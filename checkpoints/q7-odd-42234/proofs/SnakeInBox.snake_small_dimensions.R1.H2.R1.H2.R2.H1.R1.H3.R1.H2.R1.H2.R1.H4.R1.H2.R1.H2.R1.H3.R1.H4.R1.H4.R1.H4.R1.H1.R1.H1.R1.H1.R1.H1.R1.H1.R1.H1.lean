import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2459800 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3326223) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 9445602264933595545760) (lf 4280131071041755430948)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 99517816152213) (lf 129207314800843) (lf 136904835899561)) (node (node (lf 6375596059) (lf 139653681234026) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 121510330671253) (lf 140203773485231)) (node (lf 96218610196643) (lf 7084401006900703232156) (lf 990912328639266970) (lf 140754200363192))) (node (node (node (lf 148439304618014) (lf 105563317338136) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 6778560579) (lf 1062977070778040484)) (node (node (lf 88520954929301) (lf 1572928) (lf 88520954929301) (lf 88520954929301)) (lf 4353710854812276670486) (lf 14832738501) (lf 131407411765419)) (node (lf 1297054836638056472) (lf 4501284810151336230938) (lf 122610110881943) (lf 958515)) (node (lf 3837174995301750325284) (lf 69823216705591) (lf 139103053717709) (lf 563017031416119356))) (node (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 105564995961004) (lf 5839052867) (lf 131407143526567)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 663629) (lf 8389500973)) (node (lf 12013887651) (lf 846779546229620890) (lf 5973401625) (lf 8389599349)) (node (lf 128104447385737) (lf 140200551866551) (lf 122610245099727) (lf 572024230268092478))) (node (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 12282388643) (lf 5436399685) (lf 8121032807)) (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 14698569875) (lf 1957999)) (node (lf 99517413531813) (lf 106115557187765) (lf 4501428942933745877066) (lf 8523800631)) (node (lf 129204227498147) (lf 106115691421881) (lf 6778806307) (lf 141304291885304)))) (node (node (node (node (lf 13020446866) (lf 3227941) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 13356277955) (lf 4280131071041755185188)) (node (node (lf 100615985488019) (lf 117660227125306) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 1053962173398221003) (lf 1117020816129425576)) (node (lf 12819112095) (lf 136901614280857) (lf 990909030104334484) (lf 1144045712696983726)) (node (lf 127005338443943) (lf 9298010295745849426076) (lf 68725718605909) (lf 8523849851))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 6778691653) (lf 1892455)) (node (node (lf 119307280507017) (lf 136352327729216) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091751) (lf 1695823) (lf 1071986469458493610)) (node (lf 88521290514584) (lf 105016045559979) (lf 118211661586583) (lf 974899)) (node (lf 3837174995301750308872) (lf 69823216672799) (lf 1135028616763703452) (lf 141304224653533))) (node (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 6912925767) (lf 1071984270166999206)) (node (node (lf 102814874558611) (lf 128657222615126) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 5839167571) (lf 130307900350669)) (node (lf 55528088969251) (lf 68723839311931) (lf 66526426865689) (lf 8389566565)) (node (lf 6789194545579406164104) (lf 140200551833759) (lf 140202699612319) (lf 141304358887615))) (node (node (node (lf 954862087250813074) (lf 138550545711156) (lf 954862087250813074) (lf 954862087250813074)) (lf 6863008549520194945170) (lf 5973270537) (lf 860261)) (node (node (lf 10805813403) (lf 2080894) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 3394597273064513765396) (lf 7449960495)) (node (lf 810742502202319010) (lf 103916399665325) (lf 122610379350219) (lf 2039929)) (node (lf 129205167055019) (lf 141300197744825) (lf 15504023779) (lf 3162371)))) (node (node (node (node (lf 1376393) (lf 3285391) (lf 1376393) (lf 1376393)) (lf 7449468967) (lf 13624729795) (lf 130307497681093)) (node (node (lf 819742003801809042) (lf 126456320278586) (lf 819742003801809042) (lf 819742003801809042)) (lf 846776247694688404) (lf 6241787981) (lf 131407546245347)) (node (lf 14966579355) (lf 136901614182553) (lf 4353854988144777773078) (lf 7449976881)) (node (lf 127005875298467) (lf 69823350956091) (lf 68725718556749) (lf 8523833451))) (node (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 125908377182403) (lf 4353927054535982366758)) (node (node (lf 119307280490633) (lf 119860995244116) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841239) (lf 16040730831) (lf 7315742821)) (node (lf 3422855203) (lf 103916399583387) (lf 972895731106496662) (lf 811091)) (node (lf 128104447402149) (lf 140200686117051) (lf 52232909938767) (lf 140754468831452))) (node (node (node (lf 86321931657363) (lf 139649252048936) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 127007486173379) (lf 1908841)) (node (node (lf 120407194820755) (lf 1785946) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 14430150867) (lf 139104127590605)) (node (lf 10773132750418941878306) (lf 68723570860061) (lf 136903762043033) (lf 7852564533)) (node (lf 8560118009301034123400) (lf 9371810785588751483038) (lf 1004422578034032798) (lf 140754603065534))) (node (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 4279914871868140961812) (lf 113813212455107) (lf 7047258153)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 4280059004650550493204) (lf 8523735119)) (node (lf 1026919682631073957) (lf 139100906021021) (lf 121510733373595) (lf 4464643554372395663416)) (node (lf 1053944579064430763) (lf 141300197728441) (lf 15772475619) (lf 3350935)))) (node (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 15235375299) (lf 130307766132901)) (node (node (lf 963870386419851410) (lf 139650460008506) (lf 963870386419851410) (lf 963870386419851410)) (lf 4353710855362368127014) (lf 15906480331) (lf 130307900334251)) (node (lf 8191210140627843104918) (lf 9150449853405433495704) (lf 122610110882003) (lf 974965)) (node (lf 1035927981531660455) (lf 69823350956079) (lf 139103053766869) (lf 8255266875))) (node (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 125358554259650) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 128657088397396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 14966972615) (lf 8389501029)) (node (lf 15235063971) (lf 102816351084699) (lf 5973401685) (lf 1859795)) (node (lf 128104447402121) (lf 140200686117039) (lf 69825364451359) (lf 2089087))) (node (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 126457663250626) (lf 57731273498665)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 14698602707) (lf 1067481769849749676)) (node (lf 125905424130211) (lf 68723839311917) (lf 136354006220952) (lf 8121147479)) (node (lf 58827831861283) (lf 292768064666533936) (lf 1859683) (lf 141304359002361))) (node (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740197) (lf 129206375243971) (lf 8121032745)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 117112149942421) (lf 140203773485287)) (node (lf 56628003282983) (lf 139101174472877) (lf 120410684874907) (lf 141303956185273)) (node (lf 11879686315) (lf 141300197695649) (lf 15772442787) (lf 3260685))))) (node (node (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 9445602264933595480224) (lf 3984965149814424109092)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447589) (lf 129207314768067) (lf 136355080093924)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 990910679573217476) (lf 140203773452495)) (node (lf 100616656707747) (lf 9298023808194401697964) (lf 999919527894007962) (lf 140754200232120))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 55531042021443) (lf 1044961022799544484)) (node (node (lf 84122774184073) (lf 125357211287616) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091763) (lf 15906480325) (lf 129207851638955)) (node (lf 106113677910173) (lf 4501275802401721630746) (lf 119311441649815) (lf 1007735)) (node (lf 3837138962656239321096) (lf 69823216705583) (lf 139103053717661) (lf 563017031415988284))) (node (node (node (lf 15944596496403) (lf 119858042454056) (lf 15944596496403) (lf 15944596496403)) (lf 105564995961000) (lf 6912794691) (lf 127008828350631)) (node (node (lf 1269787) (lf 1753174) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 1712334) (lf 68726792429645)) (node (lf 15235113123) (lf 855786745484361882) (lf 66526426882073) (lf 8121131109)) (node (lf 128105521225897) (lf 140200551866543) (lf 140202699612375) (lf 572022031244836926))) (node (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 5973270597) (lf 66527500754985)) (node (node (lf 6241361947) (lf 1917034) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 8043744303020015894674) (lf 7449960551)) (node (lf 125905692598437) (lf 106115557187757) (lf 4501428942933745811482) (lf 7986798679)) (node (lf 129205167038635) (lf 106115691421873) (lf 7181492323) (lf 141304291885248)))) (node (node (node (node (lf 2751668233) (lf 3277117) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 13624713411) (lf 130307766132963)) (node (node (lf 118208171532435) (lf 119859250413626) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 1053962173398212802) (lf 136355080093864)) (node (lf 14966595743) (lf 106115288604825) (lf 990910679573102740) (lf 1076488969238724782)) (node (lf 127005875314855) (lf 9298023808193998979228) (lf 51133398294557) (lf 8389615723))) (node (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 55531042086981) (lf 4353927054535982596166)) (node (node (lf 119309428007063) (lf 138551351017536) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 7449862223) (lf 1062978719843958954)) (node (lf 105563922088092) (lf 105016045559963) (lf 122609976533143) (lf 1007715)) (node (lf 97318121824421) (lf 106115691405495) (lf 1135028616763637916) (lf 141304224653501))) (node (node (node (lf 46731190542357) (lf 128654135607336) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 56630687883331) (lf 1044962122311188646)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 6107603027) (lf 130307900350637)) (node (lf 29140078370853) (lf 33539064504365) (lf 8120901657) (lf 8389566549)) (node (lf 8560118009301034123428) (lf 7084410014100092207262) (lf 140202699579599) (lf 141304358756543))) (node (node (node (lf 954862087519248530) (lf 139650057355316) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 468422745127436356) (lf 7047258153)) (node (node (lf 10537361557) (lf 126459138850916) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 4280059004650550607892) (lf 8523735143)) (node (lf 1026915284316102818) (lf 103916399665309) (lf 122610379350171) (lf 545000433883349080)) (node (lf 129205167022243) (lf 141300197744817) (lf 15772459235) (lf 3195139)))) (node (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (lf 11879702699) (lf 14161600707) (lf 130307497681061)) (node (node (lf 963857191877664914) (lf 128655343566906) (lf 963857191877664914) (lf 963857191877664914)) (lf 846777897163456660) (lf 7315628109) (lf 131407546245323)) (node (lf 12819095703) (lf 7084382990303170461848) (lf 4353827965996922093590) (lf 60480388137040)) (node (lf 127005875364007) (lf 35738356211759) (lf 68725718556701) (lf 8523833435))) (node (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (lf 4362477613) (lf 125908377247941) (lf 131407277777123)) (node (node (lf 119309428007061) (lf 1736788) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 13893198023) (lf 8389501035)) (node (lf 11208532131) (lf 105015911276715) (lf 999917878962077846) (lf 811059)) (node (lf 97318121824393) (lf 106115691372719) (lf 69825364451415) (lf 140754468831420))) (node (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 127008023044291) (lf 7047274597)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 14698586323) (lf 139104127590573)) (node (lf 10773348927599370608674) (lf 35738221977645) (lf 136903762026649) (lf 7852433461)) (node (lf 8560118009301034107016) (lf 9371810785588483047582) (lf 1144036915530088606) (lf 140754602934462))) (node (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 4279896855820162596884) (lf 120410416455883) (lf 991337)) (node (node (lf 12684894365) (lf 139653278580836) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 119311307530437) (lf 8523735087)) (node (lf 1368103) (lf 106115557138605) (lf 122610245066955) (lf 545000433077911608)) (node (lf 1053944578930204834) (lf 141300197728433) (lf 15504007363) (lf 3178765)))) (node (node (node (node (lf 1679517) (lf 98966247473176) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 8338874188302428700867) (lf 128108474179749)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 4353710855362368126998) (lf 14027432133) (lf 130307900137643)) (node (lf 1318945) (lf 9150449853405299277976) (lf 119311441748167) (lf 1007733)) (node (lf 1035927981531652258) (lf 69823350956063) (lf 121510733455517) (lf 8255135803))) (node (node (node (lf 12013756563) (lf 102265856147496) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 1026937276964839618) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 136353669906516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 16040714439) (lf 7315693645)) (node (lf 11476983971) (lf 855787295844221098) (lf 66526426882133) (lf 1859763)) (node (lf 97318121808009) (lf 140200686117023) (lf 69825364418639) (lf 572024230805094494))) (node (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 126458200121538) (lf 8121032807)) (node (node (lf 981886983952629915) (lf 138553095848026) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023605) (lf 14430134467) (lf 1135037413930401964)) (node (lf 99517413499043) (lf 68723839311901) (lf 136354006204568) (lf 8121147447)) (node (lf 102816082665643) (lf 292768064666533920) (lf 6913040483) (lf 141304359002305))) (node (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740181) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 121510599237829) (lf 131407411994831)) (node (lf 56628540153895) (lf 139101174472861) (lf 999920078253867210) (lf 141303956054201)) (node (lf 11611234469) (lf 141300197630113) (lf 8634112179769926238370) (lf 3162383))))) (node (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 9445602264933327044768) (lf 4280113054993776934948)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 981897982156300482) (lf 1117020816129425576)) (node (node (lf 10805829787) (lf 139654620758136) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 990910679573217428) (lf 140203773452463)) (node (lf 127004935774371) (lf 9298023808194401697948) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 5704884293) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 126456722931776) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 15906611405) (lf 1071986469458690250)) (node (lf 106113677910169) (lf 4501284809600976371738) (lf 122609976631495) (lf 974947)) (node (lf 3837174991453258285064) (lf 69823216705567) (lf 1135028616763703500) (lf 563017030879117372))) (node (node (node (lf 46730922074131) (lf 1376296) (lf 46730922074131) (lf 46730922074131)) (lf 105564995944616) (lf 5839118407) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 1712332) (lf 68726792429613)) (node (lf 8338730055520019054755) (lf 1548349) (lf 8120901717) (lf 8121131093)) (node (lf 128104984289417) (lf 140200551866527) (lf 122610245099679) (lf 4686022498755334094910))) (node (node (node (lf 810733705035423890) (lf 128654940913716) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824099) (lf 4765294601) (lf 7047274537)) (node (node (lf 2214830101) (lf 2031736) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 1744981) (lf 8523735147)) (node (lf 125906229469349) (lf 106115557187741) (lf 4501428942383386017818) (lf 7986798647)) (node (lf 102816082649251) (lf 106115691421857) (lf 6913024067) (lf 141304291852480)))) (node (node (node (node (lf 11275534473) (lf 3277149) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 14161584323) (lf 128108474425541)) (node (node (lf 118209782145171) (lf 1523770) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571348) (lf 1679437) (lf 136355080077480)) (node (lf 10671579287) (lf 136902151184553) (lf 1761367) (lf 1144045712696787118)) (node (lf 100617059360931) (lf 1564735) (lf 68725718605901) (lf 8389615707))) (node (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 117111747289283) (lf 4353927054535982596134)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (lf 101717107859607) (lf 14027448519) (lf 1071985919098699946)) (node (lf 105563922088088) (lf 103916399648939) (lf 999917878962176198) (lf 1007699)) (node (lf 101716168335525) (lf 106115691405487) (lf 1135028616360984732) (lf 141304224522429))) (node (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 6107619411) (lf 139104127639757)) (node (lf 55528357437477) (lf 33539064504349) (lf 136903762043093) (lf 8389566517)) (node (lf 8560081976655523119240) (lf 9371810785588751548590) (lf 140202699579551) (lf 140203773386943))) (node (node (node (lf 954862087519273109) (lf 102266795671606) (lf 954862087519273109) (lf 954862087519273109)) (lf 29140480991253) (lf 468422744456331272) (lf 8121032805)) (node (node (lf 12684861595) (lf 128658162139236) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 4280040988602572242964) (lf 7449927759)) (node (lf 1026919682362613922) (lf 139100906021045) (lf 121510733439179) (lf 545000433883349048)) (node (lf 837765199746654370) (lf 141300197744801) (lf 15369789635) (lf 3219847)))) (node (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (lf 11879702695) (lf 15235342531) (lf 125909316706469)) (node (node (lf 963870386017198226) (lf 136351925076026) (lf 963870386017198226) (lf 963870386017198226)) (lf 1499191) (lf 13758980293) (lf 131407546245291)) (node (lf 14966579351) (lf 9150449853405433594024) (lf 4353854988144777674774) (lf 60480388137008)) (node (lf 819750800968704162) (lf 35738356211743) (lf 12839352759550854397980) (lf 8523833403))) (node (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 4362477609) (lf 116561924366530) (lf 128108608643271)) (node (node (lf 119307817394313) (lf 125358553464916) (lf 119307817394313) (lf 119307817394313)) (lf 105015642742935) (lf 14966972619) (lf 7315742797)) (node (lf 11476967587) (lf 105015911276699) (lf 999917328870719638) (lf 679987)) (node (lf 128104984289447) (lf 106115691372703) (lf 52232909938719) (lf 140754468700348))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 127008023109831) (lf 66527500755045)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 14295916739) (lf 1135037413930598604)) (node (lf 95119098552483) (lf 35738221977629) (lf 136354006221012) (lf 8523817079)) (node (lf 1400875) (lf 9371806279240076607646) (lf 1144036915530023070) (lf 1153061708313116862))) (node (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 4279914870218672078868) (lf 129206509478091) (lf 8121032745)) (node (node (lf 14832378013) (lf 128658296356966) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 121510330785989) (lf 69826438324327)) (node (lf 30239321546787) (lf 106115557138589) (lf 122610245066907) (lf 544999333566283832)) (node (lf 1053944579064422562) (lf 141300197728417) (lf 15504007331) (lf 3195149)))) (node (node (node (node (lf 1679533) (lf 100065759117336) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 1613893) (lf 130307497435301)) (node (node (lf 3246879172297385738248) (lf 117660629778496) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353683833214512447510) (lf 14832771277) (lf 131407411962059)) (node (lf 35736342749209) (lf 1531963) (lf 119311441748119) (lf 958563)) (node (lf 1384489) (lf 34638576148527) (lf 139103053766861) (lf 2072701))) (node (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 125358554316997) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 138552693194836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 16040845519) (lf 7315693613)) (node (lf 12013854883) (lf 855787295844221082) (lf 48934106603545) (lf 1728691)) (node (lf 128104984289445) (lf 105015911309487) (lf 69825364418591) (lf 572024230805094462))) (node (node (node (lf 99516339658901) (lf 119858847760436) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 126458200178887) (lf 860263)) (node (node (lf 981886983818403986) (lf 139652607492186) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 14430134419) (lf 9298226494919463764140)) (node (lf 125905692565667) (lf 68723570810909) (lf 1794139) (lf 8523800679)) (node (lf 129204361732267) (lf 292768064666468384) (lf 7181475939) (lf 141304358969537))) (node (node (node (lf 10256632915856673923090) (lf 128655075131446) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103915996995749) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 121510599237781) (lf 131407411994799)) (node (lf 56628540137507) (lf 139100905971885) (lf 999920078253867162) (lf 136904835801273)) (node (lf 12684992683) (lf 7121298999747529801888) (lf 1876069) (lf 3211535))))) (node (node (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 9445602263833815416992) (lf 4280131069392286416932)) (node (node (lf 118209782161559) (lf 116560715481146) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 1053955576194228418) (lf 128108541542568)) (node (node (lf 10805829783) (lf 139654889193596) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 972894631594852500) (lf 1144045712696983758)) (node (lf 100617059377319) (lf 9298023808194401632412) (lf 51133398294605) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 6778626117) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 128655746220096) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957911) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (lf 106113677893785) (lf 105016045559987) (lf 122609976631447) (lf 974931)) (node (lf 3837174995301750325256) (lf 69823216672815) (lf 995415378645057692) (lf 563013732344234044))) (node (node (node (lf 46732801122323) (lf 125355600674856) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 6912860231) (lf 1071984270166999238)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 1728595) (lf 139104127639781)) (node (lf 1351717) (lf 35738222026805) (lf 5973385241) (lf 8121131061)) (node (lf 128105521160329) (lf 140200551833775) (lf 140202699612367) (lf 141304358887647))) (node (node (node (lf 954848893111279762) (lf 136351522422836) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824083) (lf 5973352519) (lf 8121032805)) (node (node (lf 4093878293) (lf 2064508) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 4280059004650550607940) (lf 7449960527)) (node (lf 125906229502117) (lf 139101174472891) (lf 122610379350227) (lf 7986667575)) (node (lf 129204361715875) (lf 141300197744829) (lf 6913024035) (lf 141304157634752)))) (node (node (node (node (lf 1245321) (lf 3342687) (lf 1245321) (lf 1245321)) (lf 7449468971) (lf 15235326147) (lf 128108474425509)) (node (node (lf 118209782210711) (lf 125356808634426) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 5436448837) (lf 1925227)) (node (lf 12819095707) (lf 136902151184537) (lf 4353854988144777773126) (lf 1144045712428351662)) (node (lf 127005338427555) (lf 35738356244535) (lf 68725718605853) (lf 8389615675))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 4362477615) (lf 125907840311491) (lf 4353900032388126785574)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 105015642841255) (lf 14966989007) (lf 1941613)) (node (lf 105563922071704) (lf 103916399648923) (lf 999917878962176150) (lf 1007667)) (node (lf 92919941079177) (lf 106115691405471) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 118211393151171) (lf 1071983720075411622)) (node (node (lf 102815008776339) (lf 139652339056726) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 5839151171) (lf 139104127639725)) (node (lf 55528894308389) (lf 68723570860085) (lf 119311441764505) (lf 7852564565)) (node (lf 8560118005452542083208) (lf 9371810785588751548574) (lf 1144036915530088654) (lf 140754603065566))) (node (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 4279914871868140961828) (lf 1663051) (lf 66527500738601)) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 4280059003001081724948) (lf 7449927727)) (node (lf 1026919682631049378) (lf 139100906021037) (lf 121510733439131) (lf 545000433883217976)) (node (lf 1053937981860438178) (lf 106115557171361) (lf 15369789603) (lf 3227907)))) (node (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 12819243183) (lf 14161633475) (lf 130307766132933)) (node (node (lf 963870386419859607) (lf 138550948364346) (lf 963870386419859607) (lf 963870386419859607)) (lf 2287648496959042666518) (lf 14832738507) (lf 130307900334283)) (node (lf 14966841503) (lf 9150449853405433594008) (lf 4353854987594686316566) (lf 60480119504944)) (node (lf 1035923583082487970) (lf 69823350956087) (lf 121510733455565) (lf 8255266907))) (node (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 125358017388738) (lf 128108608643239)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 16040714443) (lf 68726792478821)) (node (lf 12013838499) (lf 105015911211163) (lf 1777753) (lf 4501537042519412064306)) (node (lf 128105521160359) (lf 140200686117047) (lf 69825364451407) (lf 139104060407996))) (node (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 117661570228418) (lf 7047274597)) (node (node (lf 837756402579759250) (lf 128657491050586) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 14295916691) (lf 1135037413930598572)) (node (lf 99517145063587) (lf 68723839311925) (lf 119311374647448) (lf 8121147495)) (node (lf 58827831894059) (lf 1581121) (lf 1144036915261587614) (lf 140203706269886))) (node (node (node (lf 47832447000599) (lf 1490998) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447603) (lf 120410282221763) (lf 860201)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 121510330785941) (lf 69826438291535)) (node (lf 56627600613411) (lf 139101174472885) (lf 122610245001371) (lf 141303956185305)) (node (lf 3288703013) (lf 141300197695665) (lf 15772442819) (lf 3244301)))) (node (node (node (node (lf 13691617436) (lf 102264782405656) (lf 13691617436) (lf 13691617436)) (lf 16040452267) (lf 5704818755) (lf 1062977070778040516)) (node (node (lf 3246879176145877762056) (lf 119859653066816) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710855362368028694) (lf 15906513101) (lf 131407411962027)) (node (lf 35736342732825) (lf 4501284810151336230954) (lf 122610110881991) (lf 958547)) (node (lf 31339370061861) (lf 34638576148511) (lf 139103053766813) (lf 563017031416119388))) (node (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318457409704) (lf 1630279) (lf 131407143526599)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855784546461073558) (lf 8781650092566125297862) (lf 8389501005)) (node (lf 15235080355) (lf 855787295844155546) (lf 8120901719) (lf 15168323762)) (node (lf 128105521160357) (lf 105015911309471) (lf 12913148743045081579550) (lf 572024230804963390))) (node (node (node (lf 117108525703317) (lf 1474612) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 1035945575865442498) (lf 7047274537)) (node (node (lf 981886983952621714) (lf 1867876) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 14698569923) (lf 1135037413527748780)) (node (lf 125906229436579) (lf 95507501207548606221221916) (lf 52233044189211) (lf 8523800663)) (node (lf 102815948431523) (lf 292768064398032928) (lf 6778806339) (lf 141304224751809))) (node (node (node (lf 100615582834835) (lf 136351656640566) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 119311307415701) (lf 140203773485263)) (node (lf 56628540203047) (lf 139100905971869) (lf 999920078253801626) (lf 140754200363224)) (node (lf 15906218155) (lf 9445602264933595545776) (lf 4280131071041755430980) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2459800 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25fc19881eb03c61e243c988e711a20dc400f89ad8b3a269e2c0899f89c2262626f800892ff25fc4c487390e760d044cf89a711d21e243c988e711a20dc41b785811353167400f49a7933e25fc4c4873b06820d0c39c83c5078625f401486a91356239c3c688d10b8e160a4cfc97f13121cec1a08343131623a41e283c3005211d424089a6931325fc4c488e9135a25f435689a906820cfc1328267133e00224d4c98911d226b44be86ad0d4e25fc4d589a911ce1e34468848100520f0c4d08342935b2624474897f078a0cfc1a1873d04ca099c00489a90d5626ac473878d11a217242c149ab86e2259a4d4c48308f2269e468878d11ce26961b889a386de007a4c4c97f0f121e4c47388d11312120c4c58341134309944c7c2670011262e3c488e706e2263a4c4c6ab12ce0dc42cf83410e7a16024bfc98901da25fc06980d512ee26744be88e90f12263c47389671315267635386ad0416264624c801e92ff262407688d113221e344bf49899312035401a8267007a032406788d106761e4c3c688e911ce0f0c1d88967005222844c584b3096a14d43d9899b9186264e3ec8928931325dc4c980d3019a262400482650676266c35386ad12ce120447380290f1226724c9c9a111ca25dc39188d10f261e3447488e713260024132833b13360f041d886a710ee228436382cf1345264e4c980d901de23443c688e7134223944bb89a50676266c4cf86ac934b1c8c12f82590f6e21dc42f86c70592268e49988de932723443c688e70f2623a44d088e512ee1c8c38d80c5078a259c19d86a704be096437c887710be23841648992934325dc4d18265066a00244c488d113421e4c3c6811111d2265c473498981a603344bc848312ce1ab447387891311268e4bb833b021e266c35386ad0932267c00489a1019a120400f8029041208840a249a191a203643c9878d01de23a447387d90f69267e241847f11a200a43c9899d878623a24cdc10f044a00a437f84b711d2262c3c4879311ce23444ccc0cd12cd2646468878d11ce1e4c474898b065603b41b3836f06da228400f885f08f2125c23a8991019e044400485f90d4e1be4470899511ca265e3ec87d2932b1c8c38d82db1327196c3b6499191a21e34473879311d21c8c01487010d4e17ac3d888df0fb225ec472498f8f121e4c47388d106de263623d801e93171aac35485f70bf2002406a80cf11a21e4c4c4c8e912fb1c043fec6ff00511fd63fe87ed802e1fb43fa492f866203b406980d512fa24bc47487910f12238c4bfc96711cd25f6391897d001225e44bf497d930205144be88e30d4e1aac4c3c4b7130b088c014497d8e4625f24c1c6e30c59260639185f912ff238c4bec78b11ce0d9c1b688a110be25ee16d893292f317dc24186aa925f0354069833101da17f4105801f094a12642bd85c70b8600a4461892f0dae1c0435689778bee25d62fc8008925f199c1b3836d1142217c16d892e8fd3000400b87e9102a1fca4b7c79111d21c8c06680d501a625bc01485c70af611f425b84730012007c13281df0da60cec46f83c1076221dc450897111ca25ce3ec87ce92df1e444748723019a0f0c4b78499003e07fc369833b11be097c3da88770fb61f6445088e512e30b3c499496f8f2223a42bd85c311861ed44b6c7db0fb22284494c92911c925ae49488c292d314dc3b5495389a61c8c4b48481096a11f423988e30afa1e2c3c8879911ce23a444680d5019a002400f826503be0dbc19d87b50f6e0f043ec86d3041221dc47288df12a624ca4b4c4d30b0215ec2e384bd11d21e543c88789111a238c47380cd12ce1edc19886a892cf1b3c366801e92cb12042e3857a92c709641b0833c92c32394487877492bf1cec49f495d8ec20e843de495b8d7225661ab87a092af1d8c315495588fa106a4a9c2c105920a2c42f495180421fac40b87fc929f1ff4010494d859e1db24a5c40f08161a923bac65b0ed51dce3ba87190ee5252626d894789ba00224a2c1850c9524ee3a2893d11c21f643ed88a1125224ec4614943810e14c249ec65b0eae1db249dc93d10ee1d6c49d493d927a14dc4a0c6730ee924fe0c5864a927b24f439d85f30bea0024046852f0a621f2c32182be927b1cfc13182610012114c298852d05661f1c32749338e86199c3b649318862141a494c50d0eb224cc4948930927719cc3b64937921e22cc3a2876e92530b0417282e705b62114414885f125224dc48789398ce61daa49bc73d09aa135c0308009126b055c14749298e7a24a2499c7590a1a24c416082cf05ca0b9c16d8877108a20a442f82570e7e24ac499876b12531d0c3a288df125222ca499c537121e018428287ad051924c6339892f8eb214fc3b9492d80c2141a495c65b0cce23842f488de924f24ac452886f0cb6249c48982d305aa1dac160883d10421d0c3a288a31252226a495c92705820b3c17282e705b621ec4298839103a196c3b587430e8a21e4438892982ca018414749278ce61dca492c65b10c5247648e891492470b6c437491d922e24740b2892190de0b9441c491f8cb622da48ec91705a60b3c0b2883c923714fc46149198a7e21ca48bc2c105162456489886f05b6214a489c2c9059e215a488c91111de194c47b49118cce196c475490f91ca2436459853b1185242e3b587430e8a22d2484c0eb003d) (ReplayFast.packedGroup 6 0x24ac4b688e30f2223a43c588e70f2e23441b8836f003e26f42bf847312761f5a4dec96d11c624a4497879111d20cac3eb496f92de1eda4c0c1e5068524a64b688e30f16239c3c888e90f2e234449789b507861f443ec87db1142170c49488c292a71b8c470493789321602497c92b12da238c3c888e90f16239c3cb88d1126e1f1c3da837106de007c3d88499125e1cf41978580925f25b4471879111d21e5c4688937136a1c14470878b11ce24ac3e387cd043e1ed41b8836f003e1ec436888df0ca6128c357836d10be0d9c45083450b86088c2e4834301aa15d449788e512a621dc161872f0e3609c40208509137a22ca4b0c17b0c59254e15f82b705fa024a497c96d11c61e4447489370f2e23443e689b5043e0d0c2ba873f0f16239c49587c70f6a0dc41b7801f0f621b4446f836d125e26040b74937925625b4471879111d21e2c473879711a224dc3e4893b096e15fc19587b4926f24ac4b688e30f2223a43c588e70f2e2344391871b126e254c38184b711c215ec26c87d30fb225824dcc4990f6125fe39e832f0af924de4b688e30f2223a43c588e70fa61f6c45087d911ca25fc1b6885f05b624ac3cb88d10e4626e42be84d309b224da4dcc96d11c61e2c473836d10be0b6c3c888e90f2e234438d80d300521c1449e88e092ff25b4471879711a225fc19d833d043e2656069802892ff24ac4b688e30f16239c3cb88d10e7a1edc4b7857c925725b4471879111d21e2c473879711a216742cf801f06de25fc49d899512561f4a4cac9b50ad6262e0ed833e92770f141e18028925725b4471879711a21e2c4738599116624ac3c888e90e7a1f64472825f10ee096442f87db11420b0c49d497f9256099c13280090e7a1cec4b688e30f2e23443c588e70b3222cc2c2879111d21cb438d85c708fa160c19a87d70fa612ec3ec841b083a26e2495c96d11c61e2c473879711a216742cf801f06de16643c888e90e461c6c4bf833b067a07fc0ed856f01a615ac01487b30fb223943eb873f0e0612ec49588e10ed6258429b852c92ff262c4b688e30f16239c3cb88d10b3a167c00f836f0f2223a41d883c507820f0c450802910ee26d44ca83410ade25fa4e9c5f50e7d273e2f7873e92ff1e2c473879711a216742cf801f0b3222cc3c888e90e461c6c4bf87cf0e06273c47049d18d6217fa4e7c7b30d5e1b4c46f86531379273603d807902fd272e27589c99052013442f417f82fa05fc4a8c951000126560ef8337133e160a4c5c96d11c61e2c473879711a216742cf801f06de1e4447487230e3615b42b4857106820cf40ed83b1078a0f04450802910ee12dc3e7897f8e7e1f64472892b129925b64c588e912fe26544e4896d1185272635086a303d207ac4a489af005212cc23f84b50a6a00244e3c0370e7d26be1e285cd0fad264e26b873e931726bc473899512fe07a40f581e30f26262c4688483090211ec4cf80090052007c06a82670b3e270a4b6c9af11ce25fc4ca86a103d225b41d883c5114200a425a89930f9d25b64bf8995135e239c350896d0fa126be4ca897f03d207ac0f187890f1a23a44688483090211ec4cf80090052007c4d780d504ce0f144e2c0fb0679270e19e81170af926be4ca897f03d207ac3c4878d11d2234424189b5001226b606a857c932b25fc0f5872b0e3626b439c899f11a21e3447389950d4a1abc36388df135e002426b88b3085219a42ff49af8e72135420988b3135e26f24e0c077053526fe0bd8298937b1cac38d89bb885217fa4dbc0770a2126be32886530c8e23824cac97f03d626b44cf88d10f1a239c3c988e91292230c4ca869512da1eca4d6c97f03d2078c4d689af11d21e243c988e711a2034c06a80cd005225dc4b3801f0d4a167425e857a935f26b44bf81e903c626bc473878d11a2034c06a80cd136a25f44bb801f0af6129435249af92fe26b419c8995135e25fc4d68339136e1a7c39f49b792fe078c077801f0b420cdc4b3899503d21c8c38d86a50be225dc3d987d711c2033c3ec80290b9625824d6c9bb12fe26544d6858311a21e4c474878d11ce26dc4de87a90f9d26f64dd8995135a160c468879311d21e34473871b0d4a1ecc2f887db0fb21f5c47088a111ca0f0443b82cf127926ee4bf8995135a160c468879311d21e34473871b0d2a25f437c83c511c20cf412f82590f6621dc42f87db0fb2228447282c3127926e627385370a5a243a4dbc9b70f6e1a543eb49b7866626be3db86990e7d26b64ca897f03d207ac0f189ad11a21e4c3c688e911ce26dc4dc89af13761f2c3da49bb92fe078c0f581e9135a23443c688e7132a1e4c47489b713721a9436388df0e460cf43e8825f04b21f6c3ec887710be228447282c3126526e634a87c70f6526de39d86990f661f2c19e49af8d4a1ea43e883330e7d26b62c089b511d21e2447389ad0b3e007a4cac97f03d207ac19889af11d22654473878d11a2267c2c189b58b92266e2e38028932b26bc474897f06520cb40f581e306e20d9c1b689ab003e228442f899b136623844ca87d90e7e1a7c3e849b38be21cfa4cac99511c9266e42f87230e72252435288c312fa266c3d887d30b0a16842508115116626d44d9893711c926ce4d889b311bd26d616082c3057221da4d9c72d0e3610a429c84e69363189430f868102d1266e4a4899a935f)) (q (ReplayFast.packedGroup 6 0x2f4e1c887bc97a31d3c5a744e38006001c2714bcf8bba18025e6c67d0c3d1ffe3ff8020979711242894bc98efa10125e3c4cd0a212f1612b873e97871bd43dd4bc187421efa5dfc7430c012ef61c6829a97771f6c5674bb9800a03545974bb786ae1d343d34bb582821cfa5d9c741160b1e2c5824bb1923a1db25d7c73d090625e419c8582975b0b2449e4bab8f1a1e8a5d4c6b90f4d2e9e3c6879e974b0cb43554ba385ee1012588c78f16212e86269873e973f0b3c2784a338f1e28ca5cec6b90f3d2e6e38786a49733096419e4b9780c203025cac6af0f3d2e4e1ab8b918e9a1e8a5c7c2fd017d2e36130873e97171b8c5c4c5e30c552e1e1c68298970b09241374b8380b60a425c0c1650d152dfe0438a1e96fb0c54030831896f72d6439f4b798ea2053c4f54b77829e18125bac69f06852dce2a88a9c96931e445a44b718f221eea5b7c04d04e52db6124873696d7151c2754b698e9e2d9e0a7826e96cb08d41ec4b638852180a5b0c14f0c052d7e2ed873696bb17c43524b0d8e8a15245864b5b816e155a585c76316152d6600180050bf52d5e3b184c9161526de3b389b696ab08d40d34b0f8a7a2c3a5a9c03d01b12c3e3a98b0e96a308d438a4b4f8852139a5a6c6b70c012d2e26484e696931b943dd4b4789c2035a5a2c5990af52d0e2ee86b10c012d0637087ce967f0bec15d4b3d860e1e0259dc7490f3d2ce626484ea966f132439b4b358322193a599c1910c952cc6243857a965f121c2c14b2d8bf61cfa595c4870b012ca637a862a88831d242204b27885213b2592c2f104ae0a2a591c7430eae19543b54b218dea18b258fc2e90ee511063c58b1e884f109c2ff4421884211042364b1f8d6e1e8258ec34505152c6e3a185dd0d62199c2ff47eb902e1faa3fac7f500412c6621f8512962f092414d4b158f221bd41cb896c8fe71fcc00b4b13868a1e8a588c34f0f452c3e264804d09d52c36173876e961711242874b0986ae1e8a583c04d04e12c16359879e946313645184b0387221f02580c5dd15ff1adc2ff43858816125421d4383870a00641c14afd82660ab41474afb89a615f257cc7890f452bde01b809095eb0bcc579c18b03a1284e1bd8a1295e3127c24d861e95df0bcc15b4aed8cd223ba575c9b909092ba6250843495cf128421d4ae58cee19a44234ae3918a194c4634ae18cee00a432e870310912b7656c86d10da62b7256fc5e90c452b764d4801f15b70dec3da4ad98f621ecc1bc89a895af233c2a688be95ab195c338884895a713642c1857b0a6a00d42cf80d695a3041c08984029353167c4d44acf876e1f4a566c37705192b2e1728772943f153c50f4a698a7e29a2564c7930f7d2b1e3c98a9a958b08f40e94ac383060aea560c73d05712afe3ab8774957b1e543df4abb8e8e200255cc6af0c3d2ade3a3876c956b064415d4ab38eb61db2558c6790ee5190e321873e955f081c00f4aad8cde1db2555c3970f792aa633a876c954f0c243c04aa58dd61f0a551c17305752a862a88784953f0e5c14c4a9b8ec22a6a54ec3090f052a6e1cb87be95330e443df4a9786fa1eca54ac7590bc6196c549c4490c552a462f5873e951f016c06a803e951b0b845244a8b8eaa1daa544c7550edd2a1e32d8772950b08ec1fe4a8384b20d84145480f8ce61dca400c75b0edd1fc640780210fe22002540c34f064127c63a689f094ff1cec3534a7d871a1efa53dc40908b11bde3ae86f694f30bc43c24a7786da1eda53ac0d5068529ce1bb87b494e31d543df46f78dee1eea537c75d14db1bac3dd4a6b86ee0a2a534c7590ed5299e1db8a1894cb1bac304c5db0c55180e301871d0c1128f61d58a3c94c7062c3244a6184be0f0419e4a5f846a06a252ec5cb14b71c0c3e74a59844200a252bc43f0c552956178878294a70c0c3c14a518b5e1eea527c6eb0f7929361288298949716bc3df44f18eb6290a255c7bf09561ef2274c4e90e3e13c2524c7470edd291e238841a948b120c2c04a438e821dba378c6f10f7529061bb82eb080128fe1b6833c947b097c15c4a3b8eb21dba51cc5b30f7d28de219801e946b095c17882b894670d243d14a318b8228be2408582945b10b42814a2b8da6007a514c67f061a1e02513c4530a6928962a68784944715343c14a2186061e0250fc4d10a6128761d88962943716bc2974a1984ae0bac15c4a178b8a14d250ac4830b05284e1bc801e9423095c17682ba941f1f7c3c14a0d860e1e12505c2ff02ca072a504c5c30a69281e3ef8a0585ee1e02501c75304e528063ed87b093ff1f7c4fec2f70f0527ee33d877e93f31b1c3d949f7887e143a4fac25705e20aea4f9c7db06ee1eca4f8c24b069e09ba4f7c4a1003d27b63a784290c0927ae2ed860093d303ec2d58497094a1aaa4f3c43309fe279614889e386ea27861b9801e9373125c4dc49df89a2153429749dd8c461884251843493b712ec4ac49d98e0a275e25d802893ab07ac35649bd8e8a1daa4b7c1850cfe192a4b6c7550f7925ae35b892e92b30894014492f8e9a2562495c49903fe007a494c96d11c61e5c3c588d111ce24ac497892912de25b4471879711a21e2c473879111d224ac49787b50fb223943ed896b114124a64b688e30f16239c3c888e9125224ac49787b50fb223943ed88a10f2e23442be896b89b225aa497c929125e) (ReplayFast.packedGroup 6 0x1d745904d8d9afe323c5e0875d10f5362e1c883a110dd323e3df8bc1191d36066c08d8992021adc4794d87978236165a4887c9b07044406b4d81920235f44794aff988a2bfa6bfc885153621b26bec5dd0bfd355e2f58d331aad2f063b08bc09af7173c25e85d50046045438786390a6135e625e870f1aef008c2eb4d758bf2174e12d873e8b9f174c01285ce9ae71e3c3c488989ae313542fb873e9adf04540494d6d91ca35ae2a588289ad3354c4724d67822a02626b2c5f30c8d254e4a988e29ac719ac33a88ee9ac3096c39f81390515357e146829304b605aa6aecd5b10720b3440c4d5b85c60b2c40e4d598d661ae44764d5789a617ac21884830a121a9469285810d9224226aac21b0051354e4618543105135460038141090a1ab26a2cd411a8a22326a7cd4b0b56140a6a6c4310011352e28380f90a05352612e89929a67165c6994d47811a0ae26a2c7a11a870d3c42f4d418f1a1e3c4454d3f881610b469c4d31800609746984d3d8f1e2c443cf86b910c134ee00d80d69a731a9469286de9a6f21fc004813b056d345609a8d149a6b053c4f84d338ad2166c692801e9a63016c697c28f051a081c0b54d2d89a6120c23d8569086e140a5b3c24b05ae2d9a695c38f05960f62694c5eb09a610c4693c4830835349635281ff0d59348e3b28c669a2b07ec0b44c6784a20e3c16589be97fb05344f547758eae1dd25fcc74f18cd205e3a58bf89027136c5fe48118a722d5a404c7411a39201e1098d148fdf20443f74001902600023fcc81310111fde40b8806802f1fdc00b47ef8ff2005a000c7ef000127562fc89d49a431d943184c9f8ec6327a68fc6b91675319e32b8c6696f700ec5bd4b2f89c22cba5fcc65d17f12ee62708bb892b71d244ad496b8f1625aa024c74d0091338e2f58ce298ff1d9c63f4afd84c22bf2581c79516052a563718a949a3b1d543b64c8784c2321a636c2f518d92c463a68b10947f096451f4b798cb22de255dc2c9157525be2fa896e9a371e244974cc383f6330a663c7df198d34661818a8299370bfc64d4c43892a310a68bc15702c207ba68ac1f90481344e12f8c969a2317ac36486209a1f03ec2d68d0d803a0e2a685c4810af53426333876a9a0f12043554d05871a1ef2681c4550c9d340624086a499ff12042f886fb0d4933f624084be99f71e243de4cf98812192a67bc0f50b4d33d60b181d299e716cc3dd4cf1861a329a677c69b0b0133b60b1862099d7099c19e4ce983561922673c0e90801339639d864899c71b2435284950c3d3386077833c99bf044419e47fb83c60cea010c7fb004133760ff81ee86bb11245c4404980920d741384cdb826a0cea66cc5b319af13342874cd58e7a0cf2669c78b19a31acc3d04cbf84921d9c03b8cbe999f1a043c24ccd8f121e823f5c7eb0001332e2d7853494ff29fc19d4cc9808209c2663c3670f65331601780eb00d5330e09a816e998304f409d833a997f0b1c14e4cbd868a1e8265dc1fb067505f63b2817d0bce18b265cc4990db532de0f5833a996b096419d4bf384ce2fca659c2c9126532c62e187d6995f0b243b64cad89b21cfa655c10501d204a23bac53f0ee9327e64f862a9953243c3b54ca78d021e02652c6b90f41328e23f841a994313344584c9f8e62144a64ecabf116d326e0b28a8299330d0c19d80ed13391b5e36386a68dab1b5400e86d696f700f45bd4c9783160ada64ac66b16a1324e12883a1064132464ae87bd191f0e444374c8d991a1d843b388ce991b21cc3af888299171d643ad8872991323ec3af88c6990f064415f4c858036006436c4c8389a616643da8afb190315ec10580ed1372007a1e7c113022e277a1e6c3cf00460f32599c5f5166531fe03b85410a2531f642288e9111a08d41c883d898f70274005884496a7097c39f833b06820efc5a94c79843e07ba63bc5a30b42007a63ac3f107ce0ada639c01b003a0e02638c11707a131be147828b01ee019a636c3b501060ae2635c7650bc61cda634c8930692229a633c5db13752fbe1bb8bee98cb178c3164c6384a231861c7829898bf1d3c2734c5d84a2316e3b289be98b3002c2364c5787861f4262ac24b049221b2629c7530ea222d2628c4d10a9a1412627c3c90b9a1f4a626c1130a69312e0028c49800e2fc2623c57d0afe105c2434c458bb6177447a481581da16023fdc8150ff5310e20584869883043c3e94c3f8a7626f261ec7d70f9e30ee1d887e698731d0c3b54c37849609ba61ac7630a1d30ce0bd8630986315bc39f4c2f8e361eea616c249138130463c58c1098571e243cf4c298ca617fa613c25f057d30963a58b9c98470ce439f4c2189922f4260fc74f1375307612f873e98370d243d24c198e961e7a60bc3090aad30563ca895c98271f743c14c118d6e1e7a607c3130f093036351858298171e245c94c0980b60a32597c005006a2cba603c7910f7930163518342980705940e44c018076035a5ffc5e917892ff60028453012214d25fdc6f90f9d2fe62ed8bf78d7226ea5fac30b07f92fce01a833c97e309a439f4bef86da0f2a532c6530eba29925f6c6e10f792fae12c8a9097d319ec3244be78a961dca5f2c60f0e7d2f8e09b862497c314bc158873e97bf096439f4bdd8ce615144de4bdb84ba1cfa5ecc7930f752f5e268852c97ab17a40b2867d0c45))) (q (q (ReplayFast.packedGroup 6 0x17ac72ec8e10dea238a29fc845179e228416b853f11c92f3e56e88df029e2b645a786af11c619ac5e74e5b8dca238a72cc5eb0c41395e2f48df308a6277272ac13b03d9286e14d87bf00de286a729c4350c4939464ee8005000e137c5f84e4f8992233a726c8ad071e220a725c5511bd9392613082630011391e26c8e411c8b14d4721c5c10051390622a80289c7f259c71c4e3d8dd6229271dc6e511d938e637288a69c6f167c56d434b8696052c61b4e358bf207843534e338992144270bc04f04e1376608584029b9317ac36586249907053c61b458786f6284c4dc84a30b02161c284476f84e21dbc02085370a0932063da87b1190215f254cca9911352d3e6eb859d0b3e3722544c9670f65157e2cc87b50f62082c2698c830abe1b1c368801f01da03dc2c08509102b12d4621455f8b321ed43d8820b09a6320c2af80f7003e26e42c08587805e360a2afc20b09a6166428484a3086e007c205881483af217c54481d711ca22cc42282df0a7f15143b741d7951222cc46884cb108a239c474853f1bb2385c5a78e3311be0c94414804d0a8e132c0eb84ea869b1b9460a41d7849609c41a685b90b6e161c2af81d6864b15443bf87830cf60c3c17e88e104e72284691887683af092c139827102960d143f689f9129e238c1d181d7064938ce422814f1c2e092c1398b67009a22846e788289c2f0b0416e87830aa220a25a7cb4f11be382e7058e169c6319ec6e6c6eb11c12d3e4228b6711422d3c29b878305ee37325a7c8e7108a2d9c450824b1bca238c6eb8585169d38be20485349c5b098c39f4e2b8dd630526e7c5511b9d370e451867b11492a2629f8dd91512211446f885f1b8638ac4724dc38a9a1e0c160824b11d2370c45082f710ee2f041d0829b0b5e01bc4ef4dc3863a370a715c2df155938a66e2876c9c4f15343bf4e2185be1db2544ca89108a217c71088e49c4b13442a78e23810e14ba710c2df1551387e311861f041205a25c4c08705712a2629f88e70a9a1dfc33d8651151216bc5eb843f171223ec5758b8b12012e264708aeb0dd62e244714aeb8d8e2bac6f5cc770f612a262a6877f0cf637646f58a8910d538660bd8b209bd715343c18dd91bd623a26fec8831a4622b26f5c2c1063a2f0443b82f71142370e1a38c7c95d71b4c2f587b3040e07f431286a70d5610c425b8aea95131efc3dd8391169237f229fca890a7e239c70c890f1bd624144288dc310d537ae70c890f1afe387c70a8deb1afe38644878e1f1c2a2d244258dc311f9387e3288e1d8ed6239270dc7b10f6626e47094e1991d235fc6ec8e0b1afe376470bc7bf17820e4443b8a05114138562f586c70f621ecc30f84a11c2703ec2d34e11800e04cc4ee4e0f8992143a706c5391165382e33d8e0794da238229fca890a7e381c4734e0994da23e2703c8e91afe37647038a991141381e6ee88e31786238433d8a051b99381611a82d707b1380e16289be9c030e8414d4dff8976115a6fec6eb114a377447a4df38bd219ec323453f91ce14fc42f48038cea2a2a29fc8e91afe376429f87bf072237ca29fcd7f1bb2200c6bf853e9bcf1354218841a8a7f37643df83911bce0b7c29f876e9beb17a430f4de791522d246fa4a899afe173c6ec831d1512379c47888f30f7e0e444518ddd1bf72d244764de78b9e0c746f38a889bf30e941d187f49bef1cec15c4df59bba23f26f3cd7f1bce233c466884110b62d9c6f9c89d1bba2d244644de79bce2374421885d11b62d9c44f8ddd1692235a6f8cb4911c5379e2668dd91bcd37be2a98ded85fa1e0a6f5cb4910c9200e3df8391107a37745a4884a80fb1fac401807c9bd3154c6e74de791ce211442f8b67049622846ee88e31bcb177439b4ddd9bae168c2d08dc992ce284c3d94a8995120e346ee888d1b921e6c4684dc99b92243c42288e51b86217a6f1c8b30a72230a6e4c8df1166230c26488e710be25cc12587370bb617746e44ddd9afe37746bf88991b821efa6eecdd919ef1efc4744a8995121f4c4468ddd19ed378645f875f115d377e479875f11893776461875f11d1376e17e878099ef376467b885e9bb31e543cd88dc99ef33dc4594dd78f621ed46eac37b12cd33de46f88d119ee21126e9c5570f053746130819699ef33dc46185370a7a20a45b388a11b9f0c3c3c14dcd978221da67bc4cb1afe230c47488e716ce22842878511178210fc037887705ee0ae439d873d04c2098c0048dcb14261ed467b84009b9726e420d84a309421ec2544c7d31511372647086f911c52a26474890f11ca2a246e488470eaa34226e4c2df10bd371e6e382e505b620da6e3c83d05be215a6e2cdc505a60b7c4294dc5906e0b2441c4dc385be1dba5b3c34716cd37063ca8793111536fe3ca8c8e9aff23a446885b31185323e6478d7e9b7b07743544dbb8a0e10242984db98b9636de2e680289b6b002420a85309b670e3c1a483d8993307ac64c4db180c60dd4146451580ee14526d7cdaf10720ba440e4daf85aa0b4c40c4dad90fa1adc43c4dab8ed61d543ad88829b53044406c4da7821604a26d2c4330c49368e10f8223028936860c7864e9b3f23bc22088fc9b3b009c25a8d9b8d5a34940f64d998f1e1e2c4494c8b99161daa6cbc4b9096a106a6cac115012d364e25784c29b2315044db4d8f8f1a1e2c46b4b218bc6) (ReplayFast.packedGroup 6 0x3c0e37189569e031b2c364801e9dff05ec2f2829d00f2000277ec3091df7018414646dd8036006436e4ef98ec6144a777c7631ddd3bde2248c7e9deb112c22689509de70df41bf801e93df1ecc3d8837d06fe27ba778c7b30f62188407d8aae9ddf1124317c6650c5d3bb62af85990f6a1ec41b783711dd7128c00f4ee9819a1602748c4c90a7a3a42773c07710693b9607783409dc70cf40fe83429dc32e641a0821d19b93b7e0b286209dbb1d241ab82d7029e3b62755c5d90e723aac2ff4edb8cd635f274cc7511d313b66300873304dd3b5e1e0833a9dab24a43cd888c9da70594768c6cb0d920a2c14780f7003d3b3e3c78ecd92522232765c3c901253b1e2ed86530eba1bac763862a9d930bc415b4ec78dd6194c2ed86b90e921c4c23085fe9d8b1d4c1a782709d870c045414ec18b963afe38187d69d7b1f746e74ebb821a024275cc5f31d6f17d40044eb583160bec0e74eb38a0a141c07d8a3693c336c44f049838bc6260a758c6190c36129a6cdc73b1b351bde2db86f69d5f14c425c8a7a9d5b12ec53d4eab883a140a754c5b311893a9e3338846951b15245464ea5840608fa730c2df1cc13a8e11783d89d430b645834e9f84160e0274ec409086d1fc61d08a4e8b7f1fc42df4e9b882212cc22b4e99829e2d0a73ac7bb16921bac47a43a38f2a0e8c73a4a2b8da228aa74bcb4911f911ae212846a93a317744e84e95868e2d92748c04d09d939d637987bc9c030984700446d88da217a0bbc5e702ee18b2652c40b1907125421b4c7d9b8e1db2249cd450a1111b602488e8869717a434541d78a9e1412071c4d30b321412024c0e3092631f4473879500921ef437288e30dd623842f886e1069e1e543d086af0d72237c3538e311ce90126071849318fa239c42280491166075c1a588290b5e0e8443b834f0f2a2c443d085890b22164c36088d11bf22f3c2dd88c286970d3c1258e9283af124c0718c7d11ce0d3c459879516221e842c885931d210126071849318fa239c422846d162216bc1d08877069e1e542c280491052154c6418d7f0f421acc35c88e3194a237a024c2dd009216dc2c7858d0696075a024c2dd09ca1e54024446d8926038c63e87e3074221dc17b846d11cd32962f584d30a0a140c39f805504c23532236c3a110ee0d3c3ca87bb08da20a42a987851c623292236c8450f2a1eec37588e10cee2d2447185f10dc20b740058d3511be38c46f986490f0a10fc0c885371c3e10742364c7d908a0c743ef88a1068e0b5c63e4e9385ba2c1a748c6c10de237e2747c4d109a635fa746c2c504e13a2e36087149d131534743c67b0f093a1605e80bf01e204aa55ec39115793a0e04482b8971f021c2a88b8e9d0309840044e7f8d4a1ea42bd434b86961fb273ec3911c0b0d1c7024e7b9b06160272fce5f0af539e63128e779a2a1aaa73acd150c4139ce2708e2c9ce312e42ea46b580de0a6a260c4c10d6a1c4a737c2611cdb17e439f449391ca211416f84929cd717c426985990e7e15ec13182611cd3120c0044e679a8a160272fc1110b01382e0c9864e9c03063415b4d4581d600bc0324d1d81d61422641c38d07420e4443b88a105ea2b060438ac11c4530de36387b6901b1b1c31244938cea34721d2c4d91c45075e1d283a3129d04061288e0081c7217c474884502020b7416f82c501c6075c468887711ca20a46f78e668203211407181d70926040440688b304960d3c1388041063a35cc588858518a235fc3df480d901a2342080c8d1069e239464188df0202399a249c8d1063a35cc1d0839110ee228424982f7101a22cc3c1854d1afe382c7284493869e30dc0a3834b11ca320c46f88d107460e9418e8d4516221abc249858f0fda253c2db88090f76194472f86209ccf22cc406c58916211dbe26885068b2b03d40604101863a35143578b110b0a092c1a78c37028e1dbc40487390ca21882071c8e90202157418e81d71ae6211445984d3101a038c16f82d705ba239473388a081c7092c1a78b110f42124c1a5859501c60c82406c8b30722228440682df05ba2394733cde9105120361c888a11166399c4728de910520126125834f16221e84249834b009216562ca87ef1019399e459834f04962c442c2876e9cc7153c7314e658d7227aa731c0870572287c13082630a06102400446c58b0a2c42192c54d0aa62092107c4310a05040647481d7063a35cc192820f0f7e092c1a781010641083e36287bd04960d3c107831e8d8b398c4228e6505ae22841628877069e1ef4255802116221e842c885930fe61b1446f8e31140939962558021162216442c9834b0fe5398e42288e505be23944228e618cf220225e7c4d90aa2388a192c31d03ae35cc1d283a107460e445e7884510ee398416e8829114221dc1a7831d1ae60c94652cca511bd3986450824b069e398458388289cc321141928e519a6a237a192c325140a230c3288e310cf6238458885910b26394401087f30d8208c438a4e518b761bda5e7c84511ca0b7c2a28a4283af075c42f45878b321ec43da84d30b0e32023f5c6eb10c517863728864813f012c04f45df8f6a1ecc36989a88a7f17842ef87ea83af075c18e88e70a7e157c459453f91d21e54422824b063a13945e788a107220d1c16b853f16ce09c461b88df009a051c41487bd1c62376c7288e5f8bd2)) (q (ReplayFast.packedGroup 6 0x430e1db8aee9687199c3a18b42a183142c28284d5086d42fe0028064a17b27f46e78090a1771e543de50b98ef60ae285bc5db0c5942d60b88144a167095c76450b189b23072857c13302d52ab61728aaca15b1af43f950ab8ec2176c32c8960955b1d0c55650a98dca3252853c1d303a204cc0b750a588221162851c4dd0e7d27063b089c0a1431d043b5509f8d662d4284ec357049209c269fc4311a7d327e2248c9ea1371c3c3534a3b85ce28ea84cc74b06b6164c3d150978e96164421284e684671e243df422f845e08ca6e8c2b91ba20af284ac61f0c4a06fc3455093808202da848c67b0f01423e370896ca11b0f4c09d8342a117137c39f508985e6325a4d6c4e11359421e0af829094bf002c1718a5e9573107455c50858f1e0d243d050838e7a1374840c067052141fe3728bd2a0fb120c2bd507b8eaa24e283cc1ed0d5924fe33e893e84ef0a0c13b862313ba41de206873ea0eb19cc5f35073851e00b46375071882a1162837c0350af9117e20a845ea0db0afc0db82b8a0d703541a050698e760bcc15c506780aa1562684c7411a1130663598c18a0cb16243cf50638ef60742830c75d17a5417e35c85fe95ff1d2457f505d8baa14ba82dc40f087526ee3a78669137541661cb87c2a0af03542c05055881e10da829c40f1fbd41463308770a09f33040ca49c78072271a826c0c1017e00b404c504b80c21412824c6c9085e1a9425d841aa08f0eac82380eb12c5411e175828ca08b19f436f4cb586da32d2641c94b1905410e43688991c32224a820c2bb1f0e0ae281fc75d180d40f607c8ae920770014033503983d61aaa818c28f051603dc818503784b20a2c81ac36906d6007a819c25b0bde0a3c14586210c4603dc25190318416007a817c6671b5540b633f8a0ca057033407e5029844a0f54012870ca04f150458549bb8d6226ea810c4d1204140962f78624a04713842e280d10af940862a68502a03f129407d801ea03b096477d501b86de1eca80cc96706fe1ed2361c1890c91109e3a486c3084d405e3ed8a5d2022405601485cd20270eec3e950118fb6403e38283b90fa140363ee8a28a01717b4804c5ef0011401e08a8090a00b096c801c25d0011400612e85f104b6002412b82591b36126420584110c9e06545ea86de9fff016c03180d89e1b134c7868afa9ffb00e46b74b5f84921d9c3a88b5e9ff7092416182989ff31cf415b82bb1fef044c0494ff581ee01927f9cb0b10b53fc637188649fdf1f4c6b782be98bb31743b38299053605ec03b882c9fdb20dc431885310ae348c42a4c5d918e31744444feb851e00cc6374fe9839a3f9e3be81c8846708cc3fa4fe581f603bc19f4fe38e7a14246f480649fc311245324fdf894610da781c65d1e0533ce3c98cf29fbb12542424f4783fa3d1a7edc20304813f6607680d69faf07d41064fd583f607b27e9c37701ea1ed27e8c0f108053f3e07a81289f9b03bc06c4fcb85922aca601c2ff18053f262f886f90c9d3f1e16087729f8b0a34148830702d53f0e17983ab1a253f061db8fbf85e60af2501c04d14053ef604782b89e8317c437e8f409f771be43e84fb9821a024a7dbc66b1db9280e3388a029f6b17142974fb380de0afa7d8c58517252d9e3a88b669f5f023c15f4f71832e088c7b84fad8fc210027d4c4cd1f513eae1da80929407053c501873313d92a8e0378aa29f5316cc2884fa78ca21dca7d2c3c10fa13e8e1cd87f494731e4c51c4ef988923be27d0c10702513e7e3ee87809f3b1f7c3c04eb58cfe3ad27cdc57b1f3312f43524f978dfe171c3eb4f95856a14d27c9c21704813e461a787a09f1f0b6c3b64f8d85ea021c51e4f8b8a7628ea7c4c75d08d93e1e11081969f0b08d432f87149f07088c0cb4f818f1e1e827bfc2db127920362f5880c9efb107c3f44f7b86da0a425d5c74b0b122eaa1a9c4cb0b1213aa0a5c353029609ba7bcc3c306753dde04c8d6702261f4a3b7c54f0edd3dd63ec838a9ee707a41a14f7184361a9a7b7c22507a5385e0f483c3068516ee0f7834086ab1d4c1aa8e16888b16ec222850e9edb1b946034f6b81823da608380988b7f19fc3c244ab8f7e12ac2df4f678f1a2e4a7b2c3570e9a2c1a7b1c04d14053d860bd8cbe9ebf1d343d04f5d832a193a7adc21b03dd01ce3b083a900e60a6a7acc5991eaf134c284480b8742094478347ef851e0f84148435f8fde202c1af4f558cd63a627a9c04d1d893d463b282d315513d3e389876b08ce18aa7a6c3b10fa53d2e2a780908923086411f448f891e12445a54f498dc21f0a7a3c32d03d91bc62dd86f09e8b08ec1134f43830e0ecc15e4f4183d21a9a5e9c79517a53cfe3a38aac9e7b045c088833e9e77044c05b4f398e8a200616788009e6f116429a4a1b8ec2286a79ac08502553cce0e781d3042a0902501c14f14053cc6230862a9e5f05ec3b2862c9e5b1544795c3110f052e763c48b9c9e532bdc01284589e4f08d4792c6eb0e293c8e11a8d2a9e4301343a982709e0711242f18f029e3f132429e89b69db3053c3358ed89e3b030405e8f1b820e04aa78cc4cd16153c5e22b864e9e2b0ec43ee87d29e27195c4abc5db085711244ab44238856108c3f44f118e7a04ac0828f050af93c3e37d8d9a8ac311bc2b04f0d896a1602785c10f07953c261668f078ece2702782c10b0255) (q (ReplayFast.packedGroup 6 0xa2923c5d10fad491626888c2a4871cf40ad924186fa0a4291fc13b03e2009c6d18f16a47b1c143e8523b92361dca91cc19103061a2a915d23906fa0dfc91552398e7a0a4491a84f714561eda91bc341021e036291ac73d00c60a42919c36506c6007a918c9a50f6d48be3da87b1245b0dc451546d78e721b5a915c739003e28ac6d252298e72275435389ab0416126436f4dff8c9237fc32552278e721c0c3eb84b90c9d48961ab8cd0a4470eac15b522190820b9444e41758596094c0ba8a9ea43f1d7c5e9521d81b2007c087836f2437077c19d521985821db290bc7490e9a218290ac7d10fa6087c909c4bd0051484619b91aa8cdf0b041478dc48cc719bc423866311d519be32a866f1091483e1a0833b1f9b043c7e6520d8eca323422988faa417166c2cb801ea413055c004520780c203cc07a8efb0e7a1412902c2e70a861dca7bfc7471efd2d362ee8b4ca407081c0b7520181da03628ffc2f9171147f677987b323f7082414851f98b9200a28fbc5cb005147d63e88985057d47ce63b86daa3e31ce48f7c4a3094a14228f6c1651dbe188c8f5c4a3206124e62a28938a3d321dc0bd88e0a3cf1c6438d8a4ea3cb1d340244ab3859e1d0455951e38eca2e2a8f0c20723bf03ec1c351dd8416082414951db80ba0c046af51d98fa21f3c8ebca5d2313045c8c451d592ce1a9a8e9c4df003e26a423b857aa3a30dc41b7832b003e26a423d857ea2430aec32591210c91473e58288f4a39b12dc8e5c4d90b0628242bd91c981de453a8e3d1c50a5e134426e8066a38b00b404851c387860cec10f87d699bf045c66f51c1872e0e844558d19112d2dde3a88b76a37f1cec3258d65237b088c0ca51bb84c6000c4fa82f1005a34ba8dcc75d0f8546de2cb8580a36b267c8d9d1b3120e1e3446e51b38f121e4c46d51b18d561a9410f81eca35b1a948d686a8a35f003c0e451ad8bf246ae10e81eca35316742cf8ef31511406680c87b0a34f03e414651a58fbe2d3a317c17b0c5d468e259841109094686003847f03dd467e33f8648a33b023415f519b82b2368a8ccc2650011465e0028092a32b1c143eb514f821a453a8c9c117021e15f28c8c0cd0681463e0c88008a31b21847638868929b1d6c4a6518b879246261e3802889e3244c2785187877646161dc8028a30735f44325181822600fa8bfc58518550a861d08251054145e63929178a2fb06140e7517b832619228bcc6691f9545de103833aa2eb1bd485551738b1230aa8b8c19322df0bdc15b516d8f121eea8b5c48308ad45a62248608a2cf195c30451658f161e7a8b1cb0510c9458642a825110a5457e24b8486a2bb223c0a7883aa2b70b0c16b8838a2b3044c1e551578b0615ec07780d6a2ab00642d651538d72223a8a8cf911109453e01a80d6a29b1f4c89087ce9853176c6144ff19fe2218a8a5c6530c554526459858911a1451e5c588fea28b079419d5143870a160c2bd914181de12842d6513f830e0ada89ec0f707152d7e2648b5ea2770bec1a1813b032d44e62ed8b36a26f04544c25135878e44ba899c5cb22631bfc3e7512f8e021f42896cb79109d44ae112870a985b0b0c6165129858e3c1a893cb67109d449649788a0a247085c0e851218226276a841c8c52106210288fc6b9176d420e35c8b789db31d4476c505f833a417a7b1c2dd1ec53b6e3588eda809309ac0244bc38eba2f0a238c5f708e1399626890829caf19ec72b4aff8d1e2bfa6a3c2c718592ca63298e648e131d74594470784c6351a2d4c707004e1c222d2c5a5003616a276cc2d71db1417e3dc846ca0931ae438a4c198f1630627e5c74920bd2fde3348bf69d8b092c76240498f7201225e1c7911785361e3ca8d8688e311c48244f5384963d4a748c7531d213cfe16f8f3e9a7f103c69f4d518e7635426ddc4d51b7536fe18e8dbe99231e546484a9f8ec22a7a616c76718593d9616c8f64888b1d7c2224e938e8e3f2a5d4c749175139963a48e6482970b5c0a54e6389a2398a5fec7531d25196632c8bfc9b3b12f46ce45158ece1452594c5e3165136d639c8db498231d2460849bb8bba26ea81fc6f5207d28e63af8a3886a71d2c1a94fa98ebe3ea27c5c7451f151bde3c986f69b4317d46d04bc18f2a2f02649c795192540e62fc90389e870bcc7a14ed784be3b5a6f3c5ed1bcd395610d8e54a23b12cc85250538c22414a7a3c1411e8d3f5609a8fd49d7700d475d4fb9806a3ee288dc3670f69446617583b7056d445e1d08a4ca22b000c0af8c6e970b0b0c5c25113881a134421a511184ca1cfa887c7df0f614436268873ea217146c3bf41a980160b8c0d4510985021cfa883c77d0171441620b8484a207097c1e082b6a203095c04382ef057543fe001806496df1d4c5b750fd84ae31bc8398003208143ee00280d69f231e3c7c850f986923c8a87bc4110af543d60a389f0a1e71a0487250f1859213c2877c06121db0c1414750eb80c215624a2c45712893e463a68f90a1d30bfc14550e798a200b44ef50e58aa60c443c250e38e821e7a870c13d0329437e0ca90dd827a1cfa86dc7dd1bd1436609a816aa1af1e3c7c850d580820a4a869c1eb0d4d282626c8a08a1a3060c15b50cf87621f42866c6870f01432600190c8a1971f6c53950c9826631ba863c077053b092414e4bf78e922fda862c00b16a9) (ReplayFast.packedGroup 6 0x98497152e783260afc973852b1b414c361318029032646728ecd1d925d6172c3828db6a5d74c3c975930ca61f4b1c98783c707923902987d2c704c61f5c322919ca5d74c3c3eb919525d2321c97792eaa61f0f1c1e487c9231e390400485f325fa0ad4327530d94ba4c2e8c587d2a61328043da837b1455475e04382f505791d5e3ab91d711c14c1e0948404a5f3061c15f52f7879200a2976c5071a96019283ad07510594a6e0438e2505f236e48ffc1870579475e8ff92850eb2062c97691d7115e491494d826304c2097c004888925f2114420492f700520f1c8ca9075104a0be415e85d1260a16142cc8b1111994c1628480a70a054bde94292ed23ae1d640c5867325ed4be694292ed23ae1d640c5929b0e7619cc32787030e0a00a497bd2f1104a0b845f352f185f24bd294dc759250a4bb48eb818b25e2430c44e82db253617cc2f48009118a19b43b9854b104a0be403f9274a5374a148ff91d70eb24a6a978d28523fe475c3ac88af248a274a8ebc18b25e23ebc8eb85f5231e0f1c3828c870c9e14ac8ca51d783164bc48eb52ed83164a143aa875910b64bb439d826304c20024229864f0e0a4ba494852ed8eaa4a143ac885b23fe21640c5910d1f5e17d42f992e700120f1c72091f6a3ff4a143ac875523fe216c3ab886325da4be416092f6a5f3062c7d79275192e4a6497492f91c82193a976c75523fe4a143ac885b0eae4bc443151ffa50a1d6497b82c105b60b848ff88c303164bb4410808705764bc613092f0a607114c72452ed83160edc577870704c24bb28ffd2f705c20b6c16084e5250a1d543ab87590e4a231c452882d076e021c38391ff057a3d0c834826100124bf494884091b7204945dd811911f233145fb80b711d606bc0dc8622a60308ec0e452ff828633728fbd2c70b9a47da97ec029089e4a4297dc7230d6624ba97cc3c9078e463c72091f725554bde2a2880ea5eb0f2404182bca5e71acc7c852f184c64bb697692ef88a60022976c2630e76062c327870525d24bae9488008a5d3023c94a51d79f5e4b9c1e38e4123ee4aac8eb864ea3ef47dc96352e79f5e467494a92e59d724b8e96c80089f5f0f247d752e1877a0efc01452df930a192a49fc5e9127d4b7633e864aa5b70ed41d98e40a0eb0b8483a52d988a6193a96bc2f324e94b561d5833ca5a7023400452d1811a3ae2967c67d259b05644ee4ab18d6232523aac755156223a2965c65117ce20d2964c4bd022e256204fc11f013d2c7e33a854b163d4b1e04684dd0a694b161da83b300514b0e26d8008a5833ae439f52a18dfa1bec0144ab195624a843ab92c08ff31fe400b52c184ae0f2404782bf0b9a1f5c47089478b9a023c1e48023190e191494889470a694afe24191b0a5530f243eb528784ae0bb464b518f832217d401487031a052ac63ab88e10eb22ac44614ebf84ae0bb493a4ab195620f1c9548ebf0f921f2c0148455252214d439c84dd231e193a75fcab1078e3afc3e791d78e0600a275fd1d71563095c95482b905da0b0415f92870eae1d6475f88e10ed2064c01485cb108235a45584ebf84ae4aa415f928d03263afc01452bd8326390429a52a98eae4aa447052bb8cea212295cc7e70fa54ade07c8066a56b07440e7820104814ace37f87d6a563095c176913ea5534a84046929525523ae432784550a56495401452af8ed24ab66b68772a55717cc00452a9a5420ad40c98ec100514a9e6378067254b00640b552a3840208fa950d2870eb21d5c463882504ae1da495292a3113a0edc844884105d24a82952c65104ae19b433c88c5108217a417691eca5471d64943882505ce1da4950cd690ee54a7e2568456a5374a6c457529d82be0a3a943d287010e1d64461529983260f1c15b52958e061c140145287a51a4a1c94282ef04ae1d6415d82b924ea064c0c883c9001229642f9845125224a5494c929ba48a1cfa94cc769251d4a5e3f387cea52b0184942928d05de095c15d8193250e064400482b9079229642289291252a1da42aa5295a50a4a3412b82ef24ea0ae41e48a670022017409580bea527059c8188624a52336e426d8534a51b1d5c4705287a50a0bbc12b87570eb2000c03f805314ce0aec15c83c9250e231c82084dd007e4a240d7828ea50f0bbc12b807f05760ae494283c914b20f1c02987590ed2062c943928d248a4a3e008855501794a36029807f04ae0bbc15d818b0006095c5ff8d2ea5170d241905289816e03a4095528789ba39042e58534a50b1d54474528387821f5a940c13d026e073293fc25b001149f610a823ea4f712943ef927b08060ffc07a830f003e07fc655833ea4f71294102801f1fca084c11f448f861a0ffc200823d01ea007a235c48f08d549e617a8a3ca4ef0174146527583160aea775cc51204203dc775498d931a15f2939c4d315f626362bd80cd131949c639c86ad1a4a3952937c4e1001149b63438aa6a4d715345eb47fb86de1fea934c2ed04ae40c2933d26710420b3c40e526785ce0b544375265905e0b9c45347978f321e5c44552639ff249860c18008a4bf1ecc3d885a11de549760c583b71f822bbc041873b12be2764531525b828a0a2c92cc1fd03e1495e2288008a4ab0f1c8ca52538fbe3772928c7490f41493e364867b1be619248d1813b0d5949360ab828aa49713e4148524983ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9e47b88fd1e06232a9f2c86327c7216c7818864a1bb437432753e1941244342a7826115ed0f9600383e508e610d29efc2350dc64f763598714a7b702f405f80f100d54f163aa93c511954f6645c85e3116d4f3e3a08c8aa79b47a442253c9876e4a5a9cdc4d90a590f969ba861b0bde2a940138025000e000c9e483d507a209849e693cf1ca60bdc00d801d01ae15fc2d785c1097a1a940f8814502e60ad4887936500361a040088003071a19449cf8d7307ca0a2c035939b017a14dc9ed539ba6ca4dc49cc93d90e9611b4444889127a2409c40f43e5a73e35cc1c683e50a6e4e6a9edc7bf27314f6645c8b21116d4e669cc88cea79f2a949ba8025004e4f241ea861b0bde4f3c25e86a527954f5e50987b6a7ab278c9e9c2eb05154f4644484c9110d4f2e1308007086a48e49e553cf804a001c00193c7a78e15fa9e6c2610c3617bc013800719fe064421a93cb828a00740f843e5a6920f9405f9114a7932a94012800700064f049e3c0d7003610d29e2c7550ec623da9e1c7b707ce1ec29e0c5c70afd4efe480890715fe23ca9dec8ed118a23ac9ddc4490e114ee690b8d80a76f1dac9dac7410e8623c29d9c7890f2223fa9d8c3011df52d363a48b4ca75f36bc3b953ad91fa40fc47b53ab8eaa42829d4cdc70ee54e9e3a08daaa74b24144de88bea747371c7c5538591ee26f445b4c398eaa30e261dc027004a0a2c14880671d860bbc1e94aa584ca2a9426989cf04ca2a9426989d31e1a0cac3db8c3b083a4e142d785c1096a40e4328938da71a4e7a9d0c30724994e369c1938d273b4e4473a5397860e0a2a9c6c8f30e9236029c2caa509a6001c9c2857aa6c723849a8cec711bd2a969a88c3b000e000c1c693750bde186c33d8681086a4d8c008801b092a16bc2e090392222131c9c68cc714ee1ec4782806b0eee1de406088e1272a4e445525395a72a233a9c6c5af0d02004433d8003272e4e3429b939d273f233447f8f0311f14e769c1867b071a4e6e46193650f7e4e6645f8b5711f54e5e9cb88cd11f2409c4195397871a4e0c46193650f7e4e5647d902710694e4e0cc8144a7231d746444c45988a23b42f188eaa71f23fc47888bd0d624cea9c6c027004a4e341e98d671a320c3c03580bca71b0eac3f18deca717241c47f8b2111f14e0e3c4878b12014d969c588c2a6a309949c185ef17424e0c61d80250ca24e342e084b9097a4e049c485550b5e17bc132838d0ca219f400891110aea193c09d819126a20d041f283e106c20d9c826885f26ca233445e88811e3e20ca9b2c90f26c94e369b19382a713243c9c68907120622f49c488f8a71b243c461938b214223929c5c76319114e263ae89bca70f40e42d484bea6c74e1c30d85ef18760994003843526c6125481c857f0b520cdc31d8144a70f17bc1328caca7074e0c003938588e610da79fc7551e7d4e0e9ba84d30af612e425e86830d1a17d40c2864ea7031edc3d883670fc94dfe47f8b4311e14df61458291060a019a9bdc5f522214de648188ff163623c29bbc8b511722c6c45d53679196231458d88c89877099401380070782171c9b38c3b26ee17bc30d867b0d021cfc0cc84d3028a10d419b84950afd4dde2e3826526ea134c2bd873f08e641529bac00708714dce3a4874b11694dc646188b30a7a20a29b7d36f0ece1d94463536f90e61d8c43d5367a6ce11cc91853678afe0cac3db5361800e1a0c21c85f5174130ee13293610bde2e849b085c7004a30ec52d861b0bde0ec41e08265000e000c1c68651086a1a2c00d84950af615fc26c8337065602640a281b703720a2c0359366a6db240c9b5c8cd11f22a5447f5369919611245c553678aaa243c05e885f26ca22ac44088cd185a20ca9b2c74d26bd4d8e30d85ef04ca001c21a8495093615fc25f833708b618f40a253618b8e30ec52d868292f725ec481535f991621fc4188d4711954d763aa887f0ece232a9acd35910cd4d6e269843892f71d54455897b11e14d663aa885310c2244c499535786e2007a14cc2591a8905fe0bf8298a6ab40d48c85353822604341a1535184420f4a9a7c10d006a0262150c76105414d362cd8c50a69723e42c488d4a693006c00e8388a68f31444358c8d268b1d3423653438182333c00846558eaa195485b507d89be41f29a0c16505fe0a4a828c75505c2414299fc7390bd214c429784b920e14cf611d83b308090bd61ff840305ea04a27bdc2591ef54cee3a785fea673134c7868c430b014cde8028290a66b1d1c6648508a667166426985df0f621b1c51580ed01ee3c342c08c430a114cc65a584e709962302997c01f13c649da8bec15722f94cb637c87d6a657401439f532997ee21e2993c73b051d4b762f4818525b94c962f486470c9e19f40ca53239b8a1dca990c4dd011614d2967c5e9259d4c7e12e825b25dd4c769338772a63749142a7904aa633153c98980610a0a128463b8ef3262f0584149475b8a5a14bc22a808500511d563ad875510ed4c56438931380c21dba988c64f0c9a17a4346530f8bd219f4324530d81da036a946c22103294a1633688788eb33ae43274757810200fa3aad2850eb21d5c42086750eaa4a3442d52eb9eaa2312973c11104be0d0c66f81fd03dd4a3616f923aa50b4a3494292e3a5d647662e591d90f961f1c6db85cd0b964c340c992e70e76) (ReplayFast.packedGroup 6 0x4576205800892f734eca1584d3071a25ec3db93390f620d140618aa501da0f9c07180d7229e1ddc01d8ca50af616bc3e5945307a20f3401382210bae153c15d82c122ba1efc3948755064222528aed2cb120925ee69d942b07ca25eca1f94a307aa4574a425417a0961414007805b00c607240048161085a007a8aed42b2946134ca0b83d5004e175c2d79449071a1074328915d287652828aec54d28165124328867f29525064a0e915d293e514638c87250ec217fc43c541991e62144a0c814f10d5505e2d794a3083a51241c6941728a152a68258505238a016ca53d2ef0a61529612b828ea94751cca15948f0b5e1074a24838d0ca25274a50c7bf2845527e2369491a42e52428aed15d10a9527638c8d810ebe231446688c91ab235f258dc893111e2c6c44a548789a6521c2bf549b910221a44668d471065526644182c910d5525e78388cca92b0bac697549385ba34d2a48c8f10ea221a2a47c3b31c85290e3aa8a42a91b14bc5eb802929170234a44c44f001150fe4bd8d3b28560e341e883cd044a0884a4280270fc6175ca1f86830d0e153417d8782a87f1f8c2d79449083a1944a44854d14aa19fca1f88f111fe21a442787511db550fea1f92171ab21c942ff888f1f222182a44c5af2892107432893791ab2522428f852126223afca3f943ea913134c99c9487954a1412a42cd3b09a6009c621857aa907102422b5481806a024aa3fc755112a3e44433497b9a76134c1f29339021e51d42e387cd0b862964014810f154a107432883c7077225ec204840f0c9e51f69cf8d59188a51ec3a485fea8f723b44758f03118925ee004803b12f614145bd877d0cfe34bca3d5127912e23c4455912710d151ee42f947b112e23c489388aaa8f73564a3d888f107651e67db888492f700ec9ae897b1a9214145bd86350ab24c4421b937528ed25ee9ac892328f225eca3dcd591f2151e64478933112951de182828ca8eb34eca39c4d328e332942bd546f82da08329c2c76b270a51b645d8b57119551ae06a8008a8d319fc7ae4d3b9a760e1421c84df081e1604a33c3350e7d51960bd89829247248c43f82c31151248e4898922a8c7226c16788709a770f9469d546184ae2b3269dc38527d634ec1c289a6a8bf00a4a2ec5c728b7267c2bd538f91e223fc2ee938e97ef23cc45f8901120e17745fb54599022230aa2bcfd90f6d51563a7874511dd514ea2987950f22224aa29c8990f322402a28c8f312022c6c482544b8eaa512c482544f8eaa23dc3ae890499672414659886a954b00bc552544d8eba2382a25c75f119551266cc88970f3223faa23c251288b13246355443806a024c55280c0a88322fc47d8811119d50e61a294269b131efc6c454279ab21e82a09c023004e509c29085d6a7f31ca43ae88b7109223ac4318f631059362647988bf120e23ec6c48bf89a7710e421e80051a754f8661f88b8a6eb006c00e838687cb0f949ba942b00524f84a1c941327f150e62f7861b28214fe69f083e526ea50ac01483c326720cac3db84d3188615ec2d78265077a0e3420e93f913a650e4a0fd43b27061944a0f943f8f7e4ee2a1ec8a306ae2182a1dd3f711061d9447d543993a64e84343541f8f7e241a9fcd3e107ca4dd4a15802907864ce419587b709a6310c2bd85af077a0eb41c69383282e25c29f7c7bf12094f861f29375285600a410b821d044a296426980070ca24fbc2f7861b0d4e0514a0f8c4304b6098499c857b27c203b407487b7286236849fc86810eee1df42a68407286f4e7c7f688e1285e50dc449884b1a46229aa1bc6e30d663e44a1ac88516a220eaa17c86f10fa4f7c41c53f994b200a410e85ef028a089400394311b4214dc130825b0d4e1944a17942d27f214dc32893ed11ee225448288fd10fe1bd44ae542da85a50ce3a0874d10cd50c628f8456a85f089400385c308ae36849b6542d92061d1c434542b822e043c57d5429846a228aa13c3b3055650963f18782a84723cc48387491b0132ce3aa88f31966220aa0fc4d30006507aa10c7510c09507e2828aa52671502e6ac940b11e15076301888f10f223b4a0dc6e512b950664798901169a241aa0bc7bf282b1d543b0887ea7df4fbca09c5f927f94fbe0119375000e000c99c80d7003610da9bac3e5000e4fbc9ba85ef0c36504401480d3022e15fc621847b086950461328221281f07940a2540d878a00a2a05c6b111fd5026933876c92e324143aa88f3115a25c4441540791d640fc47653b39db623d26c0cd81120d4e0e9c193b2a7df0f949f7540588da38a444a54039ae61e5444b54019b9a1ef29ffc895110e2a3440f53fd844a087435353fb8e821d2c45d53f99ae64ece9d98906a7ef1d743b0887aa7eb4eb44825373a6e623c43a788bca7df001c21c84350bde186c00d849527c34f849f5c117021e15fa9f0c0030052296406b821d0b021cf40a24aa581d6035a1f2caa527c20f949f793eaa7e74d943288681273e4f943a6846d1132222444893bb11254fc648d88e4a7df134c012802707aa2e362f78b8ca7db1d543b553eb804a2a941f28007000610dc00d80d71e194f861f284d3154a009400185c712ca15ec7868473096612dc06b80eb01da1edc9f053e984962a029f0c4d3000e10dc2f785050a6e4f8486e93e90eee1f3a9f4c6510e7e09849b6d36d279e)) (q (ReplayFast.packedGroup 6 0x6c00c90552361320e64192fb086d52de4bd822519062a62a3fc7470e862182a2fc87905aa20aa82dc38527d62a64014899f0af6367425e905b25f700748d64c3b803a46c254cc2251b7a46b24bdc3e512f62a6461d87b706560dbc1b89339003e10bca3f4c3b92f62a643068c3b09a6519c99c4c3b87ca25ec30d8a9925f652dc306838d187619eca6e945f2706541ca1d940111d1541e12f9503933e1cfa82bc6f5213d33de3b2946498770f944bd861b15324beca5b865119ee415c1d595031bda536c8ae800909be00a42178581066e0cac0668335121e30ec00f820d047a541699188e4aa07136472194df935a45742bd505799ee52dc82b83d2a5f7009c10e8217133e310c716858100120cac066842f25f5536e01484b51c59415e306905728ff53749e1ce2d0011415e12f908a9c5b138482b4ded935a45744c4857a99ef0f0c4da83c3296e26b48ae945e95332a649e18a99296e25ec30d83e51c5a33dc21884d3086637b433d947f07aa009c00484591a76536c2eb8c510a9a00b429854db8cf649ac9f9547f8cf6134c1d989e127e61534721948c9bdb25ec67b8433086238b4a248a990c360f941c686511bda50640048d3b285a51fc2d794d98f7e521a979c89511fa4bcc4814d6b9b5614dc6b580550a09521ea0c890529321db2a3fc97b0c362a6467b843307ca10c471694b71bda0f540048d3b285a009c6218217044250642698651290e15fc29b947f0cfa537ca6c939e9bdb10cca2494b70c360e344f08ded0b5e536ca27948f27ea1efca7d54db8ca219f4a4794f89bdb186c21989e128920e343288ded29b654069fa94ffa9f653f6a279400a9f7240447d8a95119d536ea168e251ada5364a6d4ded8c3610cc4f083b3086252dc328867d001237b4a7cd44b285a417ca73d3f10ed537b672092c69a77278c5c1c25d1705278612b82eb13c20a2a62cc84b11ea232462c882e99ef38b44bd860d07ca37b4a73867b1a7616bca24838d287633daa7bc8ff110223e470c884e9a77267c69d5447a88e22f43a98868a88f1d343a58858a7a34f44a23885aa7a33154024889327a221b46358890a88f2154429886510b2511c43154f58a6a14b42a88ebaa9e75064a0254f19132241c43594c11f2153bea0c944919ed53aea0c86510cfa5012a73c3e512f638b46f694eb29cd53b61498aa50b0153ae2d79449071a53a6a0c8cf6a9cf267c3068d3aa9bf186c3458a7b0a6a14b475d80ab01520722821c891208620eaa0cc755282a24126f6ca99076638b4a5b897b0c360f94a6f867b0d02065ca6e9419291e4fcc17b89f504ae0a2c87e94a507ce029c6f654198cf60bdc30d860d0afe2a94a52941927e5539626284bea9bf2a6471694b70ca2537ca4794e4a0bf2254482905f10995396a2594e3921e2394a70d0a1137a22f2a6fc3e5133e25ec30683e51a7551fea16947f112e241c02488688bc3178443554dd892a102c21a54db91f2240c434883305c22a1aa6cd44f0ed6535aa45c52f29164e6aa6bc89511fa4bce9798866a9ab453c2bf54d3a7aa0bac24a94a5154a15faa62c897120e240c427875520bd51fea3f876b112a24148f28866a8ff1d54a3f86b311f938b654c897b07ca0ee4306899f1c594f1e47088e310ee51944224e2da96e266c69d4a99a96e25ec30683e5278e0f341e88027133e310ca628a990f6e160407680d704c632b42eb4a99a78e0f944cf83cd12f6183454c84311c5a0022a66c05b00b20e0c97dc20d003d2a66a6294b7278e0f444bd8a990cf61a0497d54b19112479442d4e099c12241a97dc221079a504c4fa94ae953353142d793c728a60e3454c92fb28961efca5852fb95324f1c1f2897b11ce50b4a5b83d1004e310c4cf821704420f3430d865125f6533404382bb04c6160406b8aa501d202ec29b94d1a7da2392a66d42d001e0724a5a846d10be221444a82db29a14beea1683cd0ca20b0415594cd05f2534444a88fd1152219c97d846ca9a350b4a67c7550ed9533618d855b0cfa29ec2984a99a78e5314a5b83d104420894013945312f6186c306838d0ca2531ca41944b0c9e4fd454c94cb8e8a1d0445e4a998b5e1dac47485451532221a62cc44918b1531e1e69101298e532612b90730575531e32882c11ada530aa62d4b7278e0f440138c4307ca516aa61c77311c953063598900a78f25ec30683e5278e10c426993390e7e52f601d8008a78f52dc4bd861b0c1a0f941c693c70f96171c3e685c30f62310c52c94832892193ca5e899f0e7e1604123803b01862a946c180ed231609a41498309273e4a2c9e8888910da224477b881ea97f22e44578f03116d4a2e94588a0a97b4f1c4bd860d296e171c2e18c4307ca267c39f858100762a946c180ed297a462c13454bd921e186c328829329773f1c47254b9913a3c0c45254b7804a310c9f554b58eaa2392a59d365280152c645f88ad119e21ac48282db1f1552bea5194aba956225c45e8869295b1d4c23654aba956217c8f2888ca95722fc44c874b08d952a6483875d11f1528ea2688e8a943513c3b553c787ca4f1c4cf857d0af6043c6219485804e0f2a9e3c97b0c1a0f941e48d3b09be13848ae93c6a833136469dc73f0afa15ec01d915c92f734ec4bd83e52672035419a9418a87f220447c884f1ddf05ec777541989a64b2e39f840f0011) (q (ReplayFast.packedGroup 6 0xf942b385af0c361834250838d0ca21704014821d042e25a44d49527041a54447798537298f4fbca02d55b0ed525a63f7948f29b2513c15782a3086210241f285670b5e186c250838d0ca216b407c94c72abe511c97994ef12d25012a63c3e5055e0a8c21884a10fde16b407d80f9022e170452c94d9291e186c14994c705fe1a2aa6cd48f055e0a8c218840907ca1fbc30686510cfa530ca259559022e159c5ff95310bad530e08b85c114b200a4112864ea91f0abc15184310812001c00287ef022e0f942b3861b0c1a12842c2841d0b861f2c3e685c70e7e462c52c82690c9e27bc2d680f901f60a4ca478309297e4dc49cf874b1696230aa47c2c10ca2462648794c285471fbc08b83e50ace0abc30d860d2aba140427d85990546462433d948f0bae4fcca9882f12949523e08b85c10e7e116429882b115ee0f341878dcf07da4d0a8c4c2a307ca55742cc82af0fde045c30d84a1071a19448c4944f291e175c9f893f5004e54c41e889e1285a1daaa47c2a32312513c1f2955d0b32512427d8501055e1fbc2b385af0c3612841c686510b8211643459405079a559ca1694d8a80b2f844a19404a3130a8c1f2955d0b320abc3f781170ace194433e91890bae53e45ff9530a3130abc15183e52aba166490587ef022e159c30d860d0b8200a410e8217041a4cac1c1942d291e53aa151c3e52aba166427d85010b360abc3f781170ace18342e187cb0b8e1cfc8c486810f0600448c2873f0546045c782952ca31319449f891892ade50b464592f2aadf352493f5527879a0f5456e8a1307d6087410647ef87ca1fbc00284df2a4d54d644388bf00922162a94cb1122c55476148828b05de019aa7fc04d09d1473e07c80fb05211fbe157861b07ca12842c2955d09a6140427d85992a3a1fbc33d91cf079a54c4a9484590a5a4fca8e7c67b0c360e34a7f91cf2a6a55b647c91e7120d54d6a9a874d2ac7479c43151cf8d02473c2368893160a225a8e7c67b295219eca9a875d239d54d644c8b1110d553fe4f095348fdf1664a2484fb0a02134c30d84a1071a19443f7868b2ac60f34ab392f32a62116429694feaa630094a985563a8922f849799405074a53faa02d2f3285a35b4a504be185da52923f7c5990a02186c25086510cfa2f841e694190fde50b4a0247ef9a7649fc3f74be18cfa166427d84d30c1a19445f094f909a62ffaaafd44f289250b423688931122225444c86f512d954761f2955d09f6166c15784d30c1a546caa3951d2abe4e6cab1873f1802160c62184b7004e1f3c3ee83caaac754749b783e50b32140415784d30942194434593f12ac6559ca16876b25e555ae5828892aad3222403b881eaacf278c9a05563aa36558aab2c44923c55476269951b07ca482c2cc82af0c36183433d873f2ac60ee4a8e8a5b07d60f9c106814103e9558e3f383cb2ac308943e7555f89a6116c88e910d1802160aaaecae907c9556648795592aa722ecaa9905eaab35564236955b8e8e1d1442c5559937a221aa94c7ef2a5249fa9eac25727a9555e0a28008aaab152429d8824aaa71d4c43355518fb62b72aa7c745169555361288c6aaa9722ac47c8f7f10d1552617794a4aa8f392439f552984ba1fba157c3e5055e54a408b856915325494909894a9a0f078401485f91a0d525612b9494aa8b39bcaa0c113021e0024131803e947735a4aa088cd1156240c51d8832aa8335a4aa08889110a207c51d8894aa831e3c3d1953b869e0d2442b5521807e0022a3ac5db1f95504e4478a3311454e36250947508790abe1f284a11d3a1944a8b84d30b325484a9485af022e504c2eb8027097a0f5420e90550e7e0abc327938ca82754eca94811707ca5484a8b920b0b3213ec28084d309423a742e08a590a6200a411294132a820f32aa1c9e30519550674e9055086e193c39f8005000e1a1c134830d2a7f0584a9ec9e3052554ee1f295170b3251242c2841d2a73547ca9bd40b0f3e4de2a9ac3cd2a671f8c52a547589a63294a3a8436aa63009c1ea552187ca545c2cc84fb09a6128420e86512a52045c3e587cd0b86171ca418a592a5654840148783078e10dc0028007081e1cfc3278269060e1a1aa97c897110222ac47c8d23109d54b639f952f1a9200dca96552f8012026412d952d81720c4aa95c5d90c9e3112a94d51709a60f94a9280052a4f102c4bd552587ca548e2508436aa43502ca8f85ff11bd547e9da88ef0e92240aa8ec0292a3700940878c430b0554664778fcb1205545e1f29515894210f2a89c7df1b9d544665682b10a61543e2648c5eaa1b3bcc5f854b7916a26f447753b390924ecc4755475800a25ee4bd85829a1722f44668c3f1205320ea05879e92f703bc08780d687cb0f944bd8c8328ea18349fe8d0b086250aca5b94db001152de2698afb066a2a42685cd0b190625eca6e94b69a17320c4bd94dd1a15542681a8290a8eb320ca3a897b194a52de96486a50d521ce419b85809a1715ec2bf8739066e1aaa641d4b7285625ec641860d27fa0f94218950927fa342c00454b792f6320c30693fd07ca52dca85c1172a13367401454b792f6320c30683e520fa30ea685c4e11a1600a297dc10f20b70024270857c9877537461d8434990752dc1f2897b20b650aca3992fb000a00a425e8c82a5f70f944bd905b2856134c652858101ae) (ReplayFast.packedGroup 6 0x14c4ad9c02d001156c62fc92490d4d56be12e803eab5b17e40f086aaab57031c06895a1ab42007aad4c10d01a20afc09d80088cab05ec32a55a78a621cfc0468974ab4b15ecaca8580ab47395415f55a19c6a0022acfcaa5052145864668b0b11f1315662a9160ab3b1cf415f82b705de3ff2acdc2b7001206340145599874221c2acbd33901c656560888aa4ab271cfc31b82beab2323bc47e8aff1205563e44a8bc110fd56360c982beab1717042e287070052380400449139226248c429557d912e0e844404f69818234c47b480bcaaef225c47c88ff11021bd460a5563aa3e3602a8bc88f0722228aa7ccca5086e12842bd54e9912e0e4445554c78dea2f4a9afc89511520e449fa52cb91260e444535213912a21fc1d093f49497166457343e5a8261e8c6088c68838f0f9425081c726be53a426f840b081e484ca8d92cb0c3610c433d8c1d29f2292c00c956307a6331c2d6541f9cba1ef2525d43b09be0e344d4801f270603342c18a4b11d14b2e0e394e92426137ca8d840f0812102c003800526be0f942508585083a545c28084fb0b32482ca0594f92706507c0148e43298e4e7c3cf92cb04b2485aa63cc1d28d21cfc25e94c6a83f30741128221075a193c3f18687283e06fc3c1541f871a5424ac4941f065616bc2c1552586060a32a7cc4df2b0255f2a74c3e50942071ca92860d0c36394c269957a9c87390c93554c7866a160aa5bc2592aed4d7e0e383e5094216141c6841d0ca24d7c00284df08161024909951b296e186c21894e91352167c1b785df2b1200a4262958b29f21f9403583ab07d60fb41f49419041a0cdc2c185af0b824fc404c8555298e02ecac689050f2223f2ac6c9bd29fa1e4445c558bab021f2425f54e9a6be52dc21881c709be484ca8d840b07ca1284a745589843a085c1065587916e2a5445754e989be001c1c685ad0032033407d85830b7616bcac0938329d116ee1de825f0b7556162c180ef0b5952de0e3935f09be484ca8d840908160f942508585083a545c2cc84c50d065614a9c5213881e102c26f86ab27fa252c19b8583022e484a9b3d37728aa4d9ca5b8c3f13a223f2ac2c3c30052171c38184beab0723e45278906aa3323bc47e85dd2a3156061e1899aaafb519c2c1555d90f20b24430554f83c61aaaa7ec8bf119e5554aa7535f838e0f942c2838d2aba1664905935f2afa5494306867d2a5a53f2ab1c2172ac553f69c194fd120224145d98906aafb557426981c72afa1834abd557f87a6546e08b951aaafb0f940e3955d26be16142cc84d3083a1a14a9c85f12af7268439f5539a70654e2abcc60d0e7d55de132816caaeb1cec2fc9520a6bf0f94aae85990a0225a40e384a10b0a0f0c1e083b1078a549430d950926be19f426287e72ae2116caba8cfd005155d69ae93f1285a1944ab9c76b11fa2c1448155718b8655144ed87cea6bf071c1e083e512d255741e295250c1a00441d8859b02561404250861b2a120c54060957126ba35b42cc942d071a1944ab9935f10cd55ce0e383c10ca238a2ab8c4d30b86443457b852e99fb171c37f8cfcaadb0ec41e182432ac70a8c39f555f8f162e4aaa2c5c32735542612c9508aa5b4ff40f186a70d5612043874327864e240aa93c11300515446359887ca9f3128412c91cf206e16b44f793df87d21f921e6c9a906de177a193c8fd109a23dc9ef88a8855f1b8c5a842a386660c9c10641c787ca12841c682af0c1a186c15193fd038e53e44b483cd0cf61a04729801109a614042cc950b07aa50ec0898109079e25ec05c8f6108da54443a6956caa23558c4354f6190da20ec42a889111123d8440f550b89a6551aa7cc0072a161fbaa79c11700510f361f283cd09a62ba21e6c3e5038e0a8c157860d27fa55741e681171a6612f472185d6a96352c4467548d8ad21a9451dc4bd0e1d25a627d8ae8879b071c15182af0c1a4ff41f2838d0ca22ba428084fb0b32482c4b483cd2a620f54089810912f650b4683867d047a116438787e10a661a9c9f88a3b03fa101c185935e9a0f50b4a794969a7fa19445e2942d12d219f4a2795451a0e5234730d3f11c3928ee435940329f925a6a168969289e11b444b889510762264730885492d333fcaa28028838f0a8c157860d27fa186c1f284a10b0a53e44b487ef038e19ec3408e530022134c2cd850109f6166439f82471c9225eca8883bb147554461c683cb22b2042405c8fed18ba2c44a974c5d90da20ec1628c5caa031f7452954f98ad21f3435254d9912a2c44433548f85160a4c12e8066838f0f9415187ef12d20abc30693fd0b0a5574269859b0a0213ec2cc948f2a8e536434581c707761cfc51dcc01145e00a20e3d42d0796456451d81090172071c05d54d98c1a33fc33e89b30df2520c870864ea91f0f9415187ef2aba0abc269860d12f51fbe26f87ee92f71cfc6ba900292d30a8c157860d27fa0f9426c873f0fde2ba427d920b0a5e044c01b8d0700111fbe002848312f50a8e157861b0c1a0f9425087ef054610c4a4794d912d153be3ef8adca9b31a0433d9453022e159c2d7838d29b226a4a938bc529461efca56c899117e52b443554d98d0219ec47485ad01f203eca6c94eba89a52aaa6ccbc505260c0c1e64969a91e53644b49453071a54024b4d48f29b2513ca2982af054610c420487ef022e)))) (q (q (ReplayFast.packedGroup 6 0x321cad481150afd562e49381c50876186c30681c70ca21a2caf68c9309a610ccac584ff2c365874b0f8f9989023e62b0fc5d70052153c09695b6ac3b00940118e4902160454088870f007e03f4ad0561babda134c57d857b09024474aed961b0ab20be40148187057a00d400482611b4656c2b0dd2c72c333a0439f558b89a61414ad28481223a578457d96190a62562c15395a6ac3323949f894a1a85a5282b0bc86b05b622b2af0d5db154956deaf5857701fa007c0ee82370419324e12b82ed0515249e0e2843b0c1a194449395e1192619f467f95b729ba57d46d5ce5f09b2243c9fd8dab11c956de21989e31a0d324eaf08927038a10ec30681c70ca21a2caf684d30866278c3f08c932b6e14dc9f88d6d0a0a170418580f708b20e24101853101421012adbcc930b5e278ca1695b69927278ca1684d3068a15ec2be84810186576c7ec8d6b112a2414649887eab6f36acadb55eda9ba10d461d86a50d5657ac00d80032bda0094387561581da3002b08cf2310fd57861c193750876183421a9557a00a2e829adc8ad1566220a91fc4d9004a576c2e2857c924f10ec30681c7124e48fc9ad89e304ae0bac24a82b70c761a9291fc927087618340e3868b247e4d6e9a4950b086948fe4f1837304ae125435591b102762bba84dc6a7130a555a493c43b26ea0e0c4938bff09a610d2493c38304ae4dd40e2843b0c36183421a868b09a62f84ad280f700b612041c381fd2bc2426a267c9850579071621d860d038e07143db89272c2248fcb09832181da4d6a0ecc72d064207641c784cf1139584e2be85810b8e310ab08c927087607143db87b12aa2183432889652c2217242e187c70e7e56c435284951de600241319554ac23249c4b2843b038a1edcaa8860d038e19442be932d0af603b424a914f1de61cfc72484591412555647293f1279f244c3b953619526238218bc00f062e0722493c43b038a1ec43db9551038e131c39e84d309b2138448793cf2aaa3f64b0285af0b8e1f1ca418f45278a10d43458c7326c2249c47b8b0b1195583e46389b71059583601495ff001158163eb95c50afd5556269843b0c1a071c7cb95f4a79f10ec0e284d909a6243c39e95510c1a071c2e4923f265a4f14a6e86ab0afe56a449388e4838b10ec0e381c50b9248fcb02873d09a613649e7453daaaa232c45d853d10615556aaa88af0a86208a9e7c43b0c1a071c32894dd0d5615fcad488e7121e4f3c472560b91ee232cb04c4490c6158160e285c90afa071c21d923f021a4cb4012860d0ca21cfc4bd8e4908b228249e2942d27e258144729607a7e24f3a91fc5c90046009430d860d188615ec39e84d309b213843eb80090e1618ec21a8145003a48fab01c0290196575c00f547186ae2212730c87b10fa2a5443941c5a8e2134c0e28965087618340e386510e7e563cb0185c30f8e520cad88d5500120974a168e60ac0b1dac4814e61a78a3982b01c4d312ca1f5cb00c7010051563e3e987d126db1c044da41c5887651c426981c726722a940e2850499cf03b467341c58a6e2a94306873f2b1e300401d85c30b8e006407680e90ab2520c9b68e81269e5804345830b016e07141fe56018cfa3d1424895fd8f8e100a9b6c5c30ca21f9c3e88e4926da292638289b4873f1d54524439d862a02da0ecc32106460e741cf81d912a151c6afe9470abff1cf40c682beabfb1364afdc90f27f61944a6855f991c6260c47055f78e7a368c4cf5471a8e210ea7e8c0f71fa14fee9fd94cb120557d6a6e95f3abd600a2a70c8e5296a5382af8c3ff08060c2c65555b9988657142e387d4a8e31834a6e84350b02006c9adcc010e7d10ee9ad843a8ff34ffc42a41518ff20542a14d429108d4d86176959a9e8b00a46d0800888773d1452595b9087532ce2fc95b2887710ec3414b1b8e8622d221dc43b0d063d1452594710b5e071c20e936108721edc99c87b101da1f94600868d06ee4224659941516354d867a28a4b28e2071c2e385c318861604ad284390f6e038c3d88a0101da15643e38c01005210dc34693610e7e062400e8c7303e60c1411381bd264d3d169ad8f44abdf0bfc14755ed81ae492425e857eabd71a9410f86aaabd3223c60a88789e8b3d1421d8682abcf1bac4488bc110f55796489876cabc30774af08008abc71aa401381ec9b7b1c046de55e183020512aefd5b1001157760aa8144abb7008c38795aaabb3008c38755d78e02077435355d581a20022a91c6b91f2110ee67f85f10876329421b94f90d4a46dc37e81110051355699685f119fe3eec2e487c71f923554353443b8be233fc573843b070a00743558e5f249246c27a2c41d1e8a136426986512a45574e0c382b7057e0be4a4055938e0a0624327558f8fae57142bd5523921e52d49b34f45838e1a34a918f45083a194421c94732672571c2d781110a6e10dc341801b229e3004ac9958f2ac557460b0828aab9f23bc6be88fcab1f1944a0c93b72b1d573611d83fea6b3248c9ac55cb9f22217a70ec90f1c393d16a91843928e6570c2e39431136a10dc3418705031200743e88da10fce07cc7a255c984b6274aae3d4732672565428255c5896e310a58dcd871635570ea3993390a0a172455255c191e61d0c48255bf91de56f63a88866ab7722141cb886cab73329472f55b7912a21fc5e08904ab6b) (ReplayFast.packedGroup 6 0x186c729801b08761cfc26c88c31c1a1a0456888e104e709cc4224ad1838a186c3068e530036071c3408ae929ba10ec39f84e115a201ac26c84c709360074328955724fe1ddc3be80090fa638044da5557916e22bc2248b8b0a2622e403795a30d5549fe00888e108b65374574841d1186217c2248b8b1d22238c4148cfd2bea0bf48c480bc95a3007400d8acb26ea1f741818a530fa20a3c63780af09221012565c29105160c24033443b8e7a160472f8c00838b071421d859915d10c861be832095832b2c18b443b91ca49fc21d8ac1038a2ba4280867d0942186c30687552aae2b44a168c3aaaaf1d5433e86512aae50b463e527f88762b040e28ae90a02128430d860d038e5844b2495a924fe4bcaad4c1c7038a25a4560964b08762ba432896110942186cb1f95a8ac97551431c8cb0ab5350b4ad45649a65a1be4699563f89a634ecae48008ac231f9c3e9940994921f4293fcd3b24fe2792568d00513c92b06472963f038a25a425085850876186c0e3865115d21a2c2cd850124161f84b248ac1047a559ca168ad1068a239c6b987a295a33eb41ff830b0252369c0128ad108b214ca560d611289e50243b5876d1ada0b04489808715823c1405d5409a89e2f8480290ed28115926a2793f10ed650b4aaa8be12c55591e6b987a32a76226442a8c0b1109591644d8c3f1139590e46188e106ba238ab1fd63f11c959063d1953b10aa2e4c442563f838e07144b4963d0ca258dab1ed545196212ec22c5637ab5258463a088e6ab534fc49f65471aa7651c442a54fba89231a49cf5415810600a29ffd44918d31e8c3cf86b318d10c8612b8bc509c2547218bc841187e20fa0e2c43b0c1a19440e283170f621edc190867d0fca4f5c1bb84332776225448288bb10ce1d4c23694152896392465653bb8eaa3886aad846d1c410c8619088e49a572f4c4544321838a34ac21d83170f621edc190843327750c8630694dd289e514c3f283772ab60c8472e93ff09b229442bd53ff8ca2539a190d4fb09b2160472f83209a5710ec0e283170f6e18340e396370cfa4ffc44a884d1a564f5c1bb843310ce56a445d8753283211b2695c8950f6e0d1445482351a56134caa396109a572254ad48d2b10fd4ffeb1b8cff087619f40e283170f621edc30687550fca4f5c1bb837906f60fc424a84332ab646c435595f508da000c0a0918910aa01ac656928f27fd58eea318772ac6f10ec0e283170c1a57b421994c6ac6b1bac5e954c78f621edc9ddca130fc94ebea2795e4a70b556c63e521397a6215a83fc8e1111a531c4504e219076388442a4e4784ae2e2487e4dab91fa23dc9dd88ca9a0f4fc49fd9384943f1efc96586f52c0d0c5e6d58317038a10ec0e386511c8e506490984d92c6a10cc83f87e1275e50b4683867d25e61db43b582c10a6e35b4282805f003e08f420280a1143e5886297941b897211629d7c7e120fe10cc26c89e3275e3eb4b109338a75f512432888e9275e2254a0d88fca75f143498d8d6d275d41fea0c865120fe19f4b1c9637285a579497956379cba5124b1b889512ba21fab1cd35b120941fe328907f1a0e58de286931b24ce4ab2b1ad213283223a4b1694dd09b215eaaedd4dd27f6506483f8c3b243253b2909c6512bb619f4909563393c643a2a0dd41b10fd58b62d78d879b0e2d24449562b8e8223e4abe91e6a0ff506444a88fd120a41fc454535ba6b6241ab0cc90511f621447a888829c8f36ac21d860d038e58b4723868b09b25864724906c9c8f136430681c71c8e586604696189c8f58ac723563191260124432562d887618340e2950b2c5958be01a8008ac5b4feca2586511c3958ae64381930012098c15f4e4d9c9a226250bc4d9142d581e4488391114936ae18b80251886071421d81c71b56134c72f5213ab16484cb03939eac5339745d85189822a4622aedc65127e258a4aed88e4ac534fc464588e4abb71d043b9884f05a62202adbc10d0a69562ea7d8904a31304342bf4daba31200946218daa9c9f393c45f4dab8ca236aa9e5d5e70f75462672480251886008c30d860d0ca24f2c00480d1011215fc15c85c505824622a71c4d929c555564828741120d2ec6450892797a6223218bc651087618340e289272b160c5c33e8cff038e2ec4269897b1a0d30ee236888c9763537461d95f50d4a1aacad686e1092205045d887e10806042c082857e9763397c26c93fb2832243c9d28bb11ad756dc44a4317838a562c493843b0c3618340e386510d1657b426984331f360c5caaa873f2bb60974a168d6b2c4f225447b89051c5621fa6b5c4d31ad5576e3f09419200a09a4a1695b100521b8410c95db07fd58960748c00ac432a940eb8caa9f5b3eb40e18402abb70b043b68895120a56de60a887eaaab134c7cd80232bb61c3c3f08afb0d4e1cfc085814103da08f42014317ac421164aaa85d71742401418b8031006e00a4adb8a1f02590c5e26982690052050409e95b10432083418b801f0a9e588e02f8504aaab1164b1084d315f62a9428295550a9e3aec29a55558e7e4014aaa562189a648fc4bd95549f3712047cd561f83ba587611c820cac37492484d558b924e071421d860d038e586c34595ed2b160bcc21987e11f5a0ffc11d823d003e339c0918f0d0051586e21d860d038e542cad4ccff29ba30ecafa86ab04c2)) (q (ReplayFast.packedGroup 6 0x38b453b8e61086a006c8409611281e512ca0c94e389b22f12a07c60d0ca2538cabd5389a81e00a2840c25906c23b0c8404e61838a29dc30682590ca239846569388abc33974a3cd3830f75454e35295eb0e1d39860e281c714ee4fec328963d1c3b4f1470e4e09a0720022525ce6110fd0e1612c8495070a40d430d833b1732542406a890903be45720e2c1c512d2454c52587b10f6e1f7c7048c73086d38260e2915312d2292c3d887770f6e3bcc24a8e0909a65694071534984e622328a9c96915a207140e38e092bc219fc652843700360074250964b269254f43bb85530a9a1df48a983ff080208fc0118128a2a75244b2a8c8d08da223c41d889722a651e442a5655994a006c250843b09a6071c15c914f236d594e41c887910a63d5443e565188da58c4447883b1eaa2152b25cca5086e006c250843b0cfe134ca9e84ff0efa274c6975451a8a2361aaf6d189012535de0138d76938309444e055e1838a38244b48ad1194a10dc00d801d09425782af1c0a107f94d8ea119363273d5786269953d0a9a15ec2c08e5f1af2360c2eb80032bc62deaa9ec4d32b4a1412855c6eb2155542e763888ea73323c46be88fea21f064c15b504391e6241c428964b10d538d6ad990409c1310e44b4cad1038a183433d868112d23824269859926661edc219873f221e1ddc282965901ee00c47cd801f001257841308e350afa50ec6fe86e10b5e3244442905910d938264b481c50d0219ec30d860d15a2071c3288e5315d2537400d801d221e57b43db843b070232b46f193651c123a066fe9057208538269b29453146a453c2bf85af1cea4e624b4c1c50d0219ec30d860d15a23a042198e0912d21404a9e950b287648fcb288e2b912e23e47158880aca32234a58d1e510c638ac4295347a87648fc9a3889711f255f48f3846ca68f50eca58934710762244436844902f61bac318563f8e9a217ab14c6eb155554f6b1483032a7958a63f18a552c51415e72e8c909c133a0421984d3038a1a0433d860d15a258fc82b8e092caa5964282523faca2241a704c4d32a8e50ec70484ff0aa615347b0923f11ce4d1e8f2885ea47f4d1c4834e0989a6551c28284d31f36578457d85af28761164704923f2b6a56c43709653120e500c3dd5653a87635cc3dd965092c320dc4b08852aca322649a2886a9c13134c7cd95e115f616bc02080110bae042c08a8e09061e02fa704d43b1ec211b438d8e0928763d84236871b29621d34b288a6d10c55946428886b110620d400582c500ee150404e5057ac7e3a0421981c50d0219ec3068ad10ca25944b2990572cb753dc4835057a87637f482b91e510c620dc42b8d2310a5596626995a52672310cb2bc0251549595633d854d27e5594e306950b1d01415e41d88911132221482b8892aca3134c7cd84592a8e59442a68c51247e14c439f87e315ee02943c1565189a6551ca1d96510aa63d847f693452a5d594626995471f361414af08afb0b5e594448388ab1102500c54d5651a87635cc6478dfcac7f3a0421981c50c3658fc18189e3200a0a2a4e0c2d11381593e453887d11ea348c4254b9babd63e6c5cd563f838a2b44306861b0cf63a04b1f86812c53593ca1d96291bfb226447d8dfd10a1593e2698d492c9335d4004563f85e2529427f95329d03071433d861b0c1a2b440e38e5315d257b47404bfd869e2ff2a69c67b27e53a0600e801b29ba2ba430d860d08765924b1f94dd08761a04008867b0c3618341818e81051e569426c84e100ce534cb278777015e101411f8213042a05144cf564f86062a741fa904d231202faa69d365289231b4a6985af2c9b39d44745649803610ec9ba8e812c7f1cfc33d84d927e53a0621d8acb05221384ad24ad1838a071c7408ad10cf6329421b843900361284269843b2b4a1cfc28286332c7d3a060e287d90abe1ec43d984a115ce26a4103860d1ca52b460e381c515a23a04b24564b8d722d82b24c4d3194a10dca7c801b094246dc2e485c72b4a360c014850516f61c04b1fc7770fa157d66338880a9031ae4a1bc74921093a3612b82f1294a1cfc09c8d2e9d03071456884d3038e183439f8e810fba1f4c3e885c90b86171c74694810ad257cc9cf94372b4555be78188e29d1b1f744b4877d1d1a10ec6738580a86f186c21987dd286e071c3e887d30b8e170c2e4860d290216142b495f32ade56a65888862aadf2c449f1548189a61414ad296012b7150de529830313c613fc1494e81838a2b44269860d0e7e1a04ab78e810b0a2234a1b8e492a5d50de7248b111fd93a060e28ad109a61834340873f038e55bc3288e810eee154c2a6877d1d1a1f4c3e8843b0b02397c2e380cb2902261400482bd02821aaca1b536da6da568e448942f91123c0c449536da6da22941c7887aa6db50bc1c7889d1e06229a740c24709a614140208e811076225c42a888506ae4db2740c0311d020024130952ea6db0b5c3a682709d1b1ddc3e987d126da56e2740d53b00623a343a68e811fd93a3602082471c923fb4746883d2aaf456c1384e8daaae3a34437555785ae09c2568cad1087149fe3c7964095a307140e3860d0c36394c57494dd003610ec39f8ad10fba1f4c3e885c90b8e57dcafa870a95a3183457494dd0c36394c00d843b0e7e1364461888d15a238363b188e095a307143068ae929ba) (q (ReplayFast.packedGroup 6 0x4e0c9df8e5d0f7652a43ae88f515fe23aa9c9c87d11923c7c417521b983a4e4a8a2d09b197607140e387b7228a537cb4382652435451640a8e2d1cbe5a5c2e3800904ca45140145697902a397c2d7967304ca330419d81e5028600a425c84bd0b82193cb36d3652c374e0cb26509b9976071484d966d135a15ec2be898d12fe034c1038481001217e4b0d566d838e0714b4b93c32cda329284dc1c5038e32dc84d969b935a0022b31c70f0cf6329284dc1c7038a32dc84d9662acef0ce43555663838e071465b96632ced308e61186aaacc7071c0e28cb712ea32ec306867b2d3a2e6a4bad663197607140e389752d2e5a7cb4d8c0527855a7e0e381c52cc625d4b4b93c32cc6071c0e289752d2e5a762bb898f06795a5e81c85770d11301639d8577180932de1328cb6acdb59b465d81c5038e183430d8f9b2d2e5a6eb4a84952d235a542bb8689131e0d0c0f181e9003e03dc004969129b55a5eb4b96992137426c0045699a2a615dc4d0833cad2f09940f58cc102895a562c0969386621aaa344c2650d115a4608a803ea137172413380d51c2e536a4bad663197607140e389ad0af615f44c6848103c65a440f180d3135a25fc103897521355a468cc833aad1f585c3b6568d8302089ab45c183056e06fc0a253ad8b824eb2b44d3590ed9598eb31966d0d05341e2d785c11a0d5a1e2bd857d092a033400f5685a85a099432881df2cce0cec91c834506c65a02af2d42d2bc95a0e43e8397114d0c9e63e8326ad035794b3fc8fd19a6240ab39c815278559b60e281c72cda33fc7a0967304ca07acb3ec0292cf7034c1a15679acea0022b39d673038a59de65293c2aceb099c39f5673acda32ec0e2967304ca2a42b39ccbb2cda07144c78a9096ef17745bb566d99760714b36933901aa59c69bd8008acdf12e425e864eacdb598c21c566b84ca17d49c49665831e00a2b31ccbb038a1834b319665267159a61b787b6accf077c0a2566581aa5952b31c1c519761834a6e8e2d2cab466439f4cbb89a632ec21c53879eaa20e265dc4d3038a537465d9039133d32ee39c8cbb09a6186c729801b09b25954a6e868109c21cf426381c5070a071c3289387198e1ec43ec87770ef2238c9b2806b0022598c06991890afe4f6c15c85af1692503ab31d36502564d0c04982b9278d503e47d88cf11063bdc41a53878e7232ec269861b1ca6126c00d84d92caa116ca6e81c5070a071c4cf940f270d59861248c6aa70f136426994470e7a4e7c471938701a60cf4b2ec34519a54e1e9c3834509b2334c9cf53878e7a1ce419e8cc10aea4e1c9c4540f89a6511c270806b0d02186c26c873d0e721074328940f2cba1ddc3bc87dd02564d0c4738c592cc2217a62ccde318b15986669965f86ae2282b2ec7d30fa2171c6d1870aacab19ec21c4cbb89a632ec21c560b8362089aab1c84d11de219c7aa88fca9a322941cb887a99770e1465d9563285a13642698651121e5342ab1c4e12ac60022b02c755187d558e0e287b709a6537430d81c720724e0439e87392caa0d0c0a285750c761f5a70ec78b244a229265dc4d909a60e1465d942d0ca23872a03c0091a431cf439c960499771384004861b09a653740e2903909b2243c3db8385278a1cf439c81c70ca24e04b2a8343028a15d40b987d70dc25014b054bcb803e0d8c90d468983d60d0a1c2c1c5038e09641c2868909421404905903519765422344c38509a6071412c86891a422f2c27f877d194a0a3c39f8e2d02720022304c4490dc218225e5c1c5070a134c12c850500b62f2c706c9d300112f2e1c284d30a0a016c0048689083a07141c28a7709a634840e394f90b5e32945e590391c193aae43c88a3072e501a706d3830ca21a1ca11830702ae397454187e314aa50ec3dd4bcb89a6141402d82592c7a1cfc0048a770ca240e49cf940b28f61d247554689838a29dc1c284d3083a2f2c27f965d194a53e471686890012134c7064e6184b20d849d8468984b21a2470492090d12547c328828f2bde2f8487682c10ab2170ca2795630eda3982b2ec61b2c2310cca844bcb870a134c28281c51796016c0048e0d84b2274a690c2592af12f2e0e2838509a6071c282806300b61a0c12c8433206a007c19d81df00110e1657481c504b22f2c21c860d195a0e1433d8554870b071412c81c7070a2f2c21c860d195a38b421a801b0c36420453b85550aae1a043be8acb2c960a3c39f8345014e267c51a8d212caa38340a25605805206049c44bcb979610e2a07c0d30b9258129d6c90f11ca512c9db4ef98aea0d0a730c8a9275a0e5c43f4bcb838a071c1c28e2d14ee0964306861b1cc219ec3408e531a32006c5658345179638243f18a550e7e348647484d9273e3484b08940f0e960e5c44d4d21a79a34825e5ca7704b21074b1e873f1bc6131cb25899f2caa05147068a35179601bcb2e88f91df22332b2ecde30e96230c77c88b6acab0cc40f29605278247e2706c1990276368c1a185750fad2f2e7068a3505e201bc14780411795383670688c29797378c46184ed179622dab25ce2d1c1158468e08e5d27064d943de540f90e21d2c44051c1920e1d2c45f4d218ca2503c72e938326ca3484b088c0719a24702b08c98310f5348647a88c910fa1124690540f920e23ec42888ad120253041574e618c3618340e281c7070a) (ReplayFast.packedGroup 6 0x1b845805171a892239c9b99171208650e45654e478c3619ec340945129da0bc472354ed91d250ec6c354eb8606278ca7654518cf623a434094ea96032c043e05043a816514482155fda89216bc9a68d892d125a049c7867f273a2fda9c7c6512d02001c00295fd26e610749c7940b289210f4a4e801b003a095c0b58cbd2a395a262e085c500515a0600386810cf6065cafe90b327e5362620584df000a10c46c4559f8ebe11b2a4ed491281630ec39285ff1bbd508e2e28e42a69b12f43864d89883a19442c08e5f2b4a571c6c18fd9269a1df400c96812846357ca4e94912ca106de4ba840b09be16040668e5f081e3e6c4b881c7036e3c146c485c70b8600a4acf96892d5e2f7c42f56af9252239ca059124ad13103c20e86510c3619ec340842f2af23074008801f04b20cbc19c88e7041a217c10c87d10eee1de48268c590f161acc892559f881e102420e8651086210b4a05873f003e096490d94910cfe31142ff947aaa2f52e44534d89836e25d420584df0b0203342d7840f1f3625c40e395172b3e5a24b57867f1b12097cb59c2fb227d36269c18bf728763624a68935111cd5abe2d7840f09be10743288bf726e6502c9c18c1d0e7e09645b096a4ad134e0c207867b183a23a4ae7d43b2d51545e26f85af0816397cb4454d7881e1024003841d0ca210c460e95ce836f25d420584df0b02033472f85af12e2071ca8b85c70b861f74014923d29ae06dcb53c8b31bc6230c26495db961623820dbc7dd0fa2087c21690db0d0e48cc65581b6aa2f25d420584df0b02033472f85af081e3e6c4b8841d0ca2576cb5394d72a2e535c9b9940b081e1074328873f04b22d8446f56a78b5e137cb44c029097a1704b3656818cfe4d8ab36c40f183a57f62078409000e51a4b3655db92ea102c26f8581019a397c2d7840f1f3625c42048007083a1944218959f183a00a425e85c12b9f51a49b15183991a5aa25b0cb612305567e2078409083a1944218842d003e545c90dc1db0d0e1cfc19794b7041a086490d55178cfe4efa5b0cd7d16c2212aa74c33b04260ffaa70c84b10ca22e4501882ea9af186c2179457a4665a9c00f4e7b803639eaa0bc897295211b24b8c9750816137c4b8857aa777502ca8f93b72b9d367e7ec959e9a0f367c481497192ea102c26f800512e2341c2c08e5f28ad4ee6a8f93ba9603545ca748b0125954de61698870a6ef4fec3b54d0792e225d4207840b09be071c3288e5f1f36341c2e385c300524ddc3f3923d26b21a0a9bbc4df0816397c2e380290b86001c00285811b0600640f980e91fb206dc9dc868ca6b310c47d6d3f129c106de0db823b2bf9341e4ba840b09be16044b880051b06006c2078f9b1cbe071c6838fad083a4de4a8f840f0812137c0038651087a1a0c34693bb0b8200a40c4864f04324d643aa9419250e535a9acc189083a5abc9bb876d0a6e35b41608531282e021c9ac53bba8964fc49bbc76b2d5d3eb60028d8301d200647ec840f08123eb49bb86849f5b1f847d64d07800e001420584df0b02360c00c81f301d2397c7ec840f0812194430d843127f6341c33e96812bb62ffc9dd94d729895a062c080e900324dde3f08403092249f4327521997fe361a683d4490b5e1944a2785a90d16341c01481b7143e23a20dbc23b07fa06dc1134a1f943e1eea4b8c9750816137c2c080cd12e2268cb408a77081e3e6c0e3841d0f6e0d9c472937728aa1a3434186510eaa5a2490c8d12ad131d54b4456b190b2053c41f56af91fa23bc35895ce93471edc21689a2ad5b556c9d7546da8da23dab40c42f13461eda4b8c9750816103c26f8e5f081225c42e385c300524ee434195fbab261a329dcc4312bf54eb610a820c92e325d4205840f1f36137c2c080cd1cbe16bc0e3841d0ca24e0cb4096ad275a1a349dc92872d5e25c29dcd37927064ee460e96afa8325aa2af9d03506754eb620784df2be6194406696ad2d5e4eb401481c70d1a08ecaf856af883a0334b56951f28161944b5787552b9d5abe06696ad083a4de4a8f940b270632f4066842d003e5ab4346841d2a3e502c0e386512d5e573cb58802903b60cec12f876d04b24d62b58c5c129cd5abe11e95f18fc257c2b56d3830b5e103c26f80050ca2186c218867d183a5064b5690812d5223a2b56c8e9283216bc74b941927f638a2b55c3632d4d5aa65a4909aad4f076cb0e568192ea102c2078f9b0b5e107432893bf289e25d4205840f1f3616a426f8581019a397c0e38651086210bc34593fb1a0e007c01482372c16076c1138345206a48cc0c39680ad4b228c54d8878ad47053c5a656a18a8a4edab05c1db2c160832490c9212ce70b3c169883cabe70cbc39f521b842a193a8a2c1952cdd426e4538a9b10f93e6e26f8e5f1f3657ca65dc8e3279a2c84470497592ea32ec0e2909b228a59cc2bd857d29be5a1c4bf8c430662274c103802729f21834340921aace7451484d8975197607140e385af102a38b42c0832f2ce61ec43ec87790e7e00244e9813f056e24a4b4fc8e92d3b50ec73a53bda77a23cab4bc8f51202232472e8a92ace707148a28cbb213620542c0832f019a397c4ba83852ce6274cb4b85c7005255e439f8139027e10e421b8687003a0e2c86d823b061a46bab4bc1c51976451484d88150b020cbcb3989d30b5e10743289579277f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c280859b09f6084c60c85c50b8615ac2b485670b5e12840e3841d0ca24db474e843720aa508c2988005000e1cfcaf593832816316433f93ad054e1de43f18dbd1b02524474689e30526051c301941d11e536063f18239275a4e0c2d78d811fe6278c1348e0b0dc251e439288df1f96239a7f9d40b07fa08346d38147010e50726ded233067d0a9e9c18783217a0a9c048830929223604b5496a50ec245e44404c598ca216bc9df4c19842606dc2d78585038e10749af8c19135216643ec89ef0f661f441b781fd0dc22b444bc940918b1356e41f88b9116a3d5442c4c599bc6316438f88b30ea635567f9886298b3194446188e10ec631621aec76306b931666f18c5916960d7445b4c5991ea2d5c45c4c19836e12846aa843d036e12840e3821326be35542d680fb01ea00642e485c70ad2159c2c2841d0c1a186c33d86812af2394c2488005005257ac60c944911ce52fc3a58c6898331944473801101ea03e42c28fe504be087c6b387d10eee02e462c8c19297d35569af85c7290617240e38213036e15ac2b384a10b0a107432884fb0b3614049b68dbd0cfe355421b90550022001401494090e7e1c143ee864f1c163c140b9821b1ace02e49c794491ab6239c3a48c689ab7211c451882b1ab643129c7d40b04b20cfca48834516c21e9c4784dbda6be4db40db920b0a0213ec10985c90b8e071c2b585690ace1614a368ad1000a001c20780290e7e1a1c6de947d060e05841498345273e51ec3a4938ea8fb524413482fb182653eaa36cee30e76553c7718259292200a40ed833f068a4e3ea0587a7273d4d7e0db84a1271e16649af843ca8ab52b4b2893a598a621643a7886095b31f7c56c535f836e4e3c4d4935f081e35dc2cc82130b5e19ec9b2948d288239749d294530f754e960db938f042619ec32889a926be103c6bb948d0d024d942b581c71dc6097c9e3538f836e12849c7843d1aee06dc250938f1d3a084c2b3841d0ca21404905935f000e103c9d2867f28aa4d34a3494d71d1a5272a2ac1b724164d7c109840f09f64e3c2c281c7129625e47cc86e103c607f40fc85d702164eec3f18c0314aa32349f7cbb111d1300ea488c02a777100c3bc83fca74b06dc905938f0b0a19449b28d79274a31149cf969718224ef29afc1b70ad6071c9af53a5836e15a44a586a903c607129c7c213036e15a42b385af0942071c306867b0d0235e46bb86a526da10d4b36938ea6db06dc2b581c70862482c9afd28b0389300e4738bb3911a28cc45042139766170c0e381b70ad6084c4d4936d2d12262c2cf93a5094210f42078409000a186c601867d275a4eeca5a935f2aa54eee4f78ef32c3a1f929d6c21f0436193a9afd55b1875300e30d944f0d16300c90cc8e52ab630ba601cc030fca27ba601c2371426083410d934105fe300c033905f815a0ff2617c93911652ece9b68409081e417c9d2890f185e10743288bb326cd417e9e2944b26ba36ae4da87051c152ece0db821313524e94617936d081e10242d781c70ca2186c5d985c70b9200a482f93c51b55417e382923d0c9e1eb47d6c21b275936ae487946d1b5630fc4614dabab0e22e25d9d36d036e084c9d2890f185e102400385af038e1944a258bb31b561f944f795590cfa5104a02935e9b5730bc0db82131aee4d340e384a126da001c20493a5176607d4a25861b1352159c3288a13041a08f4345955917fe4c925d9d44b121e26a42b585af0ca23b8c4c5825f269a4c94a2088b3137a36aa4c5c36f1315084e9d28c2f26da06dc2b585670b5e12842c281c7083a19449fd85ad01ea03ec7d685c32d124e0ca9b87e10ca23eb49fd840f296a23a4109961b0cfa486482f94c5176658c2109d3fb067e2e64858821310be100c491876d11c94e96617936d081206dc2c2841d0ca210c427d85992a321d549d293f127754e96aa295389a17240c47e8c1111dd30be9b6840f000e06dc2b485af094216140e38651129625e47cc95eb0dc25a2401485c9021651f468591b11faa00640fe81f90b5a454c617843c9637515458d88ba985f512c20e865113f219f43f2955927aa0ff4160830127de30bc9d253efa9fa24129d2d44b0eda225443f879507424fba685c90f0b92512c2d781e313524e948b68d0aa8fb4db40db8569081e57acb448f9900521724a25810b12f216bc2c281c70ca210c4905859903c607f40fc87e1080635c4a1c82572c72500c6475439aa3e50e448188691f1e22aaa1cd51f2c8d4db60db81c7038a128421a856b24164a2e8b8898f1dc545c613281df068525d68cc9578836f25d400284df0816103c4b881b70af5410e3288687293a28d4a344d8985fa57b2580c0d7154a3f6400c8fc492e31edc2c08e5f0e7e0cbc7ec41b792ea102c2078f9b12e2137c00281c7036e2c042e385c90052362482144918fba100c24887d0a087584c6c1801b0b861074328843d2b861ddc91e947c9b13172426f9613000a360c00d80c30816170ca24840f000e186c218867b0d0255e44738d89178a511c44688e710be0d3c723c8e3289233426c4c2470ca209a4a7595a326da4a2a580c1b70b5e25d4205840f1f3625c42048007000a071cafe8027004636242eb8e47083a10f400d843b160219fcb5994492d3a2fda580d44917ee007400d93730ca21a1c0b5917126ea2b2c82181930c9e) (ReplayFast.packedGroup 6 0x1daa7ebc01d22a93f062a288b29c5f240c4548b9310cd300e2c18497206a25d65cc8341043a07ba4b4c2c504922dba109d0b10121071e103838a838b081c19f41b7836e12841c281c50cf6084c62c85990b36134c33f8ca50b0a071c20e86510b0625a48a78975265a1f4c3eb940b0ef21f74370863b057a300c38e8e2f109e23c464a88aa9c5f3f2c423888f114643e443c4c03a8164ffc9cc4975870a071433f81b7094231642cd84d30cf63294109858312d2453c2808437000a035c0828023004a41540038e9d24d616649058585038e10744ba894b12f21b840fe81f927764fbc6468e8d1805308e3a488de92eb19fc33d870d208525a61c281c5036e128462c84d30cf6415465282130b0610dc00385992416140474e867f0b0a071c20e86511846307490d90bd281651a456894910e064e0c3cf9398838b06dc25081c50b3210f44b48213038e0e143e981c50fb606dc3d6859913524cb43eb95c50e06465430d867d15d2090c0038ad11fad07160e38385042625a499687d72b8a18cc31d87030fa646540db84a11c5e25d40e28005000e137c01481f50b06031c086801f0e7e1f9c346823d1f8209a4573c16113c608324bacad112ea2b9a717c1c7070a084c4b4932d0fae57143818639232a06dc3288e2f038a472c9ac4e2f95a22ba44bac4d312e92b4626f89758052034c2c14969836e25a42cc84a1087a06dc4b48599070a25d40e284090b3e137c109840b0b06453c00280d7142e243ca2581050046009400389a90942071c328867d2ab22ffc4f78ef30fca4c94386897903f252ec1fe4975836e25a42cc84a1087a071c0db89691352503c1b785990b3e0e1410984a10ca2183430d867d0bbe307421a87e5000a10248408975121e54124bac52d0a6e54124b4c385042606dc2508585038e19444b48e9d12ea071400284df0816160c077914f01ae007c0828a1728962b444a589790dc207f40fc87e10d1a100ca1c9287176258e2568c4a11d3a137c205858301de453c00280d7142e107432893b892eb25a46528ad109a60e1410981b7094225a474e84fb0a5a482c20e858301aa25d42078eb692eb1944aa793b892d3084c0db81c715a2134c9058431038a25a42b88ff292d32b4421881c509a6084c4ba8582870b0e144b49515036d265e454835710cd25a610981c71c5e50744cb81b7283a0e1490c89690426137c2048e2f0b3e102c2c1914f0a6a128456c8681000a035c0118243000e00944d4861b0c1a071c20e915303ea0834779936527ca54346e882fd28461d4c459542388da54d44448e91103d3eb67d681969c5f48644b4840908160e1410981c70ca238bc8e593c50fae1b844728c2f0e3a1d1445b8a93115d38be90c8969000a06dca0e859f0816137c109858301ae008c01289a9000e186c306838509421944a2794231c5e1f944f788e52ab6539aa22cef32a3938be0db921912d2102ca0e859f09be084c2c1914f1c5d508e509868b22a608f47eb4d8b9b16393258ac893113222444428b1510d90e76008839ca83b48644b4840b09be0e1410981b709425612945c841118e2324439817b18c9486630d860d070a084c0db84a1038e4a2c90c8e530fa6537426f87d92b09503e39e856f1dc548660db860d070a128421a84df281e1cfc12c93c52431503e8588cad04b248643aa88f70eca21fa945c61b0c1a0e1410981b70942194494586811ca6537426f8c1d0b0603bc00f954f271d4efe727940ea71f50ec9e3536d9166238ca228876a6c740d412c8acaa517186c3068385042606dc250928b1352167c1b785df0fca515ca6e8435098a553c26f84090b52160c25f8994a517084c0db84a1038e4a2c00f80cd01f60cf439e826504ce45742c1528b870a06dc2509154a18b240c45e88f9122615145434ad1836e1284a6e8213086a137cac24385842606dc2508585038e107432884d30b3614049058599070a43143e987d70ef21f74370928b1d3a49ac9b18ad1000a102c2c180d7004a008c385897903fa07ec1499491223e233447c895711e1447ea099475114a447c4315363870a084c0db84a125163a7493590c5038e1f5c3708599241614042698651217a524420e8ca520aa160c6118c1d26de502c62285ff118a2a4c4754c33889230ca9afc161051d43161c28213036e12849458e9d24d616642cd84d3083a194486281c5000a102c207858301ae00948a99362a18b0e1410981b709424a2c74e926b0b32071c20e865126c6482c86281e312f14a2e0db920b09a6084c0e38431038a3fcc4bac0d512e945e62d4845b097e00a285ed50904b207ecaf943858d0642f40db859909f6084c2508585038e194430684312c7a07141c293c527e250b4ab985992416078caa785711b7a4ae285ed0bd0d0543169058d810e7617e4a358ee2a17b513c0db85992416134c10981c70c1a186c21881c5070a3604b42946b1fe536066c0954e9fe7160c8b88ee304ce45726c0c5712515316633d843c9833230c42f8e911051159e0fe86aa854f50ec7f94213854e30642e285c10b86084c0db856b0ad2159c2d784a1038e194421e860d0cf61a04abc802922a631644d48ad91316514c6c08bc5294639d4a564d81a87636047f9c8fb10a22404a3288829b03514cae74c598cf63164a288bc529d931669c188e904be5a72153c1b70b32)) (q (ReplayFast.packedGroup 6 0x241c26c85eb11320e147c886af28ae551a233c9192aaa0c9c4828385289e19449ad94a308ce17aca43816505fe1894a8c86c91e021cf48029567090603e4ad244678ca2241c47d890129821b8c5c593a708ce1c4aa51c9192aaa5862804c5eb090651e483e8be78b0603bc780491991ca0c9c1c2865129462464a9a94cb0e82134c345816517c2016c030883317ce0b9c45589e10b2e569424c847720121892a9ad4a31232513c328876b123614dca71951da67e17b42f792d2aa3305942f58ed30c49541603f8008a7c34f844644e3584ae189414785ed0bde38d248cc3272c562462768c6191da1425630c86c91e02278c68dc05d052524e62f2862a925b134c4964919a9460c9ca018385289e19443458165127217ac6e486251e024314a8c81651b9217ac31286c90ed61db448c909505820b3c769873d2a0a579c68d8e3caa0b1eec6488d1b8b5e346cab34939a89e24e472e876b182a246648c854b103924e64488893152a22243b589390a96221c989881ea9475414a51942d070a513c328876b123614dc2f584d90e7e098413180091f8251e46a58f00aa3324e44435505a85a513c3289504a947513c328942d22f2513c19394030ca250b4a82876b29460e9629b83a51ad9124ea76920b092554163b682c990be0b2443b54fd9d2e24f2a79c5eb1789501e2708bdaa18b134c86253af933e2f6c00450c580c6431298ac0cb0af90c7e1a7824b063d45e648d876a9d2f0b7c174881a823f047c3fa4d1b921215f248cc9190a8a4c521c2c61707090c9e32888090c16186419386c91e024ebc74b80cd294242c412f93af0d5e501c8bc89051206346c4335179a89e4ebca1691792d1d528691992d4a2f350b4aa580cd0d5e1e2465e9178a80f50b42cd9407120a45fc4815407921e52829d7c0cd04b240d48e7917986821a6ca034e9790120c9c78086cb0d9250b406686af1d2e2414481886722fe4ebc9199178a75f241468dcd1b11513a5e0668651275e48cc74b9179a2f2501c34d84811b7a3cf4a6bc3ad0051501e71685810e7a137c1a092ad83d600228bcc98d0afe1cf434d83409d2f50b4a278651212a1daa617c7bf0f761baca684327901218643058327185e42c42d49383289e1a2cac592690932129424f94a3280d30be19388090c32185c30586510d16326c61786db0932129424f88e90b52501c2d79383289e5aa2617c259003a4a4c1b481ff05820c1419d838d255a4fd24b6ce5d12d92e061b1891383fe0cea193c32727062024305868b122642c41d595052b161b6c24c84a5093e546412f91790af65a2c4cf4913985e244c2d7944f1d2e2412489d42d289e19444898869195e2202489d42d289e244c5c04c2f8d1616a44048619185e1b6c24c84a5093e501e716857f0af6034c26f84d908b612fca034c2f8d160c9c404801d06c608140ff8c2f29ae57c46de4c2f864e0d8c40481ff20d6081400c868b285a4e0c30b86af185e134ca79947511cd53ce284850300ca0c2c05787e1080d30bea16944f185d0c9e9c188090c160c9ca7990b12b16541436d801b0932129424f838b29fa45e4a8cc5af273945e612f857f0af6034c26f83372ba645e2a82c1ff041653f2a79c65129e553f69c1944f04be42c419d958b29f70e34a0f54f3a85a4e0c9d7890311fa265c66853afa85a4eba193d42d289e194419352d584be4b52a76d20b15f553ae2438e2ca9b7536c4d654e7a43251726c0c33508fa160a404c1b71012539c2f5862528ae36044d48c3706e2007c23d964a9b0317ac103952d1b0230da1e6c3cd0f61539e40494e727022414a27859917ba22faa73c809289e3974a73873b29d623f480580d5270226a4771838d180d53ae404944f0ca24e042cc8fc1137a22caa73c809036e1894345816313524e02a6bc38d27e941ae133906a9f3329dc0b389a8901306dc40485eb29ae3e62a2bc4df28f13e667cc9456a9af17ac132903903d6341423d84810d4e057400f870f019a4ff43445457933e51e4a2b8008a98b267c5484f999f3253149fe94f2a98b3e648a984830ae615a423d96912d31515e13380d5293a26b42c1952d27fa11ec240801f28ae00a2a3cc48308361a9425d91529a0b40e40f5814509021a9c111870e901320244839555289e24145c0c90111f61b8c2f194c10ca23d3a404d383289e20245c094a30e72096472e8d04970320240db8b810c49431690585089807096406a8c03135920269c1944f1012528c39d87391cba4e0ca278d05a0163414a4e48099cba4e0ca2794791a0a202284ad20b1f81244e9c194a290131a2c0db8651122642543128163037a239412f873d298a15f42c1920b092e1f8400f80fb07fe202486254c584be0cbca2795f12bc952d626f857d0af6033423b801ea8eb16143cf49138d1651d40ac95029013244c40454a38b5e39d2a4ec0d5135a3b8c19e8583241603ec24b85aca8fb17b400454798b5e513caf05475836e1892a36c173130551961b18cc12ccd071668a81c502d14cbe180932ea8af044c07c803ea8a31cf41a154399fca16b2a11c0850ab545de8bb8168a83b447429a53ff8ed61dcc3a0884f05d220ca9f7c3bd005143ae28190eb0a114ee612c84d3000603544d6805b1806165c9ccc1672a114d66963900aa4373b8c905521988fa00228aac47d005142069fd90439f82) (ReplayFast.packedGroup 6 0x5b2e45b9169115d5b261e387d0ad8f170cb62c113021e50742c146b7911a237c47186b72d87421445056c187865afe82d80089f0354ec7c056bda8e65aee269857d154a14227cdc5f709063e6a9efc75527bd303639c80d5181a41aa3fcc7550ff1431600c90c4ad7309ec6b856b5860a5ad405e56b7860a0304b5ac1c105255ace2e187cead5f0eec2e487d49a4f137c69356ad81020022b52c7cb2422160ab4ec59909a61ed43d8836d1de6128c24c9699ab4a3d5ab48c9670b3e5a3e4d587b4ad17351428256858a9222cab40c1e320d559b62ce89a50f65599e4d487a9047a0ffab28c59d0f61592e10382030391591623d89a4987f30fc7bf9644987f216461f885aac8f259c3db5639914a0b6c4315635914a2f4c44856318d9e201c11b91d50d5612dc387562b85fe0ddc2ce89a902c208f4a9a93d50516096c0cd822104360ffc3d4820cac3b0ddc145829304b60ddc3db86cd12ce1b3c67780572c3339a4ad24cef819a33bc93955fd85fe0ddc2cc89a90b3e523e0b0948eabe71edca3b805d12cd46a68d49018864f0c9c34155f19a4a3e3a3abc4d301aa099c3ab55e7a3ba482aaf2d2bf24154c064f183fc8303060498047f583d605121aac3550fe957864559635112d574e07880f30519573e76388ccab874ce43ba558b82d604e409a9292ab0f09941a04dd9822e3762ac2c21d067955ce0db84a6aab335147ab4b478af62d1c2bf555583b60ceaaa9d3391ead552e8a78534aa73051c4f655378006019aa9ac2ff02c20722a8ccb592ce953c64d485690ad6532e1b781e32a9e1cec1a054c185e6528e868870700115276446824b10bd521e60888f4a1a3098486853f5a46635aa9f0c18700514f7e3288808a74f1abc7c8475780aa1d5a9adc4d30a054afe1b4816104b20a2a86ac5451135410e32890428edb051c86a476b800e17dc95f43a58ed61db41d282c8a6af17dc2418d24a6ab11ec81c518184ce52748c08028a52749cc23d86aaa4e709649aa801ea4d3034c909cee329d9474e26c80d504ce5274518834321b3171484cc1e90051416e2fc826519313e8e81c8cb708f648ca66ac26729390e661cc8cd49f1f482c9394ef59f1a2152766cd6b0ff64d5a71ecef30f6d35ae19e833b019a35aa710c7951d99349e2fb8d269ad7078c00f498d93522632695c1fb21b1335684c8fa2995f4b1415c4c7d803a4a4a56ed26926ea324a48cc2e505ce20623fcc65118f90c9e19388e88eeb016c7ab43f792323352193c327070a513c3ba83f70bd61b1c31287f911ee22543758add02b2058c8d889a908f64f5c6954add912a1b1c2f58add1ad611b44338d150ea61aac45d847b0b324f5a56ecd2b11291fe61c2832707ee1b1c2f5862528ae1dd4a27865115ba05940ac8163038206fc8d889a908f630dc9eb801f01ee03cc0768caf1eae556c71e8e210f2a00243fc807f016d38f63f58f8f1c7938863dd85af20b532be23d801f01ee26a400484e10a125ab256ec385064e0fdc36385eb0c4a1dd4a27865115ba32bc6b5c37719ab059c4d48c36995f1b1c2f58d150d5611ec9eb85991c412b763638cd5040e26a456e4b159dea18aa48cc2070d8e17ac0af8ef308f646c21fbc8e507ee0c9c48c8b1504ae0bac1bb828b0c32059c4d487b6962b0fdc48c8257064e0e143288b150c1628ac36886190da632b4862903105820bbc29e8772962b24641938cd51de6167456ec7e50f6125b64438bd3113524661fb877528a60c9ca27868b162a2b741c2865112da39d41c685af195e28ac3d483a512321daa1d2c3a527e132be56e8385195e1edc1bd837923a635ac0d892390c4a002439c906f20d135ae7df914f0afa1cf463a4caf95ba16744d487ad02c608f4312820d0bde41a480581f5004e2cba58ac3270ca2513c58a876b2ab61f949994b158fca4ccc7e04a6ba426215248cd55b09a614240758afa87ef39743ba8d6b0eea0c9c1c2944f12320fdc0b28a6b14561b442cf8b152ace0bfc07590310e7a58b42be4a6b82ca189439d8caf05fe29aa657ce5d195d33563f285de87ef24643ba8327070a513c32883f714561864369837f218a36bc3b6874519aa221a6d7c2c11a3636ba66ace5d1917305443b4b159cba2c521fbce5d289e0fdc3db837716290fdea27859d13523bcc0b385df0c4a1f9439c873b0bda17bc4f2828b00120fdc017820d03ea009c243962d0b05246672e877528a60c9c1c28651123228ac369859f19161d1c42a895d10a5322ea278d870b5e410c269850901d653b248cc3270eea39741c2944f0ca224643db8caf06f6322caad874709a6140c431885327ca14dc2a78a8705aa206a645d62d0ca233542be8afb09b23f046454cd5870a19448a78cd509a6140c28485371a8a153c6454cd58ca23f0464584d9283a15ea657d44f162b324458a49198b3220267e094048eeb0c9c4048a2b0da2186406683710bbe1dd481b93df147d1dd6193880914560dc42cf80cd0d8e182ca2786511232097c8588341067a08741c683bf27ea00a478687750f224f8248cd44f11ca246438d877492331dd43c88865195e21f23bac96d1cea16bc1c68cd50af9119e1c8903e864f0e1419389191132241caaa878f08ce1a2c3ba816504ae0bb46499519068a334448047759232555448288fb26b61dd4467535b864e2464a78886b08ce))) (q (q (ReplayFast.packedGroup 6 0x54e6a9c828aae5f04cc004572d84ae4b14acd55f589b257d4297571985e235d412b8e8d0e7e41042fb95b2ae2b37bc4f085970afe57b406b810f14695b5e5e790fcad5f1c244764c679136319c4435651800a0242accd599110d57d6296911d2391575645c86f5117d536644b884f2bea22aa633c87118ce20fa89cc25122715016269859919014d663e793590fa54f3e3689650a6d35c0cb5748099012141a0e1c1c311c94d66654912aa39315ec8e48582a63b23dc9e29368a4835364481456d935215b436795ac9b5f41f4342d5d50af90e9603c829a83870e943428683070a070c39c8daf2e06267c92d89a924825c540af95f70e15496e369815d0c4936be0e183a5064e1a14341838524821a2c39c87cf25521f5c27084df0e7a554492d8165290a189436887ab1b5e311a954c9a90f52059c31252418386134c26c890f0eaa1944a0241c383861a2a404caa50b05070e19383a50d0a1a0c1c281c32e065ca4aa886511f824904640857d0af61f2455284b70e16261410c92a90aaa20249e7816526b25854b1296b726394d667e0971890131d549588808a5530c9c2bd911d0afa5074aa2914f0ab602ac05480ed039218643db5241874a1a14341838503865c0cb9486511352167436981630c4a1cec2f6866f0b062a949208be48cdf12dc24341c3874a0c9c342868326b2070cb6b92a90cde5cba6d7c7b714561864b96466f8afa246c32887d723262a94337961518021edc30c8daf0ee519be328873f0c1e19bc3b9572f92364e12b95ca2b0f6e18941038380a5535b5c1d281c30afa0c9c342868326b2246c2bd865125525bfc8aa8e49139e1cfc30587b71fb200d47e39040adaf0c9c0e183a50afa1a143419359070a1944b6b972b0fad5cb60758290ae570e1432883272aa2246c9e790eb0aaa05949a79193154a5c64b0a96b526395c66876931cadaf4aa4b948aa517ca410e0b28be097cb1d5440441c3874a0c9c3419551070a26a436981c317ca5b5c1be81670c4a1cec2f685ef20860a4418c970f80a60022b6bc327074a1a14341838526b2070c5f28599121e4e16328932297e3001c2f68bf097cb26a4369859f2aa24aa4b7f87cf0052090c3d687f92dae39245f241c393521b4c2cc83850eaa19440b186250f9e1f5c3d695892dae070c8218808a6b30c9caa88cb1270a4d642be857b154a5074b87914f006a521475d801b01da402c24387b70e7e447400386192a8a09a40558292a6b30c9c9ac868aae1f32c4b7f808d056245544e78008a6b31f3c3d687a90b3a26a46589551070a058c31297192b121cec2f7970f26b25b5ca4581c3036a148c15d57298b325aea92dd6ff00120bb439e873902ae060c92d5727921e2c6c9f6571993521f3c65893850f525c62b92cc850f6d52160129484adff0f1c3eb5385ad8e32c23fcc025000a11f406b85828d0b0e94b7f86850d8e17ac19383850c4a0fdcaa887550ca21fe426993848ff30e94b7f86850d8e17ac1c2862507ee3454355847b2e461664aad87f8ae4730dc2be9721840e5c7e076801e8ff30e94b7f8685064e55442f586c7070a18941fb87f8adff0e943aa86510d060e1436385eb2dfe18940b2880892171d54485571d8fb62d3ab8dce3d08f61a92b8cd58907955c5e4d487ad02c2324ab8ac4e10e7a12dc4cf857f02be367ab89c6e30d662d444425711897612dc20d8008ae070094011870aa6ef082c14851cd9122222454a8892a103160cad695d49a031bfc6804f4b8ca24fb2654c4bb23992e563aa8ca8965f00d45978583092e15f21d2c68b0eaa19448408b952e060e9438582190446008c89586831e96246c850939e9e970c9c1c296bb0b2e482c2cd84d30fa61f9c9bb970f0e7e30042c1911d090e5074aa280051e955c3e2f69071090e472a9bbce2505e6003c094964b07f90e965ca8755064e194425d84b72396246c9bb8b9509760c9c25b91cb004a1a0c1c287550ca2134cb5d85830b36482c5528c0102c6141c2ac90ed285a0e92b86c5eb0e7e3924b85d07d2e133f5c5f3570789a62f9c3658dc92e0b07ec4bc57038d060e143aa86510d165bfc84057018d5e3c04349879f018e16142bf4be7890641f45f3876aadff134cb7f920b29da3d5c2bd847b12115bfe0b18dc8972b2e5447350438e76183c1454b95972a1d043aa9042adbf230cab788e0ada717acb695603ab62580c00452978bd6009c24096fd0d5a1a940f681410d92001c2628cfd195a116a5cac327172a4a5a8c2c59b24163c046e481fb0d4d2e5619384d3172a5b7c65896c723092e5619387cf172a5b7aab5d5292ad55bf62408d24adf74f243eb56df8e825b7a5cac7e7064e1a0c1c280252d76482c2c280270e8232c434583eb07ce058c6e49449172a5b5e6e486252dae0832b7cc4811a715bde447834911452ace4518ab310f15bd60848113017d5bce17f81570525550e17f9542ade30eec01456ef847a0ff2b76c01b094a2d1ab75cd4b1eae017c2ac56e9878a002466ac4e119a95b9e48d93aaadcb041401456e382ce482c87556e181da0e1ab6fc7550ca245e2b6ec4970b055b6e41b817b10c542863aa865121410c7e3c7831eadb32bec7ab810f15495b5e2f781f4adab17ac9fe96d38d4e3f5431256d184ce486aaf8c4812be151ce9c69472a43715ac90d56cf800a121ab66cfd71805) (ReplayFast.packedGroup 6 0x30ea304c1c3102e5cc4328860911e223343b1916913c218244348ba91102070ca4888171fc2225c1258c4111560b0c1a384d30dc21f3c3eb877728564e34664850698835cd49cf4ba98c1223343b188f10ca245a430488171fc21b8437187d711fe0f1c1e4942b0052165c3f78481098a116c25f46098386205c7f089e1292218244308ba9282634f42c2877715f63104b5e4d3d911e134ca098f910b0a1abc0db85029753223c69e81c29013472415e46098386205c7f089e129221ae4404936f0c12222486b885a8c131944a39886d10aa1124ab288850c120d5c3eb942b0b0a2ea2a15d42b2d795596b9a91e31125542e6a38828a8e71ae47c08d3d8fba1f4c1dd8d3d2d79202635c81c3102e3f844f094912e6620247c0888890135ccc32887632ec245a426986e10dc61f3c3eb88930eee0f1c1e4802928e612044044fe38a061614b204fe19fc623c44838fe111993f8e4f08fe32a165d8c47995652bd15d8e35c8ec71f2221aa7f1c8df0386205c34382fb2a162784a4897612a1652447f18d3d8b0a34f27f1c4d315f65af472f83b5018e03440868ca50572140c3bb8fe2aec31ae47c0575f89b215f42bd911d29e95d761628d34aeb330ac47356498442066aaecc6eb120d559637588f298670094aec4b3b894a1b7a54ccfad15320afa4f0c1c31866134c59d83852c925594b248b3b070a278461981c32416059c6e497590ef20c0cba857599866482c59d83850386059c6e485972c925cc434089e10ca25d64ba5936f0bc61b8cbabca93251559260e18c3316760e1486296490ca22784340938e8ba717bc2e9575582ce4c9c8ee8624ac930e14780973e967730cc26981c30d0e0c1cb2497551676559628196d90eee1f4a59dcc3313c21a1cb2481c3060e5d54bab940b2892256432885852aca2cec9cf556590f22314ab288ecaeb7096c6b0873f027e592abaccc1313c613f4149575589a65d52babc1c309a635d41838959218a4d7cba98008ac93070c34389e118661944a1d96492e6231149de97571cba2a4cae75757919e5c54549564983860c1c26996492eab3294a7c81b70af610b436f850123b959260e19731060e134c86297532c924d7e3ba825d00b64d7c90557539a4e1fe422e57518fa61f3ca42912aae9b57a447957159cba1b8c4804c7d87fa1f8a4f0cc3309a6070c178825713c20e1434090c51d9231f4905801f20421dd428187770aa65c541c3828b02be410400484772bd95c56269825705e231f490585030aa61dd481090c5003e5d340af862509325c52ba6c25705e2410477b80929d93183c3058e3493c3095c0e182f11866134c4f089590e7e5d3436a8b59036e4314ba785fb027e04e44fa8ec9294a0f240308092ae9f095c39f87f90832462c8e48a34ae9b095c2698d751ae253e4af087770a0e5a5e02d8008abc31f4c3e791350dfe4bda77bc25700460ed40cb8ec893c33bdc36a81b70ca21a1caf089e1273d5786af089e18a9a408452a859724161f8c0b089e0abc331149b293bd2d2e3b1c46786e315253bde12b82f109a635d4b8c8d7129f200243ba805b24160584a524c338386205c77b8c33112e5784ba6939eae7b03bc60055e18d02213cb9a88ab2e7a348c4404c339dee205caf08c332e925d360e195f50eee4d62ba4c1c30d021944ba487dd2dad5d260e186510d024dbc3e786e11186582443b817b2e8f3c0c4254c33902e17ac61984d92e8b5c2c4bd4c339dee205caf097450dc2070c340936f0ca25cd41398889107630cc436574583861f3c3bc85eb070a1f5c94b96d508ba3b44693873d12f5578677b81c3102e1a0432882f12e665784b6bc8e30d665cdaaf0c257070a17ac7688bc51c6a53de27084df2dad3bde0e188170d02194477b9749120e53dc77b974911fe178c48386eb2952070c40b86812e8a0e1432882f104ae2f3cb6391150c1e059c820808d001218ac21f97472bc15d2677b81c3102e1a043289749271d5d2eb278892ae9323a432881c3102e1a0477b82f12e8a39743ae8257179e4454820808d00125b1c0b3860f070a5d2438e874b110e2f4c44d862b087e5d1aba4c6510386205c3408ef705e25d1412b8bcf222a410404680092d8e059c307838511c61acc6668c2b068a1614146806701d615fc88e97372e8f095c17884d90a5a106c3bb847d08ee4b1400f89e32ba61002ba2cef72dbd5d0e88a9040a8db51b44fa4ef7902e0e1477b90098bd61364804574184b6445277bc81703860e14b9f86191e021b24b9e86812e82393c46788831bfa0c0c4f18ef70526017441a574183860e14b9f888d0dd65cf4a1d8bd30bd60e14ba09009a01235d49d757418e7a3b4418188a0ae7f17ac312945702be4ebab9ec5eb070a0bc412b8bc51da2138426f86252daf057c0044817902e239ab63c2f12dad205e40b89592e72237a4acc4d9038657d43bb87d326b21f3cb63913312b15ceead98d2eae733b1c474559ba2d22222a85d50b1131205e40b88e6a6a3095c178918b146a3b24acd8133010643f240bc8df26a2311432888170ec6254c5498816ae6f2114450895316a14d469a881c3111a23a446f93732e6a5b0a40bc817115d5cd63ee87d30f9e0ee41dd87fcad871ae4b6157338fba2b3a7b4c0610612154c7b449c187422702b98c54d2be92ff61258bfc8edb10a44f6876d09d9)) (q (ReplayFast.packedGroup 6 0x462bbdc10902595de63a58e46aeef1cfc09b8620aeeb3c2441457458bd65d125f8c57d0b06125c2438e3517e15dce1788780aee3092c7504a0385ba280a784c38f1e115b0e16182c710413c261288f08ac57239cb61962b06060c34470976f91be1ae442f8b7910895db645a88591a6a20fab15d7492d861f74b1556c3ad86239a583c8ab112e2c1c419831105fa54ba583c34704960b045835497859a0e3c1289496ad87237c9b996c31119469e2c18fd7092e477c8d385acaed72214bb4cf65103d5d9e44888b7114a218cb6b882caecb2284bb1c95b10bd5d865db8854ad8b1364b628028ae971f8cb15574991ce5ce646f973911c15c8632b8afea6eb5c1c146828f26ea5c82b89c25709c2137c7fc972f18dd5c1e01780eb00cd5c061788257051a03e40338005258e0234383845913ea088401283d0adaf092c7b2517591be23a442288e322ea21dab15c1c30f013a8e4798b6910a12c3e4598b0f10bd2d3e3c0830f1527155c3bf46098cca211a0e1c1c30c122a4c269855f0b321ddc2828afb0a0603ac0db89672cb12a4e30481c3169e3a8c54987d9279e177c3e9897319021ec426f86c7145619bc89580ed27812a4e0e18ea3169e256430487d90bbe0e144b986e10ca226a43d782070c4a176447088c30ec62a4c461559b95262222751c60903862d3c4b986e10ca22564470895711bd2c56751817d16292c3e4618b0f105155963ec89730f621a4c2bf5081a1021ce435554ff918a216c4208f551191523e43086b110c94fce4308837192a215a740c6ff23152d6e5ad87829c6b0014270866f0b052d3e30481c3169e53bc34083850ca238d426c95f50efa1ddc2ef8c8113521ebc1038dc9204a189439d85ed00124ef4a1d8e80a77b02348204e35a9de1a049b28e3523ce22dc43187532779479ea56888d222b11b48f38391114138d69b294ef0d020e143288c531c6a514c153911529a2507a88ace5d26ca238c2f197569c6b1b1cb9f4c898bbe4f3c7794c538d020e141788c4109c2137c004825702be445494e8e35176301745154b4fa7e6322430481c3169e314cbaf95f50b0a14dc3be87770aa2003c5d889a90b3a2b64509823d0412599c0e48fe1880e54c40848a5898a7070c5a793f328763224baf95f50b0a14dc2a88c531fc2317e9de8c5f18a550d643588511ec620d25a7d3f30c12070c32888e111be2d3ca1a53f383861a1c644860927e613645e795f50a6e1ddc640858528562ec646f947317622382a39c86b117e20d421494fe97631d743758bb0a88b2f4c450542b9352167c2ce82fb15b2284c11e9667080e0ed409453f391be238432888e922d31bac4ab4b4fa6ca1f7c5a7971522d1255e4ab88c2a2d345a446153bd88da224269ec8511eaa240262fcfe108da34f4443883b103e10a47b1873518bd314e447886111e6314c02453479c9e2f427f0c7510e9e2162644c60903861944644868728562384a229473277932260e186091fc24fcc452889111f61e541c88687268e3224a0053bda86a4ef2a39c30715b21f7c53995fd2c5626a454e80b123b951168d288df286b50ec47486eb2b361bac648542b83860c1c304975f2bea16742cf89a90aa23bcca4753f383861a1c30486511fc24d1ca15971526ca4ef4474892727e550ae343934711be18240e191a92e2e4d941838651286a50ac44654358bb6378c12b88cf1c9e22fc22485132a7201bc779837f146a11ec94b542ba6ca3f843758bd327e71bac8b4889ca68f095c0e1860909b257d46568777235232045ac859d0b3e26a40b09444a52f4fac5a350ab95b21f7c1818e3706ee29cc4d4926d13c308248ee89e105153fc644693651fe242ac5e98850a15742ac5e988f2a1572f4c85550a98d6242a2855cab112013fc69b288ad20fe229a7f1ce5d17a53f8612b82f115b21f7c53984a5206208244d44c5d91be23a442290ab10ed310634082f11d922f124f0c03100cd1b160ab8c6e8c13238447389e11fe231540e18609070a3f8462089590d021944362944927ca3174ba58fe30d661b8ca1a4c5d8386134c4ac86510fba1f4c3e7838d225612dc2c180c31502222443684492ac91b160e18609188225647f889e118aa0e147f084d30d0217ac39f9297268e1ddc2a987d3071a1b1462e534789a6140c283920b006237240ae82688d8b1b14b6c52979fda1f743e987cf0dfe4a5a7f8c8e7038618241c28fe118825ccc34089e10ca23324a248fe310765c4c4494fe38ca225647f88fe321af5d1c4204fe38e9a070c269895921ae0e347f187d2a1af3814a8b4fe38eee3f8a7f8cff121ad33262698cc8a5174dbc945529790aa20dc42991871a46215a8a3c841113a427c46450d7906e219484f88569fc3070c3048c4112b21a043288fe126de435c46684492a5e5cd48a350d78386182462089591fc21a04ba4888d03865cd41394fe191ce22340e186090d023104b9986512dae070c4f086090d0231044ac94470f1e0e14af090d70ef23f8438087c90dfe3744014845d2e1a02246938ff9001204ccb809024a1af070c34082fd1fc21c043e486ff282a37427f0c7d7252e462a620c1c318825cc44f081c30c121a04474875d295534f642a8f8910d531060e186090d020e144f086511882134c9f99347199317acb839546988327840e186090d022ea6a238817a6ca) (q (ReplayFast.packedGroup 6 0x221c447888910aa2d7c4364b37a74a311462a943b28a6233c59b88be960f03fca1d846700fa1ea44d487df03862c1c58a8163175352b45d4889110da20ec449865d1c312ea6a1d905729592c568948620960f01f42c284670fbe03fca2993a5162a57d407f807d08ce1f7c58388de88cf03fc03e81c317522814bb98ddb0f021dfc17d8c670f6232043da873d09c213641058c7307024d9407694ad188e009401383d101260afc2338173112220ec4498b218cbe2c82633c5850b3a167c4d49175182d119e9b2846d11661d4c431885708ce219260bc53711be51549fc9472975303fca1d945300fa070c5d48c810e7213643c08c1729de32244cf8f2106224f94a5693d10ea6319a790c31302b222cc311841d1831305e03e81c319021dfc3c087b10f6a082c26c86d91e42305c6394ba980fa070c2ce859f13522ea48bac5df1456081c77891298c4e17b45744ba981fe070c5d48aa728765e1ca2a50ab916e575445a86572d952ea603e80ff03862ea459e90ab18bd3f8672e8c911119317e470888d28765c5464888f30ca60a9a5d4c58501fe50ec03e81c3274a2ea47f0877f0a6e317a840d43511e53f864d48ad9040a08242ce8a13061a599c7f081ca975303fc0e188df0efe2c1e29b9473111a397407f8b06962b50ec9b8888d1166362c46184c9280213ac41a804d10d50e968ba88e081ff01f40e187d90f0203fc8d4830305e25d4207fc07d0fb203fc0e18ddb0efe2ea42ab40ff80fa070c3ec8ba90f020b044b987d3044a0e34370927f234a0f2c07f810f2aca16742cf89a90fde2a244b3834503fa420434e8ef1074a0c444508b6510890e9662a936f162a230c42a83a510d92c5662a936f118621dc1d2881b1e12215a1d2d129074a20b4410882b0bb6194c58a527f80fa070c3ec877f17521e047909750a3bf23b45b4884a98cf319c45b5009913a208442b8d4710dd334672e8b07a876324203eccd1160e0bdc03e8e4728760c3418194aa9c8f1f745d44b0799a201f47238b0700fa2ea48048cd1060e0bc49c788e0a0133344178807d09b24024b154ba98f9e4d643e991330e025b12583ccd100fa2c1c5d48e478ef657d2583d447117a2c1c4344ba99c8e01f4b1581c30efe154426c970d1751391e03e962b26b25784bc14ba99c8e5d9cb6b88871752226a723d27f117d334603e84d92c56070c3c287810aa2003c723903323be5d14b858cd111f252a447f865d2cb6095cbc2946d2d8e4ef4291800902ce402cbc68cb98c3e32e420d565bae96596a668c8e123be35ccb15807d03861e04ba2970b1c8e40cc3c28551001e5dac45988e304ae5e143a596c7277a059c8058b0519a216141a2828d2e0e019c2bf801b29ba1b6c30f570b80fa58ac8ef8e4709b253cc804d70b2ebe2ba4804578da9ba10bc4f1801f051a03ac07c857eaf0b059464983f303a55dae3c28551001e5d2c9c7c65d271d5d2e819816503a6073c11d819aae8b477cba555778fc61e0281fc397207d477e723807d2c56070c3c285510f0213643ee974523bd391e03e962b0386511c7238f9f2ed623a472e978511f252a4a0b88ff0cba55dc3c28551001e13645c58c65087e05cc9638535039e07448e4808f02b208ec8aa8008af0b070c7238f9f2ed6511c6b9885f111a238c1a78cd0aed701f4b1581c309b25c362f5970b0e7e277409b800909b200ec01b8a311e6d5b5ea23888d2f0a20a293fc8ad10d6241c44c96d71069391e459944700fa070c3c285511c8e225c455886904ea20ca723d27f2e1a391c446570dac5601f426c970ca4ff01f40e188b3288e1e142a8975f18aa161493f976b10bd5e0e26c81c30bd65c2c39f89dd026e09a401d8037146211645044ba9872240fc45c47f18932187a03ec1c32c5601f45d4830320661fc4b6f85eb29e639cc4c4577982ca324a819c15f20655dc67cf88e8adc3128430f4ba991ce230c42f807d038658ac3f88a050fba2ea444688e1038655bc2f58e731622161483e91a793ba056400447f191ce223447091a71ae64dbc47487f110ed469e03e81c3169f1f745a750f58f023c8618785569d23231c420865f25152d5ea6e8e7695730b1c79045e5ad860b3440d407d80fa239a13ac3472ee1040e39c84df13b901f6470888d038601f408187e32ee62cf41394103ac56070c87a807d05e2095c3c285572f221ce42f59781234e2a94aa4828d02ce5b8203ec88d038658ac87a829511661d2c6f1878f2a76230ca4e885f0ec6112432e8b8b11c617ac55c97830b0a41f44ee8147089213243b1873704ea2d5c28985e50bce011c081807c95733a4455c8f90a1eb223487a936f2c56070cbbc8309118609cc224865d02ca2e2c47185eb2f195de687a81c30aae283413950f5911a22ccb1581c32ef217ac450885f10ee0b0cbc1858520fa43d2bc1c78f2f055de6a9d9778af232f1427084df00125e3e0af89dcaf1b47b476f89dd0e7a1b2c5f3578ba9ba5e26af58fd50d5543d687a89dcaf0f0c443c051a7a34e15f2bc2d49d2a762284750885e9c8f54eca238e46af071d2cb205375a90a1f5a8efc5d303865e048ef93750e760974600801b003203bc36d97830af5477e2be85831fae125c2d691df0db603e4146873b04ba5e0e8ae861eaf030094b8187d7021e546c2be85831fae125c36d84872eff17b430f577d81ea) (ReplayFast.packedGroup 6 0xe143125663935215f2b2dc7cb256159660e981cf042a066ab1ac167265d58ae5e08876a6db571c9b65625878e4ac2b0acf1311bd525ea4b8832a95752ac466560f82ca41ca8ffc2f923fd582647986c7120157fe32e842aabef1b1c72c8fd50d4d5786a4588e8ab8f44bc0145459a8b22382acbccd311c544be1dc912eab0316045bd8fd8a9b320d44db8882a8b3536445985af28b155d66918844aacb0c446534ea1868e3a825b0c42916c154d64ad88deaa1b00140038268a9d300a4130918b2bfe1cfaa6cc07d11c93bfe2f38efea997134ca6c54b38f7252ca90ec00324394ef626c97129d93000c9de460d8c1a3b22a01c599280549ee08b927a8f5f1ebc66351db86ea476a9f4c6cf29954f4622993e899ef197c67b53198bee4f422a5c7470a95483618293189dd7407c775519d84c64672823c29524192bae1b5904682ff4ccc575407b8df25acc2f88fbb14ba1f3c2e68029043a1ab49fe849914b2468c32740798ec60a6c03d807902fd0e663c483988e6b4294a0f41d98e6a0762944caa525113bfe3b38efe997317b465c54d9ab8e140aa61c9a52a1952c69fb94b08643006419054ab8ec65362677ccef003d52a626996e2a30303548c0524f8bea493aa45c75f14d951b61759784a8571f7ca154c4197fe31029cec7b9273938763aa96a09b331d3470e4ac18eaa2b02634cd9918d10f966cc83e488d714e4235521da43a0372a32c2dd16dd1bc63af86f0a77b098c9de4ec98bd23b22a30c2eb2e59513680f9666a88b1d8cb0453ff8eaa4ffa912c78b2449510e25b9662a86b0eb4a74497584b225d2a18c26528c950be0869442862f1d5418b4e298eaa38a2a01d59723cd4b9e4cf948a956f1d5455b50dd8bea4372914c1eb245149ee01192e68f5f1ebc93d51fd803a47f28edc01923b540be3a1902e9dc309647704bdd8eaa2f72750c7531d4146162f59184a5534aa464450bd803a42f2a00c5012cb14fa62f994c2a5f7045c97d53d18e7255d29c4c755276d4b3e1329388a0a3001c967454b8a96414298cc4d1263145ce3a59172a37f001c8df51cb8b86472a82cc76120b134263aa8d0895531d545544e1595d638529d0c7012d814e4611e9534a71f18a4b8a47ef8fde41f29adc78f27d14cf608b9580a637096c9d04eeb84163baa546c75515192cd62fa8b34a5970bcc99e529d8a1a4c6a8f9c4a523e5466e2f7919aa36f134c8db520d8ec24832080c7610201411e12b9046955b1d545564fd387da3f4a93fc1931c812c363aa8b0c8ee31d543b849bd8eaa26f2499c7551265362e18e8d8a8bcb0f5c2f2525b8bde496a8f3c59926b5248e1358922a3431ce4afb517585d651828b4c4b9286144e612d929ca253009c8d0503d8a0240f288ac32f2c2942ee3dc9402a1570414b1250a58f724e427fec5271ff93f762058fdca03f082c80f4e598d8e396283fd0d103060f1c95a40ff8dda253a06bd005051901f644688e100fa035c8d280ff0eba1baca224ff18dd61d7485d4f218bd61b1c668c61f2f161882233c5eb0d8e0fdc31040ff81fe23a206bc0d708ce1544afa446781fe119c03e87df16be39749b2963500fa119c07f87df16be39749b2951717a650ba5afc8cf11f63c0c480496d91f60a9c32f885081af25b403e80ff0b52035c5af84d90afa15ecbaf941d229e00d4047801901da402c3db8cad0d5e098415882b31c9207cc8aa8227045223a472e88e10cba1c525afc46700fa1f7c5af80ff26ca514ca00907f25952d7e5af80ff01ae25b403e84670fbe070c59b82f104ae5c4c819873f0afa17b4b838009294a00d40b2904098cf5c1c2be40d792da035c63384d90afa15ecb83975f05e2095c74694a5195a055c20c85fa98cf035c4b68b5f05e2095cb89857d0af61cfcb8384190bf604e41474b5f80fa119c07f93650fbe3f845af4ba9ac1e21ea5afc8cf113220d44568f091105035e4b6807d08ce1f7c5af84d90afa15ec5bd8ae30032453c06b8535004a42925afc0ff00fa119c3ef8b371cba22349b29445166d2b8e53587b701da0e02535c4990db125b603e84670fbe03fc0e1896d14d60c245af8aa115c622325afc3090f5a26a4b8b82570f0a0a2c146815b162b029c8204ae395c623a2535c96d08ce01f43d489a90b3a070c535816716bd29ae4b6846700fa1eb43ef80ff14d65c04583c88d19a223a2535c7ad0b3e1f7c5358b07111a2b8e72e8ae2960f0bc412b97130e7e0a345ac806695c74d946484a6ba6ca1f7ca2988f3119e22fc47d88992e2a29ac44197171fe129ae3a7913892db119c03e87a9135216743ef80ff03862c1c571896d179e319c9b293e5295a29ac8f3889094d74d9423691150ea622da4b6cae308ce01f43d489a90fbe03fc0e18b15028e058c4748e5d12da2244442881f107608d432f81a892db51344b6846d0ea629aa59bc8bf113221ac3a98b3695c72c1c2c280ff03864e945d48bcf05fa4d943c2853711d242ac57184c91e41415e329916895c7231c571916911893c862738c178852237a5d4c58501fe2ea460b94552bea4d925d4c0ff00fa119c3ef88df160e16140e182fb0f0a14dca39888d1cba5134a224b37906a21ac13a88ac960f01f44d484670f5216743ef80ff038650ec5838b371752319e0b18b5f8c42189c2f68434966f50eca2a83111542514c59b8cd11122))))) (q (q (q (ReplayFast.packedGroup 6 0x341603c94ef11ce238c3b4945907560bdc15b8bc30b5e33548058c1d09be0024b2e8cc0970f01e4a77876928b214e447088e90ed2516403c8e0924662e1c6b582670e7a32dcbd194ef0bd6511c00484831af21abc78080cd22fe16025c3cd0500f24d943b494591f460e345c3886b110621441248e02970f0e345c394b29c134d547044d058ed251642f58d050e7a099413397a70ed25164682826704ca1cf45c385eb2a5a00242d784831af2160c8c8c0cd1e0134163b4945900f253bc6828e09246635ac1d783ad2322510401485af2f4946463b4945900f234145c397a89a0b17ac0f5815926aa464468257a980f253bc3b494592a5a16bc70492331ad60ebc1d680292f4b12044cf97a49c13267c704552d8dd634469b287ba970f5e8c3b4945900f23e8c2f5878911063444428817b2f5217ac5c381eb26aa48cc6b58341019a3c04a96801ea6ab1b249aa4b878f1221ac7d1888310a20b14397936529de46d47049233170e35aa688c76928b21e242f58d112f531cf413282672f4f00242418d791e0203342c185af2881344634085eb00f21da4a2c97a703d605646828d1123233c049199190af4f1da4a2c80790f1253bc8da8e09246635ac1d783ad00521204a2085af2f4b15ec2c180cd0b595e8e03c94ef11cd35e62418baf1af21a927d1c5eb0756097c17b908b1ce60adc0048cc11f460d94780407980f2230a9cbc165272d5e8647588a3108e23b4157c65f055d5e761e090d098a7194ca9c407980f2314c789cf1311bd5e5e3cf88e69e27238478988e282b7000c2cf89a902b62b2abcac28906815cde44d88b5117e22e4854883eae5b1d3c46f56a59142237c47190a91089317662e88e09d573aac47956819cba1f0aa3cc0d50e723034a3c8582aaff1eec3c488e6a4df0efc0448a3480f3314c3b4945900f249bcabf972cab175dac014557f8fb246a2937cc530ed2516403c926f0e7217dc2fc8cef2e915236695816b040e41aa677c36d19de5a040044cef935229dc3668ceea4df1da4a2c807918a649bcba481eb000609641b68cb526360d040668967159654b4ac5526f8ed251649378078a8f311ec81a49378dbe2cec49b536389be120c5cd94792bd652348a1526f84b21cfc845926e9eb71724b744c5398a61da4a2c807912ae5a947ad93632f2a55fc32886812e6e5e5c9cf557f8bde17b439c876928b201e44ab900b2f3a0c24abf801d1fae38b44d684b5090d5e76993878500a6155abcac76928b201e462996a512ae059447088a112a6239c42297971f094d8e7ad876928b201e462996a512ae09647cc873f09c2267c0af93630ca2254ca22d3cd28894d4600d9350aa0f2d4442253638c42188c251936326a3006436d4f5b8ed2516403c8c532d4a096417883c1220628d49a885ed0bde402cad980d5217a3d6c1a1535180f21da4a2c8c5305e2440c0b982591f323074739950709be4d4481985c70ca24a0c3709445a88a2382b52c9570a7157fe2f5825902be1fd2abfc259180603546ca8975050a00fa629cc5311d2397447088e30bc657fa629c0790ed2516412c8c53298949ce1848c9e9c1317ac364847b2bd6454c5cd948d08e2160c06a8e089f331a0418391ec993f096481a9037051a059c02e801e98a717ac12c815f03d6341436586c924e5255e12c8c8906da5e4c49c895718a61ea42ce859f13523e64565903709c203548358779147e076cabf862698a70db453b8a2b0da21b4c0669273147e3b840f283d3022e0094623495792720db412c82f118a640cc1458f991456033477049398bd61b1c7cc88118c4a06dc31045bd8ae20cfa03cc8c311c2255c3b4945900f216f442f86eb11d2239c4949797224916f6bc986e10bfa1b8c375938f2c1217ac35286a729ba078c0f589b08a7317ac235893b0b8e1bfcb7e84810f9e2754356899f2d4911ae70b8f972f29111677181ee86ab097c15b4079914201e442f414b8e662a7a03cc65d11661d4cbce8763099223a403c884505ae112429c88110856111423586310b7a1ccc0bc814b06a901e647489390ec613243b49459089214e464f84450c6201bc03c81732ece21da49cc763089624e2bcec85f0ed251644ab97932f3a239abcfc06f193d5e763b4945912ae5e4c494892f2f2f1abc359979711c55e6e2e483c50fa55e661248876af2f17ac70b8d012f0d5e56bc18028af271f64bc8c5df20af4f3c4d2495791be23844ab905711d15d9e12f8b3e80f309241cb82c300f1255ebb3876928b21f64b36969128f65d9c3b494590fb259b4b4889569e271b8c789495791c2254c3298956af1b3d54422566dacda1ec2bb3c85f2ece239abc3c0292f0b0f14bc15767aece237ab96d71312765e0c0148e17ae5a099c06a8e16af07034c344976aaecf1da4bb39458aed7008c2e497452dd15d9e450892912b55d162418ad0ae5b1c040f493a10bee5c5624186acae27171c7cb84810dfe27544cf945d0b063f5c59d970d866e1aa2b85c68900115c067eb8b3aadc7099c66f8ee3227a00fa89dc25f057244ec15f56d785720afc17d8196ad971efc3dd838d0dc2416a845c5f721154ab601180d30afa160c24b8d0f1fae16b41a080f923024ab4243800703dd4ab624192acab9f573c46256c78d023b7ab62c78f0f2a241ab60cec711455a860b290332cb1599e36383f708ce) (ReplayFast.packedGroup 6 0x217a69ec1ef067d0aae12f80790556154403487e31af2136485885ed0bde002406a808d007e317482082f120b203e40364c5d85f6329a597c58322be15f2155c0692e920aaca1d8d7900d21f8c4748b2f00f21dfc1c284d90a5a14bc9b6911d1fae160c06680d51d76007c8058a9d094a1cfc13289b0855701a403c82ab2e912dc669e88f28557547485840699af201e426c80692a320aac4748b7118ba23843ae8b2f1fd12dc66bc806900f21364a8c82ab0b522dc4b9b88df0e9e211447184291db53fa603c855109b25464baf859d0b3e26a48a589a500ce10fc7f4514b988a3974930914b11c14986475865d29853fa62a8800f29ea14d4048802302260cfc8b890bd1986201c0cd8fe896e3136460e82fb227e4984b448b70a4c3148c20a92612ecd2dc617d913f09b2307412f8551001e14d4047802912ae11cc20c89a50012060c0a192b506821ddc2b88c8092af15ec25f859d09890aae6bc806900f213644ab82ab16e216bc2e280910a6210fca1d8c45178623ec479938f22952dc626c852f29e23aec04885830afa00948af42ab92ae01a46bc80792c160aac5b888fb115a582447956af91ea21949cdcb7910952dc672e85af0d0e1e1417893f916e2238a155c4d9183a4e6c20a800902861364297825f0d0e4db43bf87850f5a0aac19d560b80f235e417d87850ca244fcb44960b11d144fe12f83bd227d582e9cd843f11c61c2447054c3ad5e23aa4abcd7900d201e426c8957179e530ab04c85112024e3c55855d585860b2c41b4d3d9a7a21aa9c3c853270e21f2a61d43b0d0e23a43c282c10612228443b8b2f072e14bc0378b172db60a7a4abcd7900d201e44748dd328763cac2d484d912ae530c20a8b2f0a5954b63db84a71349530e39d88e9287617ec0a18b2f29852c5e1618b16a9871364296852f26da116404287ad004e0f4c19d495780f20c445508dd31e56136439f8957165f16bc5e1495789b20994004852d0a5e4db4208844f010a00a42ce89a929861ea42c18237066a582a034cb2f00d217bc2f6873b12ae35e403c8551001241642ce859f13522ba44d28a2b0bbe41ac3bb81fb0c4d416606a84d9135a38b42e08521090e00fc00d806ca057167c4d48ae9145633de0b18626965f01a42f785ed0e76255c6bc80790012035459785af0b8217140148cf7287636165e188e899ef035426c8bcf011a0ef401f833d01ee01b25e1d68129a25a045e19682965f1364296852f165e0f36259858280d335e403c84d9183a50ec03488b7113622fc45c95d510e20a8e1cb8c0680d301e426c873f04ce09941238c1d12ae35e4a9682a30aa201a467b85c5025a2684b4483cd1456167c81543cd8b5e50ec1e689710eee26a42b586211316051c1c6905899ef1364baf859d2986177c3bb8e1f22ba10d42c1840929e90a8ea96807909b23074a1d873f04ce099412389571af25e642d785c12d1233dc2cf89a90ad628ac4c58d85071a085c151814720b35a04435885128ca20d26c2c0791af254b44ab84d9183a1cfc13282672f3216bc2e097a519ef136439f826704ca002460e943b12ae17f44b88a2b019a16046218e1f0ca2361447d888310a233dcb044d859cba361482c88a5107a386445357a5aa5a004403c84d90e7e099c1328957183a5e64b4485af048e35e42ce859f1352530c2b5806b1e0a076c19f934301720e34160806f28765a0414d888292e325c43db97a388ee2692bccc4d9001214b429794f1081210440428e1f0af6160c2ce859f2986331409585df0ef24d0aa96c07909b21cfc1338c1d12ae1a04a96855100d22684b2e975f0b8a04b4b488a2b20570dc481556918c3e1edc21789a4acbb167c4d48a2b19d954b634084d90e7e099c1328c1d199e1dfc004831100d253c42e2812d012214c4204861f14561eac3d4902aa9e31364296852f082252fe75d8582a8e7081c0b85441841205c29b6c4d90a5a44742bd5369a8e623ca9aac21903a14366105838a926f082c49b4ac3810e2b0a701c4a3087935e66bc80791c065d225e7c25f179e0bf45c485c125c1380e70191910e7625dc06a917f14620d0486c8c0c9c07380c8c8d6912cd945fe3d689a508f638b2701c4d91c061cfa7d1c25f21620bec84585f900121c1c06a808d077e28c4789ca590575380e26c826504ce00242418e0312ce1ea47744e039f3653c45d74dd38aa213645e780872162170483885309af301e42f590b12876238449488a111d258a443b4b9b8bd62e6c8c885808b7b16f4aa74d6b81e604a2682c407075e3f3a03cc0791185314e1c694b2970f176c6294b2187621f741b3911b0b3a124624787ae80f301e42488f1280f301e43b49459234a2c841d8846a9643124403c91a52e91124603c8b8706061da4a2c825906c20a3468c816719362c843ee9501076212440578dd2964301e45c383030ed2516412c8361051a34640b3815f1ad652fc03c94ef0ed251645c38c9b1a32057c0b3830304b20d841468d6b11ce1d2c47088e911c6211468291e9164135ae1b082591c1235ac00f8909075e0eb407c8029134f12044d34b8791c21da4a2c80791af22e1c3ee936907621f443e985c7130a380ca77944710be24a4bcc936c9c070bdc8814d7991c222cc03c94ef170e4e0c9b294470ed2516442f88e911c635e443b825f1a0935e62f184c916d9)) (q (ReplayFast.packedGroup 6 0x4b9c7eb87770482074c0a388df0cae27aa831c5c30fb225cc8c887d32f360f0489589db096e521a682c0790b52170c03e84d92f265e64682975f1fae418c84a915f22ce562a8afc0790b52170c03e97932ebe3f5c84a8e0903de457c80592611a1e41aa8b3c4d915223e5c19a8a30a177170c26c95451fe214bc22796aca12b5e4c2e183c31c2e3354704900b22bd418e03c85a90b8601f468284d92f325e4c3408dbf1fe2003c84a9063004e066c95a877b2d6612dc25d9486a0c7170c01483c319621f4c4c2821920c54256bcc80252ed65e02682c4d92f325e4c2e183c1183a3354a3e45a99a0a01e42d4807d0b8a01a426c90bb2e921f7c56c8e371b9e369c84a91671352407c1028407061a0e928b3c7b506f229acac050958fbe17142e089fd140a148484a8686a17716a4682807d0b5e01a4a77916700d253bc03c85a900fa17142e084d905ee42ec76494af28c246362f68bc4a1770bdc6678521212b3d0c0144d0580d2469468297489a87218c8c6886a9a0b01e426c85eb0e7e341403491a50b5201f42d78d4321760c0c6ba825d212a0e14b9f8f010c320dd414980f92c31425603c80690b5201f42d791a51a0a13642f5873f1a8642ec84a825d1aea0c0c2e087850a3e00242418d2722a610bc30e89e3052640f4ad2509586062a841c290952e7d42eea1d923f21764f2a6a1c069234a17ac2d4807d00f20c3466786810aa2003c12594472d1208ec0e8821b04461a9c35793632986350c44654c39ae61e829b1d43b11f2241caec90bb2afa1ef2682c069234a01e42d4807d0b8a170417b8d0500520ecc3838e010012422c2fb848326c65c0421d94578036006436f4d0580d20bdc03c85a900fa17142e084d90bd61cfc73982611a0a0e1401480090766120c693852b28ad3416682807909b217ac39f826100d253cc17b85a900fa1e1470f852129ba5a241d99457857a086c722c2230d59341603c806905ee16a403e8ccf0a423d0cb444b9b87e256122d4c5a91c8a2e6c68285af22cd50ae44182492101459e9c1969e9a0b391403c85a92ebe3f5c5cd8d0500d21364ba497991c12457c2f6800901aa33542c183ad092e07bc919906aa2bf1364bcc873f04b205a431083851361382625286da97373914ba480790b52391426c97991c122a44133915f0b8a170403494d700f216a472284d92f323824548826722be17142e08069246600a40f48009067e120c2b58b9aa2bf01e426c915f2ebd39162d4807900d21f7c6e78d050f5e0ebc26c94ef234a546404883ad22ce10fc722516780d23414a7894ef0b524694a1d88e91cba530c8b388e09a0b01e40348d050b5250eca1585af28ae586abd3c2c716dd515e03c80691a0a5d2403c84d91cda01a418685a9199e1a042a88e09001e48ccb2c8163003e0334b4483ad03d20cfaa15c07900d234142d4942b2e9201e4186975f1a0a13646788ccf0d025e642a8800f28ae0eb41f5819b03a1515e03c84d92f323f5c66a944d0122507429a858300120334ba184090b5a129430f544d804a008c069800915a207bc24b8dbca85701e40348d0509b239b4a15807909b2450c2d480692ebe5c04a26800923a603541d783ad146200a2a26d74328ad50ae03c84d91cda01a468285a91522099cbaf8e0922bf16b40668e690b05341618687df15b20d9c88d8dcf1352513411e8d04999b0d1466645a980d20eac2d487af05ee01e438384d9183a402cba447af8fbe1ebc88d45a980f201a417b8a3d011e0eac383825f171213648af913f21a200a4004847d089e160c2bd80cd285616b424e84a1097e349c2d44f13810e0bf47898b88af4b1d7450f57998bde4442ac2d58506815e560bd8a9eae87106420a9486a4c317bc930900aadb72a6c41c4bcf89b2096439f8bcf05e23b2487e8139001217b47468d2b2e0e5e52b66c86f104220f445188571ec709247b1560b917a20cc43488f11406213ab04ca9b10ed547660888a6a913023c0144ccda6e63564666548789b253d42c14e6d84ca39b27b2c87910563d9443053f9a2be0bec12f84d92ece14d4a0e82b90306160c1df8a5901aa52229f0c8eb290e23e28afc2fb227e5a227f8c4d90a5a14bc88e94be9ecb09247b24f8986122a82750c88d116622844148ea110bd36fe1888aa09af3226c41182cd10e1092e34083072d4101a6125943b00d201f42d7888d1b7e23a259bc3911fe10aae46f89bb11c5092e59b824b00d201f403c8d790aa21484ba482ab04ae0bc4ba14d79966e092c3f1806914aa0aaa59bc24b0fc63174ba44a11942227d2155c8e91166217c3a982aa9423296451a424b80d2092ca29807d0b5e28444744a6f88321602508c8e10eba39d2155c88d1f122382125c06900f213641558a112e321a1c12582fd1541092e5378899117e21ac125908094df4e949fc8c3a942301e4034807d0b8a170417d8a110a424f8415d82bd0e76098413183d1043a0894b8a8008942301e4034807d0b8216bc26c9689030e35e45378d7504ae284484592d294df2cdc4708e2114dd35e604391ff0a620874112911d20e21ab2155c07d0b821364a7985eb0d8e3c846569153070a09842b486251362081c61b40699af201a49c188e92e920aaca1d915ea9e3197433b8848a4c301e426c96cd2ebd457e72e914b9142416655588769fd3228447388e3244a) (q (ReplayFast.packedGroup 6 0x2dde430824910f12dc691681851982064457283450f561e041608b71117e21ac480885111e610a45bb4b71991a321435797c70bc238fc46f97cb1db2212a24fc9ad001224e403c896f093e0db4a68449f9d9a00944d680791e2226840048d8901322dc44b780111272127c31d84b70afe0334662812b2f9a5ee43da57cd86de0cc485a449f9d9a00944d680791e2226840048d89013232345b8896f002224e43278cc1068a26941b88473025601ac25f849f0f621ddc05c94e111423574be596af917e5abc43557cb8dca5f1a6c4c191166a321c15b84b71b112dc603c89ad1d9a00244b78011127210e47888025245a5cfc3238b33198215fc37084b1191a02641a2836d06e254b4662812b0f562d6c1608b712f8f228446f9387072e1cbc3de4f11935a1bec83e96be9d9b01e47668cd51d7224e47668f112e0216149b997c72f93502cbacd75917ed5f1e03c97c59a0a51467a08028a20f192c32382230e193c4678884570822137c2bd4f1189863b3449c97c50daa33543f180790af2137ca5a8c1d0e7e15f400c82591e22034c9a78cc50052468400891bf2f5e441c5ad51a18cfe0624325457980f2268400484390e7e59ec386945128c2468406685790676129c55757c599aa01e468297c3a0fa5f0296fd2df1e895f0622b8f450dfa00a2766c0791d9a5efe2f897bb0b3a5ef65dc8eb8af7701e44d68eb8af731ddc05c97aeaf6f26a4a0785bd083615c44c597a18e1a51a2766cecd0b7a24e4bd0859d134a5344bdac85f2f075e0c47157b38dca22e2b49ce5b11d159f6324818f027659f2766c0791d9a26b4bd0893909865a4c39e84df08ae10e4004967b0e1a5144a3091a10af254b465a9440acf7193c7a2813b2cf55a4e00889ad00f2307439f8c810afa5a4c12c8777019a4d3c3bc806b017a5ebaa70c8a71aba5382bd8c6e521015ebe6ad96cd1aba538442f9783908a3d5446f45bd8b3a26944d4859f12ce078c2de56938e7e15ec2be978313413b36bd7873d1d9a1b3423d87b72d2615fabd7c73f131a25fcbd6c6cf0f6d344e17d8d12af4301e4bd085f11d722ee42ce89acaf4301e449c97a11843161446f88b31bc6308446157ab91be1ac447157a992ce2ebabd0c67f135a42c426f857b0afa5e0e20880d3290f192c4c28646a163115c4b78008927301e42f4867b1272136485897990e7e099c00492ef0c96191ca4391bf031212dc241870c927301e433d85e912721f8cbc18027245a5cfc03c867b0f0227ec2ab9545061255946ed8d0f209d5e0e49c87e319aa5e0603c867b0f0227ec2f48557061255946ed9691000e137c70f873f085e5d7ab48c5e908ae5d0c4ee493980f219ec2f48939245a5cfc01385e92e165a44aa2573f896e12cc32356918b3a26a44d2940f183a413aaa2c9ad0af6137cb978102a45b192425d864a96af5514916861e927301e433d85e92e7e5e04b48893916ad5e0603c867b0bd216744d4940f183a1cfc7d1975f886a520c8df56918bd226b43f880cd1456188430f969129065d0eb97864a8fe315fc62384950fe12d5e3638e5916ae187ab9fc0790cf65c2e2f490512cba26b400494b50da65a4264ac6b919295b062c180d5066a402c39f56af91e621445018834ad3f00a489fc2fb227d586e45688f312b6241a5dec2491779459e8b388329227096481a89130db5586648388f11156213c85488feab9f11dc253515fa2be08caae6d58520d64662690c023004e267c0ac8d20a25b23e4478912d10d156065a888489b33218c6cc88f4aabf4d4486c4a7584ce29d2aa2c6231c3e3454aa24ad59fb6074a304cad50c115386a7088ecaa8b099419d54f3a06a0cac80f84990afd534612c8b990676033406a8d2b1595182630488eaa68f22fc9a388f2a95f08240b75451a8c251442be41c78046009c10f898506860cec0e680cd038d4fe6467888327f221aaa3ec0071c3d51864d681e503b652d4004465784be307483185ed01aa195c716541d861a5732397c72f0f2222e48ef8864a7f3351c41a4657890e3b8c32b49919f46264430f5261803a12644d8523fab9e231a55cc2491571459e4168ec71055457ea6883972d8142eeb6088a4a0c75e64a3e8c1c9f47188c104861e9ba739745554d0594ae034c66a970a94af008c012974492d70c44667465780360e2a03ed40b2f4101e603c85a90b8601f478a80790b52170c03e84d91a0a418c4b58bcf0cae5c4ca8c8dd314ae09647c4873f01225d0c504941d001212ec2c1813919620cacb83829094af01e42d485c300fa25ac83186572ebe3414b8988df2816161452b4dd39a0a01e42d485c300fa418c32b971311be25ac26c951928162f3cbaf85851ba655147f890bb14ae447422783091ac2160c195963c9ba715443bb80912d6612ec5044a5794ae2fe4452886311f2557c47a4a57913622e445e955f10b1195e03c85a90b8601f48318bcf12d65d7c68280290786385c6588c4510ee237c370821f11c23f943b286570b5a125c52b9486979f00944d783c52f065c0a4b5c0790b52170c03e90631a0a136412f8c1d1ba63e8c5e7960b212a457cb89940b11be217c450896b2d5d457e2e183c10fa64a0c4c2907122061decaa25095804a4ab27d1c0790b52170c03e8dd3001e418c1e08cd50fa634149b982fb27f23e8c868913f011e00a4a0588e129ce) (ReplayFast.packedGroup 6 0x13ac26494fe8adb2664109838d00f22ee42b68725075648a426c856f255a19ec94952ad80f215bc26c922d0266040c949cc8d1bc22fda2b7c4810add48a65dc826513a601e26f0cf6d11c5377ea059383288e5e5a392c56d177226640138025042601e41e98191212a48b433f867b0ade5a945fb456f8df627522b6cbb904ca1cfc2b689390ade3fca2b6c213177201e4132873f0ada32b44cc8027004a0e341e98191245a194433f867b212a474419b832b0ade05143da87b70ef21abc10481710e4a5cdc72d890111e610a42ee933a8e4b23a491487251bc254e46ef5229ae6e237c3de872b2a7147467f9857ea12b12dc2598b349fe709942ce89a9134a38fe0ef83409773084c5dc89989b03114420d4bb9933e362439f8d810011266603c89990e7217c49fa97bb01aa2cc6b6e8bb89333084c8c0899900f238fc33d867f04264254132800700063fcc7668bf711ce2cc426c84571e8a193c069813b199a0d02598c265000e01e45ef91d12cd605c400e8fd716613fce03c8e3f0cf619fc84a8265000e000c4cc821303d63fcc26c97c101a60d04914863b028a081c0b894f325253fce132807917be4744014966b28823d0271fc213212a0994003899900f2495c1d791d109b23fcc03c925701a60ebc9708265071a07ac1a08e3f27d6407c3554e3f80f21364646800708f640d495692290dc2115c32581731c7e1ef43c4888111563fec43452ad800e000cb4851d197be4ab284ac213212a46061d794d6a12b267c109946700f22f7c109909523023b344cc85830afa125c7eb8d0f090e16ec2088f112f4146064cf80790cf62664109918101aa0cdc004907d2e0225e28c0c0790cf6266410985830afa125c24197010b5a4ff407c9181001142564cc821300f2495c8e89107133e034c5ef90950b0610444d051d181a6295c00484e123a1495ea438a5913b619228e8cbdf0afa160c6878497090616b400480f904ce3416ac29180933301e4bdf8213071a01e46c48d05000e099497089d3195a32342b68ecd133219fc33d801108ae3d1432783af01a6044c084813b06820d141b8836d134a01ac2ce857f13721ddc05c94e111423574be593f89333084c03c8d0504ca274c2b68ecd0c9229641d780d313313b36112870c933301e41098d0504ca32b44e9856d25c232341c6817302760d041b689991c7f22b44358ffb110526666468f6d1c7e21f22b6c26523a215b40f587b713320d02682cd8913123624682873f183a0cd42be85830b3e3b3400484112f420894788c2210c9d3b36bd480089b131384b3a4d058012137c39f84ad066a167c2c197a90822441a618d3731bc62c9c46f4bf3812a04bc08c44ad8af615f406994870822002224fcd0f067d084e03c849f12ae33549fa84ad09b22fcc01284550a5a14d42a8821297e701e425684d926f601e424f8957095a33549fa8c311a0a13648a18bf31d9a15f2682c4d919aa01e4be297010af641f434996be986313644ab8cd50cf65e6476692ef0afa3c4488344ad80f2127c4ab8cd527ea12b468292571b12503c132943918620cf2a1cd29f17ed503e9fa8079133e00248a1895588a2255292bc0271fae19ec91692571c12188430f8133094207bca1c52578df6416c92b8df2a7eb3ae403c4ff388ae441a682cd0500f2127c4ab8cd5095a336e7eb8e0919b6502c9b985852eb1336e33d86210c3e441c20484a1134200249198cda9a0b12b403c849f12ae3414788970128a13c464ab97c50d923c049fa80cd1fca1cf434d858292af1ebc2bcc7df145112b624f8079135a5eec2bc8f1116e200244ab8ff30afe033449c86d513422fdc21c929f19820cec0ef801f094e12c4256864ea53f33344734ff3804e12dcb9f847309662cd433f9233209e193a4abc0790cf648b4b9f95448af3127c49c8ff3253e1b544ab84df135a130c22b8578a53f01e44ab84df135a444633d96909fe7255c24f8939135a341426f97c100f1255e24f89ad00f215ec2be80d312ae00a4b2a9461127252d42088363220e468419d867b296e1b54b5549578afa034c4d697c300f124e63ef911a893f01e449c849f09b24a7c4ab8cd52e02450c75c911119fe3fca888c079093e13644ab8cd51d7224e48a1929f2e025f147f9d11117e73f5c00492ef0836125c2d68fe5275a07ba4abc079093e4a7c26c89390b3a26947f984550a6a2fcc75c89569fe716747f985f12f793fce4d4859d09b216f460e8cad177209944d08ecd25de3fccbdb9106a53f13644d6857d1d723b3639f8c1d04ca4bbca7a449f80f2127c39d85f30bea002406a8cd5135a3b8c4d44e3f90ca229cb418ffa893f3b3449c8079093e16146c4895726e65f224abc079004e00942ce89a9087a503c39f826504ce2684b88845122aa255a6c4ccff0b7a5c0224fcecd127201e44d68f1116e2002421c849f0daa3624a68929f0966129c81a8e3ea9a32fdc473807912de3334a684d89927201e47668f1117ee239c36a8b71087226b400489a11b124a7c25984a70afe033400f81df199a0cea6c4cbf711ce502c9c180791b1232348a591250bc13b6655588a096e3009c01284df22aa15ea24fc0791d9a3c444d689391342002421c849f253e12cca96857f16e20db471fd31b29a12dc60128c85025633145b8867f0c7a0044be687b50eee1de406083552f5d)))) (q (q (ReplayFast.packedGroup 6 0x21c26c4d1d31b1222b48ad886a9bf70d1403c850f0bd23ae431a867f0be21ce410985af25260db44d2836f1d463be4716838d13725cdc3bb853101023fccb9b8dfb0f863c442f04ef980f2143c2f48eb901aa1cec77186350cfe17c42f98739042616bc7518e2d090e29ac4cc966d0eee14c40408ef9117e3fcea15886a9df337ec77c85e12f663c4647197b104924e1a77cc8a1270e0a8e15188e29d4726a46874e4f87a611125dcc9b91c591cbe03c850f0bd217c42fa85f30e761ce410985af177212e400480290bae0354295851f2b0a00fc3c28345050a03dc160806d1e260c443978d898e52474c45f8ea310d51cbe474872f2d512ee603c850f0bd217c42fa85f30e761ce41098ce9004e170425e80090c9a0354a6d84450b0a0f4c0c582a9291a1e043f187ad177133a66748a591d9a1932674cce900521934004821b14e933a69a6821f14ea0022666cf1f105124de011800904ce1112287c213126e034c08b8ccd0d12267c1098937022e034c666868900f2143c4ab8ce90cf61cfc13394d099d3084c2878937183a045c0698ccd0d12258c08581150b8a01e46c48a9104ce00242418e5f1c9e1024311861f1c3e3c0480f830d1fca0ff434a8ce89c9f255c32591bf08360c342178ccf246616b42ab83fd01f206cc05b4d89842624dc2e2850f183a32346668079022e255c06989630216045401285af1df2115c2088e5f0b0a3f5c59d86a50dc236247274ef9842624dc2e28de30a1e3074646811701a63334344807912ae258ca2381150b5e191c37088b31df200241338a75007e1a840208e5f0b0a3c448b68b39119d3c4659c88cc9df3120ca5b841a9c9f00446f1944711d245b445e88cd2c162ce418790929b133f0c66dcc8d2afe23a2666c213126e045c06985c50046143c03c8cdb088a1cf46664cdb804a001c22b92ac999b01e42878213126e045c4ab810b0046333433d94391e7a4eec0fc81ee999b084c49b80790046045c06984451342099c2878957004a441c2088cdb1cbd24de1098079199a24dc26f84e109b200242b785d6926f143c66691a5042601e46c4867b126e393c2b780289c9f01e4109850f199a46946c4867b126e00a48d2867b126e19fcb378c1d032936264b8948729e6175a666c50f042601e4666895712720eac1d6856b00524d347f984b928d225c2666c21300f2362433d8ccd0e7a137c27084d90aea0024a9c966f027650e41a04ccd80f24dec03c8d890cf61b540db867f0a1e084c5fb88e71c9e268400480d51df217040148ccd2b093be65fb85d71aee4a7cb3792d50329393e00289550052393c97785d69c9f0eb49d6841b0aee11dc6de4d89842601e44b8802924ae4fd46c4873d1df1362603c937b00f2084c4b8925700524fd453a9450931311044834971897212f4323450f842601e48468d890a1e001c13289d3195a15d4a9c8023022e1a2438684572cf5143e6c4898900f23c446c4908d042616bc60e897100461714069811700123234727870d0a1e51a433d84111bc6397c2c293d1268d393e2de8a448a1f3c4460e8213211a25c42e28c8d00f216bc883843f1bc64f444678e4f0a1d4f46b54879111c525c603c82131b12514400480290bae4bbc9e893ad12e2262c19f89a929ae26924b8c0791b1215ac2bb8971083631662518c58a9af11dc2c04f11a11a084c03c8f110e7a137c26c857529ae54e4011811706861a2409d870d1e2d54e601481e50686089422b8da0a9af267c788c07926f63c428e9c7612ca53c4603c8bdf211a084c8e9867b1e2224dc01480d329ae534600484831cbe5c0435281b70c72349a788c07923a619ec33f8bdf288e084c2d7938328161b540db88e71e22171493d94d09e2301e484682130bae00a478894f388a655ea788c079211a084c9d68f1114ea002420d8577197a0cfa49bcf410dfa07a43568577090624dcae654d1a706511c6469619284e50f4a68886b10ca215c8548836a9a358649c1940b125e5aa44564f119d9a3c428e9d08d042601e43f191d30e7e099ca2885c52f0151462eb92ef290d474e846821300f25144a6885d7290e495c8e992eea9a351445ef821301a6045ca6b80090906397c687833d04be1f8c3bf85370b8a16bc64688b329a210fc70788c2a9af045408b96e2a9a3120c69394b7aa2a397aa33c7a30d7250f2a28d08d042601e48839451004635dc9fa925714ea4bbaa28d383211a084c2d780290b8a49ec8c1d18311d111162228342a883086410a8648a81f26ec47953f58436087c324508d842601e4013966f097212f4323867f211a1cfc60e90e0a11b009c012873d133e15d40c8908ca6d307bc8355293a6e6502c94952ad84ca001c0018023075e1c34b3d5293a7061e84b0c4e3b9c7623ca686c009090634e2598c0d5166226b2623cd0f188e266600d8d0c8adb228443b8ffb10bd084e03c8999004e15b439c85f30bea17c400480d5135a160c24b821324533f5c2d681ef01f641aa109c9990ada1ce403c85f50be6002406a8583096612dc2f489ad092e16142f8873b004e0094109838d135226948358cdd03f6331cb3683d3258e2ee433f86370ef2378c8dd82bb00fe4da4914875f29fd48a66f187252e6e48a42f08e3b009a208441790a9103148a660388e29773193415a82a9031600fc1458785008214dc392d3a52e6e) (ReplayFast.packedGroup 6 0x4dbc540959a88bf117c267873b0bb2161c80990db0fba00a41dc912f23761f4c3e8921516b2170c4c2821914ea45bca24939f2b4625dc51088e127c61d341a78bc98f421acca888b2191923bbc4254977ab464e7ca2484d3070a2f247e8805b02521014201877d068a140c2c295a917224f8a22fd0130fba134c22f85c71e2a456a22fc977099e161c80990db0fba00a41dc91bb0fa6170c22f80090bde1a1c590445f899e1f7486d901312ee00a41dc87d30b86117c3e882192376161c2f690931643288486b45878fba2c842c3497792ee133e80987dd09a61cfc267800304ca44c401485c722b71f3c25b9156a2631f7480984cf2262134c39f82650abe04dc12d800321b60ee43e987d12376170c10c915b17921dfc86b86210c464d44adc84fb0875456e7e88064a26344bc01485c72261133e269873f20261f74267803b22b64a4c2e38f0d0f9e165c71a529389a61f7480984cf0e7e00ec8ad82670abe00c46a4800521b600a459783b90b861f448dd821917921dfc86b8e1f09f64ce25e4c4d317920e14914c6d5036d2f2628485071f9e2f228add12f005228be2e38a2e899f404c26984cf0b8e002423e8f1522ad133e80990db0fba133cae3915aa3a73bbc224873118fd133e80987dd2e660edc17b85c30fa235bc267515ba026436c8ad802923770c343ee83b9283a08ec3e9840501e6369a8adc4d30e7e404c86d87dd00520ee400487d30fa2170c10c845d212628841348b2121ae10c470f50d7a8f6502c8ad90d71091456e8ad8b7927c5456e47a8f5510c5424e26986871bce0e142b485090a063f443be9306a0271f742e490128d871bf4361508d8df65be27dbc457290d3d964ee8e1f02d2007421a4c9783160bec8908c969df3221441d8893213e225a6fdd73f0822521a62cc07918b206da6bed2a71a5d34f626f848322ad33a6443888f112610a46be4c478e964212618c6af0c3e502a397c6fd0d59127e2c1857b01de1fe2081c0790a1e040c01285c9078a034cbcd8f15265a1f6466a849f000e17d413289d3067a0d0c26384d9068a311c09a813b06d642cc5f9830908ae0a3c32580410cf630c445c88bd088222d224fc0d3078a172401180251eb6111426f82590afa311c7eb8d3c8207143c03c849f0206097c1e08ef919d2001406a8dfb14ea0cf42e3921500521f6494c8e1705e21cba77cc3c10bea064494a91030c921de43e84ce98a1e127c08183c104be01e46748ef90b8e00a494c8779247933a624f81030a1e01e467485c700521c1400481931bbf17cc324449f8a1e01e43ee83b11e2a48f44cd41038a1e01e408185c30b8e127c33d8f111bbe099c06a80292b0a0f0c70b923d068a1f6446f88e70882238a788c0070052115c3828da09bbf143c08185c3013201e424f867f002219ec2e380290786385c4cf8009247a17cc3ec87770ef22f7c9ed8d89ac165384459937319a626eca1e449f8a1e040c2e385c300f215bc24f800500521c141e18c0f94ea086c476c4570c9915be2fa8265005224ec382967c893f143c08185c700f2127c3ec8029078648f224fc50f0206170c04c85c700f200a438283c3133e00246b287d10be6104432493f517be0624008849f0ade303a24fc49f0b0115be0668cc51b123c146ef41038a1e01e46878dfb0206194433f867b00223be42fa826500521c0c52d856f12e61f5c3bb87790e7e4dcca0584d901323d947888ff3017e31bc09a8341068a3edc4738cd311d93ede7db88b29fe7574c0954fb784ca31bc0a38b629e23502c00893db1e213d96a058011019a0cac09580bf2e0e0a34788d60b29c23c4445a8f6511453c464dd889b107e3edc42c4ef980f219ec6fd8eb91bf601e42878d0f0052143c03c8703133e00244aa8973228537ee03c850f1a1e000c27080d5135a00a42c18703090211cc4b992289a1f0f0c8ca410380f233a42fa850f00521c0c916973f0fae04cc68781032d81343e674802900f217d428787030fae48b409d813312e615bcb9f82651a1e37ec2bf83410b0a0d14a0593730f4f1e9c4734dfb819a0cac5654d0f99d200a403c85f50a1e1c0c3238455013248b40c28011027625ccb9f8a5b04ca303c68780cd198a36240958ddf8ef602da687c57f1a1e0d026c4c0cd198a04ac05c4c0f8aae303a674c50f00f23ae45cdc0090e4a495c8ca80288e4b1c0c22886468a1f01e4109850f0be617d42f8872501a6045c49b472f9332343ca75472580f2143c2f885f50be61cec392872f07560bdc887800901aa1112397c72500f2143c2f485f10e76084c39785c11d72035401483ad2b0a255ca1c472f80f21cbc33f87250a1e17a42f885f50be6084c6bb800929b652342c28d191bbe2b641b38cdd20d51cbe39280790a1e17c42fa85f30e76084c39785c119d2002428f8e4101aa1dfc5cd87848e5f1c9403c850f0be217d42f9873b0426175c6bb8009097212f406a94db0c9a11140ca830d14523e741f38fd726d11c9603c850f04261cbc31b8eb91b121c942e093ef23391c9603c850f0e5e3ae46c482131aee536c287873b00f217c42f48eb90bea084c6bb85850cfe18dc8dd8ddf13520dbc8358cdd2cda1de415d807f2e6e378c4e487249b1301e4397850f0bd23ae406a867f0be217d439d85d90426393c0138d772b0a0d146fd8d8906da2fdc47387612652)) (q (ReplayFast.packedGroup 6 0x25dcb989146a37719ac7e5516f8ca63f2a8adc4d329da482cb45514788be448e3fe88a0a1af001400382691ae13fbe3eb81c31d223e5c25b858316f6455a748c029130a4d52588d485079629648914977838e1f6422f85c70b921f1c4bb8553125a239c1398857110a134c58885850a061414a9e840b00aa017ca008ca51d22002277cc1dd046e089a139c92d0aa623844468ecf10be09cc4b595349d233c04ad8499b80aa141a496c55309a6412c03083092bce154c184892d036e1e124bbc45f1142170c3fec8c30f9b21dcbba888c8f4b003c12541c7838e1e943fe87cd226a0bec3c089b503851ff68a381c68f9b071c22f84d30abe266c3e687d30f9e070c380877f0796043c2c1857d11ce1a742c2859b09f62644450949128261ae474847cd838e171c2e487fd08be1e947e885c9025a157c4cd8383001e071c26987cd079625dc10e82170bd61cfc69986a70d5a3fbc7808577006203f24bbc55f11ce117c45081c70f9a117c2e483cb21ae1e94a428a59043a085c0078ef91336456c4bb86b914dd25de007855f1336524486b87a5038e25dc3c081c90ca2051c0b782092bae17643008a6e92ef003c2af899b2922435c3d281c70efa07340a3816f0412575c2ec897714de194c300515b8abe52442698d2d0d521abc57f85030b0a3f9c8a8c8971156525c4404fe79d223e464428f9110ad3be626985f92b621cfc6998aff250204dc7f385029337435c3d281c7060e2cf43c18ca70386171c2e4845d1df21ff6b0087d08f4b071c3d291350ffa1f4c7cb91f88ffb44d41e4899b0ffa1f3a4cdc3c913351e960e387a5228f46442358d29267a1f3a694c6ff12751e960e3958f08be34a48a381c321ae071c3e687a4a28f1dfc3c0855306251e9626987a50aa61dfc3438385230a140a3d2c55f1fda54bc18987810d0e0e14b6a86af22a20d5c4bb8f911ebe1cac3d24d29a1ae071c694958ea1af170cb984d2988be521426981c71aea117486b85eb1a5244c66a48008a1af071c22f84d30d0e1dfc77c87cf0fde1c04a7c83cb22b25b644bd810f09fa4c6277cc4d31aea117c2e487cd0796087477c90d7225b329457f86a8a1af349c3ba80089df3482c2b48d3309fa1aa439d820926ed1e9644487a510d93a467c0976095ff329482986ac838f117c26981c7004a009c2e387d30f9e50144ed86e1096e390c2bd858524162bfc1e096c128163a447778ef89fa3154c7954ef9aa2e4e7c5db93e49ddf0c1c95f4e91a80a4f84723d4f1188a10ac9454aff838e171ca02845f09a61f3c25b85830186009401387d313b6390c370838d2ea2070cbb9878105f653c477c939f26b64f920e3c1c70e1647e43e74a9d96ce217a537c82b10f2223c78488c492ef20b446388911e1221ea3d2ceef1075181e1f287a50e925bda267d4ab11f10d7682981b6838f008c22f84d3038e1f3c3e896b307860f1c52c855f2892133c2a98f2b153a0d747f694012a5e140c2c28e46899f085c1e383c309a6133c39f860708be157c7e8895315fd133e1e183c7042e181c2af85d908be29bc26746078abe117c2698e910bb22d649cf95a30c0e133e4a984ce8c0f003c3408ca7049625dc0e641c788be1b8411287d30b86071c2a9860715033bb48f346078aa60d7402a8def153a1dfc79584d30c0e1cfc32884d308ba1a1c1c285030ad2379c0048265026e3fb43128ef9274e54ba303d00b0d0d0d763bf84d301c6141c5409228838f134c0e3873f08be008c3708225130a086410f835d1e2a1f4c2e18d6f08ba181c12f94e9146a0af400482fb29e23be4580940b29223e048964b018862387c3be92ec8c0f003c269873f1e2a1f4c2e1845f273e2c047e8825904ca4f9400490d70daa51ec30381b725da106c3be85770392480c19f46079e2a502c622874d001e134c0e6814702de480c00c833f00ca15ac284841d0c0d435e34084311f4632e27e8c5c31e2a4e7c0078fef28161b54a3d87491fa20c1c59e81c9036e05841409093a4163d5a7f7c68104964a041344b0189a62bfc12c826521ae00246f384310aee15a42848ff5067d2bfea78939f2b46133cb2786b32972178cac041c780461b8411289850432087c1ae8f1520161b5422f87d30b861cec7f78aff001e130c537921b06760d0c2bb81c7167a55cc81a41c7843208940e38ff5036e3d5a537c5c3273e402ca3d8749001e502c39d802309a63f4418381c9027205840048b01241629ba7e8c5c32b464e7c22f8f8095ff130c57f4f1589a61664b4e87b51dda3fd42844affa9e21cec2ec84cf273e402c90d833b06861b5486b947b206a15dc253841d15fe238a1aec7d30b86117c2698a750abe0d74748c73f1a9200c401d8ae10b0a51249cf93e51c8f1d34b204ae189a6584c7ab435d8abe1f4c2e18b59001e0d7462e8681194e073412595a3273e25de160814713e24f921aec45f0abe1f4c2e194f112ee23e447f835d11992a06269877f070a141a4bbd4f1228e25dc42488a5213e23d24bbc35d11c5133ead1939f29e2593c35984cf10922d4445244cfa6de53c4bab445f8fba117c26785878b8e296a267c7dd08be403c809802888bf161c80987dd09a6133c2ec845f004e171c78a8acf0fa61f3c72381c3071a1b8437f84b714423e7ca248583061a030c7488ae1287e31544bb88911502218a4bbcc5527c6) (q (ReplayFast.packedGroup 6 0x53e42f9849f23161cfc3e982a50ef2192a3abcca509a601f47af8c1d0be641542cb93c28caf0bc417d82fd00fa195c3ab877b0b0e3b2c8fc8e4700f91d5e269807d1ebe05b48f385030a0e4bb42cb8d4504c600b43ab85c70b9200a41e3958c8eaf001422f84d3165e009c0fa82430daa533232bc2f105fa01f41e0825f0cae1dec2c3979b1f21195e26991e70a064bb490d8cd484e7134c03e8f5f04e6003c5e485e90cf62ffc73980090f0210c470f87570cad2f26269807d04e62f247af8ce5194a500467e84fb267215ec72f945d1f723eb4a418781290e1f2c6fb4cfd8f0a038c9144ce589a601f41398bc9001e33f46cc85c70b923eb43c087cb0f8e00a40c98ce5221d3eb62e485c70eee3e460148ecb878e48f26ccc4d300fa3d7c22f92551d961e043ec86d51dba090c6cc90c51a625d3c0044d9987063d6c2494cfd80fa134c3c285071b3233f42e385c91ade2844976427380fa154c74382729ebf09844e94f5b83ea51ba580cb0122ad3be657288e30e2a4fccbc694289dbb062c95a4ecb80fa1ddc723c5872615366603e84d30f0a352c2838cfd25da095cba78e0c99fb098c739802d199318dc15d4bc98782307412f85f505724a645accfb9088909ce03e845f09a6154c6f7892d0b7e1e143ec94910daa06dc281858504e655ac8934b01a2aa42540044a99a4aa1c0c31d92f5005109ce03e84d30782307412f921b0c661f5a03ec07d0b8649ac2a6827309a65cc41e08c1d082a58f234ec8ab109e225c74a88688d2f3ee415f41c784be486a03ec1c70fb201f447345399602002203ec69704e601f42f58e7309a639bc0e385390f8e355c0044539838e134c2f582731ce639bc3ec85391a9a332234bc4d304e601f473781c70fb214e422f8bc905f61dec178816d07061a5c2e385c90f8e34b4a9e85852416165c699873b0bee41540048507005200b454c86af145e3e4234bc1c70fb209cc178949109a639bc17d816d29e21dec5ac853908be1a5c20e94f920fa161488f4697a2b6117c26981c70fb209cc29c83830a0e4bb46a28e730b061a7434b86a30fae08341e38242979301f45ac84d304e639bc0e387d90a72117c5e4878519fa171c3e587c70eae1174b8c8d99194a13ec69f858100123ee413190409b330e0ca48816d1a4e00241319041056e00b47ab858524163eb43578fe699fb071c13984d30fb201f429c8b5917921e147378e471b325c64249801d00321314ba9845b19fa00241318e7320824724044869d2dfe00a26ccc1c704e6134c3ec853916b22f243c28e471cde366412b935f1d0735c40044e4789a653e427d907c9b33117c13981c709a61f6429c8b591792003c83f8493003a0064262975308b633f48c58fef1c923a0c0044bc98d0e1d5c0e14b5989a6071c3ec82730a72154c17e87850d0e070c2e385c90f961f1c69680292a7a061c77c920a8a730f0470b8e6d1f2e562a03ec273038e1f6422f84d300fa14e45c68b5904ae0bc45e285ed0012016ca52828d02ce18548628386977b0b5c40c4b5988be071c03e85390fb251249f29517125e25de35988e28caf124c0b181d3040a189a249c4d3092514e613981c70fb2117c26983c104be418c06a8cd514c2171c90d95c30cad01f622f81c72a2e09cc3ec84d328161b5403e8553125a0bf43c28bbd27c901f622f81c72a2e09cc3ec84d30a724f9403e82fb0eae25dc94183c104be5464b818093057125de0e3845f0fb2545c29c93e52816512449747578b8e17243e58029030e0af415b82631add01f61ab940b00fa3664220939a8a7309cc269825705e21cfc5ac8539027e002420c8757030e103c86289b52e9e57942bd4757832e088c7c390411ade1f5a29cc2f104ae27d476582b684e7071c3ec82730a7225dc3ab85c324d610fc47c88ff11021d9432e8b8a8eaf071c3ec827312ee071c3ec939f0a7309cc29c85c3038e1f645e78bc90a9a117c2698ff126da24b43ab85851c8e5e644b5900b00121cfc21882470ede0104b1f8edd160a229a76ed16306ae555a5e4c4d31c2e39b45e44e47a922502c5179165114d28be5db885e90fb1024a7c453984e621f40e387d90a7228ba5e4c8f5005128be0e3887d145e4f9422f87d90e9a3fa2547c74d244928be26982732f32071c3ec8259125a1cfc2f68f5b2016025c54748f589a628ba43ec273038e1f6422f84d310fa545c736846b0f961f2447a893a945f171c37f88f5890257c42c185f728d521f60e387d904e621f422f88f512ef134c73689771c2e134c51780290bee171c37f95f0964304ac07880f50a0925de012976a91eb24b4a0593e506ae2c844bb88f4964324b49f286d52816154c2698b2106221e145dec1b70a0616145db4b21a816420c03e8b792e8d21f613981c708be134c007887d2dbe385c736819b164224a4bb188de945f385c7ad8009005203545174b2189a6096477783070e7e482c95a877706ba140a4bbc78b1ebd21f69b78273038e1f646ae94f112ee21f4590976f105a231c431846b00ee2ef2590c85310f220e435c8edc90fb071c3ec89772922117c9f28c451b320d5c43e878b179125de13981c70fb2134c12c873f12ee385c7368d711eb600a42e39479001125de47085d910fa1b8c723487d964221f2139c45f1142451c4bb81c30aa61e1418881c708be1f64139952ea28f) (ReplayFast.packedGroup 6 0x1f62e485c7007e09cc03e80290e0a3b2c0c987e70c9219343ab91e684e709cc1d885c70b9215bc158c03f09a617247ab85030ab202cc0578055136a00242f98dfb0e7e51042c0911507f909ce1d8920b0b2e15ac6de81db136901f603e827323cd01f601f807c84e700fc2ac84d300fa166487585990b8e17242b7803f09a6142402a8a491b261f1c01480090be637ec324952d03121abc57288df04e61d0cade427391be238c2ee8273109a20e4b39893284e71804714814f10cd01f62e385c90fce292201fc07d0c52117c269803f0b86277c935845508a645343ec827311ea17c437c89b3265a401401b8009071a0f3c1588a5924ae56c48cf867b2d7a1abc2c28a2f11562204aea869c945f28bc442886f1b8620f4bae885691eb47242438b2f0036453a139c07d0b8649ac229845509a64dec47a8b31001100fe03e845f09a609cc01f85f10df223d46cc85c70b922e6c0149483275a37cc57f86a69b331be42f8932d1f021fbc22b8fc90c8e43741109468973700fc47a807d09a626cc37c85f10b8e17246998f110a1256940188e6891eb01f4303c4d3136639b470b826711ea00244da9744807f09cc03e845f09a600fc30385e90cf61cfc5cd8d99086236ac7c08b2f29063edc01d864b004642c48704dab8b8e17247db4d9989a63e8c311920b04f204dc284803104d12e6e269807d0bd21cfc33d937b2f262f7c133800908623e8c30f8e1f241643cc284935100c9181e6cc8607007e09cc03e84d31b562e6c43e94f9000a001c2f9873f237e0c1c1344b9b807e181c6d58d99194a09cc03e845f0b8e1724a418c572a7a1dec0148705173536663038ca5007e01f42698dab1b32343ca7c8ddf8be61c945684d99807e181c6d584d300fa4dec65285c70b92520c62b8e2d1b3136ae3bc81b71dda1b526ccd2ab290d315e2cb859920aa1b540db948697e709ec02d92c08c0f134c30385030b0a479c5f9845f1c8d181e5f9803f04e601f422f85530ef61df42c3855f28162e6c38286070b0a00a42e496d90fa52e6e2c387cf0fa217241e582211736495a303d4490c0e45425f9c4d300fa4dec01f827308be2fcc6878c5723ce141ca058d99125a0c4402a8dab032a1de477c86e11bbe00226ccc4d317e6315c28185070b0a117c8f3940b007e09cc03e8d99060e4bb4a488cd5071a526c8049165176e21926ccc31317be365602d8eb898af01f4687803f0ef636625f9c03f04e62fcc8f38c57125a524422f8fe898af134c281856b2416141c03e845f18ae19fc183877f25da1f2cb684c57862609ec1b4958513692fce2e485c700fa1dec524ca4918ae00a229cc2592a120da40fd8340807f01f4269803f0a7217a433d8e8708621cfc27d93390076002409e922d2906192a29cc03f00fa09cc22f84d3194a3fbc2a984fb09fe397c29c857b0b8e520c5f987810abe48a25f9cbf31e221f643bb940b290e1cec69794910ffa365229cc4d3007e329403e8fef09f64deca6f945d290614e27f7c7830f0a1f64914453989a601f49bd8ca509f638b44da870507860024a0487771ac900fe03e84d3007e14e42f4867b1f46187c3c0920b0fb2142436d84992b493eb6334871494df1f5c0878b2f0b061e9e2088d648a731e9c29c803f04e6117c7d696d90fa61f64a059151114229bc3a48fe7a10a22327d6c03f08be16142cc8e469f23115c3234f818e064dd27bac5f308ad1e9e22f803f09a61e9c8f38f750a051e9e03e85c70b922fcc788803f0f4e43146988d83136a00247c087d92d393e0603e85f30e0a117c2698f910eee48f4110864f08223e027c8c5f309a637ec7c0c5811eeb1614723d40b2892181c47347a788be391c2af87a69c8f117c3ec87a7a922502c3d38d95910a3e0445547a7a816524447388e31f02489442a46578be61cfa01fc07d09a64dec01f85e90cf63a1c39f8bdf1f461e042a982671c3e482c24987c7261e539c2e48189005100fe29c86571c8e01f42e385c917e6134c9bd803f17be34c4955403f84e636542e485c700fa117c26987a704ce0354014803f2b0a1c141e180590fa23b8c7ba47a789a601f49bd816d0b9226d41e1923d00121f643bb85f31bf64fd4a2087a71cce14223d3d4910daa502c2c2920b041a0d143d34e4789a61e0c28187cb2436099c12c92ec97e719fc2df87810f8e00a40c4919f173719343abc5f322d1195e1398539001e195c5cd84d300fa3394269807d26f609cc22f84931b561f645f987568a7309cc03e845f09a6154c29c85bf1a9617240088f0520991d5e3ec86d502da1d5c955956c8eaf502c3ab4dab80fa343c6ccc58719fb5e6c0144b9b80fa343c22f84d30cfe1e043ec92b5030a2fcc0048b9b0be61c942cd84ac97e7134c002826701aa5ba404b89ad09fa00fa5cdc0090be62e6c1e280d317e5195e03e84d30b7e1e1432b8ce597be2f266988eb88caf134c281858523ce117ca05807d0c52239c51786568a7309cc03e845f09a6154c49685bf23ce502c00885392dea1d5e3eb86e11df1195ea8e8dc28a732c84826427380fa134c7af82730be21be44d98e73183a00242418d9b1a4a44d490587d91a7e5a62139c4d300fa3d7c13982fd05f60bc432b85e91ce614e232bc27300fa134c32b8ca50eae2f242e385c9290633942cb953d00521dec7654ce5a0aa36aa5e4cca510fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c2cc95510af64024b9f8c4287cb499c4a041f58c660ac403e803f09a64fc457185852416165c2cc951f07ca329443e94f9271a41542c1864b000e127c3e991952dca07d43f38d0b1fde1b540c590b113c6391a1f2c03f15c61664a8f807d0b2e482c2c293f10c660ac426991510e061c14685802907ca0eec7f786d5047a447c33780070be610440fa864b03162b9c723511fa392160cb7280d11d72251420d86451f7e391c17f93009c8f391c9c443e5807e502c685951f2892449c1f2911ea2a32b8c2cc920b0b0a18cc158807d1eb523b63eb8f8111da17cc92b51479b8e2502476c7d707963e0411088ec94df00945374f5b8fae1f3c01f84d30daa31243f383bb07ce0fa41f58a2f0052451c7ad9157001217d4b9f4f5b800634c47ad51478daa547ca2491512e7e1cec2fa95d103ea08340a391471a3f23bc68f8902a2a31b54a8f84d322ae000c9af81f5041a051c9799147aad64dfa723d14712812b8e01f93f10c660ac403e84d30af632948758ae31dda2b9403e82b10c6600fc9f884d30af632948758ae30afa5b643e987e72d76034475c8e46928b3ae44a28008a28f19b4aae511f8cce23c2858c23d07fa06b41064e4789a63d5c281873f1a8a02cc92e80b104d204dc09e81ce95c7134c2bd8ca50afa00fca0287db1eb25ca4571802f004a007424380070be6104439f826912be2b949d495628c670ac403e803f09a6194431985e90cfa1cfc83f90b10b0a166c2cc944918924fc488f83cd0e0600a41dd8e4704ae50b489393ed11fa1acc4815127a7da1e7c4814e4791ca4fc42cc859724164c8ca5489e30c4a08143b993ff058204941fe43cd807e312426987d72792391c870802918020f34988511f807e42c49f886330b320ac4624907f0cfa00442f4865100fa134c3f385870f9e1f4c01486e1021e0f24089810917e252a431286af223e21345a888a8a23f1dcc9ff82c100c202da858c63320fe134c2f4873f056201f401f857b0afa00ecb6c96bb1eae140c3eb863b210600242ac8c5701664bd2841c007026e19bc24c8624a0ff185c0db500989a615f487596bb018e5caa7aec4d30af6009c0118c432d75391e012810f07922cbc2c180070be610447ae4633807e18cc2cc86510b0a4fc4a8f93ed1a15312638291950f9e0ee43f34633807e19449f886331dd92a66b6c87d68c6700fc26982b10af63294875857d00fa50148f38f590fb65af4b6c8559005e02cc57180250fae00743198a991892121a158c03f0b8e391c0b482b10b323be457289b51eeb1c140c4864915c33dd432641698b8e172478885e902d210c46d542b19c8e00fc9f885c70b923c4403e84d3201217cc22b89b50e0a0024570864d14b206240c987d115ca4d743f382b1280214142ac907f276e23bc481884d112a21fcbae8866a0ff0c046984ae1807e01f4a0185590b8e40242f984571c8e172478887050012404432680550312064c5708011269e032c78280b70582239457293f10ee5419e43b8c6311414026723803f27e217242e3807d09a636aca4389b51bf610244ec95a521d619247ac81892ac63fbe57293889f6f572c4464e47807e194472385991f6d3fa699192409f6f58dc4724ef9a7e23bb69c488e49c8f171c2e480290b8e1724788807d007e391c2f985e906ba532c00490671ead391e38285c70b923c4403e803f09a63bb439f8ef908ae391c7a24ef989a610c462b8f571c161044ad24eed80fa3bb401f85c709a61a3436a9593036e115c20896989ddb1c142e385c91e2201f401f84d328061cfc30395931c161a3462b80091c8f00c401d8ae098af001421890eb04d1181e269916908121044ad28f5880fb181c03e4a2f8be62554014499587865b44004407d80fa00fc2698c571a1e28bc2f497990cfa1cfc13389952416165c2cc8c3d0e0600245a2c4d30e7e0964bcc803f086200a4bcd83c501a61f9c0e28dbd03fe18924cac4d30e7e099c687857d29ce2652517cc5700fa134c51781b7194a2d1436a4a2f80fa00fc3468c571a1e134c5178e470b3230f43818995165d391e62b84d3135a59c2517cc571a1e00fc2698005000e17cc4aa8ad1005211dcbcd83c501a615f422294ed0b3209643f39233047a28ba62bcc570bd2134c39f803f183a01f433e93f11c8e2392734c36304720ff2723c259270938a651587b72f4654b262bc5c700fa00fc3468c5729060d74ac989b498af26d401f84d3078648f462b90eb00fa4fc432888e51bbf51fc9f64c57a416165c2cc856b03b636f43f3407d89a601f46e18c571b31370e2f484312f3259e26cccd0f29f232946ef4c5780fa171c2e488150ade520ca4385f30bd2315c9e14cfd8af626b45244bf59282342a300c5f30e4901f603e86011a1e4a0c1e0825f0e0649a40144b9b89a617a4bcc861f1f461cfc8f994b5131d180603e8d0f09a618042cc857d0af626b4069802914935cfc2fa94e68c0300fc03e8d0f187a1c0c30083b1149226544b14a4980fa00fc30084d3187a1c0c6878a49132a15f2524c3b109a601f401f8c3d0e062cc4687920b0b2e0d8c01480d31b7a2cbc2c18ee303f210448df8a2f8eae15649764757824a2fd2300c03f187a1c0c68787e719f901f62e385c90ade05a403e445f922a25020b4c5c90b8e00fc2f48fa30c46521ca548169136a2764139c189261d) (ReplayFast.packedGroup 6 0x1c7c3a091608adf134c7ab85032b4a156402f8055201626420edd3f108bd05a601f85c300fa171c22e81db02d2161490585970b3215a46f3856f0c22239a4a2cf4b1f4518469f384d3128a18442e989e302ce2e0c0044945a7ce244e3a08c688c231d04ab5456f82d215ac90585c70ade24ec8b8456f80fa170c2e3845d03b605a42b48de70b92265401444cfa85a244a1e6c30523d90c8e4528b9f11f107d6a16845e82d3170c01f81db09a605a41e694012672030c219843100fa0e140fa93e727e217242e3856f0076032c01a80290e7e007c30a8611099e0ee44f28239285a0c8c106894523ea244a4a2d42d07724f9c9f883f10572244e5258abf1576218a191d1cd2892075410d82bf18aa0c8c473834f27c9133e269807d0b86076c0b481f5007e0f341c28431267215bca0085050ab210cc9f393f10b92171c3f384ce8adf360c00493510bde5dda267c03b019600d4014873f003e1854308856f2b120f1c267456f80521f4490a91f504320834267c383051e43b41608a43099d0f360b484d303b63d5cad285c7079a001c2f784870e7e12645f143cd83b63d5c2e1803f09a6140c2ac805500be4c140b495a500fa00244da85ed0e7e264462b868b078e47fa0fac03f0b8601f49f3803f0b86076c0b49551280615640fa9339086610c426983cd0ba638f400480cb14550f3601f85c303b655449f885af00fa0f3438f87471aa90f369f893e52a2e0b6c4a041f589a643ac7ab805f00aa402cb95416983b617242e3807d03ea05a41c28815086210cc99c8e2d019a007c004826502ba00a40f2893b0bde50c4310833b122643620b4c1db03ea26d426997991eae170c01f85030ab20154058805f016601f42e3845d0b920f0c004900b02d2106c23b89910fce007c34587d102c608dc4c281c882d33d5c26985030ab20154004900b02d107d60ed8d930b8600fc269979903ea205421893c283eb134c7ab85030ab2017c02a8e290011076e2e1807d007e24440fa81db0b92170c03e803f0ade4ce430383cc8c67321474f43cd92224fc41e6460796f63f64b928d828aef082c53541db807e01f448885c303b607d62cc8ef883b700fc03e89110b864fc42b7841d03b6547c9f6959083b700fc03e933d03ea26d42b7840f0bf6079448885c327e232d40ed456f80fa00fc2e184d3095b4f9c875891127e2377a1e6d38927cd07d601f807d1222170c9f884d30e7e09640edcddf27cd05a6269841b0aee11dc6de81db2dd6007a03ec07d02d207d42e183cd0c0e4cb42f884d312ca15f4b6c810f20fe495a1e6c16900fa170c99681f50fde134c31941f58df217c42e18d0f2be226bc014416983ea17a403e85c309a60f34381870502d212b490585990ade2b8c7d191c909f614ba2b7c07d03ea0f34381870502d2170c256803f2416134c328907f0c72472c29a852d0ae24ba429b84fd17e252ecbaa44ad8bd2134c39f857b0afa5714841803b2d764bbcadb41698bd2134c39f85c32f32099c12c92ef001214d42188ad108ee00a40428b9b092619f40b4859916890f360fa85e909a61cfc03e85c3007e32c4b5984ad0ade166c2cc83cd18921f9c33e83bb1c82191a2b7ccb10bd2134c39f85c30af615f47ae96d9021e00ec014907f149112b62e1803f187a16640b442b18b86009c22a8f81258e2c020fac07d0b86134c0fa87030e0a12b42cb80290ade0ac42f98eb910fb0344597456f821e044c71a8b2f142e001c97742b1856212b42cc9449007e01f4a05951f09a607d438285c30e06165c014920b0b0a1f4c3f3887d0a6a14b4974853709fa449c2b78ae505fe54fa43ec5990b0a134c2298b2f11ea034429780090a6e321c39f825b0add12b60fa82b100fa170c269857b0afa3294b5d9023021a3ae450b852f08a600242a7866f003a12b22b7d51f1c8e342a256c4d30e7e096c24941f5856201f40fa85c309a632c453784ad0c0253e4b6c97290b0a3d6c90544ad89a6170c537803f005231242cc8f5c856301f40fa85c3007e134c6878d9905621c0c5988eb9095a161490585970b32342ca8f856f2f360f1406987e722e248cc6de92ef03f214d429681070a6e0ff416089408adf1c0c51789d925bd12b62be84ad01a615ba158c5c31a1e00fc26989af187a00a42cc8cfc83eb194403e85c3007e134c0fa85850b32547ca0582b1289221f431c852d0a6e449a43ec599289200fc03e85c3189216142698cb12d661f9c1dd802908aa14b429b93891a3d0ac601f81f50b3201f42e185850ca2134c61e86391a1614b429b938883eb01f42e184d30af615f4652816903ea18e4adb96bc83eb170c54c416989a6170c2be857b1a1e26b406991552ce101f60fa82b102d2181c0fa807d02d24cb43f786f90be2134c4b296d908ae41fc323416983ea134c4d986f90be2171c2e48d3302d2355c22b8f4520fe00c47ab42b183ea01f426982b1265a1fbc319d4f9265a5b64303c6f90f9e4cb42f8803f24161664b7e8c492de21f9a158c5c70b923c440fa85f10df234cc4da807d007e134c3038457056200142418e7b1a19181eafd94868563115c204860723cd07d643e81f50bd2134c39f8633056201f401f8c4915c615ec2c1859b241600ec6008fa3004a10c4a418e49128a43843254ae38bd25cfc621861f26a2264243ec1f50bd218cc158807d007e)) (q (ReplayFast.packedGroup 6 0x1044597407dae0601f25bdc3c32aa92d16a308f788f171e2ca134a4b8bd21cfa4bfce3d1de647ea4b2c1430e7d25163338860923b31cc3db46118cce4fb2267c91127d908e63f387d082d32454a67407d821e1f5a01fc03f11ca08e40b4807d09a6133c4bf81c314962514afa891d12ca35d40128abb0c22482c27d93b502ce37224a2ca4b00fa08e4267874112fe070c0b4803f128a239a525c4cf12fe00fc525942c92ff08e40b48f8f1c2e25fa4b2c169047201f40e184d31aea1844afa803f005244cc4b28a310dfe120424f8f9700121f9c2cd859709f613f4600918507d2550c698461189a616646d78610960317ac7d1494589a61664233907d29f243aa267c23900fa251426795f50a6e11ca55dd07d0afa11640868a089533134caac857c950f58544614a6f957e218c43d86731d25292e03e8239038605a426985990afa2aec2bd861108f6031c6d780d1003e259c2fc87b702ba0d141018207194a1cfc7378f570a06091c09e891500ca02c499a81cd1fd925164a2816904723e3c4bfc97f14961bfcbc34a4b82d208e47c7897f007e30f24bfc5990d9e59a24a2c4cf123b01f411c81691c2e070c3808023007e5acc65883b90fce184626985992e5241f4a7c84332e463962267c03f099d08e601f88e502d208e4495803f0b864fc42d7807d0c222472495c7db1bb9247601f85c3099f4fc454a4239807e239403e803f0b864fc411c85af0c22170c01f807d02d2171c2e493f104721f9c267454b8e822afa267cabf064700a4191913510f508e60b484d30b3208e499987b10f6a259c07680f70b0232947ac42398b3200fc2e193f100fa05a42698239099e43ac2a5891112274fb43fbc74311bd1f5617782b88ae31d0c54a454ba0fe119a267c1690f8e16642e1807d007e133c23d854b0ab2479c0718d2d0bd630dc83f80f71491152e0b4803f00fa170c2e385c90f8e133c23d848327e2134c470854b194a17ac363873f2b6200241318915150d152e7ac805500be259cad044cfa7e211cca3f85eb0d8e1a92239cabf11c108e670b89b482d300fc0b488e483eb1fdc4a7416982d201f401f84d303ea482c2cb859908e608e426795f5038614dc27d854b14de059c2e98fa30bda34ec004454b88e601f40b484cf03ea166401f87e726b1133e11c847303ea16642cb920b0b3605a403e8259206a470c26783b11cc232c485e833b179e1c2c27e81df25ce471a11cc47303ea16642c2816900fa00fca1682392bea153cab5854a8adf08f467a42398ade00fc0fa8599285a11cc905816900fa134c1d88363196233545e785710a6e35b4296852f2c7a12ec20480290472141c05295e28ae329bcbcc80090bda10c44a2456f807e07d42cc942d08e616140b4807d099e57d4a24854f2c82152e47c88690a9620ca267c1f50b3211cc0b4807d007e134c3f38c3d179e1f4c1e0912b13b655c425b85350a9e52fa239c1f50b3201f452584cf03ea165c2b7859908e6512403e81690386482c2c2936b0f3e1abca0581671a76402c310456f80fa11cc0fa85990b0a244c9b544cf807e07d42cc942d00fa11cc2c291cd2a524daa239c03f27e207d42cc8597241601f423983b106c6133c12c8e61067607ecb1994f127fd133e01f807d02d207d4905859708e616641d88cd506c64fc426796fb04be3b5ca5091c30e16077c2b884bb0012379c5374473807e4fc40fa859902d201f426987e70ade0f04239825914de4ee49f8873f201629ba2b7c1690fa512b600880b688e750b40ed415d8bde057431041f592fe01f426981690af644742be803f03ea4db429a854f006a04340148ebb29ce455425b8e492df64a0c4e78ca52e5107d64bf84d302d215f42bd807d007e07d455d8473095a500465295c5092a5bec282934f0ab2133c4f1956727620c0400890ab016d133e9f884ce895b01f40b484d30af615f44bf81f508e65aecb818a9888e70ec44d680cd01a645540048265005211cc5e541f592fe134c0b4857b007e12b43f381f50ade5714adc951b2df60f2a2b7c07d02d207d40e184ad007e4fc42b789111dd907d603e84ad007e1f9c4bf84d302d215ec2be89ad01a645540048265005212dcb7d87d5065607d4652891d1256292e3a0939e92574fc44a041f5a7e243ac0fa44ad807e4fc44bf84d302d215ec03e892b038612b42b795c51886102c24a80250fae0f2c724873f20a638f45258a958ce64fb2525c74710b6219454a8862949328ac00f87b7040e1882256cca5095924ae0b4803f27e225fc269857d0af601f44d680cd01a645548cc892b14960cac39f87b720a628ac8758a4894970cec4d28473005124ae198892b0f6d25fe03e84d302d215ec88e857d004e008c6218a4b077225fc9b685350a9e32c43e98ebb130a087cb5d8ae784be31d476b497f82d2134c2bd80271886008cb5d84d302d215ec0138c43007e43ac52583b90afa01f459880cd28c22b9c8058f570a0626446a2868b016602bc11d8e6907fa52d44bf800923365a32573c03f27e205a45258abb00fa29ba55dc7db2809292e01f8a4b0fce134c0b4857b004e310c01196bb07861f4a537c9112711292e01384c309a605a42bd8c43004615f403e803f1eb2479cb5d80eb005e14dc1e19461196a29247148a2b20160024312861f02b21a2a524c9111bbd265603082928c23) (ReplayFast.packedGroup 6 0x6348ca83c7007e243c4728f3910ed17262f886a723aa1ea498a45c789be10448ab42278a1a06348ca83c704424044382803f121e009c45d889b10e20b3c11380050ae6170e58d89408ae717a478b4227807e404444d88bb232a0f1c43882cf0046009c75c8fa724ad06360c689b483e70b3c7c5418d8b8600fc0f9818d044e378c2b94227807e01e41138fbb0fb217c43808e170b92171c2e181931c16192433d877908ae39cc94c848326ae2fc4af58b3b087515ce2b9803f03e6385c0c68079044e3eec3ee888d114200fc03c844d10ee43e442245738ae607cc0c6803f00f211341138fbb0fb21f7470b85c30b5e233445588971102213c3b3838f0596248c113803f00f23eec3ec844d0fba17c43808e170b92171c6d094870d3a267c62c8bdb1a4e3d122b9c1f3031a00fc03c844d044e3eec3ec87dd0be21c0470b8887113622f441f8573032618cc32488590cf60b5c69a88b48ae700fc0c6807903e6089c7dd87dd1136113441f8e17110e1f6445e83491e4621c2226c5f10cfe1b0a113c03f00f217c438085c70b86309a0c6c1f31c2e170c01f822728b20634b8e93fb121e11ca191d3fb121e3272113c8e50b86230c113875503e617c401f85c3121e1c042d783231246382a191c22703e617c40c6803f2e3a4fec2e1890f0e0226f44a086510d864fd46e286ad0ae6120c995422783e6063401f971d27f6089a0c6c03f0b8607cc70b85c90b8e1134a2c818d121e1f9c89a832304de196c4de426f923e58ea0c6c1f31c2e170c01f844d28b2243c0c685eb181d06360f98e170b8600fc2269459031a1d1438085c90b8e30d432889110d8e119c72c95b12bae1dac4928147133e26a4004873f186e39cc1238345122a09ba61ac18d03e6385c2e1803f089a51644e6c90f137906360f98e170b8600fc2269459278a243c45b891f031a17ac485418d807e170cb1d8c3f078e170c12b89cd1ce6422c0c68008984f088410e8fc922d61ab25cad085110d113647281f30be200fc2e1890f0e0211343a293ed0ca21b0c9fa8649228e1ab40c78483275d2736ace8bc4889b00fc2e1890f03e627345ca844d2ab52e5601f81f3044f089c4e6c5f10ca219d4361883e83e700fc0f989cd00f21f7480749cd91ca170c4e688c287130ffc202923313c6082c0798388939b2e5401f85c3121e16bc5ee88b7089227325cac5c3118623945ca86732c092e560f99011007e4fec2e1890f152a22ea5abc66111c121ee9d1889c83e707cc43d8ac191c62b044c54b2b8e9e2742560c9bb11bd29d64dd888e931700fc459487b807e01e438281030b92171c2e1867b0bd237cc92b8dab290648f426f8dfb0c3e3e8c3ec873f26a2382421d463385e2095c94c45758ece3fea225c67f1ee907ce2e485c3007e07cc319887b28b20f0c2ba844b13162442225c6330b8600fc43d9459078622ec47b88cb11fa4f1448785af0895262e12c873f14ea402a43dc5c31186170c31981f3007e243c4c5891f0e8a196c33a88a510925894400887a931758144c54a7581aa29d451f87e72429262e4c585c30c6607cc01f890f113622dc5608abf0ee64fec1678c892cb621c24e6cc350e3e2afa4c5c5c30c66260e01f8981921e303a319c8e50ce618ca491c43f1c1d18ce0f9803f0b86243c9f6844d8b92171c2e1803f0e8a2c6c44d8f11133e2ffc43882cf0ee5112e2648c3508961134719898300de05cc4e68c2710fd089e2e18b9483e700fc2e1890f130207cc4c5945883e7260401f85c3121e17242e3870503e6161411385e90c661f9c3e88ecb0442495c98786511fd118ce2f485c70b861724788899f007e167439f89230c662392491c5e90e0a3dd43248e1f03265d7a319c03f2ab6170c4878f4a844f239411386511eea2b92113d3a5172907ce2e1803f03e61f9c765885f1246217c487839f11c907ce2e385c30b923c444cf87051302089c0f987cb0442091433e85e90bbe4c4439f911508ae10442c042458f6a18cc3d842278e0a171c2e185c91e223dd411385e90c8e520c70f42278b86171c7ba803f1a7507ce2e385c30b923c444cf870513022d5c83f867d0bd25cac39f801b003207cc1228227032609a4002803b16552d5e2e1803f0ca2243c47293a527d926062e1803f07862d5c3e387051a6626046754d33921e217c9f3951726d60b6c5214ceb921e33ac82b87b496af0f0c01f85c3121e1f443f3898116ae4f9c4c5c6731a6526064d4856b131515d639e85751302267a6abd55b08bd33ae9f38c0f9222242a5abcceb0786171c2e18b57000a303a5abc5c70b8617247888ceb1eea0f0c3e887e7007e002475c8d6529062d5c69dcae51a435c9c4724ceb878608e42e485c70b8633ac78882650d061a2c69089ce99d719446c9803f0b86243c4cf8ceb036e48c4ae7800904ce1cfc69d85e92e4e355647e88ef137622ea696c2ab11652ce64598b39118533ae1e187d10f5634b406a8cea9a5b0f0c3e887ab133e00246968651078600fc2e1890f190a03343058581067e104410d864f1a774f9c699d55b27d934b632885c3007e243c515890b11c9347e0118027265a17c492b4d0d964202e2685cb9b0b0533f60f78ed699eb0f143eb4c578cc6533a600c3c7031a098415f4bf18036006469c86df0906577a5f1c3c725f12f3e0188008979709741464b9b8966))) (q (q (ReplayFast.packedGroup 6 0x11ae23583c5176305a4014446b8b7a11ac05145bd814605a40c68bb10dfe24ec0148a5701a61a248c88009135a45fc60685bc976306340b48cf50fae1f3c014848113aa267ca2e85830f525c32051c0a311c9133e9fd84ce975b342446f4b9f90ee43c442f40a3807e028c487803f16e34fec54a4b2380a6410a16dc8a105b6217a588c8e11646237a576c5f51a5d2b9e029900a936b199c43c8b9f114525163ed8f4c81472394051803f121e251432d894d937a22ca4a2c673007e26f445b47d58e7e1f542c1487b83f607ba3eac0d52015028e0b4818d01461f6c190c7d314b65bc2051c0a311c90c6612b87d48147253418c818d007e243c051889b128a0c8443d893f062e12ec57689d8928b228c35bc6671215028e4a680a30642251417382db1b8e1adc40d4321929a17a4739831902d22ffc26f800904ae17a401f819102be051419081f0928b00fc487955b12811ade49f818b062e4bc44ec431783164c3a051c94d007e243c0b4818d0d6e0b9c16d82e5136a0f2401f8b1b128a028c23983168147028c0144945928a4fb24dac2c10fae1c0c01489b504ae4a1c15c8083103126d66e389b510351f5604187d4936b062c97840a38b0e00fc75f971701462dc40ab8009133e41ba051c2571d7e062c5f08c9305da41cc0518fdb03912536472818d02d20c647c0894d005226d448a8ae7124126d64da8745007e23b2573c5e90cfa597476f8ae70fe12bb62f4867d2cba1fc40638a2b123a29224dac94d0bd20c640c68f81007e243c0b48029113621c416789b52ab61dcc3288675107e2f54b2e8edf188615fc573c0c7145526d601f889b10e20b3c476494d807e2c6c18c935d129a22ec46588fd10fe23bc44a84c904a21e624a6c03f1636243c4a686111145253601f8b1b121e1adc167861110f11ade01f86b691db243c4a04319831a00fc0b4831925060f0412f87030fa600a40698a61068611144d287ab026a04ec2fa91d1092a440c31282c111ca1ade487832388961dca18cc18d007e0c8c1c683c511da17a44a68319062a2b9c4da86b695cf00442aa904d0256167c07889ad01324a3a18cc03f04b20db45ef84df133e057c4ee8f7b051641fc18c8bb10c4926d6487955b228d253633e970a8b8f1cf413285c7001123b601f8d55089600fcb9348b58bea061491646b7919622a443f8867185a20c22e4ce0d0b8f00fc5b89515145d11ce6b18ea710990c8e19184e109be1cf439c818d0fae1c0c3e98169007e11ccb48907f0052034c49b8343067a04d43d5862488e706343eb87030646137c22b873d0e7200fc0b4802901a624dc1a1813b0c9619446904323831a1f5c38187d302d20c8cbcc85e90052034c49b857d0b062fc420587a90f5a18940fd833e864700fc191844b8ce62bb2191d35d121e4d9c13789bd085223ba137c8bb187222d2113cc17116505a60c6803f02d201e408191950e0a08744b987cf044e136413785f11a3e4ff4356867b0eee5c0424c86df0a5e15f400c914e84df05a40c6822709b200fc03c80230e0a040c8ca82210b8e1f3c4b983c70772009c47a8b2f0a5e2a943bb85510ef6495c007873b0bd217d45888d2f26e61adcb054227831a008c01f816900f21c1408191950442171c013826f044e115c7e4426f807e01e401180271e22267a113c027007e05a403c8705031a465411080230206171c47a8b2f00462a940138705232a08842b987cf12e60f1c1dc8f11089623b400480110ef200ec9448d2f1b1105a6472803f02d24fec0c68c49168a11ca0b4c18d064609bcb8e87012dfe17240e189b51222089c4a684d9007e2c6c0b48ae7175a14dc2a4852f010220a25d6c03f121505a60c6870109b25bfcb8e8d7502d1253601f8b1b113625344384ae7804634f400445c9831a09bc3808323007e46542f88d1f0f9e08743f786a70ca2172400486c715ce13646ba8be495cf1944b93426f804e008c0c68323044e09bc1e396ff130a46745a28ae726b21f6c6138745137a2afc4a08911175a58e2613c03f116e247c55f890b2ab62eb680594e284df06341918227168a2b9c9ac87db04de1d1443b8abf12820b3c4524b57911a21dc1c788a084df00fc1374b45807e3f02573c22709b20c8c0118027031a00fc8ca870520220f1c11085c711ea14bc29b86330ce626f2319c89b10e20b3c4074227844e230a191cc270c660f0c0118027031a00fc1918cb10fa6261410f87e715ce2d12191d3fb06452d1661383c3031a18cc01f93fb1a1e22cc5ab88770fa63d443f388451c3a326c5d6885e8c6706340118027007e18ccaad8c27168a4a0c4c29103058224f25a2cc27031a18cc5a28915007e556c49e4c27831a343c4704bf1935252d24e6c8b710b23dfc44d4227844e2392191c90f157d089e5f88b57007e089c28689cc844f089c2868bf1007e0c8a5f8c227031a31225a2c3c30fb61f4a4dac023004e1c042f586c719c656c4aeb876b2c06267cb314227807e1434113898b136a2f74a2c49b5844e26d447b865d1c2e143498e88fc8c6709641b68632936b19cc4c5850d007e2732492c03f121e24444de4633968a2dec4d44227807e14344878023004e06348ca8d0f0e0a404411082270b8e15cc31988a30d3a22a22e4c4e10b91171e00285f30b8e193a3ccc7991bc9248e43c869d8cce26f2319c2270a1a) (ReplayFast.packedGroup 6 0x634051803f00f2056c0818ac10cf617a457185bd09b21cfc2bd85830b0e5cf22decac1031a028c2de85c7807e01e42f4867b0c0248b42ba89dd1ce65cba2dec03f014601e4560867b02d200a42c384df09c25a422c3c03f014601e40ad8ac10cf62b8c2f4818d0af6160c7eb8e09018e5b8400f4575807e040c03c85870fba3e02267c67f167911f68e78aca88bf4dcc3cf88bc82b700fc0518079031a1f644b987d314b61be4267810f08be16f40ad445f8cf617a42ef93cf0fe2407c778415b899e00fc0518079031a25cc37c87d90fa6171c39e84df09c2002422f847d13520df40ad447d807e028c03c818d12e61be43ec87d3099e0f2480985c709c2137c004847d12de040c44688a100221ce40848113071a315412294ff0b3e01ac5ad82c1062602e43be864b02e6172443c857510c11726a7f93870ece31822e3c18d01461f6401f8c21190115de46f82272a1d133e01f80a300f206343ec8a5b176111f601f80a300f206344b986f90fb2296c3e989d90b7a043c68584df08ad117e3d887b50aee4faa051c0a311c90ac64a38fae81a3034c59740a38146063406882b108be32a4b7d818d0146034422f8ca90f9e17242e381c3099e472c23e84d90a5a14dc504863319620fac1f48923015202040538009227218fc0ac81d28c7f53c499145c78146063426c84cf0a5a14dc22f863301a232a40b485e9264a191c2e992dd2709133e22f82b10c66063405180d119521f3c2e48cb107d60fb41f4803f27f6009426c8169096611547e089591246455c2c191c900062a940cd80b70022282c537445f807e0ac406880a309b2063422f83c125063b0425d852d0a6e18fc267445f856203440c68bf10b8e00fc15893fb01a2028c26c818d0eb214b429b845f07623354760900b17be29ba22fc0a3031a171c15880d1257213640c696c12f3211f422f4759856203440c684bb1879171e15880d1007e5c4c051818d09b21d6429685370b8e00fc6074759807e0ac406880a309b2063425d84b3089e32c42c183b1066a0cac22f8fc127f61cfc09c89171281171e01f80a309b20ac40c6914301a200940b48ec108aa1c0c51783b121ba117e0b4818d007e00244d68fd703de300c751906a8563063405180d108be171c31f84d9171a00940b482b115a647dc90c42b1831a028c068845f0b8e18fcaa882b1038613645c692e7007e12cc2278523124615ec724902b208253c41778be48563009426c82b08c7f1364941825f096e1f522e3c45f2aa20344051818d0b8e172665494851961171e051818d09b2034422f863f0a5a14dc50481692f321724aa8803f0b8e02048058bdf1aad18fe26c84bb09665b0465845c988aa1c0c99245c7807e156c7f8445f91ea034405181691d8211543818a0908be47dc15a875888bf028c0c684d901a2115429685370b0e1f6c01f8b1b02d23e041f284d908aa282401280810b8e1722068c0a3031a05a401480d10c7e5e1422f891f12465e1426c803f010a282455d970908b1247e22f863f01a206340b480a3005200fc48f892510475a142a28822924b00fc31f845f099d248e01f855b2be9247ebc284d9007e02145048abb08b21a767eb8b3b0ed5117e068818d02d2028c26c80290c7e5e1401f93fb265a17c42e187ef07763f044bd845e8c7f06340b480a301a21a7431f81c3007e3c8431f88f5922200fc58d88019f824fb235bd34911c118fe0c681690146034434e84d9005200fc99685f10b861fbc1dd81130a5e14dc4bd8d5681a306340b480a3005216f4658870b01464b8c05184d9031a00fc0b4802901a2285ca11852c81a318cc2f4818d01462d140b484d9005216f4068845326562e7c4734633968a262c22589bc8b7b1364089810f1a162822068c169014600a4658870b01a24ba44a38a09190e467497740d182d2028c658818d0e161f4c3ed85bd168a136401486330e8a1adc47a8b2f1412034431f92ef08be096c65646b78c661d140b480a31962063438587d30fb62d140148453142e02141f2429b90ee2d5c14d4633831a1f4c3ed8b45007e18ca34ec4d9131a1b3c0f1836f20d625e4a068cb7001116f60b4940d0b7a028c0c6816909b22cc4a06803f257200a40698b2f0afa001c7eb944c8b7b028c26c8169031a00a406985831736285c047818d02d2028c01480d309b2160c5cd852d0a6e285c042803f147e556c4a283e48147239401f890f01462dc2235c13b0329028e05185bd08d617ac3638d0088d700fc4c0803f014616f437f818d08d65c7424087d7290a1f3c3f78e49004a05a42f88cff2dfa1ab473f87a91faa395427093c11b3e4f7c32445bd8146063401f890f02d216f445787450d3a170c55f88c68d3b00fc2de88af0e8a243c439869d2aa2200444e469d8b7a00fc48786b7118916f6051818d08d600fc0b485bd0b86070c79080a30b7a06340b489830b874bdc99645bd814611ac01f890f0b7a1be42e195510bd6599c6ab45c3814616f437c89828b7b11ac0518169031a16f42e181c3124a17acafb45c388d6028c0b485f10b861b1cafb907f2da5170e05185bd007e243c491971d03e61a7445145bd814616f4b8e816908d600fc487889b10e20b3c2e1891f0ee5170e2f885c30d8e5b5483f95f68b8700fc438889b059e170a2dec18d0fad11ae2de80a3031a11ac5f8c6ff1879)) (q (ReplayFast.packedGroup 6 0x367c0458c5114f7364c8e2408b9d7631dc3d687a902c605743108e5900121cec0458b072b0a393a4c5c2711b56408463b87a919ed23eeac283d2856709c46df854d141a1e1417d82b28c573244add87bc856715346c18d991b3d09c66d587df0fb2153426886810ef219fc159920d04e2021c712898b1b3e12e46a591e71e0a17545c783cf03720af2138c7df0fb213441388c772042314420e8d9f00be0154037801f094610b40048a7b0c5623cc47d886b12021d443588c2894f739b448e462ba87629ea138c7d928761f7c2a684d104e214c42968081010a16bc3158d8494f7217c4508877072e2c5a315c01912ce18ac0db91e68c5700644b38da90baa12d49f48a7a84e300743ec943b0ca21f7c2a6843f223a3a744cd876f2042479c02087a904e23634622879111f64e3c3154d8dab5a553c20a80088f2350ec72e914b0f221e4c46b4927872e21da452c2651c7d09c600e8e9d20421ea488e843f0fb250ec32887df04e229ec72e8927114e1c244524a7ba1ae56b4004427198aa22b4479886b1132220c3a88347058609c2159c67f1b561de43ef87d90a9a134415990211b06479c63b87ad0f523bbc0b095d119261cec53d89df0a6216bc6bd911d0d4a514c6c688e894f70acc8108c770cfe15346c18dab0ef21eb4ae8873b02c2324c268800f2eb63bbc6a586510fbe1f6457b8023022a066c93581c9087e58c4a1d8fe111f624048f18882856719fc6d587790d02367c6cc82b304ae29ec63b87ad2ba129ee2a684d11b561f643ef86810ef219fc6cf808d011e29ec296825718a2018c6e28ef31b8f574400f4dc5894610b40db8a7700121754868802718e129ee74e840914f600242d084a3004e434453b83d0856719fc6cf86811b320234159926b1d3a006c2d0806518a10ace268854d0d0232946d7867f1b3e36640478dab0ef21f7c3ec85af1af6175401382b30a0a16843d4843720aa252c60e945311d23974bd28dc48567023400780650036006421b90550482001c0b781c905661cfa6e2d6070f8136be07185991ccd367e2a684d11b3d36ae2a684d11c4e1e0c7e886810cfe0c1c17d8d831b32367e75789de9b3315342688d891b27009408a8a7b24d536268e280910a0a00142d084369b07134428392ed005a00146bcc9df283614c24cdc55309ae266a6b1c553018202f428580f51e35355e35d90ac9aab151c2764d51810e4f6a69ecb8f07da2e2269dc74d0f3d34ce0b3801e9a4304cc6ff4d0189ca154c7738ad699eb23844688ed514da23a2675d14911cd33562a38828997f407c92f4cb18cfe1e02654c5f1193b19fc64b481f8b7e062c93a867f01524ad23b6c74f0ed90f6e444886d10aa32fc40f422bae7e121a08fc3d907b608ac08f4c899caa3912640c1150ba12c6e25085a681472c6c45d88ef1196225405188fc98df40bc46f4c618bd2298c49f83b513b5312639d873d083530fe3ed83bb080130f626d85308ba3174401f85d698731ecc61ac4a50b4d0606042808701020c2c26d800902ae060476183d4985b0c2c02e80a1182d0c9e01f8326984f132c26488c0975b23945d688e69843055c12d837726f9305e4f196ef003d303e0c4823b03a130360d5864a9807009c011823b03a229641fe4bf193c64c5c00f4be5a47e233a5d8c1570306073a4dec903137a22f25cfc00501312e6e8a48c8296e31abc5df4b5b9e0623ea5a2c4d509ae0022598c3031b612cbe879801115a7018c1848553240e0302560c0690bd219ec56f92a902be267c39f8bdb17fe40148df841112aa2afe2bd8e5f28a12aee1bb87df0f6529be04092e4945f22fc4678ad720421e1474383849417220c44c850d071e4fe2504c259051a40dc0318209003d26362f586c71e42263425d86390e1e4474af5498d8bd61a943538411223a537433e8625026a345497784dd2655262e2a7894293071cf4107498186ae2d924acc13d0e7a1cec91686490dfa1a4c72f8028928f1f1c3e48118928b00fc35681411b3646ac0138023248d249629685310b96173401b800900521c046a849238dfe1be422c491f8bd63c04312816702be46c424b801e8ed75c143b54917807e0c9c83f902100f123d616a89328ffb1f5401f85af283237c23f8d3832d511fbe44e853b11351f5601f88e88f3338ecba64759917e10a4479463f96862d2448245df859a20c22e4c1670c41171e38096fe8b874cb41e385c28b7b19f476f458787821f4a2bac83d05d2208221ac15f1021063666988fc82d31c143e7415b8bd24caa051c4c90f3100fe01f818d02d2028c03c810302b6161c99686f90be21fbc3e787dd0b7a19ec67185c70b8645642ba84d91cae4cac2978435028e154430f86af0b9222ac442886f10ae5b0c4f845c998aa511c47385c9210a5da442a45c9910e35e44f888588aeb00fc05180790b0e1be42de8df30206063499687ef0aea115a2dec0a3031a00fc03c85870df21f3c3ee85f1265a056c08181690b923c2c8ac85bd09b215f429785df0eee19222dec03f0146040c0b4818d00f2161c0ad85c90b7918cebb688868bbf3f5cb808e550d4d17262f8932d0b860f242408cff2dda42322dec03f0146063403c85870df21f3c3ee8103265a1fbc2f881690aea45641e5845702123f24323867f0eee1de4a3490e1002202fc0018133116631bc3fe96cc8b0f) (q (ReplayFast.packedGroup 6 0x57c3bc89dc88fb16ec1b68259272e077c53b86c7074a040c6da87d90fbe0a347bd82f10ef2057c30980090e7e131c26d84131afe323473f8bc327290e960ef8a771b6a0db41d28a2b0da2018c5048f7b0ef6187428543a588fa077c53b8b5f1e923de46da8a770fb23e4436c84a32042479c2818f510e721354698877914f237fc1d24f9192ce1b3403190c09ef309641b6821b027633747e28f7580c6259a7a4cdb50fbe201c2dd825906da1dec3bb828b1412003c09a8d2b0d9a07bc10d81d096bf36d423e81df14ee1f6412c836d196a0d041c6810f1e920a345048fff0d9a126425184d30af640848f385af1aee175c3bb934d097235840048d6526ca5a045af4f4984b20d04087877b0f2213542698fff1fbe142a3c8c5030a0a128c484447d83be29dc6da825906da007400c81ff0da628243e1877b09a6479c82a873e83bf36d43ec87df0b7609641b687a91efe483c23e8c770b46078c0fd81df05160a4400482f109ee3d2439f8cdf082a17cc93588e111c61e4478188ce88fb11f409a81fb00123de407c8f75051a17b43bc8f81a0ee187a7bcc00900ce007c1468fc509421de4bbf4db586da1ed47bc8db5007e3dfe2cc850e9ef30db43d987b5094a3d2c12c80031eea2a2400f8ee1005e47f27bac01901f23f126dac36d0f661ed42528f4b04b2483c0ff8c77003e11f407c81351f8916ee12c836d06124074145828d0206017402987c303f6007c2dd87b3094a1ed22ddc25906da0c24146805305164074081805d0f8604d400481fb003e1f7c3ec85bb0f8236d46bf8c8d1e92008c0f7896708f217dc35286e10f761c8c3c98d8c9eb716fc7438d2a9e93096406c958507a62e626dac25906120a34029805d203a040c2a8800904b2136c39f8db50bee021406c89748f8709641b68f5a8f831f6447445bb8fb223a412c836d06120a3402e828b203a040c0298f4903f6007c09a80090fb21f7c7ba8d7f0b7634ac89f81ef0bee259caf984790d4a1b847bc8b99071a1c8e3e187230f813de67e6831901b13d2612c836d196a0d041df80d88b7709641b68309051a014c02e901d02060a2c64f939702be059c515800914ee17b421784970c3e19ec8529041010603645cc85bb071a3d243524f759f123a7c0e080109ebb1f7c4504d3184b20db4145828d1a6234ac0318f5ba46e32d27a8c25906da0c1c98d95d1051a282402d80630d9a3b8406c8023021e07bc65a4f4b84b20db43d987b513f228ac36980ef239e057c4ba4f399bfe104c3254f1b8fb20c0c55d837721963c6c1bb8abb06061f649368f3594563c8e30c8d1a9e373c6c20087d301ea369a78dc3bb07723f3c2038205047d3c463ee8f0ba25e44cc80a4f059f123a7c88081b9002139e636385eb1cf13be610282409de307e40e64eef8bd2192a71fc7931c7d3bb617b8ee7876e0af2765c74d05864272757c50709423142753c25723d93a8e8658abb186b321461a4d7d84ae0c0c8598a19032235f2159c25704b62bdc97782b29c6b15341848ad300c238d405e80c10fbe3cd274fc30904ae2e3c5c481091fe53a4e33f82571d7e4b4464b4e7f8bd237cc73dd1bd0c9539a639d90352a1224241a095850d324bfa733c93f08a6062c33e85e9245a0c5c8ce800904c2321c8cd94889c9f128414891cf0a02169a726c2fb199d159e80f80fb0bee1894250840b0ace007a723c4d50862142480f86249c8b13446288507086616aa4c1c4d11a92174c39f8bdf001210c448f89829c7f16cca454e3589a2154c569892d2626412c25085aa9c6737cc22985e90cf6395c09981ad1ec9385e441889904a2385a714c0190b55387651c88d08f9b1f344504e179b1622b444188cf106a35747834e0f8f4e3adcb9f8f909afb34bc0168d7c9c1b095c1788d7718e242cc51a81912e7600146b74de5896a32026efc73909be138400481851bfd3726459822719aa139a6e2d60911d1132646184c9116536be2d98e0e9b5b0d0419d810f1edd32861c6833b1b15309e6508c27115d362e7268d8b2b7536ae6d688809b532934ab4829e9b3310a44784d8d90ea0e5c44f4ca1984e32826c4c2790e7d36166bf87ba99f30c247f984ac8ddb1d843de444782f6111c376863099ef061c8614b179dc644f419e498b81e60414095464381220ace08a852c84e300c4045c54d0f0a0c343f18e26806315342688dab0fb21f7c13887851b7e283417d808b0566190c2d085990f5a00c439d85f10be617d482a85072b6656d44ef84550b5e175466f88e928a62c0a018c54d09a21cfc4c589710baa04542988453086e141c01892ec93171534268926b13be114c01b843725d9190e15982711b7e36ac3ec854d0f0a0bec045800f141a1f7c268902118a232946d7898b160e102422a84370036007403290e70062175401182410c860732581d6a921361d84437886d0dca2c0a583c4d10a6214b408a8d88931706b44c5843720aa33e24c5c01b003a0194001816e856709c46df8dab0fb215343c282fb0116003c50687df09a2262c2f4843308622c1c62882b313be14c425c8b1702c6056400f8c9180b2002258bc4310bd2134472c8621102a28ac3698daf00b2292c2ea80092502008c1204b0798ee1ea467642b3ab6647140ac88b5030a008c72c870d261d022e2a682710f0a0bec6df8dab0fbe1f64159898b0862) (ReplayFast.packedGroup 6 0x31bc78b46dd86ee2b34145970700ce051c1a080330e7e56942ec8f1708962efc46f43e38cfe28221c4c2ff071212242518499094a38ec1f183770516055c00485f309aa106c28192ef0dba43ac504c7df14411b7617f83771df62b121f1c3890912128c2528e3b17aa0bfc50483611baa001c0c281570bea43bc0a286d50d2a467c39f84d309a2498c00781c907e60f8c6b68fbb0db938ee02d84d70a1137561c4848909462f5400484d513661b526e3d2c5250d1b7636e8f1694130e2417f828d0516016c0ab8a0900112b1633f855894130e2426a86568dbb112c9c4448985fe36c44f18dc687130bfc12d825d071200246ea8489141210c425186dd17e201841408fe8941312241c48dd517aa1b52244c3891baa097412d800905fe3e745048bd5190a122436c8bf10412018456286d894130bfc21884a3190a1b645f8820900c23fa21c4c25704b20bfc328867f0cfa0e242518e9d1ff628246428bf12802018481e84ff21962c1c78b8d530e86570471d95e894133dd45044ffb8cfa128c21b86d5208a34fc504863b00c2003c9c843898cfe0e24244c499094a12227f8c67d0daa0bfc31e8639039208ec800448984ba096c39e873b0012106c97790ea871319f433f825d04ae096412d873d05fe278c1c486d5190a1b640048bf1047a018400793910c7a18ec6248ff11ff612243fe95fd21d6552c57d4ffb804a54c409483fc9fe31cf439d803f0fb612246cb87ce8713278c33f825d04b60bfc504806300c2259c00f800f047a4e440c4863d0012312423f802907121f841dd932d1b4e0ff21c4c40702120e2278bc90511b221fc44a88cb0b662f026a9cd5327d93756504828104b6018c4b3806100b60bfc0048fe91baa3c5a7f7c6930c8d3fa62518f17803e2b160078ac49bab17c4361873d003a1264800841b0c8a003c0e74a098be23c5c6ea86c3141247bc57f4dd58e7a135c7f44aff85fe4774ab386de94133c5c17f91dd0be21b1c4b38dd50d9a31dc56682932de6282439e825d00123f54284840915fe192c37d81ab130a048c7ecc0fd021e0ff278bc2ff23ba3c5c7ec8fef1256259c6ea86cd18ee45d414980fd141206f41fe810f07a93fbe33e82ff23ba17c459d86df094614246a4873d1fd3135490495ee9e2f19f417f91dd0be2009c37e81891fd22cec36f84a30a1213542688f169fd347742f886cd18ee2b3439e864f1d3a14227ecc67f0cfa3f6417f80290df63fa44b38dd51fa62b3407496f317320974004847f1b353fa633e82ff23ba2cec36f9001094657bc2848fe182ae2d127ecc2ff23ba048c092896717e22cec2518fcd8a16142426885589f4f031c2c04f97a4660ebc2014787861e15443c34f919176162446c4f79a8163eda67fca310902170426c857b01de1bec2f88cff1a4a259c59d4f51904a21044578a0311893d263ee8a049cd346b43eb4299ab4a0a642c04e6785de2e22716c741299d36d633694ce9a6304cc0ca4cf5894203ec2d54cdf9caa1ab25e1c3171cce062c49f89db02264c0c15d4b87a4165a625afc67f00912b2e3408f9e94233c6c51049f7a90a1f4425e87d289ef31dc27b9242825b037c09680fc92ff0c0c50743a58946140a0efc36d04b236d40ef8003000a2d7c1d284d700b60a347e2877b003a25d621b85068b77009c1e943a596be0e946da8acb0c5211f40ef80030fb21f7c2dd825906da25fcb83803300ae00b41a0958512ea38b400f896714ee125c24e873f0d3e27dc50883d3004a337c838932094230db45658b5f04b20bc446f8b87116527de3148d7f0b9e4d949b88c27118633d49378a1113ee12fa5afc47d03be000c6da825906da2d7c5e18975186e1b1c2f58a91000a00cc146877915d2187a5e1c47d16be34c46da85bb0fb22b2c31493651afe0db412c81df0fbe00bc01e828d05e22a445e193be9a630db412c8b5f08fa077c0018db509ba1cfc5488975006a00bc146877b267d25d612c836d068225d400c8e2c9597077c12c8acb09ba1cfc69885e911c134c6565825903be137439f847d000616ec1b68d3112fe5c1c02b83411c5a25d42f888e09c5b00740ff85a714ed25fe23e81df000609641b68fc5003a00642d3897e9a630e940ef84dd08fa36d43ec87df04b20db402d8b830a9a00c41e78e8d1a560f4c1a08027006a4172565cacb118533be178828c96bf077c6da825906da135c02d8b83051a059c3bd8c770a092b2e6da87d903be11f456588e9000a238470e838d02b600f451f4acb9b6a1f6423e83a5071a3874474447d83be00140018db50fb2143c2698f7f135a38b43ba8cef10290e960ef800304b20db451f802f217a3f120efcdb50fb21f7c2dd825906da077c53b83a5020611f4565828b051a019cb83801b190a0d04ac28b990d321a540f5869b1a5600245af83bf2d3e307426d84130b9e53925afc10307a6337c0898b5f0eee1cfc26d84131aca33d25afcf5b16be33d66bf943b19e92d7e26d852e959736d423e83a50206077c53b87d90fbe16ec12c836d060e0bc43bc8b5f05222b2cb83801b003232141a09585173239a434a81eb032a0e3439f86490012136c9df88e11afe1bac3914b5f84b20db41048d2b02d632d41a08dad0f86001c09c810f003632141e986ad004e121223ec47d03be29dc36986c706da0e946da85bb2e0e25d400385ef2e82))))) (q (q (q (ReplayFast.packedGroup 6 0x193c328867f031206140dc80090d8600a4b7a8d27077614dc13789bd2366242c3cc40c79b8e02bc1c480a3015a3c0470186af0dc21a4c37c86fd005217c417f80c705161cf4624897a818f0494029804126e617c417f81570502002439f908b098e46d426d8c8d07c60ff4063864b035e5bd429b8ceb09d6117a063c38d0cfe031a1f1c1bd181902be2f882ff052602bc09283e3254206c21f1c0af024a0bfc05180ad17e2126478091dd2de60e241f180270df611548008de31f8a2eb21f1d6f305fe17c4014863f0dfa08ec0c4844d0e5e07a41ff87e1007e4cb406d85d125de137453795ae815f0bfc05180ad17e212641498f0123ba2cec1c48e030be20f8c11d81bd035606ec324864b245a02dc06086e10df2371c01491890a4602ba1f1c2ff17960f8a46ccd810f3106c632381b10c9d1e664778f91184918fe2f8843d0e5e00a21f1c2ff07fa5bcc1f1828c887b46ac10e83af00510f8e00485f104b2095c21d8c4923564bbc35686e10df202be64680ae818f1ef406343d58f76031e4828bdd117d02be8d98d8511d102b600d801906ea01749a086de81470bfc1bb80c70f32028c36689670d9e049c02e932f05265bcc8ba825904ba002405687db0f5203f405783fd2422043c1ea80df09061cba057c23b037a06ec787810d016d02b62038401047606f40dd8f3b1e1d028e17f80c70f320f8c1bb8389015a1f6c05791dd05264d0414696f322ea29ac701873d04ba401462480a325de07042aa8f6b2d6902be05687db05fe031c3cc83e306ee0e2402e805314563084004843d283202bc46c873d09b6377c1458de31afe051c6c088ef0c7e23f246cca2b1c06028e46c8de328321cfc12382591b02028a46cd2ef0303191cb889106815f0e24063805d1456380c0298c21001202b43ed82ff0f320f8c1bb818111b24bbc26d841b0932305c61680af0a6123661c4837707c6031c17f8799015a1f6c02e8a2b00a630843288009087a50646f188d90e7a137c1458d7f028e238c485863f11dd236606382ff0f321cfc063838907c60bfc3cc80ad0fb601745158053184209641238de30ca210f4a0c890b01451b0e0c481b50eae00a20c0c053001210f417f83ed03022a0c14590292a621cf429e8de3048e506463780a28a7b4bbc32786dd14b1060617f81c10502060405f86c30aa9060617f80a7022641340c0873e887b0bfc12b818b1d7e4a1c043873f00de44846f1899f0ca2242c48288cb1f522362056c2ff018e1e641bb8389087a02b412b818b1d7e4a1c8ba8c93014244840de8406887b0ddc01f90cb094a169c07c9341190902b6063837705fe14f433e8c85087a096453984a517e2007c11e840707fe02b4092953114b24e4221ec53d0cfa0bfc1bb828b041210f23ccc73b0be617d4b878acc8a7b031c29e820902ca10f621e86d88a7b0ddc17f829300ba29cc252801f047a074c0568406818f0ddc17f80c70f3214f247ac649245a1c3229ec3e3071223d4063837705fe30f41499341051a5bcc8ba825914e6002425295fd17e203d42038c85047606f47878c3f1e2e14f46374c3d818e0e2495b8a7291eb0e2417f88f503163afc943917525b6371c0468bc31d72019c32786fb190923d61f18389187a37042ad88f49b83031c1bb838905fe29cc25292b705260a34b798bf10e764bbc07a864b0356101a61ec0c706ee0bfc3ccc25d159a0a2c02b8209003e10f62528a72818f0f8c1c482ff018e156c21e879911ea000c002825d09ba2b3439f86352b6923d61bb82ff11ea3134145815700124bbc61e4c4d8e7a096ca5348f586ee0bfc0488113020e0ff40de828b0e7a0aca3ccc37704ae3afc649808d02ae002475c86c389b61cfa21ec43d1d7e4a1c8ba802d1f5510f63ed83e30712031c33e853d18de2392063c7db06ee0e2417f80c7087a1b0c6b087990e76095c12e900525de441c012897110251e661bb82ff1ac21f6c1f18389159a1cfc52597070be63b84ad992d7189a16bca0c87991b0e241441a88f5110531362ad852e8d870bfc39c873d09ba47b45668c8500cd10f63d4837705fe17c44b386c300ae10f4145873f02ae4b0a21ec9670f521b0c02b85f10d8e1b341c4873d04b6002497786470d2610f420d4ac59b821eea36ec11718991b0e2f886c312ce0ddc17f8293051a5bcc12c825d00124bbc787864b024606ac7ec40c78f521f6c1f1837707120bfc29e86dd0be2259c36386c31baa0a34b79917504b209740048f0f024603f40638ac49bab0e241f186dd0be21b0c4b387db28961ea417f80eb00ae03c471d873d04b6096412b828100120254b0e85cf1afe3c5c6ea8dc11e1e29f408c4f0f8be200a46fd8f0e9c771b744b3805701d61b1c2f8838907c61f6c29e837705fe0a2c39f8157133e002420986470c961a540c583411e2e3606225890a8dbb1b743ed83e306ee0e2417f8d811c763dd62f491ec9c772f5439d825904ae097471d9483220d38ee39e873b28960094b9f897122ae35fc78b8d871bab20d444188cf117e0b547c54d81990a278436c46dd894612646ea86dd0e761cf46c090048dbb00746ea80270d9a22d40f786d10932006c1c483e30f521f6c17f86af159a019c01692d70db937561c486d10d9a126400e801b0fb61ea43578dc707c614f417f800f22fa303c0f780290dba1cf412c8e5f158b) (ReplayFast.packedGroup 6 0x3f7425b86a6975b17ac7368a911c3e099c6a64bab9b86387a5c0d22d0c9637fca41947c96d719ec87a89fa961f252452545bb804a16ea56fc25906812996675879e93db1ce43a7c6a7096e1aaa35ec6fb1a051aee39c84db09b2181635386ad093212122ffca03116513be1798a3c888712842834429877a3dca136c5530612018405e424f8aa60c3c3c2415185e24ef45ff81df1d1a38346334131804a009c1e8401791be176c474875d1c421d3c26587370ca6067427282271852181409886bd0d76005c6e44131833a176c3a784cb0e6e091c329842913da17fc35e86bb002e13bc136885e802f04c42c588e902a2005c532824f08860002277c74f0c0a13bc0a3804121d911a613390a288cb040c2d281df10be22cc2c281030b4a11a43ec846511a23b542658adf105201343a98b6a95bf23a418885511542333c2df865111be089c470875d0bb609b63a9873713da09b42774465820616940ef858508ca2c3a40fc3410676043c1e944658206169423487d908ca2b7c12f913f15fe0c4440f4aff9afe238446188d11daa578256fc1030b4a11a43ec84651afe23444508ed51b89293627189d2941f32143d9473194ba24ec248ca5d0fa648f46db446988d222ca247c4cb11a111a608185a508d2077c2c288d10996217c3a984eb09ce01341139565105111a629b8f2b19a9119608185a511661f7c5148cc711c21abc2d287df061a329c5fc88de88c748cc3ef8490888f0cf45c080ef003d0fb61b38939198e1f7c3d786cd091d0a8612497a683eb41f4b4d41a986ae2eaa0d1c2f1206605940d08257208229e4049851d1789068612b82f12082008c08981972165029e8198257294a05dc82080a7005a56cc839900b0862188a0bbc5e915be47ac31040818cee067433d80810efa15442a68829001605dc45082e314be2d540a390fd279905de2a888290cf623840ce815310ee4f343b282d12bf206940a38d19111a29341d08f1111d1054e2a8877d0a9a5d0433d825721fa410430d851d1881052eae98128810319ec0ce80110cee2bfc4748e3102960c0c529808110ee095c3068d3d02a605cc15d82b718ea4b14145828d02be186cad984db089e365c29641538cf60c0c764860d04ae2384474875d1c6257e43188ed1087e054c0af861b1dee002426d841b1a4e14b423f85d482a743f46d293d481032384474875d0cee05dc13585fd033a00440bd84471e5e18c438e87310e6606841168231010220a400582d1034a01cc0fa815281030c0c5078a5311d238d403c8ceb1166020402084eb08c613ba040ca5306064d0c05e8127024a0fb4037808101b20a844b1888c83432384474875d02f618c421f8f2f0e661cc438e8303141e239c529819d0022068416888291c6a01e467588b30352051c0d1846508d2139a0d4cec3111a2be4150834500de0a2c39e8530834305ec3ae81a7137e068400583a1028e20a4761888c82972bfc4748e310cf6238433b819d114208d40d48877279a0b2c0a58f2e8353228433d819d002206a257fc67b033a004433b9501114208d457f887703533a7c12b82f10c1a20a40d48147221a43f257fc8a111c2067414a876502f60b2c35b93c7034209642f58a91028e136c26e93a1001206643fa404b8e96132c2a3835309ce425c02580451ef9285626f8a1494df07acac34a6b90ee28de5e0888c937b4ad40118e9082ab055477895dc92173ee4049810701f923663588b50904717d40c78da30c911e66310861f02ce28da159c5e914963524159472b90462392362d14500511b0e104816a8c7f25c4a4344e98cfa3dd2159c2b31899117e39e8fea87c717c437c8cdf1f91072e2f880270df641e2063c0c70cfe072c98d826f07c610f62f8849923463fba1f1c0c703964c6c17f867f0f0a17c41c483e3094610f439e825d0012106c2298556887b1b2400e801b263617c47e2806700662f6a1f1c0c703964c6c13780a307120bfc57f83e305163b4c10486de87c70104675867f0f0a14dc12e806700321b7c5ea841d09d222ca1eac90723821e7a137c67f14421f7422685f101460e24287899f17b61cfc0048f0f0906397c25292b715fd072e06385f101460e2417f86af06ea278c80f83611e0212640e5843b0e7e1384362899e83970d841a293730372239a063c0a307121abc0568f0126e602bc1a289e3203e0d8424c80c70cfe28846df87dd07ce4a1c64681cb1afe46cc47487bf037255f20e5c67f0be210ec6ef873e818f02bc1b083450712028c0568f010d5e031c0e58fc111c9072e0e58d811205072e357803f26e6530a063c361068a4dcc06388b1117a1e343d040c7818e4dcc2a28903037335043d040c78896031c22581b8818f1cac6a088f1117a366499d40af85fe02bc02980c70012096c92641b9839626f2063c0c7015e104c0dc82811365072e46c8d81117506e606384511b8e10442098453015e028c0568f0107120bfc0dc86e10df21bf431c8645191a00a40e781cb016208f45068b3b1cbe35fc8d983d483730bfc06380af0be206e4324828b0822114400385f101460bfc12c86ad1a4a366c21e8ff10476417a0dcc0c70822001c0c490e904b2366a063c0af00a60e2405180ad1e02380c2f882ff018e1bec0d8864f030a002423f8c490515031e05780530712028c0568f011c0617c417f80c70c8e)) (q (ReplayFast.packedGroup 6 0x1a046df80310c86192c6f991a1127e25bc0b98949001e3c8415388a11ea23154625800926424a5471c46438c861a0422a85e917d236fc00789bd05f600c422989dd02ca191662a8ea08c8700c42f4868108a627740b29051129200246df8173031619140d68cb11f3a190c3ec873f08d2091c4428e3990ee179454f88e8910b21bc45688851c7230527a8cdb926993cee12b825d25de283a79ac5f11f761be45fd81170ba227dc6ce84b916693cce2a68b069adf0ae415b8d6f0006065a791c7b318e6384a583c52d0a622c1c08a91c50a0d3b86acc88be9d53092416297949073214c41c887114062072469c87511a6210c42e88271ec622c2243c8591136121c41f4e7b9ea2216a6d2c05308d9121e5b3888680d301a42c0857d096a121c2f98c4a9b331f4408b87ce8bff217c42285ff1051022604480089b13217c42288df114234f65b3888c9a37420445f47978f2e224c3cd88d691ab12b42ab48c7918e16cc46a4cf99d52234a4afc67f12bd313e3ee90ce987f09641b68f7b068200bc07587c2987b26ec42c4c39983e20fa58dd00f14ba5bc42484a4184ae0ae452081070295111e252901f088d2c566ea87d094f3097c93e82b6949b1b8467d4a11a1663fdc4fa4a0f9cf6191a4f7c25b1a7925861828d1a8f832f142e389492b39014e02988b30e8a23923a9cc390f691c6e1bf8a0e80a7014cb9688b28e3344cc89a8c4f0051190e6718c4c8acf30fc2b34595827a2932029c8b30ea6014c42f449f8fd62582153c5e9060e05942de81d3040a27ba13ecda513b909be1818f9f0a1e17a47c4800f0e4225240b285bd17aa303c13789dd1cae53749a6849f0e19014e02988b30e96239a053cf231e01014e0ef8053014e19ec340827d00f200441848b730aa21f7c3ec8e9f054e190c61b85951636247a2cac05d0b29190e2f586c71de637f4321849508f22034802815f1b31190e38c871b0d4a1b8431540a780a63e240078a090c860bc4053816519260df44f740a78f82190c53c82f100a63e240538ec92016068a3e0c64300a61c844a48bfe8c87014c504872112923e2400786430f8217a47708f7313df059479949bf91d2223443b8889ad2630523e0c0531f12282432187810fb2003c0ef8f2104960a9a321c6430bd2077c18386b68c87014c13e8721129236243e042a7a9e2190c15347c184fa1c8418381df13ba188c2048e7f0d6d1c8600385ef2f1d09f613e85ef04b6182e0af97410ef23dac1bf8a2b13de189213ec1df04fa0b0418182f10d02182c5ab88450e421c644df88768c1719ec470427d8cf61a0413e860b0c1a2aec47081df2691190e3dc8d8b142109f602989490cf6077c3e0873f04ba0024444827d0fb21ddc4748d8b14222634321853094231c6438d941e84fb097413e8a1104fe4adc3da4a11852628441bf8a2b0f6109f630c827d0f6528461498ef3203e10bc312488986ee1f7c5398abb256e186414947c180a625245e2405391120bc412b80532e821f0433d86810c1a0684820809300721cfa3e0c88900a6155c53c40539112284417887c120662c5402e8053145600242f68ee10c3e10bc00f4b1585e240ccbb9825720860a3400887ab143e28d405b810919f1287e03f900b1f0200223e0c8890f821ee4508825705e2077c38c871b0cf61a0403c8d7f162a44e40d08ff326861ddc4fc8a1e962b077c3e0888905e2284433d868100f22c541bf8a2b1de6183414480530c4a10bc71d8008962b1ee46bf860d04ae1c6438d828b1e763cd40b3815f00121cfc61e8a1e9423095c17883770fbe28148ba89fd19e20a2c33d815f162a155a444c889061228446c3c3770fbe282479a87b294231f043dc81df1b161c6ca59888906121f043dc81df0bd219ec7708aa720663f6473f8a110b5e35fc4d4899f21ee056a508c7190e36323a444c1df11121f343e081df0fbe53bc4fc87b91afe1c646c3488990e6077c44487c107421c6ca5981df11120e842f4867b142223243638e5908ce187c7d5d7892e7e3f72508c7191ed91f064618a110cf63eac3e097729f571f047d54fd98bd205942de8a2b0f56346a7d5ca110cf62a9c51081df0f9938ee27185d29423077c7d587c113f223a471d8f7d142227dc8958973022e17427d5c7c113f25dcc328871d0e32254c9b04f7d8d022cf27bac60d17893dce5ed92ef1cfd384e3d88e130f653dae3d987b5145618648e74f1780ba3c5a7a5cf2f107d3cee0298f1785de0a32727ce4f0f6d3bde01f85a69de310244ee49f99e961b1c80c89f913de03ec48f4ee18da61722769c5e91c3e39fc7b2845129053b0e27197989d2317a44a484db2f1d394e0378fa89c771f64706c7d30fa25c0c6eac4bd0ba137166bf87c49b831f7c6784db78cee36960a38a5e9b3325245484d8592922f7a681cd0300ae03241468b9901fa0c0cbbd4d3d84b209748ae91b09a070c2493b4c758d02003cb50442b8dc210aa637c0f1047f10042038217047d159e2f586c713f21ec407d801f040e159c7294c678bd61aacbc48d15134a119461b4c4d8be219ec7908e590d8e077c4d2861f0f6e53742328e76988319fc6df4c3f8d9a1ec44dc84a11cf130f60038417236130b638e842a984319ec4c84c078e32301a4c7d5cd2b0a05044c74c17800e17d46ff4c0d8c2a14225fcc5eb0c3e1884bc48d151797) (q (ReplayFast.packedGroup 6 0x13444598cd510be20a40268e2104fa014c26c84c708da22344b48ceb09d525a6263882909a222cc4228a0311be014c3d7848f07561cc2305c8b300a6182a48fc14713b9234e4a4896f0a3616fa2f2c68108c109f642f809109a2136426d8739114223a441488b31c42209c47388d3108a19dc50188df04fa123c422867701221792469c4d909a2024445088b311d23884414804d19aa209c4738053098e08bc305c22709d91796305867b0efa1792413d1491725206e5c988e6875b07941d6880d8686480419d4645a17622aa28cc73d0e72327221cd167106905560aa8821177a206a0aac15505ba0b6441e415590ae0b8c41b409189b213444068155012210e428c864523160f0438c85cb1e461f3c35786e1104e08bca788885aa0e2282413cc350489191641389290c89209e0aa84d1101a136447084c7012210e4322893b2266014c398885e8c8b134440686448a3320340dfc4d109b206fa21cc7d9037f217c67588a111ce3b3c5c9409182aa134426c84c7087202442e587d325661f6428c40918872055440684d100a6136426e84db12921cf4263873908b206fc3e987d70fb233ac413853301223aecb818689123e239a413c7d9001e1dec3bb88850e16209c4de972f0276074c77c82410d56007424248278332228467588e710be209c0a3814503d625a2413cf67104d22163ec87010a33239c470805310be363c39841bf887220344a4873d0e7214642e68029110a1f443bf87831b4606fc189488589a2203426c85cd00a61f643e38ceb0922239c42f8d8f16122282398c8772cc2238a248c94924921aea21cc4dd09b610e42e685cb1ffa583221cc80d09a2136439e87d30fae1f6467584391f5e239c4be849088731f4c268880d02aa13643ec8ceb0fae10e437f88e70923217c6c7848b9726228221cc4db0e7a11644c2808f217214ca0aac9490e7a1cc42488ec109164654014815503223eba0aac73109223b0424581550fb2203426884d909ba136c39c8313087219ec74389dd0a365d0a245c4dd09b614942e687c71e8910e6469960b0f1a33ac029932d19050556398849109a213643ec85a519d63b04261880d001e136c4a4873d0e7219fc828896f030a055421c8525233e465499689d90482122c36a81cd094e330c00f8885018a0d0a442c05318d2239a398c9490e721cc43e4898d110a297e0c2919e931b462c22a8b34910b1cc43e4888509b213443ec8ceb0f96203426e83131d0e582c4b4893b078a1154048853292d3014c48fcd412c81221639c87770a36191a398ca5d2316203444283130f0219ec3988d889163091461a8f22910b252433f910b12dd20363ee8b1b1019209e41388b110ba21d44b48842902730f4430480d901a1f74268805309b2131c47088d110be21dc76a8249110a36e48978812910b203443b824909b2234476a84d10fba014c26387d3230e44cc409cc6b11c520363ee89fd0a325cca38bcb8b11c5182e38b848f0d5e19ec117860b0fbe2032305c7170d5e1ce439e894909a2182c02984d9098e19ec247822f0f06203417b88e111a2238c42f88771daa5982406c8e11142254c7c288448e2f1ce439e894909a2182c26884db0e7208bc38b87b10f062ba43128147101a0bdc6638c55105222cc42f94651089203632888291142297c42247178cf61944247822f0fbe1de42f2c4d111c21cf441488a11166238c4a9885f11d221147108cd5009a0b643ae8e1910ee1ef41c682b900de31ea247c22f0bd61b1c150867b091e01e42f285670fb21f7c3bb87170e12252426d84dd102653744068d1513da1a9c242870f0036125c011822501b21a24b95481389b625243638e792072444c5748c73186d1c5e36385eb223a39e475686a48e1314b429881151af6175425a86a48bcb123c15085eb03be27e43ec87790eee2634ba0894915222f14296853104ba401a247c2a10cf61b1c2a684d102fe2a443ec848f2042360c6a581df123d123e33d85eb0862367c01b800904c2050404886ab0d4e008ca2142a18d8e08bc72c82a108d215342688785152209e409b8bcf1342038c5fc44698bd61b1c30f8e591e4253740ef8e76854317ac363861f1cb210c4217840b1e42077c633422f806222cc018864300f2123c01886811b7e3704321822f0bda003c2348cd509b6014c41488a110be013416c84ed083a188c0a3885f05422dbc43b8c1d293911a6340824b060e3a9a230c5ef259908be23081730c8623841178c5d03061f644a4800911d21974131875d152257e2117c6810062190c03c88d11daa370445088e108c236fc26088770eca1914232822f245e11a43ec972f11d239646e944618062190c6e086811b7e11842f284c10c8917966df82fb001e074495a82171c024674004458b8bca5b0c42b44c18d0236fc3d24461902617bc0048461045f00c4232922f0fb2077c6e088a1125222cc4748877045e2a6a230c08d2ecd08be34088e90c862384018807911a2217c2f596931b8222846df882911c6014c2db85b90996013432e854709d613b4260858b045e1c5c2308708902700c43408469234d190e01885e90c8611a440990510011204e321893f03be00c434084650bd236fc00384db08a6359460e91a1110a204a49fc7d90e6122162f48c4d0d8e10bc5789261094d204e7a8870d004a204a321c5e91b82) (ReplayFast.packedGroup 6 0x1edc076857f0b023ff426c84df1aee00249a68c71190e323452f945482a300fc015850f00ce01e475c81d9087632b439f81512bda099c26f94550012323464393eb07a1054601580790cfe00fc287843b195a1cfc133899f116a0614386919e80cf07640158079007e143c2438067087605441c0827e890f006c6428e3c82a307640158079007e143c21d815104ff002426f865682a307640a84267807e008c6bb8b4682a300ac03c803f0a1e10ec2fa815083b300ac03c803f0a1e099c3db8ad903b2016400d847718e6019c004900504fe0e06183893484ff00fc015807903b2016423b80090bea099c3db850f15b231cc8028151995a054489141d984ce1edc1a2803f15b200ac03c850f0cfe19ec0ec827f11be51540aa948f0e52121c35891de84ff099c3d88779005601e433d867f0f6e00fc56c850f04fd076613387b10ef200ac03c867b0cfe19443db803f15b2143c0ec827f9c7a0dfc23b80670012401457689d3195a4ef48914267805601e401f86af09320164328867f0cf61b64642820b0f6a1de44f087df03b300ac01f850f00a6237c5b0848680b301643d38eb7045506062298d6480b312dc386866f00463ae46fd402b807e25a427284d30b32099c2af802b23ce40847ac85530eee569413f87b7030228ac369806300b2124c2d78d77269a383c9ce89d9120106062cc84d304ce00ac7ac95a504fe1edc24c91e70aa606046a281d91555060601591e70aa6003c133855f0eee166413f87b709a63d64ad284990db208243bd820503a61f7c3ba90311ac22c940c086b684ff00ac8f38553001e166426982671eb256942af877b0eee40843ef803f0f56032c31383810eea38f413f84770e7e002409f89d3039e284462f43818b32134cad28d45155631cc0eccf0d2d9d032e07b820705120e02015ca8104ce157c3ef8599007e500499c80e318a2154c3bb877b1f72003c0158433135a4d9406587ab1de603b41c08a49040e080c0ae873b03a641040ec40cb807e166499c89ad26ca10c4007940109a61edc8298a2b0c3a1cfc065829300122e3409e81cf03b325b47f18f608057099c2cc933909a6329472f857b0c0e166426982672802038c652857b0abe314472f85d1097212f43ef803f026212a42d793390aa63ee43bd8777018613944b88d650e76414c75b82b90f6e00ac1a288e3007e14dc4b48b0311322b5ca6c81d911052a061338f5d0abd26b62cc84d3086210cc2f48dff14921cfc09e847d81960022133c59912722284471847d0b32134c01f8a810a9a154c4d68f59153235146bb8f0d0bae464c13380651fea2aac00c833f2f3207ba133c5990006099a555c0651fea5c924d6c9bd15021ddc2a687d50b32134c01f89692672033406a80d3135a32942bd85af1aee17449a684b9273a4dec6b2800895031f542cc893908fa134c01f89690a06038c20e9339019a35144d68a8115562ac45788031194a15ec2d7939c95e33aac3a886b118524eca558c2fd183a0d743c24aab8dca2184558883700624f92540c59909a6140c99c80cd135a034c23e80d50faa1b944b4937b29be00242d785f30812307431f867f150220dc558886095035b6c7aa8b490ec221e24b4c969007e24a4a2949d996b62b5a4d6c433145648c20c0c0090be6134c01f8f590302104414c426789a600fc06a8267135a3c346bb85d7232611124dec03f1efe040c54087b50aa626945dc8f1492df0c4465841698fa6296c0b4940c88c71f6488d8cc707621294231496992521e5a35dc3412b0a07ba294d22f18ee1b4c80d403584be0f042c387d1097a5c0c38591f5043e3b5c1a18371006a03621d6c2210331005e0df80910aa2134402984d909ba136c4a4873d098e1ce435d8629002e544c1878ebd154246cca1d974910be1794008846d0e624f6c4468085075a07ac0148199028a18644f641bf8122252439e82fd0a522b0c00840178122005c0df80110a5221da0dfc9490e7a0c445618876802f1aec048855109a2136426d8949037e25a479585e50fb222cc00b88d092d306fc26886bb0122154426c84c7052a18a402988d110be228476a873112d21f6440d88e892d31dfc2b3868690371d94b1447eb8eca18a442b886b0fd62aaa35dc09104fa310447045298aa2134426e82fd1aa109f613e84d109b2234442f88e111423b542948ceb103514a60488011108a14a417e887710be228416b855109a2014c26e84db12921cf439c82350d7619ec4fd82a113ba1f64b97813511d22fa4916876112d23b3423683450676223235dc8a1046a19dc43b82d709a2089c46f814f0d7650842ee88e312d223a43ec807a92d30e5c1ec46bb914213440298949068a0d1c446893f1db6238c5378cb703d6043c7b785bb0d7514a642f88a105ae13644688ed501221544268805309ba252439e8aa127b61e0c7438085010e14a411388df046a21dc4ad88e70fb223a476d8761072e238c5af83d9254222341a28da103d6207a13ec09109a2014c26c9513061e3af467588e7154223a4470867b173a237a048c4d109ba136c4a4873d0e7209f441488b310be013404888e10c16211416e8a0311be19ec4ee972f026a192c28d877f0f0a1f7c1f883e911ce0cec469cec51119182e18688d2812313444598cd510be20a402684db1292131c04885e50c15024604888e90eba)))) (q (q (ReplayFast.packedGroup 6 0x154c5cb810713364c4c04c464380c25522303c5530f09167e6528d3f1fbe1a922c5d6cb001114f6295836f135637aa295c7b50b462a220a7c14f0ea22e12287c5f10df23eec5fd8f351b320f0c36285d1096a2752261c67b1bb627ecab2867b0bd2154c55384a99da638445c044998aa61e0a243c7d90efd118600384531cfd0ece17e808707661cf455a894887670bf42a88e23128611541d9811708c21cec78943b38e0e0eca230c5511286115471181171e26276c13082630a790fce96d83b50c9618fc15a92bc87b70dd41fe43b3a5de14ac6434379822e495a14cc55112d601e41bc806519fe1134014402d80f21e14269802b007e25a483f82990a0616140168901120e0f6c435402d80f2134c3c2907f0a061614283802b007e1e0c3f18ccf053219441f9802d0386534cb448d830766475c0b9938b2c7e55aa016c4d3147a00b483143f38ca232ea1edc6b31a750a6603c84d30f0a41fc281920b005600fc3c187e30faa0dcc0b38b25150650ecb1681c28363019434341ab95a6154c0308f1c80cb016401f802b2e910166696802b007e25a433f837b07b6003c0328b3d060e45f4a0586d50fc6303c0b781ab03a601641a2836103620a6447f8881069a225a14cd25111bd06c6480898911e5016602c825d181101660f881612416134c01f800900b20a647ab84090af64d340d84299a416134c03184ff003e255426195ce8357134c01f823d07e6482c0f888f503560a2c5c18293200a016414c41f18e76302475c416f95e60fac94340658cfe34b41bd800f00ca0c340b781d3028e00ac47381f1046f19a446f41f191c62d3446f416f845200fc015940b2d263eb446f40659a5a0dec1ed800f0a9a19fc015896908c2305c115803f11ce305c007940b046e0734661920302de0064032873b090e207c89281f080cb502c47394911bfe192c002840900ca51d47ab4487807e009c646873b0be6328422b93f917da193211bc2370482009c10c8ae1288108de403803f191a08dc10188f50e7632846f093f8845719fc17d822a88c30f6c696837b02e6062c42f803f005615344b482d908c232342438821218e2272243c03f04920a7454f8d0085b3162c40e885305b221ba230c8811b56214c497886e87b719fc3bf85bf061a00ac1c0c03f0fc5054626981510b064574976437b8aa60c442df437989b215440428fb484d3014c3cf42458cfe0bec7af800f04573ad4579820102dd07c642b85e110d6215490f885a82a31384002802510f904f664687bc80b300fc23b805880cf1cec01dc25b1e7500ae0a880670b3a167c4d4802b00f200fc287867b0bd21b4c30f815d133e1cfc01d8971220e1024574403b933e00fc01d84090ff2441a01dc99f0456002401d858280ff101c1ff81091f9d01a63af88c280cf019c0158079007e143c03481f11ebe04f403f80111ce61cfc33f818b0012257c9168411157d07c6015806700d207c417e8079007e143c39c873d09be1384004819105760adc0418245212a04c4b3787df1c6e4a5a122c4571d9a3d1209ec06900ce00ac03c803f0a1e3d7c03f873f04ae04f203fc2fd007e1cec2f98eb900fe0ae415d92fb0c6e08847ce83d0827b01a401580791ebe019c17e803f0a1e39cc1228f9d027a15ec4b88abe827b04f402c424580d200ac03c8f5f1ce6002439f806703e20bf401f850f0cf631644aa82690eee1ed41228a1306f626e421d4269a7b632042be90ab285d07c617e807909b2544c2a88c41010e250c7828aa100224f6c31a8e7280d3019c0158079007e143c03484d91882054433d85e914963e24a8689dd026e3d920a8c02b1a5901a6015806700f207c44b78069007e143c0ec87df070101a6033802b00f207c44b787df0cfe377c188803f0a1e3f642f481510e7e09a401d8581027a01a20f8c03f191a00ac287805306f253bc56c87df15ca1abc53981f086f300fc015850f06f20e066468d8b1bc10de601f802b00a62404428867706f223cc3ac89d086f300fc2878c8d295a01e433d85e915821c84a6e899f141e15ec25c948280cf00ac0338d2c83b3076445f427f85f616fa133ca0b115904f624c891c80cf04f403384e1005601e401f850f0bd239cc5ed873f007616042be8069102a006c61041d9a81e240209ec06709c200ac03c803f0a1e014ca778ad90fbe28a464287b514e6284c4dc85810876453c39f81d918aa346c09e846d112629d4443413d8ec204f20ecc2f71992281209ec83910f1019e0158079007e143c02981d91d72019ca778ad90fbe28a43578c8514e610ec656813d0ca239ecb57875f03e33694674413d805601e475c81d9007e143c03394ef15b2321421d873f09be00243ef87b5195a0de45148a7328e6014c5028823191a07c40a2817308da0f6a033c02b00f23ae40ec803f0a1e019c33d813d145610ec52487b70c421cfca7b8c72827b00ac03c80670cf63ae40ec803f0a1e014c133827f000e0e044b8922d0af615fc0b9813d03225cbc26c80eb01da32346c5829108da05546d4886c870300ac03c81d900ce09fc0038eb90cf60e04656813713b90e060ec802b00f2019c13f8007222109fe33d8eb90012267c72f857b0c7e25c422985d084cf00ac03c867b0c8605444cf8e5f0af625c42e841518cf6001c2304067805601e475c81d9007e143c0338151190a) (ReplayFast.packedGroup 6 0xe341d680a7016a0ec489783bb00521bfc3e784b50d5a075418f88f91102213c46691d310650c7e446831f10bd13065858ba8816b015c10986c70d5e239c05a8fed033351c43a681b8816b17ac49d86ff0f9e12d425c89d50d5a379c00483331325029e78085eb00be436c2a9877f0c32185c6a5899b0a161cf426a8009203e03bc07a814514de02e40f3915880af066412c825700ae1b2c78085eb014e0c1c125816518ea333c7be8681098202d405480b1052643cc31180ed29ba251412ec7010dfe251c01440a78332096c12e800904b2095c39e80570d963c0405380630862142480f80f50d6e0f5618187dd047d029e0cc825d04ae015c10986c70d5e13141848011014e3e7c12b825907a9029e41083091e02017405380f3268602dc3bb8f7690430c24780805d0aa22a8406080f3014d131636382130332096412b80570d5e131478883d48f833574410883d05a221ba262c6b70aae5402238cd231139068e0298b388333066402b86c9206a1f0423881a30bd61cfc26384c5196e1f5c4a4870d0b5e4dc45d493711616230a262c8490d92015c0cc84c5206a1f040d185eb0e7e3e641098f010d8e0eb41e283c30f9657fc014870d0b4a340c0048413082e12fa424c05703321b2481a87c1034617ac39f8f990fa21f3c1d685af2bfe252438696a68f831c0437f869500520f1419d4199834617ac7cc80570f823b443bc83030d92084c2f5873f13ee441436386af033221243e887cf0d5a045c92447c1834617ac7cc87c106061ada0ccc5eb04261b1c35787010d2a066442188498e1a014c67581ed11cd210e0af81448f8317ac238873f0f0a40cc4a485570e1b35247414471834617ac7cc82130d963c0436486c70d5e49cc9978b2f07ab014c675952f03db35043cf41a38bd6015c39f8f990d961b241788ed1206240cc0d090410072068c0049273082e07b41e38c890f8107b60f680290dfe1ab202bcf010d9217ac2388259206a49cc1ea82f1164a3b441468057034513862d98873072e22721eac5eb08e21b2481a83d509c236141098f010d8e1c341c691b3296623a2386c8e704b246cc3578b99019200246b885d780a62992270c2590bd607ac0af8cb72822207a1eac5eb08e209643649273206a1b1c10986cb1e021abc5988303051a242419e838d19d65d048d98bdf129213841ea44718d8e084c8d98f010d9211c403188e90bae2cc418189e30e7a095c149943b0c3a352c2a68d7f2795175e23882131e021b1c2eb825705e23b44abb45d791d246cc6c587e3296616a62a684d11c4e185c6a5447188e2095c36393630d8e084c357805323662992238c0530d8e084c8d986cb1e021b2435785eb1f3211c476890310b52278c997828d19d6015c0d1879f2876241c47c957d2bb21ef22d4cf992aee11c602991b306060bc46fe952f0f3e16a423885891086197c2eb4471a87611c22ebc8431e4e227a2d4d34b116d15ce203870d080113868d994b284271b2c01f80d5107213842b982130b5115ce270883901aa00fc3658f010bd6221c33d8213280e21e42b980c706063a1c819899f00122ffc24188b5157e155c0088d670bae042c40ec0f9016d15ce36580d510721384109867b110e00fc36387e309862a4a270c83901aa00fc78086c90bd62074a71825710922ffc27084df0012057c0c893d5239e40c40a282ef0d361a54af6857302620afa424c6c711ce0c9c41c85eb103a538c9f882571092239240ec83901aa1b2c44988ed103a084c7e048498e82290c9f682c10cea47b432d884891db00fcb13481d90720354365821300a62a5447242138bd6134c1098d491039224e278883901aa1b2c44393f111ca224c3ea48b589be2f9a449c74120f5221e26c85eb110e120c5f384532d124eb439748878bd632b42e9900290fb39cc737800890f3120437d8cdf245920e636380d50d5e208e7db88e6903b174c00447f9ad8a35cc44b4471910e22fc77088b72d8a293a109c4d3090610c45c340d581aa084c08140d591ca084c27886c708e250b406a8f010d921abc2f5881d0ff21d54a16803f0b5e208c41c8233293120e63aa85af019a00fca5082332c2d208e066834514de00fc41181171072269c2eb802909b229144c74839822e0d1441c9585005228c447648398ad20ccc47686ad044a5a22411c34510720cfa40ecf0108e20354363803f285a1f8410980cd071a20741a2833f067a1a6c39e825f0b02208c41cc8ed03d25a22411c2c10f4e245240ec4710d8e50b427886af0ff324a43d042139e020334365821289e31b1c473421389a6482c2c0848303e7268454840d588e23c04066803f0d961b2436394ed042603543448a6f246603ec2be857f09b2120497084f1110222ac45e88cd03e6240a278c90f11ca13c443b40d59e02033450a89a10d961b1c0fa80d50012407c07c84e11a0911c678080cd0d9240d45378259298903560fa899f0902160c07780d5003e11c400447c385d2250202dc0f918ee166402d81fb0f851e9e252840107fe03d4102801e8eeb4b749924759a19612943d947298e760aec09f90408e1b085c95146d980c2432c180925f23ba31da36ac08705fa00447648e9f27b5195e02f859b0a0909b603083090aa600445698b9704da041c32b866f01323da412e84331df62abc147466f9c6a2dca32bc26d0612)) (q (ReplayFast.packedGroup 6 0x316c3998f2e8dab154436a4929a5a6367a492cea7208640cc491c5ed2d2d24766cf85068a5714ac65f9018922b0beca12490baf12204246ec673299d1e5e46e87968ff3225c3fc803f1a8124262cc94c692030edc17983fe91db48ac0af8b4491bb00fca2948bb8be617d4ad948b589461b6a1c4c3891dbd227e08a92a09127014c7c88b04910f1f643e846378c6e064443ccb450e7d047e171811e90df1d0464146d587661b523c5c68f0f1500d601f803490cf00fc492485d8e663bfa05acb450169130628684c0909b001c787484980a63722421d3f7279520c672495a6904318a4b90481789a62e1a406c7691b011c7616b898080fb044403e4707a93a3a82365d0052e75029e26d80a6836306c419345e5800e1792364c78f1835195e3af8dae8c1713646ef45d384c22b0a2e5c0cf126d171e4a495b484b7096c42145a989a6195a2c5c2571e2d142e3af8cf289bf137c4aa44dd89a64ef2262cbaf134110a612f8428895b095c733420f8df22d7206ec4d5041d03268d2802a8013032400440cf819e0022028c0510011015602a8008807b00f4004403380660022017c02f001100e601c8008800b001406e40d9800a036206fc00501bd000e00180dc82ab000c06c40938006024a046c3b31d26182c17b8bc304890136026808d0b9a172c52c84ac811b01340468155095b1c1c256415587922962046c04d02aa0234256d00b1789127e4198b1f109d0556035800f004e0094ba08257009a299c29792bd20820594145855b194e1ddc56a406b84ae0134733808722020f241e392fd1b724af42e9819716460022026c7390e7a134426e894909b6013415d82b903065cbc1db806b08be004474f849e80d7252439e804d05760ae426283c909ba0edc0c184d1037e01ac09584ad11ca1cac0aa84f580a6250226bcf0113d9131639e804d09ba0aec4a484db2e5e134439c84d70516131226bc73d009a0aec4a484dd09b65cbc268873901ee0a3c262c1bf093f48e44ee427589e227b2026c04d129213440439741037e023c0438ffd1292134413a87d721a24a5442f8053098a0b8449e849e898b20b4a7e881884eb252426883b7078e463c41489cd151a2c3442b404d929213440439741037e3ff4047805309b6137439e88311176219c2628895009a09d44548bbb076e240c8688ec505ba2132262c03f052a0f0469b880c893f218c47b88b7151a20b21d6c159235d0ea617f83da84c7009c01185d10b8d026636388e70d8e084c0748ceb0d5e0262074c0370d02015c10986c90bd603a41318dbf0a9a360c72684311b3e09c48868f291249098e02b82130d8e1abc131803704260c345658afe874f2384461831f9c7e23a2131c8d11daa217c89288e681d300dc34080570d8e1abc2f584d709aa00240ac862309e6333c18688e710be3b3c892403781d21b1c780803704c60c7c1d382132366015c2f587e30b520eb49b28d7f04be30746b884d70b1503a636386c91e0200dc131831f00ae1b2c17b94f101d2127c1d488f92bb2505c61688cc893f13442a68d4b0c2e1e121d6c5a911ce0ea6b1f881681d30bdc1d594a1246603a453c83fc874f00dc474438391ba419445f426384c600dca1d86c7042646ccac1803729e250ec02b83830e3a1d34435849f10c50e0e01b86c704c650ec10991b300ae1abc23688e914ca1efc1098f011afe3a3c2a68d4b0c2e2eb4446431f806e084c363805323661abc675979684c73c0401b80570426038436386af11ce46cc474885f108a53c43a688d111c221dc1d383a90f3e163413187ed0dee253a131c2311e49066608480fc825b335445940b990ba236c5db889e816b3d942068e1e814f36e429640378d8e084c01b86af11ce33ac04cc053174e234201bcf010bd600dc04c910d09a21534130812c813300dc35785eb016a154c0cc873d09ae13542798009014e02643bb877d01721f3c3e88ff9012653a425a83c124e10266004805704261b2436385eb1e92188c0aa8147026a0262053c7010dfe462c1318f49014d098e3bb877d1ade1f4a0ccc0b5006e015c36585eb183a1cfc7378263001210c470f877703321bfc349845d1bcd06664a287d108fe462a05ac0371e0217ac05a873f1cde04b66a582631a9902d6363803703aa015c1098f010d5e17ac39e84d709aa002405a861709ea13e43c282fd014e04b41e08c98825b0e0c4858199079204b20ccc73d0fae0afc93884b51fb902d601b81d500223c0405a805f05fa358a05ac4d509ae00dc0ea80570d8e1abc0cc80b483ab1f744fe419989aa135c004873d11ce029c05c8093180206641e08fb683331f443bc8dd08173008c1e487d10fae1de46b740a7a9e2029a05ac00929e2015c10986c90d8e1abc2f58f490c4605540a381350132029e370888481331ab424284b52506239c42f89f1111900de1098f010d9217ac04c910d09a215346a58d9f086200dc00489250282468c49186ac81333c0402b80a70fba02e42a9805f0022066405a80c10ef21adc9a78bad09ae1354004809902261a220ccc6c71e02084c02b80a70fba02e42a9805f0d5e03d407980e90a16141421884d7001229bc7f681992a5d02e605c88c2812b271c04a40b990ee238442291d31051029e78085a929e2029c3e886e1288a230a05ac05f0aa602e2053cf010b52004402b86c70bd6) (q (ReplayFast.packedGroup 6 0x4caa13dc77d050e0a1413d91c51cca1cfc31a85308def0474370969312e60f546dc90110fb22ad433f867b1b110f56b4986e1023a1f646cc89730ba219ec33f857300560f5437b81df04da3a8c4fb46f78ca219fc33d86e3908a238c46f8e9910bd0f5608e96930dc2221c3ec8d9912e615cc33f867b0ba20f54bda407f98ee407c03f43d5804e1f640ef871b17de27dc6d387b50f660f54181807f840a01fa2b9d693023a1f642b98def0ca2254c33d85fd91c6237c4598227165515ce370811d0fb25b244b98db90b5e00ac2b9867f05f61e0c29b88e10dc6235c78c88c88ae715cc4a9867b11bd15ce08e86e10bfa25cc3ec8d992d9200a425c8887078222346dc83b70d0e2cd42b98b450d0a238c4228a9d1eaa215a2b9c7d90056155c52a88b0872b095c5208573076a052a08ec11d007e5a4a08ec8e312a619fc42289530cf604742ee88de823b04741ca89530cf6502c37b882921b634b237bc6e111a219ec37b85372a02234e46f88899eaa217a37bc67b0cfe194446f88891eaa217ca8086f711861534459822726751bde18185af0136143426689b710ee299c4c086f691131f743e748239e0e230a37bc115232e1b2a1cac6e511d1047647189530cf625a408e88e72eca237a08ec9530cf619fc00886e70dd2239c42288df1142177408e88290356089c8dd411d8cfe211411a867b11be234460891490b1e1634a408441111a0d6412c87ed129e047433f884505c60e541ef8877071a18dc85941ab861206aa35fc8f90dc623fa342c9891d19170612f908b09a6307473781f528d610a42c08f0d00524bec6024461896a1ab21f9c67b08c10f6e43b888911d109a633d8df482ef153413486b90d66237c47185eb02ee234403c84d9020625644d6417784d21acc47186b911be17ac4228551105215344598177037e217c4e48c1d05ba234a0bbc54d04d21acc47186b911be17ac35f86c10d5e23a4767879d0aa2095c17897411292307444683db02ee238482090fd0eba4b4c0b381530c3e10bc37b87bd003e03846fc41778bd6307417882570cf605dc30f957702ce53741f990b3146a3954047896a87b70bc447486e10dd638c447081810c8e55dc9698455141509a62a68ecf04d21e742a685510b0a23a48a4810304de1a1447186b30dca2c8c422867716a2228441182f707b600940478a0a87b7095c17b807902960f6c962910f00510f6e12b82f70206136401385c108aa14d483992a307b628c425b857f2e0e453c1ba8ad687b70bdc0818d7d07b619ec57194d496474524081888d191623a2342c54d0aa209bc8a48103111a01e4474858500a61a1443b8761163e11b2342c4d90a9a01e44ac86850dfa5a2483e89a892b313642a6807918b226a42298d268d0b17c426c86490302191c0c8851f0d0a49fa137c79d0b0a45241378103111a23a403c84d913a221dc1d087611bc24524081888d10ee0e843b080790cfe13643c485850be2113465696890afa15eca86848108f652f4014895917da56aa137c0790cfe003c18384cf0fc6303c13796891a5a41f42f8900519592c7e2f88cad200a00ec241845318b231224e8c9cd13a12c6e17d85191ebe32c40c587e3181e05bc11585e9126e23d24e1c9c32b0a15f42c084b50051270e06989c28ae70ddc2b9828a961b351458b4b0995aa059c7598507051a10c48024ad5851e2b541494b038b6216d43ff42458a320912578cba10205145622485410a292b8633d84d11d212b664d08a4a95af095c6774ad58e76391c8024ad395a62b0663b837d15812b4e4768ad31456018c1bf85090c3a10c499b4ad391da2b54569892322121892491c5ef12452b56476850915a710cc71e4ac18b4631dc515816715820a4439d9005158710c43124ac198ee059c2d18a2b0a022b02368c52904b21b4463b85990f52059c72782911583189492d89228da309644768a7714561b440319509181a1cfa55fc55113f63a1c2f4852f0b9a36e43e38be9149638cc0c78bcf1a192ad63e787d1078636e2558c76108d91fae3dc87ea92eb4714b288974955f39743914aab81d6276a429c0f7067d07fe0ff833e8fd7218c3f5885281ff1bbc07f4a9f807a2cb254cc2252a4d2a4e2668d90879752141e58a590e0a193a4fcc73f1a5e117c01992a520750abe35982ae8acf27e42b34a8d906e20fc7a988189513102470f48b9917220bc4328bfd1095012e2c4804a9507133c3908a0e95031d84a4f4a638cfe298a53cc5f104be30747a08b45207207ac84a92e100524d4c64346718ce25a8a288c4cd0b6a01d42884a7589424152539c2ef1df529962a682fd05e2360a52fc0d312c5293e25c84b30af529163af8cd894632cd496982b50be6193a508ca590c99282e12b8cae93c3250448149db93b604340aa49dbac5e043406c49d98e8e4fb24e9d121056d16e633e8326873716e41cd87be93a33a4c12249cd85f62f0a4e3c07b1f760edc79a49ad842626a43b58620935317c443e499b86f609b21cac395023a0f7a095c2f104ae0dec2a98def00c23bf400880bd15a62e5c04183f50255264e1788257056e27d4089919693030bc412b81911301262612b8f5f0e7e17ccb4b4981856e27d44b6c113012525ae95086a892bf35d4b4b49558aa642fa4a2c2a1170124de43e907d090625c472f85d0926b19ec79047338cbe) (ReplayFast.packedGroup 6 0xde64b88378964710c42799546960f0c34667487d8bd621f2579c25722023e1c5c44abf8492316a550d20b24363b8c75d89de951f35c4b4b4a8d933e37b440a858094eb1cf4843894889bb095c17584dd1365290672f85d10af528be30f8fa30db528464768ac100c214222b8c571120927eeb4787b08b3b11ec366859d2d2927e64cf80fb01ee3e9c24195208c97443ca0a82b88abf015428343f7800e17e445842678b321eda0d6d4b11c55038e2f588110ed6134caa381ad09a600fc39f8137179e038c28387e3036e1dfa0d6c54d04ce157c2f588112f1212043b584570aa6223423d84d3007e239c64681ad02c6385c8f2885f02ce057c1fb416382b2058c1fbc01f08fa53b20d6c5eb10225e24240876b007e35dc7ea86a70e1e19ec848864b12f606b418942678bd6154c408978908f61dac26984e5007e1f8c3bd859907ee5c8c39f87b70b5e35dc7248f470d4e1b844fc8267145d27e66c58722918f267ca3585812c8a270a270c4e10f7518ae081862a8b672f9467c88c70b663b1c46d471b8e361d4a4fbc3a119f526ee6bf939c89c31ef42708d8c886b17ac10984352a0526b62f58e590d8e345430f8bcb0d551f166bf8c8d0f89268e2d18c7706de097c0f18d7110d62d4c1a089ed0bf200bc283498998c622324bac43103e525ae26a85050a06017c4b389a288d319ec234495980c22c224a9c0a51b3d2546268854d24d614c408a897491ff05cc5aa48d780aa141244dcc1d04be35c45a281eb116227b444d48d385e2095c4c089f883fb07f435448cf821e055245cc2590e1a07ac4ce8a6e91631a9c35584b70909226e4cc886a91070cec6d6881f04421922435d2e106751c4664687ba8dd30e5c37646e78e62238203ac307199d01c603a807112a119363ef830306ee0ffc20381091fa604a22ebd1491609144601380230ba2343a0c4c97306f2221a0adc8cd115e3094462411d82b6230c0c486e1023a254c0ad96930e22193447386e112a60624b49803f0e2204740ad864d114214444b488e30d6617f442f83090c0e175a288c18911420624b49871102b61b8408e89530c9a239cb49803f11a21c4443586e112a6238c43b88290dd21b9c2a0876718fe144421f80211be6237c2208c1106b60d642c687f290d7056cb49803f11861334468464d92e6221c3ec838d022e174401384b912e227dc32685f503be06544b78851918621dca85885e8e235a4c4a9811d0dc21c4442880532d2600fc67588e7160a238a42bc27f14c6062c10085570e7602a459f485183121b8408e89532d261c4428d800f0402056c4b488e711c6228442885e90c9206445478b4517fe217a428c8df12b6217c424c2f104ae26045e488788e2325cc44387d9078e045c3c08029055212e4326451b85fa181a100ceb514c6062c17d8af30e760adc1008f928313056c08e8189169e5a4a0c4c9531cb6062480688e884fb17a476f4189823a254c127815b1cb61b840c485e91be6192421f817304fa0b0417b83030a3600fc4618877105223442668c7e8def188c0998e1e8bc312e44b9451b906a233c4418c8d218e178213ec11d1f3e5a4a0ecd6970519062608e97832d260f5442f415b823a056c13e895302b6146c187811d03120c3418182c11cb61b840ec851f189e582c4468a8d11a622e228dc11d144a056c7ce81891cb63e7c5fb42ad861e2a820c4c11d02b6062413ece270fba5a4a0c4c6e1023a254c0ad85e90c92396cbb883031c65056e4a9811d0dc21bdc4738953023a1b840c0815b031209f484887e315b2289401f8ceb00a631a213ec11d02b6289469641898e72191c28d878482b7254c08e86e104fa1c44b49803f031233ac0ad8739098e252432481331cae21220adc18912a60474370815b055a17a4719864882b7254c08e86e1055a06040ad42ad9a5a0626388969312a6047437081811c4e062439d85e90bea0a5c01795b32d2e277c3e58b171ef2239a14bc4d10a9a314453a850683130474b49827d12a61b840c086470c920a5c4ef85cd1b72443493f8189200a0c4a14bc4d112a6047437081812af622343248173058201bc15688a110ee0e3c12882968d931acc364471192a6047437086f7ad26147e24387d912e6221c6cc8a5d0a3e284213ec8e312a6047437081811cb60ecc18883090aa209f4015848710d6214400b8f5511e617a46f9864908aa38cc37b802321bd1bde2ea802913be063cb56427d8aa20c244a98e5b12d209f4435961b0fc627ea13ec8a10dc2254c18880110612238c08e818104fa21a44278f5511e217a46f9864908aa38cc2688abf010a5994b56427d86120c44370895307660b0408e81810c5225a443b827d10be21144ad823511be36cc2f4957b111917f654788e28a4b09645708a4a87ab0c0c7cf43cb990a1d4a13dc7d900563c6c1838f7d1d46432c55d8fd100fd04764a9811d0dc25a4c4b983d51b7240443ec867b0ae61bdc5b985251b422524799827b1146229c4dd889a84f704743709693110e25cc1ea8db920221f6455a85731b321bdc29283cb0be61cec33d8da10cfe194413d8aed2d2e17f213dc11d0dc25a4c443897307aa36e480887d9156a15cc6cc86f70a4a0f2c39d8da11292088433d952b0cfe2dcc3e0871b071a19443be827b160e47f47e2834507b250a411a87111871149622985250c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356069815d007e4e0c06a949115f616140edc94511cd059e26996891a1649aa084c15d0166035406880d30046134c084968915f6160c6858585083230740119689007e4e0ca488a1717ae021429b83e51c5d057606884d314ae120c2fb8e5f2416078caa7820b1e790426068800701a6008c084825f077e1112084c0d5016604220a8c58512890426472949103b502ce068800701aa034c01184d3007e0ebc52f8109088a1cec059825f15f653b468585850b32165c1b194911b7a07e40ae8125020e054429a816707fe156401f877700ca07fa0b3c5370582059c186877d03ff283cba44167a706059a0aec3af14be035406980b315f6165c6de94ed03f2042401f85992706524401284d30b06310c1b1858501a2001c08c8f9707fa0b0405581510a6e1dec0b340ab8156029428340b382120ebc52f80d1000e034c269810b02ba397c54684770a12140c0ff92331b7a00640fc90bf01660ff20aec03f0b8a0344003810924f6042c1d780d30046111439d8a5f01aa16142cc920b0b2e52449c183631b7a07e41fe82c102ba438418687571ad2059e4a289e082bb042c1fe803f0b8a008c0ae8167058252449f88bf482cf4eec47a415d807e5d22084c3af01a2034c26984831cbe46dc90581e31b790346069810915f6166406a94ed007e268477183af01a2078c14e836929220d142c288e915f2239a084c0d11342134c08b81152436059c72f40d189a6268401280d1022e034c1a189650b950356269815d0212035418a416781a60cf4771847b0d1227e400f40d582ce03544bc8f9b03c6482a0b3c4310bda001c0ae810901a6008c222825902ce07fca7641679f4616e40b341ff800e008c269920b03de397c2848f3d08ee269407b923307150576069802309a65e640ae920b29da397c08b81ff0a120c5423b8483003e07bc07b8f3c862b5e640f985ca83ff134c21881f32671057606984d302ba10c44d081f32a363b8a0aec4d32f32034c0ae8ee30e7609647d1868102cf0714312820b03fd057601f88e901a6134c1c68117077e0f3c57d896d191a19ec619918512d2507a084c0d3022e53b4269831502ba25b419384d3022e034ca76831502ba25b42dc8507077e0ebc57d8167022604244cf839d0ab10576069811729da044c269907f2a3610c406a89a102ba54824cfca171496114c4d0431581a60efc1d7811715f653b40b384d309fa14044b6899f0b72004418a96f4933f134c0698afb09fa166c87f90bf03e605424b6c0251f462c042f680d082cf165c29c8167206e2df428089230b72188a2cec99f2f221eac3d689a50b3a187c546842f28d5241626989c291e72a6c44e46d38aa620a22f3c5e70e6d18be4748d7f185d07de144828503a5069e70a86810acd06962d08c7714261b4c3d9417d82f6002c16881a5034e05f40fb804a8a2b145441588190892176c3174899899a2db214fc07705a20a7a0d6c1ad11192256455884f155a23c2448d039092e0fda447c2bb12da0ada436c1111ba920ee4fa90b30792024a3fcc6ad096a18122b8c57111e519563fc889510da2264448888f10761bac32a47f992221dcc47b890510fe1bac1d091b88e3700fc1bb87db0e3518ae31587f88ee340143b840bb824a021405d4a9793b614c2531c377047e101c54b4771ae1e0a32239c76908e61dc2487c3772c8e30dc8ed44f58ed2243c27a467980a619e455488408cf3014c7c594cf0cf220fa4bdc3fd068a1e2a203c407040a08fa1f1c3091d0e19ec55385e9079a0a9c5ea827d02ca3f6412c80b129ba128c8ee88c10fc60f8c36d48db86c209647a694351b71174e17c85d2903f1b9c42f462b9a821e6c46d4577914221149e68b54887b07ac0f180cf018a11e400f429d80460094435881e8397322c44641818c5613820adccc3295e1a9a05cc0b90cfe17c437c8649030a191c22681cb0e7a10f205cc29d0cfe1be4188844d201a17c4324818503020dec0c4803f19d6191c0ad8ce3193e468c10786af11ce15dc05c48c19de2188a2bbc67f0be200fc37c900d089a19240c28181053a0dec0c48ceb02b6338c32391a3041e1abc0298ba682b700fc67588e702b622cc6f1857682b723043c6815a853b00fc46886f90be2298c43b900d114220a433f86f9201a17c43248173089a06140c082cd118601dc266876712f614dc816829d10bd25ee33f844d0df240342f88649030a06044618767105201dc58c86468bc33b3c47341898c8e17840c4443d8be21be43248647007e1cfc6cd843d23461a9c28fc01d1ca906062f886f90c8e00fc28f8181129236e4720932d135e0f3c446897b19d6239c3c7953b1722217a3adcdb90eb52e5e37488a0971f097c6544b878e723ce25c1cac10a1210cc2188ef3266d2dbe4918622888f111c3d94b618012007a5afcdb91ba92d767f090ee96b7097c9114b5384ae0ddc9e94b4f84ae44625a4c0110aa606ac13687df14a92c8626885531c4a2e3c0858b20968f16bc71249459ab21e7a43ecce713b5119e43e85f10d8e187c72c81df08ce3eaa43ec6c71cb217c44d68d150d4e25e437e8945026634c44cf887c928b17c44a2489f8be2114c327852d113e14c259fc5f12542193a0e5c73f1292104c22b84b31a4a072a544ca89237d17262f585c8967340142444b2f8906397c4264b2b89062682408c5eb1021) (ReplayFast.packedGroup 6 0x2ce439e934f0a1202dc20581bb075254c408789e701bd066e0318683001e099c7e69053086e1024205800709aa1b0c28282ff091215641fc83fb03a232240cd43f981fa300c75d8d9b147614d2133cd6d00c648d44f282930a12141480282c105fe0fe4204855901fa195475d8cca83f70ed41bb844b24a61edc63b826703f624142b8c3011329099e1da83770f6e13dc5608c7704ce016c4959253289e242439d90050d4e1aac3708c33081612dc01493fd2c3e086414082790a0e0ff429b8fcf0a9e35fc562857094032a1c4704909876a0ddc3db844b24a64ec4482cd6d1582244c472405b86ee24ac6ee925304b21164482938118ee078c3fd8c3f07d2016c566490584b2377436389670d9a36c4031848907d23dec6958cb488b3134c2cc9647019a3ba45958904876b0ed422c9253089623945658a8a88b3494c6b681dd27e10ed649588e88543468c22c84bb0d4907762688ddd1256494c2a78a0116320ed463b85a10b321eb448481dd054230eca0c8bb52a8d24260f1954f1162468c23f8adb17ad0a86495925317f20a843458908976b5064a27845312850ed66ee84d1140224ac92987b70a064e041f383f1142607747318433111a50645fc846c83bb134458c81dd0f6e140c2828a13085a125402a8bb50d55077618584d116322fdc4958ddd18ee16845fa87ad047a0774280805517fa0ed401485d527fa57acb7791a3014214ca1dac757076a435a5fec44f1945077618584d10ede02ec0ee84091286435a0eed6ad116207740148d9d0a5d2c662f585f70bf2015458c855e97f351fcadf4bf78b3216a4a9e964708f6284a225d2530ca2112c484c92b24a617ac3638e590c3e10cc2188a13121222c461b81fb18ed22962d08c770b32269490e88a497eb168463b859903c20fda5f7c7390a092f9e17c950505752876082810d017d236e3438dda87970f2c3d9486d86061f7450e8f4d11b621b4627487d85ee28f41d5887d25a929ee12f81df0be229e443c86cf032207ac85a49458fbe0c0c1bb8a63203203d43a9492f82ee54ca45ad02118a2367c2cf8d3f196517968108a7b18a10f8e268854d2042352c2d542158b5e2d02063c41117cd02c618187df0d0205946df800f28da074cb50823d17aa09f406388b480af1a042f2830702ca01d410a800f01620f8c876932705264014b638623041610bc02b86da82b317ac34080b901d2188430f8159128905062a684d106ae1d343d185fd125e16142f586af0a06314406e910d086622c40a08bce964b1544726801116421b52153cd1522ed08560b28681060e073c0e98215054e3f6c592965895c32b8401d873e97db161c0d34be7889e454a4fec3b7177627f44438e0d1b7214841118eec97c3047460a41a7a26a1f3c44787d282ff05fc0d34bdb989226824b2c027004617422cec0f906fe0a32150c17f0d8e0a845608e3d186e10cc1bb82690fc90a860bf82a10fbe2b2c47242a18d8e17a45ed867b04d22594b9f846705423f740c282670b3a038a5edd42d0fca05fa565c74710bd23362f48d210c4121ce1868aca8c9b21cc44e88cd21f221021cac5af0afe35fa0dec2f116a61f7c32681bd07292e763ef8de894f729ec6cf488f9d022e72130c261111d2f2e1789138977b0d0c10d844497732d142a68a651c9a2edc2f68431178a360a5dbce4925a641025d7cd931b3d2eb674e8950975309640f58878974f2e8402a85ed13612e862a9830912b106ae00881aa8c0f1a1c30341fd83fa46b25cecc3307a12e6635888a292cb17acaf586ab1cb225947ea4adb9e7a1752532cadb0862299256dc4d114ca2e3449443238fb6014c1918a2b0b462b6a36cc06118ee1eb456a407fa1961f6c36c807e89ef13dc5a24b91a0a614220ebc4d103ad2df62688bc496db17b4a82872896bb00747144811842620425aac5eb1217084c4854b19a0aa16842824b09947223a257cc15717c1028e1bb80a30f6d29ce12b8a7295ab0c1498b469787821a5c5304aa9968a5a5c2824a858be229024acc061150a2562546c06117fe0bbc542d1391689297e78488a08cdf308c47342b38cde13442a682b294af58fc4734a418df61ab250bce27006228943ef831294031ea4b11896693f3009c39f90e12459279e2cc8a408ea3237c3a8885e8f831f0483349e18ed2551a4e1c0530c42187c0af84312261267e08e87ba92db5624aaa496580a617ac363861f207225162188b452af524962e880292ac21f4a152c2a50e7d1ff65e988e88fe31cf45ae4769968a13440c88b868dd70184182816515a919de0c28b44849743cc0078cf10b8a51b4125465b8cee2112313c66511c106160c28c168b8b0594816830717aa13fc56a45b989a20184177854f161111de1768924883334cc9ea43e58306592a1a5c6250696189a1cec5eb2f121892193c919101d032e06586248647014c18ac7db14021ecc2d08a12853b017c07e41ff8ed20c8a0fcc73d05ce0b944158b5d108d05765e28df70fae0afc1768641032d045e80289e68213196c2f186eb0eba1d047a740d58dc20c5c72e40d3804e0bcc9628a8481a320ac2a188c48167134c01180d301a2001c0ae80b304b2111408b858308321cfa059c15d01a2001c06980b30b3200ac57d927b0ff902ce0ae80b301a2001c06980230212059c06a85af24f600fc64687f111d1)) (q (ReplayFast.packedGroup 6 0x237a072c5191351037e2d780132e6a35fc02988e90f121e740729005086a237c35c8cbd01bd039603c85f10206013c50a907d042619ec8a0861e80b3237c02c888d0f7235fc3ce85af09a603942f8873f01fe401412b848320fa21dc64685970742293469c40ff91be016435c8fb680b31ee46bf85af02063e3c26981e300b2039676388e080b317c4abd848314821cbc56840379d8e23843dc8d7f0026238c02c8845006e223408184d311120c0c672403780d23b1c47087b91afe0164422866b11c6177435c874900261e74a4f8be1060600dc43b8f6d04520e348598a3503221b2c0728c1f1165039600983030f7235fc4969197020e25ea06fc8df00260c0c3ce85af0206039402780df200a1944145814716c622ca072c03f11d2237c76388e100260c0c47180590bba2b946f188b309921db206fc07902060c0c2f8804f200a0a2c39f950302662e1a027c69d20f900de08e8714802b16bc5a087148027037c6bf804f108a234445085af06ae084446185b5034223843b1803701fe1b843eb838d0e3a217c009834906b20d6c1d4888d0fda21dc8f4848d053e49cc414401381be35fc450804f108a23441ab85af006e1b843eb838d02f21c7442f82110342230c2d885b511c21bbc0108805046a004c0908015023e0f7441480e51742378c0d14121846a0482009c235002604820bcc0df1afe0d5c108804f0b5e068401b86e10fae0e3446888c30b6216d447086ef0042201407f88a1108a08d42c6858f0fda0d64090c3d907ba0b8c0904037918616bc06f8d7f009e0d5c10881a111c21d8c46885b10b6a22844228235006e16342c7865b089218c40bc80211d161fca0d0c5eb0cf61be49968d1f1be62fa467191a30d4a3494356924f23564a0c0ca4037809e196c0fd88c30422037c450804f108a08d401b82c105960b8c43b882904ae2e846f18053116638ec38a8b4b0d5e107413488e12f3e410201bc1fb01be230c1ab82110bd635fc450804f108a08d42d7803707b20d241d4888d10ee2f7c39988e10cf61be49968df317d2104c946924f119900de46885b10b6a17ac6bf88450b5e0e3499692b30fae238401b8701072600a443b8bc5216606840998e3b179613e481241fb81be2344450878d03f50e4e797839310ba1ffa108c0df11a21e3446f87490d721e7c027884501be23443c68d7f1142237c4ad885f0b5e4524461858d0b1e0fe437087d7071a08445b282c105960b8c43b88290256181a108c0df11a216c42da804f108a35fc450834506920d641d4888d0fe621dc12c80210ece3bf410883b487f3013c4228c9511410ed614f882886af238c450804f108a08d408e829d8cb64f72027c04f11c20a7446f868111860d5c42f8165076a55ba1abc8a106ae013c47088c30ec6037c46884cd053a237c1fc86810f1a0fec43b8249170a1cdc0a385e3076a238a1fdc8a101be230c027829d11be0fe43408e4d07f617f2215c0ed13b50fee29b85eb0132187c20e8b2322922d2c45943f98d02014c3a690e510be11dc3d243b58bd60264310429d81be23443c688a1053a5d8a1d4c34506922b5c44683c114c22aac51a429d853a051c0278b2911c10a7618380df11a21e34450829d068a0d24145825911190a7635c9250809f1e74027838111be1d2402780df1afe02e447188a10f3a0ea40ab816102ca502c14e888d0f16144412c83451a2e3f1435d833b01d600bc1e280d88753013c18380df1afe02e447188a10f3a0e04a05829d111a1e2c12c8b1c8703171402b404f81be35fc05c88a10bfa217a023c047009e1fa216cc67f05f649540c5827f1dba003c2a980a910ae1f2415e40df81be1e741c04267a68a217a0fdcb9310bd038e2f6946b2425037e06f88a10f3a099c446834901c60ea44228b3d03f63174a48878a83f7037c1d48845167a099c44681fb114221dc62a838f053a5594461882905b23c1a1d4c3b50752238407182af11410ed6071868f023a2284133888d03f623a41c88c0721090ea6133888d03f6037c450879d0b5e1f4c52d918b053a130c842874d10be2cf43e6864c853b50dc46f40e391c62284133888d03f6037c2d780e311d21f4c3e78bfb0e02223c47088771a46211459e8fb681c7099c3dc8d7f03f62284446879d210a014c337821301c5099e0fd80df114216bc133803f020623a4269877f053a238c7c78e6d03ea161427d8b0111be1d24615429d84ce00fc47486e50f021e24461875f20b20bec422865b16a1099e2d78d7f02d21f4c3e783c5124a1bfcb6f41fb81be16bc35786b30d72238c46f85eb0c42187c0fd85eb04ce038cbc542678b5e35fc3e797890dfe3f720fdc1d11afe1f4c3e783c50dfe24920e8c10309a6131454840df9142037c461879d0b5e074447081fb1afe5d2408184d31e06238c54880e9098907ee46181d111c216bc3e987cf078a249437f956e83a33b3c2d7867b11be256c42f81d102d235fa0e8c2590cf619fc0818af109a60d746ca8bc90efa141a06fc8a10b5e223406f8d7f038619ec0cdd48111bd037e450888d0336238406f88e1114216bc2f185db11c6237c5f686812aea21da0cdc6510b5e19fc33d884511be08d45a0904881bf194446185af08561f3a02dd2531bba24ac1da837700b607ec3d486c712ce1b34367806322ea066c48793b112c20c049068127053a) (q (ReplayFast.packedGroup 6 0x162461288df0e964244178887702ea1e8c1ac804a802f011c2c48ecf002e039e61288de802f039c3dc84cb0aba3b3c3a5817d0d0219ec470875d051e11b42a88017111a3e3440f85eb013207cc063870882fb13941568de311860a3c470850b0dc237cc21f865681cf1624265874b09ca04b44e540478b121d2c767879f0d72237c58288e30bd61abc3d183450996011c414817d0cf609a42e4841d13de54940208d54808f0c0c2c4874b1d9e1e7c35c88df160a238c2f586af2d8e1e8c1a284e501ce011c2a8828f11c219ec13487210b921dc44f7842f265d011e3c28e87008e08c614788e081cf211418185371bc602043c2404789ca01e446884cb11c21d748a48dcd1d9e1d2c1a685b706a6425c2738c2b0f461ef436080e70462011c1cc835f049a179a023c681108a107c21280470102217a1a6c75d22d90a3e71f88c283db0c3c272803f0fba3af48488de3184e230c00095da82fb054c474887303da099a0a9c4e500f22344096815282ef1394096879d02ee211413e868105f62734474957700f2054c468417789ca3b3c029819d02fa19ec1a688a102ee00fc1339149051d05de3ce87e302ee1dfa1a6c67b05ee3d240bb8e8682fb0d3445084e500f22344096815311d205f4133434d89ca01e40ce8ecf0f3a0f5c413885f02fa24ba14fc03f09ca3b3c8a48c2511be20a413e826703da228402988c300023c7c43b828f87521e8a0f6c4e5007e45243ee950103da155a133c4e5025a099a13ec03f1d9e13948a48c2511be1e745ee88e510e6228402b882710bd099e01f88d1099613948a48053139505f601f914900a60bc40268b4f22062eca0a9c4cb0f1a162461288df11c2197441484e500a61ee46e68e3f1186054c27589c9060602c4422817d010221dc0bb878484630d446fc415399e221146e7882909ca04b42c484cb00a605f42758877139229540a9977283db373c181878114a6054c8488f1110da0474272807911a21944272805303da2c144709511105e05f4425422da0760064637422b81e204ba114c9bd06ce21f2108c81310c90396bb98a82813f40ec5964045820601e417d8d2d01ca062c33f8cb1195217c4226804f109a1f8c08a83791f7d00862a3800b059a027c3b0804504220e6c01042118b6e2f02022c6f30dd90086265894f0042355c60f853f008a35520fdc9930d95022e33f808a836f1344342416f861a19fc0b7822a825317c460e40d38a9a134c0328271122a39bc0fd8929036e2ebc2168e9d1dd6515c09480d31c8507ee2a690211b06165c12b848883a3294471141cb8b7618120d1ce530579067e17b856f24162c6a0bcd0432081058e24286a88293086c23541338266065a08fc3c120b5037e268854d007e1abca0580df0dfe1c040148db9175e49ac8108d83223a41c45ae8d7517be46c206fd40b0d5e00fc45a80df09a2153425084971b06141c3528d750bee5a5a06fc3e320aa167a038cea5080101a63828e271b7218e4935404380860a5c2fb85f900a9010e021859f175e25f2021c03f07c6408400e849716761a94af586ff1b7200a404289de806f25943eb401580460f1422240018f3a16bc00980590002005401b8d7f00f2040c33d85e915c6010c42f8303144240cc3c280690aae037c1348623145e4d44252857f229e01c48a784df21f6282c0118d3111e9037e03c867b06061e142ab903301be3f5c57484a10812278c00f858b1cfd037e819945a80e300bc3b883f511a901a603c867b15c617a4081827d1f322f549a89005085e16b421d4043800200dc6bf8103111a005403c867b00b21e7457188e911c6004c2d7834d10ee0bdc021818b0a3231844044043806e23a40008d7f0206223403491e4806f00040298059006e238a00ac05911c60004029801511d200de01f85d68003037c02c80130f3a16bc0008d7f11d23a3c00a8037008601c408f9005086243147d18991102d047e0388043060600dc3c29033049624b45988799023e5a5c27e84ff1f46264465c857f1f722a940128023141611740ca88f4823f0c0ca92828f203e18747ab407186061cec4919525264e0dcc30a9092808709641b08bdf1246549201bc67b038634643078bde802b016401b400180b2238c35980df002600fc3ee950107aa436c46885370ca2047c806867b108a237c00a88c3046208b42da85b110522c0c010800b0bba2d3421384210292067c3f980710002010c04e411f80b25b7a06fc01301be35fc3ee885f0b5e3d34446834f0e9a0164acb40df8026037c186805900ca1a04879800f0ade482c08e803f11d2134c2d7849329da10c42199687003e072c5c6847c81bf00fc269885f00b2238c42280df111a047c090867111bd04869bd85e90cf62eaa08fc03f11d2016447184d3108a037c4468013023e238437a812110ee05ec2f186650c59038e39d80e2824300fc47484d3002616bc17b83ab183a097c5ad813f0242065c10d8343067651ac1b1920b2969048602c85e9006f00dc46f411fa6ca32349bd82f70756307451e825f221e17cca828b5881bf23a442f874d00d211b202cc0130b5e5cd46bf88e901be134c02c8213102217ac0e8876b2f121cfc446954708f64014646816304cd037e2d780132e6a35fc08180790be2037c08f88390cf6334208fc0130b5e5cd46bf8103111a037c42f80ffaa46) (ReplayFast.packedGroup 6 0x356a262ce6d095317dc5db423182060bec89f84ab03be08a423284c509be12a44fd82310eee13ac1178dbf001e13e4b2387b700323be485344f986de3f6c85344f189f223a2275c4ab08ca131426f8103095227ec118877711d208a40ef913f05f6097c2ab84eb0f3a097c05492b503060ad43fd8241214e13c450f42318956119426284df020612a447488d109ce08c227cc793296513ae468879305f6314c15c44e783be06fc60e8e6d0bee4b4cb10883089bf1f644fd8034898b0bec08188d1171e011c0c58d1322060e344748a39055622ba255c8e7002e22ca254c8d111d21e4c696822f1375124e28594fe8557139400b88e7016a0aaa246c50b118502d612f81df0bd219ec39f8c97037e3b0c05a42298fbe08a2046c08d067511f600384d510f2103c235c50312aa142222cc02b006a112e6bf843da6ca25a4b2640358fb200d221dcb8f14f510d62ae8d7f023a23a43c9850b273a53fc1bd88e91afe4e7412294fe885f248c213442b84ae0aec8649040884f14245c184330c3a38f2212c5f921a5108649186152c2105e62f785e915ce54141778178883f0184a3b43fb8bda2b0a1fbc53d0f520fda1fcc7b707ef29fc0f18c7686431f6c8088320834b1f6c0d283e38fb64c221eec5850a0633aa1ecc5a311490f5e0768154802b044400a43b5acde3202147c3b70fb63b9c08a828e875317cc8c584510c9d0e8e98f852c87370bbc51f97071ef50e6612f886b072710ac1a14389968a006c2198509217e35145e7833c870707a40f1843d005211d48948b60870319cc55b414b8756286457589db12c5041e1758257258a0ff40a5810714150dce5a28a2d15510d8e48d93ec86bf19cc534435b86760d0c1b889da86b3097c10f822308520cec21582be86af10ac19d426584ca1fd21a9c01711cd0d4648d8940869f2d145ff426f85fe09ba1a6c6ab0d4e30cc4c3431da85a265cb3f431181663e6c4d0946b06863c3484c42a18a7a166415089a1118d0ab62f483890dd6499a143ca2509a215346c18507050e2dba150c59908b21eac7cd429f81ba1414281805500be10cc2f78a488533095c4d9429388662842147cb15159d09f648c857484df326c0b28edf1d4e47b431186af09461cf48029567086240ec20584092e0e003c81e974b0b02028c6b2862b26a21b8437c827d04de3b8443886ed117d09f6440889712ba241a137c053070645cc43a895d1115099e3808db8849b1d142a487c280931d1c0244213961a14141098506845b00a42ea852f238a3aec282850719ea5612109c4a10b5603bc4e241ed91d21e243ce874d04d60c742368915191d06a6219843109a200fc07485eb0e7e0a84433417d83d632dc4cc83f682ef24c40f941758bea17ccb878aec82a70a4c145822d200905362f4867b0951039e0ad86a51df2074a072c85b118a256c44e408d919e0d02039c5952519013e4c68455129228c429a404b8df226cc996898d1291011e28c83b313a1011643b88e10eca211432f93c6802f1394027822700e6011c3a5804511a2452400b88e91e22378c9984045809e01cc02584e50f3a023402288c2811b040c446803f11d201e414c83b3163e2a0443b404589ca040c446803f11d2013c46f86b90cd2089c767879d0a1a1d7c61280010de2164c2c887bf14d637e40228845029a180a027c073008e012c76784e503da013c2f588e91186000400b948b11a22384081821312165374134407380e6230c0258047055607b4474875f000237c2039c2ab009f012c2a88047061e139474381ed00f223a400b88d08097011c272879d001e012c42f807311a200fc08188e9111a023439384c9009e0474072817713ee21da072c0470096217c03988d109ca0234264879d001e34b4027c10300f20c0c2f88b1f195a133c058867f181e4014b44804e811b139403988d100f2012c42f812d1052011c767808d11be309407284dd10ee039c4618001136d039e03c803f04de2c7a072c2ab011b139403988d10206223401f8079008e012c42f830321223a1c2ab817701622c7c1ed40738096217c0238ecf0e961394265801711d254041ea886d0aae223478888e31a5a19ec0bb88e12a9a21da025c26b04ce012a02bcc4f0fba0bdc2c38b5b147a12f489b404b84d620a40238ecf0e961394474801702a62344081888d293a015c43b804b108a0124501875f11be05dc4614057858e202c1d080730ec20e8c255404b811a155c13f404780962284272879d00ae039c1c0867b0bd2211402388d1007e1f8c55380e5105236dc46040e789ca01e402388d080af139446f88a1008e1ae44688103188e2232025c8a11d9e217ca9a885f114213943ce80570096234401f810311d21f8c44690911cfa211418882fb13923b2c43b40579142217c272807903522342025c8a1008e06a442f40478b123b3c07380470f3a005c47485890e96139402b88450096378c461800102ea238433d8b051766238c93986f919c505d62658b0a809702047c440479142005c47485891d9e1d2c4148267053e09f461288450cb6237c00582e302ee15dc2928bb2802f011c42f80170b12302c45040478f3a1ee400b87e30b123b3c0238b73051e309447084c311bd011e3ce87b9002e1f8c45085891d9e13944148c2511be015c422804711c237343ae828f0f7a05dc49340479d9e)))) (q (q (ReplayFast.packedGroup 6 0xf04036825f006e01a404987d9110e06fc63b853d097a00541b78b7b0051024e0368069168a00dc05a83c100ae097c5ae809301f6047c8598a3513b60d0c10d819713661112049c3c104be3b5c53080ef13b60afc10d8197136607ba034c037016a0f0402b806d04be0f645ae806901d2024c08f8a6100fa03bc0aa411f81f60e2a049c0b50782097c859814b146901a665b85f903d627a201bc0b50782015c12f8069006e024c08f8cb70d1207ac4be80ed26a628d486c817c812701b405a825f006e35c403483c100ae2d1443c820d13662a44b8c8b0d18a214241319055032e266434b4037816a0f04036825f012621e40b6803725a6103c8104037968a00dcb178fb9081e4c1201bc3431dc6111463c803682db02d4036825f10f22d1403483c100ae28d415c82fd161a084c62885090ef6103c2c387d10b963752049c0b500d20f0412f80e901260afc6008cc1227603b403e8154812702d403483c100ae01b412f814b220642cc17e8b0d02da3144049416dae060454941414b82760e4c66040e9816a2344473878d00ae0f04036825f190e17d40c8937b221a440c859922719020bf41cc85870d2e04d43bc83452abe188490b942680d30f0403687d9110e06fc26f853d00d21c0c6ea8c81190e49ea05ac0b511ce01b40b6814b03be05c4468843b023a23a40748492841b2d142a988d682e30dec12240e9816a239c036825f01d221e40b685f3029610ec5a2854d25a6277c298927b1ce105b605a88e711a223a43c9806d04be05b42a6845902e231dc62987fa82e301b405a88e704be03a40b6854d08b235c443c8b4502e2591c3db8c91172105c6036816d0a9a02d447380e90296097c22c853d0eee1dec2a9800f0a6e23a40b8904100de0d6a0b8c22903be44fc27c416d816a239c036816d00621164036816d05f61e0c05a88e701d2052c12f887911a223a43c981710b421ea482a89a282e301b412f8d71227e00c45a285052b6608c20b6c0b511ce03a40a5806d168a08a40ef88d111d21e4c12f816d0d0e146c1068d7102e2139c63b85051a8a56cc214823198a65b5a106c06d04be21e40ef85fb081e360c22c417186de1b3c0f1820d12da090a0a5c0b511ce097c03680e910f217a4114814b164a2ee20a5c06d04be03a443c85e9168a2a4422540e9816a239c46888e90f2601b412f800701d217bc4e78e8f09a2052c0b881eb04ea08c436b4171a73a23a20a5c67b13c103a603680b511ce077c46880e908764dec268843481d301b405a88e711a223a43c980e900624d946bf814a81d303a4036825f016a239c1ec81df2f6a0994a3997ad02e109962fc826482975b2c73a40e991a223a43c9806d04be064409f873f1d1e13449b296cb11d21e4c9ce40b582960bdc15580b516b603a417b8a3d16b60eac036825f055e21e42f6962f17790abe09d8cc106864d4c1b2815481d301b412f80e90bd621e40f5834c855702d4b9c414b816a1e74ba480b50f3a01b40a580e90bd60aac44d414b8f3a02d43f18c5d1142238c47082af108902d605a806d0cf61da42f48c1c8253196c422909f114102d6036814b016a3f0c17b8b5b03222d1409497b4816b23444748793016a052c90b84c58f42597c42f414b8f3a01b4178814b0fc637bc51184cf10910d6e4688fa911850d6666e955f067d0aae036825f01d22ea443c834d04b508c61ac870e816b01b43578a791ab101b625588b300da02d408e8969020608c401a88e91afe3442118c0b502060aaa0dfc7d90b0d02d603680b5037e040c46884eb0206221c57f41bf820601b426280b5037e08c412f86e106b2065c28582bf06aa0d6c17e869f0aae1cfc24380391866465a285c1030a150d661de83588a170e341e088e91afe1c8a262c4e31cdd02d60df80b500da097c4d9850b0312131447441898be21be40c444c58206138c0ef823111a21ee42e788df098a0bf42ff44c584be131415c450b820601b446884eb871a0f044748a39118506fe05a810300da077c11888d104be06fc4d985f109c6004427589fb0a160bf42a383bf077a0f0401488e90b9e1bec26285250ea603d440e454793f617c412f82b70a7e18ec292450b80da02d40df825f136613ac4fd8de30be2040c0ef823111a239ec2858fbb11d214fc292863b1f663ea229fcce10ea514964d289ab13721a9228cc4130c7a00e415f450b820623441c683c1161113ae11880110206138c11481df11a2097c3ec87790eee23a42e784c505720e341df8e85147239ea262cde30be2097c01c8413082e13140418b3f25420ad4352864b0d9a5392262c06f1f5239ea0dfc0b504621a1a05ac06d03be08c4081825f1d8605fc4d68a910bd61b1c3bc867b1ee20aec01c8417081a39e2036c22900da2c940ef82310206014c05a81bf025a3074bcc85ed25a62edc99f877b245e161445988d10996272a195c5f70d3200241a0406d83be08c412f81bf0a1626cc036868709d501b60ef81bf183a08c411486d50206097c4d984e71cda17dc262877b25a61ecc7098371137201b4a90832b06620afc7c186a889d7077c0df8c1d0206097c27585190f52407c1e587530d323b9228cc1df037e097c28589fb13661dec273450b8462077cbda44eb983a08c4081825f0f021eac2758729098a32144ed83412b0a4bfa275c1df0462040c12f89b30556) (ReplayFast.packedGroup 6 0x24c02a80b5894a125c3544055806a024c7f28054812700d482d8b450a1225d48964055806a416c5a280552af6475469f85ab0a11015601a801f20b62d1439d85eb0ff616ac08f4035802a00d419a8337021e35c402a8b4528d600bc0048a91012601b408f80b502a2259c2d085bb02c502d601a833700aa2d1419a8d71005e21e45488015021e024c036811f001251ac05a85ab08ea47c4354411fa25a142205ac035066a01545a288790be22a4449d9748812700d419a805510f217c46b8946b11a22d145488009005e0e3492983b1012623a451c8be48127314407185aa80ab00d419a8d71066e39b42fc84d3119e006c458805524a6460404986fb0132515a049ce6d09a201541d884d324a646cc01a88d1098e030c4ea846f00d335fc2b24055806a0cdc73684d3066a35c42fc88cf003622c4087801500da18143fc85bb02a202d201ac38d002a00d446880551cda07ac2688069084a27b4370893b11d232343c98dc480d3015453781eb0bf239b44d5806923020ec41b284d7133a1becba4406980aa29bc4d58e6d09a207ac2fc800700d200d446890d9012624ec37f87f9016b515c04c81590341024e47380590f1a00544748c8d2d95015601a8015012601546b885f7066602d41e7806d0d5a104423f926b1276175205ac03511a20e3400a80b502a235fc4748c8d159102d602a8d71066617dc049803511a20054473878d016a1ab4370806d078a03a64748c8d09c102d602a803511a20e3423f893b002a323447488e70f1a01643df405581262d140348035071a00544d081f32af617c405a86a3068203a409e811f13320f1424284b500aa16140aa413d968a55ec2f888d102a213c2074c9a1168a55ec05a86a3068203a429e89a50f5a125481040e98a9a26845a2957b016a1a8c1a0809300d200d408f8999078636e48d1852c816b02d45a2957b0be207cc4d0809300d200d41c68015027a0f140a880e90f9601542c2820d116a214202ac16d2b6601544ef885082db2344473878d0bb22d14a908297012e154c2af841d0916218c8b7886081d304f41e280b5168a55ec0f989a100d20e3400a8ab502da548407480970aa641542af416d80aa21420aac20d10a105463ec853c827b02d45a2957b1342024c00a85bb023e4fa463b813d0052044c98c8c9112ce591c19486a8827b0874ac289ab0d51047e04980150b762d144d08069006a0e3408f88510a9a0f3c116411f93422d1400a8055041a54845ae8113023e23ea05acb452af617c4049801500da0f146194093968a01a401a838d002a21dc92983af076204f40f9957b016a17c41f383e10932288c04b85cf012504f61d89253230235c42fb847f06661aac52080992e9102d600a8877076200d492983af23022d1403489a103e655ec1a085f103c61a6435180b52a4203a409e8297012d04f62a984371a9d03a65a280e3012e154c221820c81c7153475740b5871a3244ad98055003e024c25784b901c613f405a40e3894e13fc05ac5c70b9d024e4ef8d430872351c5f2406984b235c403483612a4a29bc019895e80d300d446881df11ce1e341c6801500d21ce45a284d114de0dac45c86e100da0f1409e88e880d309646b880151cda2f7c5f5895f2a42044c034806d0126078c1948fc481272b7c35491f1206901b64be8f6e80d31a8c56f9035092e12542844035802a00fc26980b31cda01a41e98035043a2b7c81a847b236d01a62699181134e12042cb920b0b0648cc0f192c906821cecb7e403589a639b4059803f002a16ec1e98f6f006a2bec2c084832af608342f880b3002a17942e84035807e23a42698e6d0542239c3c4858524164d5c0f9898f242e2c4a00ac25f00da005401f84d3006a35c42e089a915221664ba44035802a01b412f802b006a0bc417b82fd01262c340348ee32416554a034c0150056239c12f806d09a61cfc034803505ee0bf41788093161a0a5c90b8969019a3ee415f813f28d6054423e4093806a0bc400a802b11ce01a490b82fd12d2097c03684d30e7e00fc47480b3071a0ef40148093019a351414b800102a2141423e8a4f0efa51ac5998aae812700ac473921712d202d2034c03505ee0bc400a802b11ce25a412f806d09a61cfc05985ef0bd217b4532946b00d20ef401493e51e1a3ec445040698bda17bca35844512ca038a01ac03504be005403684d30e7e01a4512835d2042024c0748635036103a603680150166390c93583bd038d024e2f785e916da2ee2034c06d002a097c269873f00d217a401f802b11ce000421e4069802a00ac473803512d2097c03684d30e7e02cc03485f50be61a14a35921701260ef401480b582a23c32049c25f221e1112034c035002a097c03684d30e7e02cc3948069071a0d5409f85fb232e06c428d4069802a00ac473803f26ca000411988e8806b0054015803f05f600d41d595770d0219fc0d84035a27e0bec00a825f00da134c39f90d1088a51ac2f68064802b097c05a83c1002a0bec89f979d057200d422289db00af00640768cfc806b00d447380b500ae0f0412f801505f60ae4036979d168a344c6b881592c5e541404495b306862984007897d100e1f4403485090a0a10743bb81d3028e237c47086b90ca6180a034c34511a21e342c280378cde1e8a01ac0b507820054689806d0fb214f401a4015816a)) (q (ReplayFast.packedGroup 6 0xcb4af586e111d232342e78d7f014a1edcabf40e797ca058c7d440a589f603d45ed811913ad024e7368035006e02ac2fb86ab023e234400c8d7104b2015437080150a0a05dc2c28c7701ea239c02c878d0126029405ac71111d10296a4888e711a2083c4be89470f061dfc343830d0149024e6b882592922239c4688055006e00545cf811501265cd4052c78d0143519c262409391ce01643708cda80ab00dc01a801509a239b402a80930142002405540a189a215346a5801b0bee10c4205840912a257ac298852d0b52029c04284bd0ba9024e02a84d11cda00dc01a8093003e038c05080a5015726845ba957a814b134473680550126007c07180a1006e1b8400a88771ae217dc216847904b240845ed8bfd2bd646dc85f8c770052234447380850f1a277c2d7826711d2411c3dd40a1805e35c42fb84792ced024e02a84d11cda153401a81e30126140c62880b5012f1cec4d0840b2a9d024e01a84d10a9a015404b836f03c600740498ee3134225e42d54093806a13442a68055012e0dbc0f1801d1cda0cbc04985aa812f078c19d833f0e762684aa7897908222a5a02ac4d11cda153401b80350d22055434a86931dd621e45ef957b067e015400f89671e02081447380970b0a02845ed850708a635140218b5d11d2350c2b5878913be122c05595e28143153426884090a5a15ac5ae40978a9a13442818c5108123514298852d014a02841338c7d0f05015600c8fe50f2100de01a801520b62d1402a81e3023e234401b873b04b2268404b854d01ce1abc0aa801f1a9610c4204895100be075c09e8c7711ce1e34a4884c482ab12941d240e78d4a252c23c8d4b003d025e02a803706720cb44d082590e7600d482d811f03d2078c5a2801502aa025c352894b136211e4208847f02b6007c0148d4b0aa602541fc88e700b2039c2e7811901ea03c428440e791a2239c3c6800f002a21dc3e8877b0eee09040e98d6501ca4dbc05cc51511c1025e02a803706720cb44d0873b006a416c08f81e9168a00540ac802901ce102404b888707ee259c2e7850902da03c404a8118812f00dc4d080e7081201540f481590052055419c82590e7600d482d811f03c62d1400a80970a12140c2a9845d012a42fc11581190036173c3e880b902fa1b7a04bc0371342039c204805503d20564014833904b21cec01a905b023e078c5a28015094a025c00f855301ea117404a81190b9e1f4405c8b3b02fb1ddc54440e780aa1a6c3578155006e268412c803520b6047c6f3817d01ce071e47381a1834223420dfc5cf023106863c684c481cf00dc4d080550d36379c0f18c49085a007c0f481590052055419c832d04b21cec01a905b023e23445a28015110e14f41fb839511d232342e7879302da0254007811901e214143bd877701ce46fc617417d806e09643a8416d8aa625aa0acc0550d36055401b8339065a268401a905b023e234400a8159110e0fdc36683950b9e23a464694e50f261144617415980aa1a6c0aa803713421cec01a905b023e2d1400a887711ce34fc6cb8bdb0fae11444748c8d013216cc8af415580aa00dc19c89a104b21cec01a905b023e07a45a2801524a6313c2e7813d0aa602540aa84ff217e006c0788119005211fc3528bdb08a2026469c4155802a00dc39d803520b62d1402a81e3023e268409e8553012a313c2e7833903d2055428481590d4a11e423f801f2efa00a20acc03520b62d140aa8509002a00dc39d805503c6047c4d0813d0aa6025462785cf24a60ce40f4869b094a2f6c00f80f5023200a422880991675055601b89a124a634fa09ed2531a7e025e2818d4f094a125c3524037806a416c02a811f03d22d1400a8d7110f22a442f886a3027a0cf401b820d012e2aa4281850520aa126cad985e508b605b44cc8c4f02aa173c0ac416d806a416c43c85f1002a00dc6b8820d00aa025c2f2845b168a1414ad98c911522140c82a849b027a1a8c08f81e9110e494c2e7812f02b312fc08c8028812f00d482d8037027a015400a88790be21a8c08f88d10a9a4dbc04b888724a623a41ca8793185d025e01a905b00aa047c43c85f11ae204f42ec8b451522025ca90895f162e313c0ac416380ee1b4a0acc54d02b1025e2a688e700b200d482d8055023e234443c85f1002a14dc6b88037041a04f42ec8b45152201bc04b81150fae056447488e70f1a00549b78877178e23ca01bc035027a0cf41a2905b168a2a4402a811f11a2078c2c28c7711ce1e3401b415991ce00549b788d1006a21dc4b194910f1a2f9444c8d4282ab0fbc1fa8782827b015400a803520b621e42f886a3168a2a446b8811f11a207a40f18009005e0cc4067801f1f8a00a4071815518ee128424e88e700b2141c3c685370aa6116c09e4155806a416c43c85f1002a2d146b8802f00aa078c004801f01c62a441988fc503d2033c01486a30d32047c468820d17de1edc284853711ce126c02c845b0f1a04f625f85cf189e039426684c0823f07a40f180b31f1e482c01484b51e1a4f0c19c908a80ab00d482d805501261cecb8a89a0812735c4a35834280ab00d482d8055012602d66b8802f0685024e0498055006a416c5a2873b04b22684356840b0a06154c85f8d4510a5024e02a80351fca02d404989670b55024e82d8a7f0d4e40d44d292330e7617dc0178b1680ab) (q (ReplayFast.packedGroup 6 0x15601b8cc70012040c468801510ee01b402a858513f61f6447487931536228202ac06d0012040c6138037198e234400a805508ca27ec3ec88e9191a1e4c0c08c2f0dc217c435287930ac1015601b80090206015402c87d911c2386c107405980da002408188d1002a21dc4748ac7006e331c45040558012040c01b8cc703be005442f80590fb21ecc1a2805480db002408185af1afe01a64b987d91a521f4a02ac0590fb2015202cc62900d101560bf88df10ee22840a78844806f002402a89fb08ca1b1c0ef80351356259c04b801501de040c01b853f0e7e131c4a483410d2a0164627850f0c124dbc1c680e10d5e2344029887711c23b5403680950bb6095439b4095a6de01b402985db0e6e30a44f5824904a65ac441b8659084501b65bb88a310c223ac42382c318b50166081801511a223a43c98d7f191a29f201bc96700aa27ec07786c71356005439e80590d2a0cfc1128d2900da025401284bd097600da04ac69313420024055870e80db002408188d100b2259c02a89fb01de26ac34a833f1a5223a43c9838d0dc200543e2405992ce01544fd800908ca00d44d580970206005402c806d012a01a43e889730666118449d409593421ebc199918108fe1ab2036c0591342005401a89ab001201544fd846512ce03bc04a80970206193c20886ad03d20ccc4ab888700d901664d08015006a26ac004805513f611944b380ef012a025c55a92d900b102560a4928d067d01664d0800900aa27ec23280351356259c04b86c703be0054866805908221a1c356877f066615441f6831280b31cf40048103002a025405086dd00b1028639e85d5006d02560048103002a268401a89ab12ce025c23f86ad066601661f6809480ab00d44d58967012e002405089a1014a01540138058814b02844d0800902061f6400a87df0d8e1a4c05280950157114c7018c48814b005400481030fb21f7c37088d111d21e4c43b8761030102863ef87d91356005405086951b59028601a89ab12ce025c39f89490fbe1f640048103002a0154013806c812f1cec19540558f52259c4d58035001201540f48029018a01644d0957b067a00cc0cc40598fbe1f64081801500da02542298058812b2344474879310ee1d846e68ed880db23a4468806900b210fc6f18a45118501a66bf88d111d21e4c43b8761185d0156004810311a21f644748793002a1f7c4d580350c0a2b6c356846f082e104439f8055067e030ca7a8c2700d1015608188d111d21e4c00a88770ec2015401186dd0c5e0166a34864680ab2344474879310ee1d8452c864f0c5e00de29685350aa22bda01ac0090206005400385f903d600d44d58967196e29bc07780c513f624e43ec806d039500d6004810303d6234400a8877112210943d88cc70dc21f644748793172d002600a80370dc2015400484d311a200d4929815111d232343c984e0806b00d40048b45196e239c26988d10f1a1a24076834500b21abc78080938cde1e8202cc03500122d1402a88e700b2134c468878d0d12030c263903908de1592004c055006e1b8401a8e6d012602544d0957b001251ac06785f10d3e25f419d809711d200549b78d7f01421684abf40a1934a16aa04bce6d012a024c017957b17de0154a358037019e25f446888e90f2600542f8936f03e61b8443b809724a6138204bc53701ce23a204ac093006a35c42fb8339012a1aac20580971fca347204bc0931ae20ce42fb80950d56102c23c846f1cda039412c80c308d6234402a85850b5605444748d7f0f26158a04ac0931ae20ce412c80350d5e02547f284a512ce3c04a4888e70b0a16ac61587d4812b35c412c8093012a142428180eb12a9025635780931ae20cbc12c8e6d00aa00dc01a842d086202544b3801f040a028428290bf0156025c12793bb020a029406c409784b2524404b88e6815735c412c90bf292200dc3bf8de91e561a1c37d86fd005202cc0e340a19ae20964a488093065e39b402a8037006a154c65580a10806071c05980a59baa07d2050d49111ce1dec1fe80978fc600fc0d04095806e1a4c04980550dc2005477480c511a225f44748c8d1afe2f62049c037006a02ac6b8825901261a5419f820b203e26ac04a842d08621b7a04ac5090a0603dc4aa4093806a00dc0558d711cda024c05080970a0e142405280950a79025e2168097003d029607288d111ce1e3402a8059002a35c401b86e109f616ac23c8bdb0976117437c80b4814339b401a80370156039446880931ae209642fb8055002a42fc2a980a511ce016405c878d01e2078c00f842d0a0626c42c2949101fa436c05040fd8dc223a443b87672afd03c62fb833f0d5627a4205850281cb047c4bc40b980aa230a052c53d12d602563d68c7703c60cfa049c035006e02ac2fb8e6d00aa005404980f701f2017c078833f06221edc04a81e90d42029421886e10172083c50040b991ce0164468878d0dc202d2052c035006e02ac6b8805517b612ec22e80290df206fa049c035006e02ac049840b0d423f942844093803200d401b80ab1ae209642fb8e6d00aa005443b86ab2bd6047c19688d10126154c00780a502a2083c4be86ff11ce4dbc22e878d00b2379c6248cc309f603f408581230fa609043bd877703a602e407240a580aa005401a8037015617dc0498553012a39b4355811f1ae2) (ReplayFast.packedGroup 6 0x154c3148009111a1adc0d5885f00222c8446180010ec6024c0f64097905218a400487d90132025c35b40999fa25594b5382151401025e422865f0fb2230c3b186291bde236c2b3811d2c85024e32e88c308921d8c314803f11a2133442f8009114222344738017171622cc471851700de024c04ad0f30335024e4508009111a211435b8e0505fa098c1c68dd08123002446188e1108a20a43b18627012216bc00088e70fb2069c5a09642812315042248763007e335c468406d91421434470801510ee010e0088091164201b43ec804310bd024600486d50e0d02360048f228087002444688e70a9a360ca78808d0352010a046c11d12ee2212036ca231c4e29943434069966e23a202ac2f10fb2288c3c19773219a10ac28e8f74808b295c2364043908a00d65b388de805f23a4004888d0722387200ac295002a230c01f80091e2213442a68035006200bc2f28b5d0086016459d80f90a0216ac6c184971aea257c2fb91b08087153434081a9050d00be01890f30085005600a88c30a9a00bc609830d108900be3b2854d001222341288295005e1f640188487144620f434382c1071e01142d18c7714561ecc10383fb0d6a0152022c54d09a2141481089530bc900be14a8009111a239c45088e3108a1b242c290210bca1074879882111bd00560ce82950012223400a802f08e200d600484d10a9a00d42f58099035244346a585070c4a04dc4c190d7179d00d62a684d10d0e121c512804300b20c4cb5c895e805f005478888c2802b189c471811d02f61d946324013826a21ea004c01311c200bc461802f0012004c00a936f0cba112438b402f805e004c0048015008900be004811d002600bc01a803111ce3564622801510ee237c47086530e263f2c3b28f30806b22cc00488e30026238400b88e708ca077c00a8877006a1f6479687b5068a217c55c8828806b005443b801711ce119449c88e9207e2282017c02f006a22cc1178352806b00bc08188d1002600244b4801510ee047425581df29e201a4265803480d3014c40f4035916e4f647a5402f8026002400a84d10a9a00bc00385ed086203746a58069174243cc70f801100da00d4015852914561f643bc862511d250ec0468a1d079e0712046c013001225a400380d929f60712036c507003a05545d3403597421614009800911ce16ac01f88e9005a0c3c01a40698a9a00bc26884310a0e352c2f68bdf217d00be2689799005d01562a684d11af100d6009800912d2005424587ea805f00bc4d0854d09a2002401a95b30a0a015400c80fb0d75015626880352b66038c00f939909a200d4ad980e3003e01542a685072d5a268400a95790a9a285c7224055806a5ab426895b3001e1534282850701c600bc4d08013001200541c2802d1542059c43c85391c4e59241f482170c2a073418940358a9a13440098d78805f15342688013006a00bcb17891c806b1344bcc401380d219ec01a85e900aa004c00a8121168a13445c3818f0dee10cc279877f0f0a01b491983e9209d01b6034867b006a015400981210bd213445c386f709e61dfc2198015029213545a288cd0e7a01b400480910fb24d44aaf808c8123220c4d287e280db0154009803509a6048201bc037105101a602a801300125ed202ac015002600d41368259001225a443b805510da34641b0830311d207c43b0811d15e21eec3de85af1afe0e344ef854d1d763d6c19f405583be002408e88e7002604a4471403780022a4c4614013806a00244b4867f0026077c12c902d0b8a0c1c473854d1ab219dc39f81f1068a024a009c035002619fc1868a25002a403464688e9001225a42bc88e70002267a009c0350cfe004c71384d1006e239c004896926f6015403640598a9a13440718bad0a0d004e048803711ce00d433f8059002619dc0c2800912d200548c185e9006a002428881691b860de44b885d104d204441ac4059806e239cb1f800912d201640344091806e239c004896900db58fc034cd590989016601a867f030a19dc02ac5e9006e19fc01a837b00121f8c56c8dc30e4a09a4517893b094a557c1c44037806a00540048969005600c408e80370fb203a201bc009005600d4018837b0cfe1dfc29b88d1002a21dc46188290ece01dc4288bc7071a16bc3e98d7e806b005443b88b3002e239c01b893f0fb205a42d7803512de33344614035806e22cc00b88e70fb224fc231800903be005401a97b4806f22cc00b88e703be040c0048015006e01544ab87df06ce46041e585e90cf62dac4fc878701210156450801510ee23a43b0800900a900de47488b3002e239c2bc80371141015608e82a2806f00244b4811d002a1ba443b403589860c4c8484009806a239c00b8009116500d6004810311a2015403488e90f26005443b8761006a00dc6638059012a1edc232806c812b0164004810311a2015403488e90f26005443b8761006a252401b8cc7012a55ec2f88c2e812b26942fb8479174a1cfa036c949185e1eec2f88f410dc255ec0ca92d880d31f6455a8d2904ce1f4a02cc5af00b201a44744059806a01544a48037198e077c004801510ee217c45080590f6e1ecc23288451d5223842f88f412af60654229889f0eee283a02cc01510ee00dc66380090206234445083970f261d843de8371006a01544a486e11b9a17c439f832d23a9))))) (q (q (q (ReplayFast.packedGroup 6 0xbc42282e300aa3a5442f405591be002444688a1008e23a401788450056026c32d805510ee1d843e090a902e6238c010854d09a2016444f895e8043211446f8009111a0e4485488e30f2a014c4598227163e008202ac02b0136237c017884504ae015402982271db6238c2f88cad0532252426d845f219234ac35e90b313ea2a643024055805e06da023c02b114200bc42282e30012223401f88d10f3601540238a251446134432887d911ce0d2403688df12b62d94049885f16ae0a64b8c406d80aa011c512802f108a19ec040806c808f00ac450802f108a0b8c32d800b11fe01ec461802f108a00ac04d88a100122234023876710ee01dc46f8097153901de33d85e91bfe264c5c040478056230c03d8077008e10fc055867b1ddd02ae03d802f0056230c03b8047087e3f2404d8009111a5ed404b8a5f10ed01de037807710ee0af415d918b1c921c0c1d44047918600ac2a080470a2501ee461802f108a00ac04d88e123a6024443b40558056026c459801711ce1f643c18557005e2284459801711ce1f643c080530012223401f88d10f36011c015809b00f62384343848f11c6553443b8055008501ee459801711ce1f64848807b1a59025e4fa883b03f5011e023872711420024446809711d237345e94097808e238401788450cbe131c4508009111a00fc46884cd0996230c4598a230fb2239c69188770126010c51297190c1a2df2049c8e3023a427a023c8a1005e211439684c700560b8c004888d008e194433d88df0126025c473834912b62d9442f829916ad025e2f8867b0ca200bc39384c70e3e00ac04d8009111a1cfc04b87770fb211b414c90050f8205cc44f88c3099213344688599090654f204bc8df114200bc422872d0e4e131c38f802b0012223405288e908da0e442958299235222cc113887700430084468409391c6047446c4047914200bc42282350f02011c471811d01260a7447340938e4e002444687d90ff9011e4508727001222342f8809310ee011c0b986490dc21be43fe4093805e1e043c2809311ce1f8c00b803f11a222cc266854d1185024e39384c70e3e00244468189053211b2023c72700562284017884505c600244c4402f805e024c05980ab11d22284015809b012e02e402388770ec20b34004888d0cfe003c6318173256a11341ed40b980122234046c08d11c102ce02980310cdd02ae01f88d1012e024c017802b016600c405584cb116502ce01f8097012600bc015809b1142002444688e7002e0d24459854d0b7e037c0dc40ab91be026c01887d9116632c43c0812d11c219442ed8c1f006222cc3ec86af0f6202862c28bd0812f00bc015809b00120c1c04b88e700621c1a04bc009111a0c1c42f80ff012700bc4508009111a08bc34088e70f1e005c45984d10a9a28947268a0d058221dc5ab949d10be286c474803f028100be461802f11c21d8c015809b0012223404982fb012e00fc468879b099a028447387d918ba1e043c188df0aae176c055949d0ea21cda055c8c311c219443ec87630a5615ccb2140a1918602660009026812f00bc004888d11d21e5405088a08127002444688a1005621dc166825116ae208a017c02f118600ac04d80090f9a19fc17d8cb1001e0b643e38200805f230c474875f0012223445083911bc21134461802b0136002400787cd0cfe0bec76e402b812620a4015809706f602ac1138099118625bc3ec88e90ebe002444688a10722378c45980530cfe34b45a585f1089a1614017860b126e1cfc05990051bfe05cc2b640b380122cba055c0991186024c414802b012e25bc3ec88e90ebe002444688a107220dec49a8de0812f026404988a100122234470809711d21e54050c39129650266015809310522284004888d18823cb447087d911d202366e690608057024c4148009111a21140508053116600ac42f80ab007e23443ec808d0f36132c35780b310ee02e42a8809911c2207c5bc817f11bd02e605980090156024c3ec802b0142025c47080a5016b0534bda40b3812602ac3ec8845114200ac42f82d7001222341a3949d014222cc41482fd1c96025c4708b692122237a055c02b10be21144508009111a010673e88e8805722844228235105200244468309002202cc47483910056154474f887704a20b2c3b0829b00de02fc08d83de8057002444688a1016623a41c88093105202ac18480a1108a230c2648de3016a0104234802b1c3901061c888b300a6237c11390a911c617c451c88d10ebe2d2c276858500822f4c55e86e10b5e5c6c83e87ab01ad02d66f188b300a6424446f82272152238c80c91a90b0a4cc2059c093105202ac18480a100121f6405290911a5902ae049882911c201a43ec8b73012d01a647088a1001201a444640a1812620a45a48829108a024c4508009111a217c16b80a111c239f447487d91bde21dc5ab8abe8143002444688290aa6024c050887701321d4433d8467090e0f6a04cc8450126002444680ab11be19ec24380988157228442f80091a79029603d8f348143154c004888d07660bf46f788c31d0e1f643a88095ab3e23a2049c8291142002444688e7002e22cc2a98095108a024c47081ab10be0b5c050887705fa3a1c72840a1908a002487c888c81332ac447440959052239c00b88b31142002404a888c812720a447380171166) (ReplayFast.packedGroup 6 0xdc04c88e6806f002c00683d500b2005a018c50d001a010471f948b11a20004016c0c911cd005e00b800d00160c0c25580c9141225fc1bb9513184e194429b88b3006219fc016876d0bb62382016c02d11bd00c6006800b09560ddc3ef80c9012600b600b84ab001a002c1818d86802f003400583031166005c47387df14120ddc0168dc102a6186455d402d91be002c00688b3002e239c50480c911a2132c3288377025a0c0c3b685db0bba0034064800b11c2238c2bc8944801700b4029800b001a0024446803111d200dc3ef85790076544c236876110ee0bdc84885ff11bd00ee0068037001600b4018857900a601dc4614037805a12aa018c02d00160034004888d201a00c443b803711ce005c42c883f058a01a44f8867b0bd2011c0a64037806221dc005800d201a00b480b8321029a16bc01b830f00aa356c01d821080ab00340058321202e00c480687dd007e00b42f886f91f763664039966f124900de006800b0642404480b8031201a1f7401f802d1826155c01b83bb00e6249425c8fc9001a002c80b900d005a00c405a4037801a1f744438071024a3752018c00d0fba00fc00582f7076e42447dd803111ce405c03c4031805a014c020879d173500b6018802d0016003402a900d02e215e44748877006e239a02ac055006200b4006885f11861d4442282dd00ee01ee86d882880e301c42024079801a281c1db8321110e18ec1474077801202544464055908a00b4572800d00aa494c371405580aa002444688e71a6a217a02ac02d11bd00c6006805511ce00b401892532f690156016800d00aa3c446ac80091f6d015601692170f3a002c004888d11d2022c236885f0ec221dc1d9882911be524c422402d80160034004888d0cf600b43ef87dd11d20154744827105ee21dc3b0804480ab003401687dd11d21f7c473800b0012223401b887714ae230c03b959e806f000402a402d801a002c33d8e27140a21dc0168767118500b6005800d0cf6093c71390910582281443b800919e217a45c08173005a2344446911711d2069401b88e6805b0034005867b140a33c471385e9170205cc43b909105820024446803f11d2323488b400b80160024016809d011a070c03c8b550ad2245a03cc09d0016002401f88e900f202340e19689012e0034064804100f6210c06980871e850276005803f26ca003406488e70002002c01f88e90082381a016c00b007e23a40208097273a002c03c800d0a9a02340d8802d20fe0c3c6c1408d801600fc474800d019201e4004808c812f002c01f88e9001a03244738079001216bc00081c3011b289413882f70359002e005800d011a143445988e10a9a025c474801503aa21da04bc54d11c20034004888d0f721d7404e809713fe295cba48b0708d90276470875d0f720034004888d173a093c02286812e91025e004888d10ee0e84470875d0a9a527442f88291b060b1c35a8d9e811b234404b808d2dbd025e00687dd074d023600588d1001a22cc47088c324a637a426688e7013220a2005c8d1001a139400b84cb11ce1f7c470865d0016378c461876308922e2c471817f1bae028446f400b802e239c470865d10be00343ef84e500a6234426580411b9e04b441489c9012e23a43ae8b2711be33c42b388450dce238c00582dd05ee2e2c21f809d011a2a8cafc4097802e139400688e70fbe238402980411e2227f43984093928a0f2a034c00911ce005c319403b852a4e4c01d8f1f00d1024600682f705723e845d1408d801a0bdc39d873d1c92372c5098e130ea61ed407a840680f752446a188e711d20024446846d0eba548c475407791d2003417b850d04fe0dec33f8cb10316061429b800f15ea05bc0cf83eb03462342036c981069d01a640c8f5510550166929827a80ab002451b4041801222343cd87950081011e1f9891e80871f3cb648db880831f54468403b90824bac4644035807e2342017c281151d00ae39d8174804304ac4cd400d801200ac04d803b001a230c01082f10f990086017884511420024446885f0082228401d802f0056026c189800d108a00d4021867b0bd2008403b87690549008633d803f1166306420e8020808700bc015800d0076026c0488312806b0024446803510bd00862f48e1f09c63d7a006c009111a2284006885f005e21140108e7d11d200ec015809b00860c4a010c02f001a217c42288a100122234020803b005e00ac04d800d25c60c4a006c00900760bc401786b7007600ac04d802f001a008415984d105e22fcc02c4021805e008447480091166005c47387d9014a34b433d85e915c10086004888d00760bc443b802f114200ac3ca876100aa011c034817317a61b8408e85f117d2196c0104069805e00ac43b8009111a1d8404d87c080ab206c470404780760bc443b87610f720024015809b005e22343e0817307b613442a685f1113e4caa01dc03b008e23a4004888d0f2a22841c888c30ebe1efc00088e71afe00bc422805511be42a447194b30be216bc015809b16ce1f3442f8e6b11a5015602388e90076002444688a107221e54a5990910cf6011c474803b11861d7c004888d11420e4401787e308ce378201dc009005600bc04d805500d23a2433d85e90e0e5d0401d8b0e80d3011c034405580122234450804711d20234004888d1142011c47483910056)) (q (ReplayFast.packedGroup 6 0x1be000868a80db000447b406580021a0a02bc00111dd0156000868c80a30004488403f89a235d401f82ed04ae35c4969895f2a420ae4146810f261900f64908c56807736e44a48f950fad00de2a7805f1b75002e005929c805b19b445140258002499c43f85df1151005602988008027004c1e0825f007e00540118025057e300410d819306760d0c54f80ed01b100960008015004e004ca8f83c1007e17841cc821f03ca4a0c01292d312923074290840f07ba076a012c015007e009c1e08399043e01b200ac015004a3e942c3811516bd009612f83c100a20cf41a280130076097c01f83c1002a00940a5910300a20cf41f88345058201540a1873f006e004c02b82ef005a00a404784e3248a00f444a402da44e00b202bc00104be00fc1e08015004a052c8818051067a0fc4160805502861cfc01b81350026547c18d8083259e489c62b405184be00fc1e08015004a052c88182c100aa050c39f8037026a043496792270002004ca8f8c57008d00f652180d10a861104417403b8002341a01bc0010782434417c8ffd0b0e097c01f814b15de1f9a012c44500ca0d5a00ac0130782097c01f82bf002a062c0c1844500fa2a7c02b80d8802b000412f83c105720b0415f80132a3e009439f813f032e19049418db9002a49e46b48473008d0096000825f07820ae416082bf002600940cb8cc1068a341c016c0012a3e315a012c25f07820ae4160803f190e25245a28679000201bc48140138782097c02882bf004a330476b8a6104363374009802d032e17a439f8625081a00f2016c00100a2097c1e082bf004a330476b821b19ba004c53082b90582239c0c582ed20da0be4277807d0c42005418e80290e7212f425d85351ad2290a012c25f0782014415f80250276086c1988444804b00b401286af068a239c2f087a0805b0004012820b0db6128c704825f07820d0c02882b911ce00fc029943305060a148f885090c462d1401d807d006d00960288025005a00ee12f83c105720afc31d803b1f4900b6000805104be0f04012906d06860ae415f803f00fa00dc0cb802700590096000825f07820d0c076834500a20ae416082bf11ce00fc0128be303160bb417c84ef030601f4a16801501b200a425e84bb007a14d46b4800114860632037c00100e5009612f83c10686014415f8071004a01bc03e89850ba24a0a037c25f0782014415c8c870bd201bc3104073912623f2012c3c104be00fc0128027006e065c38185e912e24a0a038c25f07820d0c15f803f00e600dc03880271d82065a039c25f00fa0ac44d740718002097c1e082b9005b00b48fa406f85060a9a036c965250501461e0825f007e01441c9833a80a301441e0825f007e019410f928312ca4b4c29385ed183901a62f6840d0c49019622281ef0032276a02ad353006d014612f803f0782052c88182c10bde239c0288087008e4434000872b14850146473804104be00fc1e0814b22060b04521804780022392020c00127e100ee1f88014806f0cec1eb8342806300043f3402d87e21f9a010c6a707061a9200bc0512a4100560008238801b0b9c41a400ba626128420f90ef241a40d48f0400986da1b42000c00b002e002400a8021005a003444688291186000402a867b00da21141ea8877138223a2000c00d0016005c01688c3002a0084414800f000221dc4c0803702de28a2000c03111a213342a08001136d00de0058017002a008401688488063005c269800b0076095c01880370e7d00ee004803f11d200045354037802a005c006800b060617a40328bc88063002c00b8015004213740064015802a2382016c01511c2003400580170a9a54044748303000200244468e89205a06dcb1540018b5e0054006800b002e0c0c470800111d21f741908a230061000600b85af0f7200044ef806f00122234005801511c2008401b854d205a06dc43b884510520b440804001801a00040168d7e806f0034005801706063a2403480318002239a00ac00b0c5200540ce80470d0e01a4473803101020002018c0310eba01045364031806200340058017060623a43ee8036806300540ce8629008e1a1c03488e7007614342a0800100621f5478c88d080d3005c005800d0fbe01661bb8ac10f69011e314800d0016005c181804107aa282451288e911ce4d940008e06807720a400a819d0c52005c005800d049e2e8434340158c52003400580170606005401d8047064a294c4bf878500b2491403480611c6a038c00881c113c615c2034c0170016003440c80550871011e00a800b002e011c468892d1051011e00a831f0077003403d8016802b005c006800b0606005401d8047007e23443ee84cd14462102023c0150e4e18a402088e9008e29b201dc015013618a4006800b002e015403488e900765d22034c00d0016005c181803f11a21f7426680379446230a00ac09b0c5200340058017060600dc03487dd07aa0054511887710822d3c12b83b7036a2cc40484069908a00340058303002e18a401b809b11d200ec02c8a2301625d2202cc017001600344208be500ab1a04125403b801a002c00b83030082002444692530fbe00ec511887707421cd2023c00d0016005c181804701921f7c5118d7e808f002c00b88e700021534ba48075108900de01b803111d100ee006800b037a282201bc50d0c52) (q (ReplayFast.packedGroup 6 0x462082c70504e50406164804681df0b7c422407380e60b8441240bf83163efa021c7db17760edc02180bf23ad005e9898431200a13442a793132096128408d91cf01de057c00b40e596fe506c712403985de40cc06e40138072004a067c18b11e902ce2f4867d19d9022e0768a4a80ef0bbc035405797fe46345db4053a58a0bd2025c1012b2a040a01dc8151886595c07f40238002000c357885f00a2502c02b891b13e6012c011807700ae1dcc90280b31055008e357940b13e601dc02b805104ae1dcc9f6894d0e86497c0fc8a730c86018439f8ef30f5a04e4284842d0bf5000e00086af10be000c01d97ab078e4ac4011802704ae00d438095b109221cfc2fb92d3176e0afc10d8cb50d52041400d849701b61edc142952080770f1c9588023004e1abca0587010e3256c40188b4f05d612a47b840038002217c6dc800328161c64018809714ce023c4be40039b721abc12b8bbb000601dc02b803b0e1612ec25884b70116014c8868bd70122033c63b8e3d094e10b427f85fb15f20c9a067c09100ae01dc357837d013e0c9a029c05300ae014409693ec811712ec02b8051010e38942998537129900ee357800300ae36e401d8e25013900ee6dc80430d5e000c5dd825701160bb404f87ad06fe3f6c067910d00ca003c0fb92b50192026c01d84090bf5033e12b80cf2a6e2be2067c9490e7e17ec20a8071014d027e17682570f6e324c146859d02ae05844a48c77013d02ce35880aa81172eec02b808b00ed0236096894c8117024419340779732229a001cdb904ae00d438c800309a235c4737895f25a654840ae8535021e462c1e087c90966036c00c8e6880071c646dc8bbb04ae00d403b86ff12fa1f247d78319011e0ae41768133032e0e6c00385f902761aac082801b025e000c12e40779b72095c3eb9283231601dc39c89ed12921a947ea81e108ea007c8e78e3c80ef1f5c8c5928304ae39bc39f85f725a614d429784b300e207f473480dd2e1e2b52027c6732755008657293ec8003008400088e28073462c38191d9009d000635888df10be000401c804723161c0c5ff85e911da01dc020c04100f719cc4a64039804200e4045805780f61ac402b408b8072217c12b801300020084357808b011a17d40c895c9056e567427b91950f6e29dc14192590289023642f80390116095c009891b250e2b945a2873f1f8e033a045c25700264a1c044c91b15ca2532025c8c90d62231201cc85f04ae004c00086af006a2ffc476810d1bc600e417782b9143e19444a680468073000442f825700262ffc4768de300a600e43eb8ffd05720b04090403990be1abc0008bff0bd2095c009803511da043401c863b056e0b0427a8046807323b412b861f081a2ba401c87b704ee0ae2000c0210d5e217c12b800100961f4c3e8801328161c0c6ea8bff0bd2320418c959d0572023431d82c113860482025c6af076e462c1e4870314ba296c25c8b3528162ffc05885e9168a59bc025801101160aa415a8e84800300041db80308097024412b864f0c8e062c328863700a603949f6804a80ef0f1c8c58455131a00ec327402b8bea17cc12b82ef2a0a49d401540018042217c12b8013000217a4a054013a3b23b043eb9195056200a2000c85f004200040c881930d5e095c01a940b17fe2d1400987c7006204d40888a67007232047fe860100d212bc7589634802700040c8940b17fe1f5c381863b130a30c4206808914ce00c2000d28700261abc12b80770e7e56745a29195281602cc0af800124b2492a03bc257056e0bbc943813d109e20cc03b824d117904f612b82b705824a1c33c804b8d6601ea010c6af10be095c2f886f90d4e00848bd83c71c16079c28c89b280431abc10786f90be2012c7d283c1004228fc09a404b8be21be4353820f04ae00d44e381350e7e012c20b813d2316170c082851f2b3904f62f886f90d4e083c12b84b5256611d484a91ab1c7a1c3400c8ef6826b00c404b8a671b723792095c24718aa0d9c223412994ae0c8c3a841239b72023c969852d089e00a2090c941008d00ae2f4802a823f17d40c889d2823b440411084ac818f114c06340e78cfa039a010c4250041038647680e082131acc08440d984e6036206bc5ed01ad03163ed80c4823715742d541158aba169a002c55d0009000e2ae8002822315742d2410d8aba138a082c55d0909036e2ae80da8207160446841018af6234207fc57d11a103f62cd88d0819b033446840fb8b322342078c47b11a103b626c88d081d7134c46840e98f3a21ba063c5f7018d039e23b82ac81cb127c03b40e39566015a00bc949002d038656084268097476402540df9c922f9a06ec2ef15e5036618b877480db41d403640d7a00a05e2069c5f325b103461758a0a819f17a45e440c985da2ec2062c3770eb1030e80f87a6817f088c7a840b985fe2fc205ac67d18c1029617c80a4816717bc12d40b18bd216f2041c7ef010502ae932807a814b021c2e98949031649d415e873b1c92114c96c92c90a69028604391fe813b3f044064017ad5a005a000c0010695026e0008fcc8133000495c409780025bea04ac0012701024e0009238812300046b6408d800235a2045c0010aa9020e00088a8810300043f2407b800223f203cc0010fc101de000890280eb00042ac40738002232a038c0010ab5) (ReplayFast.packedGroup 6 0x1c6c53a80430e7e00fc802840900e2004c29885cd15ed010e39d8613239d00fe0018009202e00a401d873f04f201bc311401d8052000c004803b0fb6016401f82c1003a000c01f82eb13e6432c63b8209040a13dc1bb87db20220c84ae48dd90d8a1cec6ca82908053000c004803b018a432c01a82ff007e045400180090076432c3ed89f305fe030c1dc83bb00520ec41bb859d01f21cec9a096f3190a36744be87ce807f000c03f89f28077002442f80030252014c0778351000600243ed8f0b10be014c0778049034a04a401f8043007500fe00180090fb63c2c01f804907c60694094803500b621dc4708ed51166238c2658c6a80b7000c3ed8c55076204aa029c0090092014c00181a51f81014e001800900b60404029403f8012000c02481a510be405c01f805b01de19e2029c1291281012607f800300121f6c02f8049076e1f44b818bbb00ba04a442f8dd50086014c077812d08e5014e00187db076e1f44b818bbb1baa010c25e870b04320c542688c8500a6284c80f84a3013643fc85f811a80bf002442f805d01de000c0949017123611ca02ec0090092016e0018bbb0fb60edc3e884bd00b60174b81870b1baa028411d92cb1ad6240202ec0030fb60bcc1db8bbb0fa212f438c913512fa375c640810b01860ae483484011e8e1aac24b8a1280b7000c1798bbb202e062c14740498012000c01f8051020204a4a67403f8202002442f8003202e017a011c301024e017406040218ae24ec409b86c2801323a4010800915a6032a004c0cb00ce008406a805b004600243aa885f00922232004c02101aa016c07d80670006008c00485370a9e00fc339809513b24f9204ac0b5016602a405f403f81aa008402d8067137e008e07d80eb012a00fc515854f0045016e07d800300b630dc509843301e239e206ac0cb1596019c06a81110eaa000c23688dd01de211442a88031f1a246a06ac06700421d5402d811101aa1e4c3dd8b4709190446080810d8702217a070c82911660934422406780ce033e096807a80cf0084569806681670bcc2f4867d181e033a033c82910be0b84033409f9236203a02dc6c7000602cc02d408d8202019e048880e807704b44a0402f846e4fb2010c00301c20ddc033803b11be02440178743004100be46f87430cce0d8c017800300ce03848ba8b5302ae199c046800316a631141bb814716e2027a046cfc3250e3afc6e3818b0f2e0e3445d95b308a2423c327402f81c2023401788de820f04740999100811b000c1bb8067007729cc04e402f8cce019c00180e116a60ddc017803b011a016c001403b85d6095c01d92c5020e443c951403b8be234ac3a7803b0d8500be333806701c2000c8ba8b5302ae00bc04641038eaa02948bc40e181fe03843a880670eaa237c710969310be3cfc42281030ba602944a481d10a6e2c42081c66706c503fe46f81031f8203fa081c75101c2199c086800281ff1d4430840e191be199c3a880a381224fb2033c8df00ce040c4df406781c203fc04e800306020ddc9d880610ae2044402d80a3200a357c6958055237e1b3c35580671d35028e0018ddd00b61b64051410391be038400180ff1cc2027207fc101126503860488237205e517c3b9406980d2000a06fce97108901a61808a6280b301640014033a08605940348032809b0bb40b2804d2202532206dc25705da13a2066c91b1299000e023800301972f7445940c9859e4a12040c73d0745000e023800300cb217c3a382db11b9017e48d839e809736d446f4023819a008c284850300be01d201fc503053e10cc30b9230801303ac00485048077425454240238206205407f401d8fee315a004c0eb009600ec281400380122b0463b80470006018409088a111be2ab442240038006011c0048ac1012207fa004c009046e011c001801d253a4aba00ec009046e011c001923a802714bc8a6852c80132b0447680e1085e00240318a2b1c7a1edc21980ca80070b040878047027e008c13e80df027e1684160810f008e008c13e813b0102095c39f842f0bb200741358003002608dc01f94a3256235c412080ab027a051c0a08bbf05ce20aa01fc047004609f4087813f001e02042d082c10276095c39f842f00260194064803507820f241e3803f01b64ad408d82b525f9044e12b81570225023e09d825705724ac4047802921a20dccb4b84ff0a46291a06dc13b0036095c57c8509085a4b4ca5195212a82036a040c13f0b420b040878047004609f409d82570e7e10bc09780810f6247c41448d950285037e2d08075026a0dca011c13f0b42043c12b82c10c86018453980230276055c284842d2a0a54844c580b7035e037a011c13f0526043c321825700c20b0469781390e7e043c09f829304ae01841608d2f00aa047c5728643003a42bc69580470b424a740a3801b01d6491415b838d147223a48c5802312ce27b2011c26b188a008c5df81f92a2d050e0078065027a073c0c38fda82832d0c451413f808e043c12b82c11de629cc146828b00c6007c0b0827c827b003c03281d2827713445a287f1026b060c130412f81021ed2089c18321a20aec0e48113042e0f42090c37d15a9043e02388a1059e21da059c10f016610cc63b93d682372f3c59641118e7617e42fb81d8821f17a45e6410da7da077448d4085824a1d5c042820b2e3e)))) (q (q (ReplayFast.packedGroup 6 0x1c12b801d00a22d3c0b983b719ee1d546dc80d12566007c0218053016a42da00fc005000e095c67b83b701a236e4959800f006a00a404d400f800a001c006801b05820edc12b801d1b621224007904300e6248c27e808f00e9003e0078007000a095c00e8020801f00140038257003a014400d82c102760edc8688cf714ce048c29b8912801b00140038a67010e19cc48d894d000a299c043891b0ce61bac489400780360b0400f800d04fa248400780070ce600440028257018d001e00d801f001a003c03880070023020c4a640078036007c00680e5000e2482007c0050036007c006892104fa0b04030864314e6081c060804901e6003c89c8011168a01f2007c0050036007c006827d1242018412b80e5058234bc02a811f016d003601580cf000a006c00f802b004a0b04006816520865de404a83fb00c6003cb4b83e500910036002801b003e00ac0128079001a4a1c75f8131153208dc05f8d52801b003405682e7016500ae00f80ed000a007c00d82c104ae00e401580a509d2062c9438ebf046e04c454c864f08ae520c209802f000a190c53980c1260900e6065800504ae007c00586eb0043246c588401f803e00e401080e08073008400f801b00722f749bc883e8073006c1608039004223a407880408033001412b841900324cba01cc0670042007c01c891b00e2253201cc00522020374049803880cf008404e40098b5e0022010c01f004219cc048807e8043012c010806500af246c02740218ce6008401dc91b12250086002801f00360b0400880610a9e4a7498980bd0b0a3294250808713c6415401d80210ae25e2404d402f921a244a00fc00500360b04034805700ce00bc2f480e70cfa02c45ea816513ba034c05780a90946102400f89e301b208f481483fe805f01e4040891b005d020603c82370146015c00d82c1013a001426880610a9e4a7498980df0176128439d90050102278c05c84530c7e049cb5b4067800a015c06d8079046e028c002805701b608dc03c810280af006c0338057019303d4036c7410ce6028a02bc00500ce01a400d82c10ce60244064977900da278c02b8075129a01ce00290430276248c219815500e5015e0648067012219cc02b894c8193019c0488b1080cf001433980130dd60052016c0c9005900ee01d82d300cd03d603382d500b5031e5c4811d220204c463881911292021c51380c681e3001412b8b8918da4404043838d032200244a485af257903be01d82e900b503b6087801a81d7017c16780668107488429d808305ca20fa006c00d1159039602f82e5007502de00d827d010a039203ec07d016d03960758007800a006c13e805d01ba04742568007026231c407680ef01ca428401c40e581ca03be0148741111a28cc86a40ed810e03b479b400b80160012075c91b01c903a642282d310ed03963a0866327d9037e002854f0912412c250931281a30014a4480d081a7001433e826e817f0014176818b1d7e0294069800f02264b4a01fc0bf007d02be0028f0106ea17a433e80af04dd035600285090a0a186c2188116818f0014256910103222964b879540817f22842c48b9481433f9c450401b8036012a04fc005060240cc5a2825701ae1cfa04bcb4f14ce00140308afd29290236446819b1141021600282ef04ae190c539806102be03048208b4500fb1424218950480ef01dc0024073800a1e64312816500dd01c633092ba80db0014175825700320dd4ae99779047d015e00284d105d601b4037903300ad01b6002904312462df2032c0050602153c4ac405d800a041c321404584d60016023800500c900761db9088800b011c025801d000a023201bc03f005316244594005803a217c0028045013d001601b92e30009007602e8101013e001402e8101005200dc42f880f0a6e3f04268875b020a007202ec005006e217c1db92e300ba03bc0c59089017e4bc439d9295076a025a02ec005006e4b8c04f4037806e031a022c07106be01ca01bc755006e0114086810101de3bd406f4037800a01c408682c1020202945e18091005d0016025885f000a00dc170882d0122152a01bc00500fa01b2002c071000a00dc02e805301de24f203ec071127900de002885f003b03bc00d4005800a044200dc6731c59001601b80c7076e00d418580871f1a475c05094c125fa36e494d92910812049408c807d003a44746628005073a02dc00d81b3010900de0258037018f246c0388a94806f004c47485d3129200dc470810911c500de339807127da021c29b8fc11286039401b8f01018d03160c183ac81330efc7de4017a2662ad449d82670131000e00180168013002453840c38012438a060c00323c102d600186be8167000c21c40ad80061912054c0030159026600180988137002407440978006025a04ac00315b901fe00193fe80f3000c337404580060112038c00314ad01a6001807880cf000c440405f800622aa02ec00310d100c6001803080b7000c4194059800622f2029c00311f1012e00188e68093000c1c34043800623c201fc0090f3d00ee001884e8053000c337804a803b0274023401380065d22004c5e10007011c0148003001200ec062837721961f6c01a801d022a006407a823f058219e401d8029000600243ed90cb018a00d400e811501ea01a407c917506ee006411f89f31e16) (ReplayFast.packedGroup 4 0x39840654001800a006c160800d000209f40128257000e003c3a0816520865de404a80f7068a012410180c500662a4466980aa801f0054003c001001a006c02f82e700b50006022801b001a006400e8007124203943a08035001e01c4000803e801f006400d82c1001e0034490801d000e00440358004803b001400d800d003224840078a8d01090066002800f0dd600645ee80588033001400786eb003a01ec2a28018803b001400786eb000e013402b4019801a518c00d400f801e006c00680e5002b0034046400f801e006c00680eb005a038c35c801b001a03ac03c80a0801f02740028237001a095c03c800b06c50036006801b001e01b4077400f803600340748015001e001c03b8040802b0014007800d000e006c1608061227203a40028b4500ca01845338b4f01ae006404f95050866035424b841b0c7a065c013845c801f003400d80e9000a001c007800d14ce021c044400f801a001c00780e90035003e04b8004801b19cc00a8005001a006c00786eb0191003e00d800d001e517c07a80911a11003e00782370075003e00287f100c2001c00d82c10a9e4a7498980df094240144f180b9081215c40938023014e06ec1dc83fc801b0014003801b0582095c533800d001e583c002800d001e007c9b8800704ae0074588401f800a)) (q (ReplayFast.packedGroup 3 0xf044a48535001223a2005c00500060064000801d00660272002c003000200ac00d8057005200b401080a5032205aa001c05700063f040274003800a0004017801f0006075c3b7806f01fa161401c80c30d5e009a002c00700620004002800b0026005c008400b806a004a002c0070e82000400e800b00ba00f2001c003000900e62108004806713a4002402f8dd60012016c5b9000900ae53980048053190c00240278f320012012c0b10009008e1e6800480434404002401f80c2001200ec2590009006e1b4800480330bbc0024015860a0012008cd5900f200da007c9211c590036005891b136a4eaa003c0050002) (q (ReplayFast.packedGroup 2 0x40048741006e19cc00380050006002c3578025001d00060008003003a002c2f4800d0ca219d40118844801b0004001801d0016022cb73400b813a00260028741000e002449088dc8013001400180070002007400a803300190016005865b000a000c0668019000200740108b89010e02640c8927f071a) (ReplayFast.packedGroup 0 0x470ce6012c3a080a30096))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459800 : (runProg 6 (evenMask 217) (s2459800,get4 s2459800 0) p2459800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  intro h48 h64 h100 h112 h120 h122 h123 h125 h181
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u56 := (R (R (R Z4143 u48 48) u112 112) u120 120)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2459800 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3390,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1636,(R Z2563 u178 178)⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1303,Z1892,Z2688⟩,⟨⟨(R u7 Z701 7),Z4161,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,Z2161,Z2847⟩,⟨Z925,Z1528,(R Z2327 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4019,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R u36 Z1696 36),(R Z2589 u122 122)⟩,⟨⟨Z554,(R (R Z4094 u48 48) u112 112),Z554,Z554⟩,(R Z1348 u155 155),(R u70 Z1949 70),Z2742⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1451 u157 157),Z2203,(R u57 Z2918 57)⟩,⟨(R Z973 u148 148),Z1547,Z2372,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨Z421,Z4038,Z421,Z421⟩,(R (R Z1213 u72 72) u120 120),(R u36 Z1748 36),Z2633⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,Z1375,(R u56 (R u36 Z2023 36) 56),(R u56 Z2768 56)⟩,⟨(R u65 Z835 65),(R Z1479 u125 125),(R u36 Z2232 36),(R u57 Z2947 57)⟩,⟨Z993,Z1573,Z2419,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z463,Z4056,Z463,Z463⟩,(R u121 Z1257 121),(R u36 Z1800 36),(R u36 Z2655 36)⟩,⟨⟨Z633,(R (R Z4141 u48 48) u112 112),Z633,Z633⟩,Z1391,(R u121 Z2109 121),Z2806⟩,⟨Z882,Z1508,(R Z2297 u173 173),(R u57 Z3012 57)⟩,⟨Z1037,Z1614,(R u57 Z2497 57),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3491,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u65 Z1670 65),(R Z2567 u178 178)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1312,(R Z1902 u69 69),(R Z2697 u100 100)⟩,⟨(R u71 Z720 71),Z1417,(R Z2168 u122 122),(R Z2854 u120 120)⟩,⟨Z931,Z1532,Z2335,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4024 u48 48) u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,(R u36 Z1707 36),Z2594⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,Z1353,Z1958,(R Z2750 u125 125)⟩,⟨(R (R Z787 u72 72) u112 112),Z1456,Z2211,(R u57 Z2922 57)⟩,⟨(R Z977 u148 148),Z1553,(R Z2378 u112 112),Z3198⟩⟩,⟨⟨⟨Z433,Z4042,Z433,Z433⟩,(R u57 Z1220 57),(R u36 Z1754 36),(R Z2642 u123 123)⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,Z1379,(R u57 Z2067 57),Z2785⟩,⟨Z849,Z1485,Z2239,(R u57 Z2951 57)⟩,⟨Z998,Z1579,Z2424,Z3246⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4061,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1263,(R u36 Z1808 36),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u70 Z661 70),(R (R Z4146 u48 48) u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R Z2139 u170 170),(R u56 Z2810 56)⟩,⟨(R Z892 u66 66),Z1512,Z2304,Z3052⟩,⟨Z1045,Z1620,(R u121 Z2516 121),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3823,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1129 7),(R u65 Z1679 65),Z2573⟩,⟨⟨(R Z521 u67 67),Z4084,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1320 u122 122),(R u6 Z1920 6),Z2727⟩,⟨(R u71 Z727 71),Z1421,(R Z2193 u171 171),(R u56 Z2863 56)⟩,⟨Z939,Z1538,Z2346,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4029,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u56 Z1176 56),Z1727,(R Z2619 u179 179)⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,Z1360,(R u71 Z1994 71),(R u56 Z2754 56)⟩,⟨(R u1 Z800 1),Z1462,(R Z2220 u123 123),(R u57 Z2926 57)⟩,⟨Z981,Z1564,Z2393,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z4047,Z448,Z448⟩,(R u57 Z1229 57),Z1784,Z2647⟩,⟨⟨Z619,(R (R Z4132 u48 48) u112 112),Z619,Z619⟩,Z1383,(R u121 Z2093 121),Z2796⟩,⟨(R Z866 u2 2),Z1491,Z2259,(R u57 Z2955 57)⟩,⟨Z1002,Z1584,(R Z2430 u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z478,Z4066,Z478,Z478⟩,(R Z1292 u154 154),Z1879,(R u36 Z2663 36)⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R Z2143 u170 170),(R u56 Z2814 56)⟩,⟨(R Z897 u66 66),Z1517,Z2311,(R Z3076 u188 188)⟩,⟨(R Z1054 u69 69),Z1626,(R u121 Z2525 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u65 Z1685 65),Z2580⟩,⟨⟨(R Z526 u67 67),Z4089,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1344 u155 155),(R u70 Z1941 70),Z2733⟩,⟨Z735,Z1426,Z2197,(R u57 Z2914 57)⟩,⟨(R Z949 u67 67),Z1543,Z2361,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4033,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1191,(R (R Z1743 u66 66) u100 100),Z2626⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,(R Z1371 u123 123),(R u71 Z2002 71),(R u56 Z2764 56)⟩,⟨(R u65 Z828 65),Z1471,(R u36 Z2225 36),(R u121 Z2942 121)⟩,⟨Z987,Z1569,Z2398,Z3211⟩⟩,⟨⟨⟨Z454,Z4052,Z454,Z454⟩,(R u121 Z1249 121),(R (R Z1795 u67 67) u100 100),Z2651⟩,⟨⟨(R Z628 u69 69),Z4137,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u121 Z2102 121),(R Z2802 u120 120)⟩,⟨Z875,Z1496,(R (R Z2274 u100 100) u112 112),(R u57 Z3002 57)⟩,⟨Z1022,(R (R Z1609 u64 64) u160 160),Z2488,Z3291⟩⟩,⟨⟨⟨Z490,Z4070,Z490,Z490⟩,Z1297,Z1884,(R u36 Z2667 36)⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2152,Z2843⟩,⟨Z905,Z1522,Z2320,Z3096⟩,⟨(R u70 Z1086 70),Z1632,(R u121 Z2532 121),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1637,(R Z2564 u178 178)⟩,⟨⟨Z506,Z4076,Z506,Z506⟩,Z1306,Z1895,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u7 Z704 7),Z4165,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,(R Z2164 u122 122),Z2849⟩,⟨Z926,Z1529,(R Z2328 u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z1701,(R Z2591 u122 122)⟩,⟨⟨Z555,Z4095,Z555,Z555⟩,Z1349,(R u70 Z1950 70),Z2745⟩,⟨Z768,(R Z1453 u157 157),Z2205,(R u57 Z2919 57)⟩,⟨(R Z974 u148 148),Z1549,Z2374,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z422,Z4039,Z422,Z422⟩,(R (R Z1214 u72 72) u120 120),(R u36 Z1749 36),Z2636⟩,⟨⟨Z580,(R (R Z4124 u48 48) u112 112),Z580,Z580⟩,Z1376,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z2770⟩,⟨(R u65 Z837 65),(R Z1480 u125 125),Z2233,(R u57 Z2948 57)⟩,⟨Z995,Z1575,Z2420,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z466,Z4057,Z466,Z466⟩,(R u121 Z1258 121),(R u36 Z1801 36),Z2656⟩,⟨⟨(R u6 Z642 6),(R (R Z4142 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,Z2112,(R u56 Z2807 56)⟩,⟨Z884,Z1509,(R Z2300 u173 173),(R u57 Z3013 57)⟩,⟨Z1039,Z1615,(R u57 Z2499 57),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3602,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1103 70),(R u65 Z1673 65),Z2568⟩,⟨⟨Z513,Z4081,Z513,Z513⟩,(R Z1317 u122 122),(R Z1904 u69 69),(R (R Z2698 u100 100) u120 120)⟩,⟨(R u71 Z721 71),Z1418,(R Z2169 u122 122),(R Z2855 u120 120)⟩,⟨Z933,Z1533,Z2336,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z368,Z4025,Z368,Z368⟩,Z1168,Z1710,(R Z2615 u179 179)⟩,⟨⟨Z563,Z4100,Z563,Z563⟩,Z1354,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨(R (R Z789 u72 72) u112 112),Z1457,Z2214,(R u57 Z2923 57)⟩,⟨Z978,Z1561,(R Z2379 u112 112),Z3199⟩⟩,⟨⟨⟨Z434,Z4043,Z434,Z434⟩,(R u57 Z1223 57),Z1760,(R Z2644 u123 123)⟩,⟨⟨Z613,Z4129,Z613,Z613⟩,Z1380,(R u57 Z2070 57),Z2786⟩,⟨Z856,Z1486,(R u36 Z2243 36),(R u57 Z2952 57)⟩,⟨Z999,Z1581,Z2425,Z3247⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4062,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1269,(R (R u36 Z1820 36) u164 164),(R u56 Z2660 56)⟩,⟨⟨(R u70 Z664 70),Z4147,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R Z2140 u170 170),(R u56 Z2811 56)⟩,⟨(R Z894 u66 66),Z1513,Z2306,(R (R Z3073 u64 64) u188 188)⟩,⟨Z1048,Z1622,(R u121 Z2519 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3854,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),(R u65 Z1681 65),Z2574⟩,⟨⟨(R Z522 u67 67),Z4085,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1321 u122 122),(R u6 Z1925 6),Z2729⟩,⟨(R u71 Z729 71),Z1422,(R Z2194 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z942,Z1539,Z2348,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4030,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 Z1178 56),Z1736,Z2621⟩,⟨⟨Z569,(R (R Z4115 u48 48) u112 112),Z569,Z569⟩,Z1362,(R u71 Z1997 71),(R u56 Z2755 56)⟩,⟨(R u65 Z821 65),Z1465,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨Z983,Z1565,Z2394,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z4048,Z450,Z450⟩,(R u57 Z1231 57),Z1786,(R u56 Z2648 56)⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,Z1384,(R u121 Z2096 121),Z2797⟩,⟨(R Z870 u2 2),Z1492,Z2265,(R u57 Z2956 57)⟩,⟨Z1003,Z1585,(R Z2431 u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z480,Z4067,Z480,Z480⟩,(R Z1293 u154 154),Z1880,(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨(R u70 Z673 70),Z4152,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,Z2145,(R u56 Z2815 56)⟩,⟨Z898,Z1518,Z2313,(R (R Z3077 u64 64) u188 188)⟩,⟨(R Z1055 u69 69),Z1628,(R u121 Z2528 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4016,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z1687,Z2583⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,(R Z1345 u155 155),(R u70 Z1944 70),Z2736⟩,⟨Z739,Z1427,Z2198,(R u57 Z2915 57)⟩,⟨(R Z950 u67 67),Z1544,Z2362,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4034,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1194,(R Z1744 u66 66),Z2627⟩,⟨⟨Z576,Z4120,Z576,Z576⟩,(R Z1372 u123 123),(R u71 Z2003 71),(R u56 Z2765 56)⟩,⟨(R u65 Z830 65),(R Z1476 u125 125),Z2226,(R u121 Z2943 121)⟩,⟨Z989,Z1570,Z2399,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z457,Z4053,Z457,Z457⟩,(R u121 Z1251 121),(R (R Z1796 u67 67) u100 100),(R u56 Z2652 56)⟩,⟨⟨(R Z630 u69 69),Z4138,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1388,(R u121 Z2104 121),(R Z2803 u120 120)⟩,⟨Z876,Z1497,(R (R Z2275 u100 100) u112 112),(R u57 Z3003 57)⟩,⟨Z1032,(R (R Z1610 u64 64) u160 160),(R u57 Z2490 57),Z3294⟩⟩,⟨⟨⟨Z493,Z4071,Z493,Z493⟩,Z1298,Z1886,Z2675⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,Z2154,Z2844⟩,⟨Z907,Z1523,(R Z2323 u125 125),Z3097⟩,⟨(R u70 Z1089 70),Z1633,Z2537,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),Z1638,(R Z2565 u178 178)⟩,⟨⟨Z507,Z4077,Z507,Z507⟩,Z1307,(R Z1900 u69 69),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4166,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R Z2166 u122 122),Z2850⟩,⟨Z928,Z1530,Z2329,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4022,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u36 Z1704 36),(R Z2592 u122 122)⟩,⟨⟨Z556,Z4096,Z556,Z556⟩,Z1350,(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨Z771,(R Z1454 u157 157),Z2207,(R u57 Z2920 57)⟩,⟨(R Z975 u148 148),Z1550,(R Z2376 u112 112),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z425,(R (R Z4040 u48 48) u112 112),Z425,Z425⟩,(R (R Z1215 u72 72) u120 120),(R u36 Z1751 36),Z2639⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,Z1377,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z2771⟩,⟨Z840,Z1481,(R u36 Z2237 36),(R u57 Z2949 57)⟩,⟨Z996,Z1576,Z2421,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4058,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1260 121),(R u36 Z1803 36),(R u36 Z2657 36)⟩,⟨⟨(R u6 Z644 6),(R (R Z4144 u48 48) u112 112),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,Z2117,(R u56 Z2808 56)⟩,⟨Z886,Z1510,(R Z2302 u173 173),(R u57 Z3014 57)⟩,⟨Z1041,Z1616,(R u57 Z2502 57),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3746,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,(R u65 Z1675 65),Z2570⟩,⟨⟨Z516,(R (R Z4082 u48 48) u112 112),Z516,Z516⟩,(R Z1318 u122 122),Z1905,(R (R Z2699 u100 100) u120 120)⟩,⟨(R u71 Z723 71),Z1419,Z2170,(R Z2856 u120 120)⟩,⟨Z935,Z1534,Z2337,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),Z1724,(R Z2616 u179 179)⟩,⟨⟨Z564,Z4101,Z564,Z564⟩,Z1356,(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨(R (R Z790 u72 72) u112 112),Z1459,(R Z2217 u123 123),(R u57 Z2924 57)⟩,⟨Z979,Z1562,(R Z2381 u112 112),Z3200⟩⟩,⟨⟨⟨Z437,Z4045,Z437,Z437⟩,(R u57 Z1225 57),Z1763,(R Z2645 u123 123)⟩,⟨⟨Z616,Z4130,Z616,Z616⟩,Z1381,(R u57 Z2076 57),Z2787⟩,⟨Z858,Z1487,Z2252,(R u57 Z2953 57)⟩,⟨Z1000,Z1582,Z2427,Z3257⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4063,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1277,(R (R u36 Z1823 36) u164 164),(R u36 Z2661 36)⟩,⟨⟨(R u70 Z667 70),Z4148,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R Z2141 u170 170),(R u56 Z2812 56)⟩,⟨(R Z895 u66 66),Z1514,Z2307,(R (R Z3074 u64 64) u188 188)⟩,⟨(R Z1051 u69 69),Z1623,(R u121 Z2522 121),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3866,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R u65 Z1682 65),Z2577⟩,⟨⟨(R Z524 u67 67),Z4087,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1322,(R u70 Z1938 70),Z2730⟩,⟨(R u71 Z730 71),Z1423,(R Z2195 u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R Z945 u67 67),Z1540,(R Z2351 u48 48),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4031,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1181 56),(R (R Z1741 u66 66) u100 100),Z2623⟩,⟨⟨Z571,Z4116,Z571,Z571⟩,Z1365,(R u71 Z1999 71),(R u56 Z2756 56)⟩,⟨(R u65 Z824 65),Z1466,(R Z2222 u123 123),(R u57 Z2928 57)⟩,⟨Z984,Z1566,Z2395,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,(R u57 Z1232 57),Z1789,Z2649⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,Z1385,(R u121 Z2098 121),(R Z2800 u120 120)⟩,⟨Z872,Z1493,(R (R Z2270 u100 100) u112 112),(R u57 Z3000 57)⟩,⟨Z1004,Z1586,(R Z2432 u112 112),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z481,Z4068,Z481,Z481⟩,(R Z1294 u154 154),Z1881,(R u56 Z2665 56)⟩,⟨⟨(R u70 Z674 70),Z4153,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2148,Z2817⟩,⟨Z900,Z1519,Z2315,(R (R Z3078 u64 64) u188 188)⟩,⟨(R Z1056 u69 69),Z1629,(R u121 Z2529 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4017,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z1693,Z2586⟩,⟨⟨(R Z551 u140 140),Z4092,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1346 u155 155),(R u70 Z1946 70),Z2738⟩,⟨Z745,Z1428,Z2200,(R u57 Z2916 57)⟩,⟨Z951,Z1545,Z2363,Z3158⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4035,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1200,(R (R Z1745 u66 66) u100 100),Z2630⟩,⟨⟨Z577,Z4121,Z577,Z577⟩,(R Z1373 u123 123),(R u71 Z2004 71),(R u56 Z2766 56)⟩,⟨(R u65 Z832 65),(R Z1477 u125 125),Z2227,(R u121 Z2944 121)⟩,⟨Z990,Z1571,Z2401,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z459,Z4054,Z459,Z459⟩,(R u121 Z1252 121),(R (R Z1797 u67 67) u100 100),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R Z631 u69 69),Z4139,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,(R u121 Z2106 121),Z2804⟩,⟨Z878,Z1500,Z2276,(R u57 Z3010 57)⟩,⟨Z1034,(R (R Z1611 u64 64) u160 160),(R u57 Z2493 57),Z3297⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4072,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1300,Z1889,Z2677⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,Z1411,Z2156,Z2845⟩,⟨Z913,Z1525,(R Z2325 u125 125),Z3098⟩,⟨(R u70 Z1091 70),Z1634,Z2541,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),Z1639,(R Z2566 u178 178)⟩,⟨⟨Z510,Z4079,Z510,Z510⟩,Z1309,(R Z1901 u69 69),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u71 Z717 71),Z4167,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R Z2167 u122 122),(R Z2853 u120 120)⟩,⟨Z929,Z1531,Z2334,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R u36 Z1705 36),(R Z2593 u122 122)⟩,⟨⟨Z557,Z4097,Z557,Z557⟩,Z1351,Z1952,(R Z2748 u125 125)⟩,⟨Z777,Z1455,Z2209,(R u57 Z2921 57)⟩,⟨(R Z976 u148 148),Z1552,(R Z2377 u112 112),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨Z431,Z4041,Z431,Z431⟩,Z1216,(R u36 Z1752 36),(R Z2641 u123 123)⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,Z1378,Z2064,Z2784⟩,⟨Z845,Z1482,(R u36 Z2238 36),(R u57 Z2950 57)⟩,⟨Z997,Z1578,Z2422,Z3245⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4060,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1261 121),(R u36 Z1804 36),(R u56 Z2658 56)⟩,⟨⟨(R u6 Z650 6),(R (R Z4145 u48 48) u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,(R Z2138 u170 170),(R u56 Z2809 56)⟩,⟨Z889,Z1511,Z2303,(R u57 Z3015 57)⟩,⟨Z1043,Z1617,(R u57 Z2503 57),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3757,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1126 7),(R u65 Z1676 65),Z2571⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,(R Z1319 u122 122),(R u6 Z1918 6),Z2700⟩,⟨(R u71 Z726 71),Z1420,(R Z2191 u171 171),(R Z2857 u120 120)⟩,⟨Z937,Z1535,Z2339,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1172 56),Z1725,(R Z2618 u179 179)⟩,⟨⟨Z566,Z4113,Z566,Z566⟩,Z1359,(R u71 Z1993 71),Z2753⟩,⟨(R (R Z791 u72 72) u112 112),Z1460,(R Z2219 u123 123),(R u57 Z2925 57)⟩,⟨Z980,Z1563,Z2382,Z3204⟩⟩,⟨⟨⟨Z440,Z4046,Z440,Z440⟩,(R u57 Z1226 57),Z1783,(R Z2646 u123 123)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,Z1382,(R u57 Z2078 57),Z2788⟩,⟨Z860,Z1488,Z2253,(R u57 Z2954 57)⟩,⟨Z1001,Z1583,(R Z2429 u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z474,Z4064,Z474,Z474⟩,(R Z1291 u154 154),Z1852,Z2662⟩,⟨⟨(R u70 Z668 70),Z4150,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R Z2142 u170 170),(R u56 Z2813 56)⟩,⟨(R Z896 u66 66),Z1516,Z2309,(R (R Z3075 u64 64) u188 188)⟩,⟨(R Z1053 u69 69),Z1625,(R u121 Z2523 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1144 71),(R u65 Z1684 65),Z2579⟩,⟨⟨(R Z525 u67 67),Z4088,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1343 u155 155),(R u70 Z1940 70),Z2732⟩,⟨(R u71 Z732 71),Z1424,(R Z2196 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z947 u67 67),Z1541,Z2360,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4032,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1190,(R (R Z1742 u66 66) u100 100),Z2624⟩,⟨⟨Z574,Z4117,Z574,Z574⟩,(R Z1370 u123 123),(R u71 Z2000 71),Z2758⟩,⟨(R u65 Z826 65),Z1468,Z2223,(R (R u57 Z2929 57) u185 185)⟩,⟨Z986,Z1567,Z2396,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z4050,Z453,Z453⟩,(R u121 Z1246 121),(R (R Z1794 u67 67) u100 100),(R u36 Z2650 36)⟩,⟨⟨(R Z627 u69 69),Z4135,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R u121 Z2100 121),(R Z2801 u120 120)⟩,⟨Z873,Z1494,(R (R Z2271 u100 100) u112 112),(R u57 Z3001 57)⟩,⟨Z1019,Z1587,(R Z2433 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z484,(R (R Z4069 u48 48) u112 112),Z484,Z484⟩,Z1296,Z1883,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,Z2150,Z2823⟩,⟨Z902,Z1520,Z2317,Z3095⟩,⟨(R u6 Z1069 6),Z1631,(R u121 Z2531 121),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4018,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1152 71),(R u36 Z1695 36),(R Z2588 u122 122)⟩,⟨⟨(R Z553 u140 140),Z4093,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1347 u155 155),(R u70 Z1947 70),Z2739⟩,⟨Z751,(R Z1450 u157 157),Z2201,(R u57 Z2917 57)⟩,⟨Z962,Z1546,Z2365,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨Z417,Z4037,Z417,Z417⟩,(R (R Z1212 u72 72) u120 120),Z1746,Z2632⟩,⟨⟨Z578,Z4122,Z578,Z578⟩,(R Z1374 u123 123),Z2005,(R u56 Z2767 56)⟩,⟨(R u65 Z834 65),(R Z1478 u125 125),(R u36 Z2231 36),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z992,Z1572,(R Z2404 u48 48),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z460,(R (R Z4055 u48 48) u112 112),Z460,Z460⟩,(R u121 Z1255 121),(R Z1798 u67 67),(R u56 Z2654 56)⟩,⟨⟨(R Z632 u69 69),(R (R Z4140 u48 48) u112 112),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,(R u121 Z2107 121),(R Z2805 u120 120)⟩,⟨Z880,Z1502,Z2280,(R u57 Z3011 57)⟩,⟨Z1035,(R (R Z1612 u64 64) u160 160),(R u57 Z2496 57),Z3303⟩⟩,⟨⟨⟨Z503,Z4074,Z503,Z503⟩,Z1301,Z1890,Z2682⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1412,Z2158,Z2846⟩,⟨Z916,Z1526,(R Z2326 u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z1093 70),Z1635,(R Z2562 u178 178),Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459800 ok2459800)
