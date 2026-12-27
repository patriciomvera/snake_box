import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 114912455614601) (lf 8781695141208057757862)) (node (node (lf 1450129) (lf 12483354682) (lf 1450129) (lf 1450129)) (lf 828761849185206420) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 7969822190145161576584) (lf 136349643374616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860077) (lf 136903762043033) (lf 958547)) (node (node (lf 106113677893785) (lf 16912449620) (lf 106113677893785) (lf 106113677893785)) (lf 106115691421873) (lf 140202699612367) (lf 8523833435))) (node (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (lf 11745452199) (lf 129206509478091) (lf 16712016103)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 1107986675349635222) (lf 14430134419) (lf 69826438291503)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 122610245066955) (lf 135255098540210)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 122060556402848) (lf 139104060407996))) (node (node (node (lf 9887797121271134814212) (lf 12080685108) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080969475564880016) (lf 7315628109) (lf 131407411765419)) (node (node (lf 47830836387863) (lf 12886089792) (lf 47830836387863) (lf 47830836387863)) (lf 16711622837) (lf 119311441748167) (lf 140203773452495)) (node (node (lf 14832607389) (lf 119859250413626) (lf 14832607389) (lf 14832607389)) (lf 35738356244527) (lf 68725718556701) (lf 16712130775)) (node (lf 31338833174565) (lf 918844288368394372) (lf 15504007331) (lf 70927023841401))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 2213861519564692815892) (lf 7449862223) (lf 16175177963)) (node (node (lf 3246879176145877778440) (lf 16644186232) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103916399648939) (lf 48934106603593) (lf 132507192107185)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 69825364418639) (lf 4722911483302723125304)) (node (lf 129205167055019) (lf 127008023109831) (lf 1892455) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 128107132035269) (lf 1908841)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 12416606375) (lf 14027432137) (lf 62129856929871)) (node (node (lf 50031738740763) (lf 12482723880) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311925) (lf 136903761928345) (lf 974899)) (node (node (lf 7084274890716363292816) (lf 128657222615126) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691323553) (lf 9371950412022486253726) (lf 8255135803))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 16040452263) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 51133264076821) (lf 132507192090831)) (node (node (lf 6241361947) (lf 117659824472116) (lf 6241361947) (lf 6241361947)) (lf 139101174472885) (lf 999920078253867210) (lf 8389566549)) (node (node (lf 11611185315) (lf 131957099724906) (lf 11611185315) (lf 11611185315)) (lf 13624729795) (lf 1859683) (lf 4722938507100450308158))) (node (node (node (lf 1286277) (lf 12885991488) (lf 1286277) (lf 1286277)) (lf 3557187619) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 10671562903) (lf 1187924) (lf 10671562903) (lf 10671562903)) (lf 106115288703129) (lf 122610110881943) (lf 8855513644349823500462)) (node (node (lf 4228128799) (lf 136351925076026) (lf 4228128799) (lf 4228128799)) (lf 69823350956063) (lf 14832853149) (lf 2089207)) (node (lf 3837138962656239321096) (lf 56630151028807) (lf 15638225093) (lf 70927023808577))) (node (node (node (lf 1433735) (lf 16912449541) (lf 1433735) (lf 1433735)) (lf 4279914870218672078868) (lf 16040730831) (lf 16980484331)) (node (node (lf 119307280507029) (lf 17046839422) (lf 119307280507029) (lf 119307280507029)) (lf 102816351084699) (lf 48934106505241) (lf 132507057856721)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 14967070935) (lf 136904835801273)) (node (lf 1053944579064430763) (lf 8486466157489772093574) (lf 4353900032388126785574) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 12416508055) (lf 1728595) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 14362001448) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 4501428942933745877066) (lf 811059)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 106115288670369) (lf 14967054545) (lf 4722929499901061201980))) (node (node (node (lf 1368199) (lf 1105925) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 99516339626131) (lf 10201735192) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119913) (lf 4280059003001081724948) (lf 132507192058031)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 990912328639266970) (lf 8523817079)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 7181459523) (lf 4686022498755334094910))) (node (node (node (lf 1679517) (lf 14362001413) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 14832738501) (lf 62129722712141)) (node (node (lf 118208171532435) (lf 14630920282) (lf 118208171532435) (lf 118208171532435)) (lf 1116998273120764056) (lf 122609976533143) (lf 1974385)) (node (node (lf 4228112407) (lf 12885590080) (lf 4228112407) (lf 4228112407)) (lf 12953575611) (lf 16980353181) (lf 2039929)) (node (lf 10994736874783114616866) (lf 118210990497987) (lf 15906709669) (lf 70926889525313))) (node (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 103915996995749) (lf 14966972615) (lf 139104127639725)) (node (node (lf 119307817394325) (lf 105563317338136) (lf 119307817394325) (lf 119307817394325)) (lf 846779546229620890) (lf 66526426865689) (lf 1085498367919587504)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 14967038159) (lf 1121531562716496056)) (node (lf 7315267629) (lf 48933703852103) (lf 135805726957799) (lf 3211535)))) (node (node (node (node (lf 172037) (lf 3277149) (lf 172037) (lf 172037)) (lf 11879702699) (lf 8560262142083443753096) (lf 66528037642281)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 16577454231) (lf 6107619411) (lf 61030076833839)) (node (node (lf 102815008776339) (lf 16107044904) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 122610379350171) (lf 2023603)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (lf 869299194305052832) (lf 14832836769) (lf 16980476092))) (node (node (node (lf 900799099506311300) (lf 10200743941) (lf 900799099506311300) (lf 900799099506311300)) (lf 132504104607919) (lf 5436448837) (lf 131407546245323)) (node (node (lf 810733704834072708) (lf 12080783412) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524816023577) (lf 4353854988144777773078) (lf 131407411994831)) (node (node (lf 12684894365) (lf 105565599039546) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401632412) (lf 68725718605909) (lf 8523800663)) (node (node (lf 127005338427555) (lf 139654620758136) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 1859779) (lf 140204243271870))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 1466515) (lf 1695823) (lf 68727060930637)) (node (node (lf 1253401) (lf 15704662122) (lf 1253401) (lf 1253401)) (lf 4501275802401721630746) (lf 9076770979996205891734) (lf 4722875450107926020144)) (node (node (lf 10805829787) (lf 128655746220096) (lf 10805829787) (lf 10805829787)) (lf 12953575599) (lf 69825364451415) (lf 4722911483303528562776)) (node (lf 129204227498147) (lf 127008023060679) (lf 129757943185572) (lf 3195139))) (node (node (node (lf 401425) (lf 1105960) (lf 401425) (lf 401425)) (lf 101716973625493) (lf 1712209) (lf 139104396091597)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311931) (lf 16711885015) (lf 1085497268139327664)) (node (node (lf 88521357631641) (lf 15435874388) (lf 88521357631641) (lf 88521357631641)) (lf 4722659250934311747616) (lf 17114587295) (lf 8389615723)) (node (lf 11611234469) (lf 119310502125765) (lf 135805726941351) (lf 3326223))))) (node (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 128107668906183) (lf 9076843046387410583718)) (node (node (lf 1712273) (lf 12885426183) (lf 1712273) (lf 1712273)) (lf 846776247694688404) (lf 14027448525) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860061) (lf 16711885001) (lf 958515)) (node (node (lf 10805813401) (lf 17046683732) (lf 10805813401) (lf 10805813401)) (lf 106115691421857) (lf 140202699612319) (lf 8523833403))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (lf 12819226795) (lf 120410282221763) (lf 15638257865)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974287171734) (lf 14698569923) (lf 110620845065368920025317422)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 122610245066907) (lf 8389599349)) (node (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 122060556337312) (lf 2089087))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 1080969475564863632) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 10256524826167014998022) (lf 13422362641) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953526425) (lf 119311441748119) (lf 140203773452463)) (node (node (lf 8117414157133615939732) (lf 126456320278586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244511) (lf 12839352759550854397980) (lf 2040055)) (node (lf 31339370061863) (lf 1630279) (lf 15772442819) (lf 70927023841393))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 4279914871868140961828) (lf 14027448523) (lf 139104396091627)) (node (node (lf 3246879176145877762056) (lf 16912449553) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103916399648923) (lf 66526426882133) (lf 132507192074449)) (node (node (lf 12819095707) (lf 13422461000) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 69825364418591) (lf 4722911482203211497528)) (node (lf 129205167022243) (lf 7896134315035445444742) (lf 61029808365607) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 128107668906181) (lf 66528037642343)) (node (node (lf 10403094675) (lf 688135) (lf 10403094675) (lf 10403094675)) (lf 12819308711) (lf 16174948557) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 12885426216) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311917) (lf 1117012018962432152) (lf 1007715)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 14967087321) (lf 2072701))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 16040583343) (lf 129206509461699) (lf 16712081641)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 4280059004650550607940) (lf 132507192090799)) (node (node (lf 2214830101) (lf 119858847760436) (lf 2214830101) (lf 2214830101)) (lf 139101174472877) (lf 8191345281055680184474) (lf 8389566517)) (node (node (lf 12148056227) (lf 136355146301546) (lf 12148056227) (lf 12148056227)) (lf 14161600707) (lf 7181492323) (lf 4722938507100450177086))) (node (node (node (lf 1417349) (lf 13422862408) (lf 1417349) (lf 1417349)) (lf 3557187603) (lf 14027432133) (lf 1071985919098699946)) (node (node (lf 118208171548823) (lf 14362001425) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184565) (lf 122609976631495) (lf 9372026984762365821102)) (node (node (lf 6375612447) (lf 138550948364346) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 139103053766861) (lf 16577781975)) (node (lf 3837174995301750325256) (lf 56630687899719) (lf 15638225061) (lf 70927023743041))) (node (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 4279914871868140847124) (lf 13893198023) (lf 15906726093)) (node (node (lf 101715631349911) (lf 10200875032) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844221098) (lf 66526426882073) (lf 132507057660081)) (node (node (lf 14966841503) (lf 128656283091016) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 14967070927) (lf 136905708339416)) (node (lf 1053944579064422562) (lf 8486466157489704943750) (lf 4353927054535982366758) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 7969930299079227113608) (lf 66527500754985)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 16577405079) (lf 5839167571) (lf 69826572574767)) (node (node (lf 102814874558611) (lf 14630469672) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 4501428942933745877018) (lf 4501537042519412064306)) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (lf 7121298999747529801888) (lf 14967054497) (lf 4612235521360850026556))) (node (node (node (lf 1630343) (lf 1106053) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 1053955576194228418) (lf 1117024664621465800)) (node (node (lf 99516339658901) (lf 327697) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119897) (lf 1761367) (lf 140203907735759)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 999919527894007962) (lf 8121147495)) (node (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 7181459491) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 14362386518) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 15906480325) (lf 62129722712109)) (node (node (lf 14429642899) (lf 15435874321) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 9076798002144061571270) (lf 4722875450107926216784)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (lf 106115691405487) (lf 1135028616763637916) (lf 70926621139049)) (node (lf 102816082665643) (lf 127007083520195) (lf 15637979301) (lf 70926621089857))) (node (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915996995733) (lf 16040714439) (lf 16980517101)) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (lf 855786745484361882) (lf 66526426767385) (lf 8892402629997261095088)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 17114587351) (lf 1121531562716496056)) (node (lf 4094009381) (lf 3837319124235667931144) (lf 131407277777063) (lf 3244303)))) (node (node (node (node (lf 303109) (lf 3211615) (lf 303109) (lf 303109)) (lf 11879702695) (lf 58829979623499) (lf 62129453998121)) (node (node (lf 7748434236364146507923) (lf 15704342535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096216887446) (lf 5839151171) (lf 69826438324303)) (node (node (lf 120407194820755) (lf 16643981352) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665325) (lf 121510733439179) (lf 1859795)) (node (node (lf 12013887651) (lf 138553095848026) (lf 12013887651) (lf 12013887651)) (lf 869299194036617376) (lf 14832771233) (lf 16980345020))) (node (node (node (lf 237585) (lf 10201636888) (lf 237585) (lf 237585)) (lf 132504104607917) (lf 6241787981) (lf 131407546245291)) (node (node (lf 810733705035423876) (lf 12482723857) (lf 810733705035423876) (lf 810733705035423876)) (lf 66524279021593) (lf 4353827965996922093590) (lf 131407411994799)) (node (node (lf 14832378013) (lf 109963645616186) (lf 14832378013) (lf 14832378013)) (lf 9298010295745849426076) (lf 68725718605901) (lf 7986798679)) (node (node (lf 15503515811) (lf 139654889193596) (lf 15503515811) (lf 15503515811)) (lf 13490495683) (lf 1859747) (lf 140204243140798))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 12550824099) (lf 6376005711) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 16107044881) (lf 18143619768341) (lf 18143619768341)) (lf 4501284809600976371738) (lf 9076798002144061472918) (lf 4722875450107657584688)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 12953575583) (lf 52232909938719) (lf 4722911483303528562744)) (node (lf 129205167038635) (lf 118211393151171) (lf 127558517031076) (lf 3219847))) (node (node (node (lf 663569) (lf 12080021511) (lf 663569) (lf 663569)) (lf 103915996881045) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504365) (lf 14564384921) (lf 974965)) (node (node (lf 10805829789) (lf 15704342612) (lf 10805829789) (lf 10805829789)) (lf 4722659250934043246624) (lf 122610245099727) (lf 8389615707)) (node (lf 12684992683) (lf 128106595147973) (lf 131407143297191) (lf 3277079))))) (node (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 128106595147913) (lf 9076870068535266164902)) (node (node (lf 1812111379) (lf 12886007872) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 14027448521) (lf 62129856929895)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 14564270233) (lf 1007735)) (node (node (lf 12953329821) (lf 119861129461846) (lf 12953329821) (lf 12953329821)) (lf 106115691389105) (lf 140202699579599) (lf 8255266907))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 16040452267) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 1107989973884518550) (lf 14698569875) (lf 132507192090855)) (node (node (lf 981886983952629915) (lf 109963242962996) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 122610245001371) (lf 8121131093)) (node (node (lf 10773096719422698307588) (lf 138553901154406) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14161584323) (lf 122060287901856) (lf 70927023726687))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 1466419) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 10268893331) (lf 13422960712) (lf 10268893331) (lf 10268893331)) (lf 16711688377) (lf 122610110881991) (lf 9372026984762366017742)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 14832853197) (lf 17114783975)) (node (lf 31338833174537) (lf 47833655337027) (lf 15772442787) (lf 70927023841345))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 4279914871868140961812) (lf 14027448519) (lf 132507057873101)) (node (node (lf 88520954929301) (lf 16912621692) (lf 88520954929301) (lf 88520954929301)) (lf 103916399583387) (lf 48934106603545) (lf 132507192074417)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 12913148743045081579550) (lf 136905775456473)) (node (lf 837765199746654370) (lf 8486430125394151096454) (lf 4353927054535982596166) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3211583) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 12013707411) (lf 1106004) (lf 12013707411) (lf 12013707411)) (lf 12819308695) (lf 16174948553) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 13422362664) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 1794139) (lf 1007667)) (node (node (lf 3422871587) (lf 136353804124246) (lf 3422871587) (lf 3422871587)) (lf 106115557171361) (lf 14967087313) (lf 4722929499901061333084))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 129207314800843) (lf 16175145161)) (node (node (lf 86321931657363) (lf 17046757502) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023605) (lf 4280059004650550607892) (lf 140203907735783)) (node (node (lf 6241361941) (lf 126455917625396) (lf 6241361941) (lf 6241361941)) (lf 139101174472861) (lf 999920078253867162) (lf 7852433461)) (node (node (lf 12148121765) (lf 138554169589866) (lf 12148121765) (lf 12148121765)) (lf 15235342531) (lf 6913024067) (lf 4722938507099913306174))) (node (node (node (lf 1679493) (lf 688133) (lf 1679493) (lf 1679493)) (lf 1482931) (lf 14832771277) (lf 1941613)) (node (node (lf 14429659287) (lf 14362484822) (lf 14429659287) (lf 14429659287)) (lf 136901614280857) (lf 122609976631447) (lf 9372026984762097385646)) (node (node (lf 4228112411) (lf 139650460008506) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 139103053766813) (lf 2023655)) (node (lf 3837174995301750308872) (lf 56630687948871) (lf 15906660549) (lf 70926889590897))) (node (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 103916265447603) (lf 14966972619) (lf 15906726061)) (node (node (lf 119307817394327) (lf 98966247473176) (lf 119307817394327) (lf 119307817394327)) (lf 855787295844221082) (lf 66526426865737) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 17114587355) (lf 136905708339384)) (node (lf 1417261) (lf 1646665) (lf 4353927053985891008550) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (lf 12819259543) (lf 6107603027) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 15435874344) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 122610379350227) (lf 2023651)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (lf 869299194305118384) (lf 14966988961) (lf 139104127525053))) (node (node (node (lf 40134926082057) (lf 1089553) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 702645114753925252) (lf 1187880) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953443865) (lf 52232775721031) (lf 140203907735727)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697964) (lf 1810525) (lf 8121147479)) (node (node (lf 56628003282983) (lf 139654083887216) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 1892579) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 1532083) (lf 15906611405) (lf 68726792478797)) (node (node (lf 14429708439) (lf 15436226662) (lf 14429708439) (lf 14429708439)) (lf 4501284810151336230954) (lf 8191327264458147414166) (lf 4722875450107926216752)) (node (node (lf 6375858207) (lf 119859653066816) (lf 6375858207) (lf 6375858207)) (lf 106115691405471) (lf 1826911) (lf 70926621139033)) (node (lf 129204361732267) (lf 118211393167559) (lf 15906414757) (lf 3162371))) (node (node (node (lf 139273) (lf 10201653272) (lf 139273) (lf 139273)) (lf 103916265447589) (lf 16040845519) (lf 16175177933)) (node (node (lf 119309428072601) (lf 10201235480) (lf 119309428072601) (lf 119309428072601)) (lf 1548349) (lf 12691760790363645214744) (lf 1085498367919390896)) (node (node (lf 10625473221738958618640) (lf 14362001492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738356260921) (lf 14967038111) (lf 136904768684216)) (node (lf 7315365933) (lf 3837319128084159971336) (lf 128108608413863) (lf 3260687)))) (node (node (node (node (lf 565253) (lf 3277151) (lf 565253) (lf 565253)) (lf 12819243183) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 1107989974287270054) (lf 14698602707) (lf 69826438324271)) (node (node (lf 120409073901723) (lf 16912449576) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 121510733439131) (lf 1859763)) (node (node (lf 8338730055520019054755) (lf 139652607492186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869298094524989600) (lf 122060556402896) (lf 139104060407996))) (node (node (node (lf 368657) (lf 327685) (lf 368657) (lf 368657)) (lf 864788446912544912) (lf 6241755205) (lf 130307900137643)) (node (node (lf 1237015) (lf 12483436602) (lf 1237015) (lf 1237015)) (lf 12953526453) (lf 4353854988144777674774) (lf 140203773485263)) (node (node (lf 12684861589) (lf 12482936890) (lf 12684861589) (lf 12684861589)) (lf 9298023808193998979228) (lf 68725718605853) (lf 17114800375)) (node (lf 15503581351) (lf 13758931139) (lf 15772475619) (lf 140203706269886))) (node (node (node (lf 647215) (lf 15704342533) (lf 647215) (lf 647215)) (lf 12550824083) (lf 7449747535) (lf 13429734148749316948012)) (node (node (lf 48930482233365) (lf 16107315312) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559979) (lf 9076798001593970114710) (lf 132507192107241)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 17114341567) (lf 69825364451407) (lf 4722911483303528431672)) (node (lf 102816082649251) (lf 127007486173379) (lf 129757540286628) (lf 3227907))) (node (node (node (lf 1187977) (lf 12080701492) (lf 1187977) (lf 1187977)) (lf 846777897163571364) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 7969822190145161576596) (lf 128653061865496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504349) (lf 136903762043081) (lf 1007733)) (node (node (lf 10805829785) (lf 16107044948) (lf 10805829785) (lf 10805829785)) (lf 4722659249834531618848) (lf 140202699612375) (lf 8389615675)) (node (lf 15906218155) (lf 110514274869385) (lf 9076870068535266394310) (lf 3195163))))) (node (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 119311039013061) (lf 9076870067985174806694)) (node (node (lf 5570224147) (lf 13422362631) (lf 5570224147) (lf 5570224147)) (lf 12819308723) (lf 16174948559) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 12080021544) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 16711884953) (lf 974931)) (node (node (lf 12953329817) (lf 126458199326806) (lf 12953329817) (lf 12953329817)) (lf 106115691389089) (lf 140202699579551) (lf 8255266875))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 12819226791) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 16912449543) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 981902380672499858) (lf 140203907735787)) (node (node (lf 1286173) (lf 12080283700) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 120410684874907) (lf 8121131061)) (node (node (lf 99517413499043) (lf 139653412798566) (lf 99517413499043) (lf 99517413499043)) (lf 15235326147) (lf 120960776274080) (lf 4722938507100450308190))) (node (node (node (lf 1679505) (lf 12885426181) (lf 1679505) (lf 1679505)) (lf 3959857203) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 118207768879251) (lf 688145) (lf 118207768879251) (lf 118207768879251)) (lf 16711622809) (lf 135804653084887) (lf 9372026984762366017710)) (node (node (lf 2214846487) (lf 131953878499386) (lf 2214846487) (lf 2214846487)) (lf 69823350956079) (lf 16980353243) (lf 17114783959)) (node (lf 57727112241161) (lf 47834058006599) (lf 15906709731) (lf 70927023808625))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 4279896855820162596884) (lf 14966989007) (lf 132507057873069)) (node (node (lf 101715094462613) (lf 17046683665) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 66526426882121) (lf 132507191877809)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 12913288357382577569822) (lf 136905775456441)) (node (lf 1053937981860438178) (lf 8486466154191170060422) (lf 4353927054535982596134) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 128107668971721) (lf 62129454243881)) (node (node (lf 14161191059) (lf 14362001415) (lf 14161191059) (lf 14161191059)) (lf 16577454265) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 688168) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 52233044189211) (lf 811091)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 106115557105825) (lf 14967087265) (lf 4722929499901061333052))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 129207314768067) (lf 16712016073)) (node (node (lf 99516071190675) (lf 10200743953) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 4280040988602572242964) (lf 132507192058063)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 999920078253801626) (lf 2023543)) (node (node (lf 810742502000967812) (lf 139653681234026) (lf 810742502000967812) (lf 810742502000967812)) (lf 14161633475) (lf 6913024035) (lf 4722938504900890050622))) (node (node (node (lf 1417373) (lf 1089620) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 15906513101) (lf 68727060930667)) (node (node (lf 10671546515) (lf 14630469649) (lf 10671546515) (lf 10671546515)) (lf 136902151184537) (lf 118211661586583) (lf 9372022478413690945710)) (node (node (lf 6375596059) (lf 109964048269376) (lf 6375596059) (lf 6375596059)) (lf 11732417495893935505438) (lf 16980353229) (lf 2023639)) (node (lf 1400875) (lf 113812943986883) (lf 15906709701) (lf 70926889590849))) (node (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 101716973740197) (lf 16040714443) (lf 139104127639757)) (node (node (lf 101715094462601) (lf 102264782405656) (lf 101715094462601) (lf 101715094462601)) (lf 855787295844155546) (lf 48933972287513) (lf 1085498367919587536)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 14967070879) (lf 136905708208312)) (node (lf 3288703013) (lf 57729259987013) (lf 128108608643271) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 8560262142083443769480) (lf 66528037642313)) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (lf 12819161239) (lf 5704933443) (lf 61030076833871)) (node (node (lf 120409073885339) (lf 15704342568) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 122610379350219) (lf 2023635)) (node (node (lf 12013854883) (lf 131956025983066) (lf 12013854883) (lf 12013854883)) (lf 869299194305118368) (lf 14832836817) (lf 16980476124))) (node (node (node (lf 684626317392527492) (lf 1187973) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030849709) (lf 1679437) (lf 59930565173291)) (node (node (lf 810731505810817156) (lf 12080021521) (lf 810731505810817156) (lf 810731505810817156)) (lf 66524816023593) (lf 4353854988144777773126) (lf 140203773485287)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697948) (lf 51133398294605) (lf 8523800679)) (node (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 1925347) (lf 140204243271902))) (node (node (node (lf 253969) (lf 14630821978) (lf 253969) (lf 253969)) (lf 1466531) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 7895918115861830975622) (lf 15704342545) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4501284810151336230938) (lf 9076798002144061571222) (lf 4169459615997977296944)) (node (node (lf 3468267126628559306774) (lf 126456722931776) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 140200686117051) (lf 52232909938767) (lf 70926621139001)) (node (lf 102815948431523) (lf 127007486189767) (lf 129757943185604) (lf 3187075))) (node (node (node (lf 270353) (lf 327687) (lf 270353) (lf 270353)) (lf 103916265447573) (lf 8781650092566125297862) (lf 16175177901)) (node (node (lf 119309428007049) (lf 117657945423896) (lf 119309428007049) (lf 119309428007049)) (lf 35738222026805) (lf 14564384969) (lf 1085498367650955440)) (node (node (lf 10625612834976808796176) (lf 14630469716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 4722659250934311747632) (lf 17114587343) (lf 8523849851)) (node (lf 11879686315) (lf 114912455614661) (lf 127008828350631) (lf 3293455)))) (node (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (lf 16040468655) (lf 120410416455883) (lf 16175145191)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 1107989974287270038) (lf 14430134467) (lf 69826438291535)) (node (node (lf 120409073868947) (lf 17046683688) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 121510733373595) (lf 1728691)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 999920078052524192) (lf 139104060407996))) (node (node (node (lf 630801) (lf 1089576) (lf 630801) (lf 630801)) (lf 1080961229026328720) (lf 7315497029) (lf 131407411962059)) (node (node (lf 47830433718291) (lf 12885426193) (lf 47830433718291) (lf 47830433718291)) (lf 12416622745) (lf 4353854987594686316566) (lf 140203773485231)) (node (node (lf 14832345237) (lf 117660227125306) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 68725718556749) (lf 16712130791)) (node (lf 1035923583015338118) (lf 13758963909) (lf 15504007363) (lf 1148553160883421374))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 3246879172297385738248) (lf 16643981329) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105016045559963) (lf 1777753) (lf 132507192107217)) (node (node (lf 14966595743) (lf 138551351017536) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 69825364451359) (lf 4464643554372395663416)) (node (lf 129204361715875) (lf 127008023044291) (lf 129757942939812) (lf 3293443))) (node (node (node (lf 1319057) (lf 12482723847) (lf 1319057) (lf 1319057)) (lf 846777897163571348) (lf 12396716465226540220432) (lf 16980484269)) (node (node (lf 7969822186296669536392) (lf 131951596797976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 119311441666201) (lf 958563)) (node (node (lf 12953329823) (lf 16643981396) (lf 12953329823) (lf 12953329823)) (lf 106115691421881) (lf 122610245099679) (lf 8523833451)) (node (lf 11879686309) (lf 119311039013063) (lf 9076870068535266394278) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c45c4b7b919a232429a8b7b058e22c25bec62f118a13845ab4b7b94e62dcc45c4b798466072a5b6c0bd11922334249855516da232429a855516f222e439688cd16f622c42728b1a96f701fc03e8043106e031416380b902052de605e88cd14e623842718b7894e71d0c5394b7989261cd425c4b6b96d603ea5bbc09d015209fc45c4b758c3223725b9c4e516d12dc603080430132048a5b7c06110e2025406b4b6d91c21cd427184b896d702745ab4b698e5a2c6a5b3c2330da92d962b685a296c7124c2554b618d0617925afc6870f4d2d76252812096b710545acc3b3095d2d5e24984ac96ab2ab446a4b5389261c4a5a8c1bb0c0d2d3e0dd8602969b151c3cd4b4b8a6a12b25a4c49509592d1e219853294671d1c5194b4587962d0e34a85e4968309341404b3f8a06231259ec2c1049a09f259dc2b711692ce62b987b6966f1a542f34b3591722cce194808100fe2cc615e839c965f0aec3b04b2d8c4a1db2511ca2311b92cae3128a228fb320bc3ec47e58fca017a594c08100fe0ab458988c0964f02941324a538152294a592c7330ebd2c8e156824705ee275a511c0830102288a3f1c7e300812c8637988dc963f0bd43c84b1d85fe1e4258dc493163302a425647d785721d723eac7d70fa92c5e1e584b6962b020403f8a090ebe1f3c3e082a7118223a4589c35d07352c4618487cf0f212c3e1588a18905302a413247f78c9e1e32351c05f0d461fdc40f8828866f1c841d78b030a361e5a19ac337009e0cd2541c48b150528f61968a3c961b113c22585d6961712742a94b098d6206e42ff4b05960a153c33e8796960b29345824b07830a15442d04b058f2e1e642a88a3c960727ec2184ad387c22b4a580c45107812bfe3a5849f07be17f426e86b10d5e03540394afd8d621bda57dc07f0106233427c85a495cb2b9443c8919121a01cc30686c112292b9657d861b0c2a228457289a095f722244b680730c1e1b044b44af595e219f433f8af495f316d42ed4af795e219ec33c8af593d20154579c32d0f352bc63cb8799065627a2577c2af006a038a1ffc4d707fe13724f4c54d13d12bb61ae87ba95d714142d24ae9865209fa573c3d70bf92b96360807295c7163c07d4ae1856e1d6a542c4e715092b7e39a855694d704ec22a8a6a95bb1be410f86ee80332134271872500312b6e38f829e95b318443ac4ad78f061eaa56ac57107aa136a569c6af0bf92b4632685d6959f1c9c3ad4acd8c121d6a565c4df0ec12b260dd82a0958f1cd43ad4ac58c3a1d82561c20500a92b0630c875a957f0b343b74abd8d162ab255dc16f0201203e02f834f0fea209c4074ab982de038a55bc559156b0d143d54ab38cf62ac61978798955f1cd42d5860b155b0f2c2f24aab8b6e1c823cec5470f392aa61598a5e954f1cc43ae445d88b61172552c24f062609f23fcc8210fc3017c3f087f89547091c51d4a178e56285a550c33f0f552a7e08f853294db12745364a9d87420f92547c737151d2a6e160877095330c7c3cf4a97823e0bca54ac67500a92a4e309875a95230ca43cd4a8f8d3e1e9a546c68b0f4d2a2e2b987ba95131f143d54a8786120de2542c7350eb12a0e33a86f8950319e45354a7f8e920d745224a5986a2296253ec233039929ee2c28a798d821eda53bc3d90bf929d6113807294e70b043b7445d88ba1e9a538c2cb0edd29be2aa87a694db15a426b4a6b8cf60152534c68b0f51299e318876a94cb1a542f64a638f5611843d44a618e461d723fec82f0ff9297e393875c94bb1a443d34a5b86520af41cb4a5984aa0a7a52bc7350eb900762ac87aa8033007400c8a5294ab1acc24386f494a7124c2574a518e860934160829e949f0be43c84a4d8cfe0152525c6ad0f7129261ef84dc948f1d045144a45849a0af414f4a43891a1692520c57f09b928fe2178532947b0cac02a4a3b803600641334a398f921d8251bc7d30ec128d63e38760946715f426e43c987921792381c4870b4509ae162876c84c30984381826a946318843b54a2f8cd21e62516c3c3096d28ae165876c945313e43b545578e4a1d7a1e6c73b0932155c1e684b6944f12542574a258c46180a511c6ad0ded2886194839c943f09343a182c105412876312876a94371d2c1ec862909fa180c38d84d894331c9c3af4a17848e0bfc1314a158f821d6a509c73d1423141c3b749fb888e27ea507c5db0bb2114c33b8054941b176c2ec84530781280e2398a029417078c3254a098e4a1d62503c73f0e41281639887a8940708ac0394a018e7a1eda4ffc72b06121f143c749fd83ba0bca4fdc4490f2d0b8e38f82e30a5927e62dd872093ef1acc3db49cb939600024fac19f0bb927ce176816b0a5927c608f852c93df0bb438c87b893db06bc2ee49eb894a128c00a49e98a9601524f3c32313b91fc6322864b0412112402a47e58fe21f6e02087db0fc9279634285e68fab1f5400049e38b8610bc32449e1800201043ea882d0fc5277e26f875893bb19c4337805493b710b42c0852893b3093c18982ec93af1c9c13149d58c161d624e9c3090f1d27461ec84d2939f1cec2f249cd879e10a41d849cb80be1f6441787f093931fc402f49c7820a027404d4763874e0e8c32147618ec61bec3b049c5819a13624e1c60b0e661d6a4e0c7250eb926fe496860b126126f64bc860b12f9) (q (ReplayFast.packedGroup 6 0x2c5447084b115f52f263bb8ba6962b233458a88e90e622fb447287230f822f243ac84b1010601fc2d284f7118a2ffe30e88b4954f1f043918aa697931d3c19b849d0962137c26b80cd116213c44644b15866e151c472872317922374258808300fe23242d28b5509be13dc35688c511aa1ccc3088b1497fb00440488b4697930cdc2a38bc897f71dfc3d44bf7812e04825fac6850bc92f264648bc909be0cdc24e88e509ee13ec46288b117ea23543a58bf711722fe62da8bf297ef185c3e682b30ec12fd630b87cd0e4a2f2426f87330eb12fce126872097e313b44644bef836217aa5f6c547066d2fae04882ec97d31ab43a287b697cf020403f833f176d287639f8a1c97cb235434a88d897171a0c5c54be389e61d625f0c6830f512f7e31085fe97bb13cc3b04bd78b961c825e0c08301022f0219bc337179312c45d1c08300fe16925ccc06300ca16dc2da86c896fb185c2768a0896ef1d1c2694a218ce6020c040862b0df10cde2588043008e137c19b88cd15f613dc27d88e10aa623144588bcf166a28845bb8a2316fa1ab459288d496fb137c27b88c509f622c45e784b1166a2ddc51188dd0ec21d7c3e98bc911812dde59a88e90e622ddc46e87c70eb92dde3988b35010602043398bdd0df12dc61a287a8944323844628a210c12185c5cc88dc96ab1d1c3db4a21916223845e78b3509621d7c39787310f6e23a219bcba311c2011c02185530a06231446488d109620cdc37e86fb0dfe1cb445c8a2111822dc4474873d0f6e1a0c39e82c10eda18243108b5496e315643a182c10eda18ac31088dd11aa1f2c54643379746238402380430aa6141c45888c909be14d419b8b1b1172288445884b300c6018429a8743058209343b68b7d013a2ddc140831f0b961c841b88b6f14a12886040807f0596288219bc04700862e8c470855309621cf43db85071162232425984df00c601140328535066e22f458d88b9049e0c7c3cc86730cd21b242da8a0716e20bc40f38bd1801e004c253433789be14d4169833716ad2f361238264866f12c439e87b700c60114032809d015222e4160824d04fe0a043b68795035618ac31085cb066e079432486c89747234426f84b10086011c39a8bcf179a1564474855317462f4459a8bd6978f18b437c4ba397461d243db4ba38e6a137c5e38505118a288c5f082a7174623043e98bdf11b92f864628a2317c11fce3f9805e978f137c4588b3516fe137c5e388dd17c6182c46a874515d92f8e59a8be0978f2cd439a84df16ea2f1a5f0c7350ebd2f7e34186ad17622d525ecc3cb09752f4e30b8758979b2f3c46884df179a23a43c08bd314ae2f3c39a84df0f8e1f243e088dd118223945ec8bdd8c121d7a5ecc083010201fc37c8b990f2a1a0c1cc833f0f612f5630f85d697a72f344748bcf09be2344040807f0a6a0a9c5e988c9166a22c428288c517aa1f24460839d065222e415888b497ab126439a84ab096e0fbc5044b3585720acc59a88c0979b2f345ec8bd497b72e0c4604bd9854e2f3c39a84df1746230415c8bd7916214144628a230eb12f565e68bcf17a3137c52b4bcd8086011c5e68bd10aa62dd446e861911692f36468849909be12c4153874917461edc46082b90fa622c446e8505179a23125e9c043008e154a5e8cbcf0e6a137c3af4bcf8e4a23225e6c6ad17972c5c46a4bc98e5e2bb25e3ca1911720ca45e2c6730f312dd604180810c122dd25e1c6950f4d2f0633986f4944718243088617144623525dfc011023e2d1a3fbc7790fed2ef63bc879097771dec3c84bb9810201fc1ae8bb7858a0e6a58ec77d1639293e3be8a4e976b1c8c5d9c4eb14ad2ec635686a711aa16ac46c4bab8eee020c0408baa975f093c1764bad95420e6a5d5c6f90c9a1e325d4c35111792e9e1848ba58e561e425d1c08100fe2c4a5d0c685173f16ac2f24b9d85ee098a5b5c25505d512c65b5857309612e6e2808abe9733020c04086f696bf1dfc5af4b978c421b325cac4fd0ee12e46054826689632dac46485350b1615a446884b111c21d043b7876b14e622e439684950c5e231416388b1015213bc2564b3384660dda258c8c911d22dac2b488d1092a2ccc45c858b09622e444604b938c2622d25c8c7250a6a2e4445884f116312e4603f807d171f03345c6c2c302012e263928b8889631cc45b5856911a2232424a858b0a6a1f2415684b097171a2c34388d511b22e1e2de864296672dac464858b170e2ccc4744b8989e21d7a258c72517121c94041807f00fa1d6c3ae860909da231420b841909a20ecc07d809d09612cce398807f00fa2ccc46087c917161f5c45880cd02011f5e39284f10fad2e2e39282a7057e2e263ae84f111612e1e5b58047008615a42a94b7f96fe230258bc73b162d2dee0228837032606ba5b6c73b09262c5a5b5c8c9119a162c5b68b7b16d62384460872509c62e1c5bfca570f9e2dfc4724b8780fe01f415382b9020222c25bfc735010602043af8a570c121f4c46e8b758ce61be25b5c8c9119a2dec47084e30e6a1c945b68535008e010c5b588b1170e15b45c185530ebe2dfc3048083010201fc19483990f6a22d437b8b74970f233427187350e4a019403088e90b12151c47287c10eba2e1615d88b49707020403f82a716252dae271872500fe01f45b54b7b96f62e063a1876e96ff) (ReplayFast.packedGroup 6 0xa12456c0330062181a454c5dd112b064444a48a58c322b1a450c42f0761227631787709133190c0fe864a912b07e40d748918e662b62446c5bf15fd22263058a34910b13845b648818e6e299243ec72314290056431801490f3214c4444875909e2212438c849110121ae435887c90df219c43c485790da21d241ac85f10e120ce425886e90632104418482f907620ba415c85b1055209e41f8826903f211440f481190ae2042404c74d186d01ce41b8072900f20dc40447f5906a201a016c01f0059005e00b87f48073007c01c4037803e00da039c83300e5003600680728017002c0394009801201ca00ac8a1002922264488014910b223400a4881910a005243ec8a9002921e6452801490eb22b400a4871913a0052437c889002920c643e8014905f21d400a482b91320052413c8790029207e44080149023225400a480990e20052403c86f002901a6034801480cf019c00a403380660052018c031002900b601680148feb20c400a406b80d60052017c02f0029010640880408003207c000405f904e017a3efc8270fbd1f7641587dc8fdb20ac40347e9905e202202fc7f500bd01063f680408fcf1f9c02047df8fd20102000c7df00011f763ee8000941717145054c538e76314a57fc00d15fd29ae03f8a6a988700cc621470d8e121c325fec4a517f92e261598b88977f12945df4c838e56320a649c5b7192531163988c4496231cac5884aaf8d0a2aba532c5ab14c928563988a1498931d145254c418066310261bc25718912fe61618c36963b1cac58e4b298e9a2fe2584c5c1161106961538b2882ef01dc0bb417580ee05d200dc01b0349030e01380c288fb01ec23e447f80f611fa4ffc77713fd2e563178b94953b00cc54e4b01804a2c02576c74915d90fae01983ea87c700cc1f143e780660f9a1f4c03307d10f9601983e4807300b401c448f8106123a05bc021016d02d601080b48173008405c423f810208fa11ec08104790906040824084870204121418980fe062201bc02d006d280e0198a0281af00bc06b43c1804a0f0205dc021017506fe01881be835f008c0d74c6d804231b260cc445183133362db866b0bb1332e029833c9993270c4bc4cc7885a14a2662c42d0c91330e19f87a899830f843034cbf8b4616740c3850a997b25d465dc3cb0ab212646074cb9885a190a65bc47508ce1bda65ac6f108d21be2659c33f195932c621685bd0d72190a657c42d08ed32b63bb87a899570e843014ca987b213dc2084ca789ee134a652c63b0bb12b4e3a58ad2994715643d34ca18c9a1e3a53bc74b14ed327e3a58720993b15644bb4c9b825e0e5a64cc73d0f71325e1dd83b0992b0efc2ef4c938cd6190c22285d6992305941764a6b8f3229ac3cd4c8f8cca199c02a4c8d83b60baa3f7c7ef00bd322e2108642991307f40f34c878aee1ef2642c3cb173d320e052831104c904b609682648fd7010440f87ea9903156424c84b698ff193c3c74c7d8de2113c37b4c7b8e7a1db263cc74109f21dba63bc3c309a531d6280876e98e706141cc4c718eee1e3a3ecc7d9000131be0f082ea98db022c09880b898d7065c0ca82ea98d31c742db85bb03ce0baa633c68b12f1319653684d70942048a631c1e305d5135638b84d493af067c4eb4b958e822e52630c3bb0bad317e327897a97d709745f54c5d87a2134a545c74715152b662738ad898b7139c3ac4c5398a6179262cc57109a5315e21583b098ab12644bb4c538e1e12ea628c48d0ded313e1df85d6989b0bcc17581330fe12a5633b8a949897269c39c8986989306ec15242a38a52082409989fb00a90a6e15187190535311e2b187aa969f17043a68b4e988b1f1c3ad470d8e1a1ea2621c3e308ca11cc3794c4186ca280a61fc54f0aa2015261ec05100a60cca61dc16b06e130e6140827d027a02d261bc35b01920a7a61ac5ab0e2530ce4a282f912b128365068c31804a176a617c5ab0bcd30b601a83f2985718ac5144c29892a2c6253ac03114e9301e1b38c06984f1ad41b487b894cf1d0427e8a66984b18ac2ef4c2386de1eea610c2010665307e0b384dc983b1264389482d8a5a14bc1d784328fdf20b43f74c1b848e1c4a60cc3a30865305e2718a08982b091c1314c13817a12ea608c3670549303e39d84b693d70cdc2a389ea98171cac45c862b1455302639e876a962b1ddc3c649eb91ca2bec4f588d50e760cdc258808300fe14d446485a50a0623141e58c0911ba183460585eb0bca1c2c2d48743162a23a43dd872917720d9c46088bd181b1f445274b158362302c39d8493010601fc2d284df0a0623141e587c3162a1da425d87a9017a0cfc1514c0b8d061a2c50088e89813235439d83cb0106020431586f90dee198434188d90b56179430a88b4980f095415249eb8962020c03f89eb118a140c2d249eb95f612c44f583370a8e239446484930c4216f439f853509c22c56394808300fe169428388b10eda20dc43884ad095602a41d98b151171301635b87b693d718844f58c038e7e1daa600c2550e412eae394878c93d716d43108bed0e7e0114023876d17561a0419b873f008a20dc43880470a06175c2ec83c113d6004c0d74bab8e7e1db447284df15f6020c04085350dee1ab44748507119222c43948b1b175622e43e282cb11812c562ed89eb84de06ac4f5872095f7))) (q (ReplayFast.packedGroup 6 0x23d4713c18705860e5a468c07f010623442a385a29c4b38844ca885f15e9388e6e08e2282ef0abc5c78900828f051c0bb4e2391c2219c70c8b5f1355388670c8e158b6e19a4698c023004a17725d1cba300fe020c25885a697c326c44b682b11a612e3e0c384fb171d285650a8be11c01285650a85551c2a37044db8d69131a13dc5838e1f91c2219c5824d698ab235a44cc4e1d90a6233457a89849c2b15544d889b311ba218c6fa898b09ee2c1c5824df592fa138c6784a159c2a38043c18df51b8224040c38a149c37151c2b485a0942b238443387ab0f4e2d7c19f86830d1626ac1618397134616f41cd832d0fe2086450a4e19945e385e1968b049beb385c3c187a70d061a1c3458df49c2f0abc5604e158f0626c44d987ab10c6237419f8e1511fe061c28282c3072e0cac51e8c3f0912169a70ac78305621d6c67887a70c2613ac34189a11316384e2da8dba9c2305fc1cc481d80be272440e8565092a1f6c1db8537095534ae7088e0b158225741a28d2a9c23382c4d88d3112d9381e7058e0d1c1e381a043c4e7010d383e1a28e089c1b1e0c55a895a97c32f84705c2b1055225725f0cbe11c161e0c3d486830d0e1a2c5608df5935637d44d14e0b868a37044ae4e0985ee2cca703cac112b92f864d882b10eb626c44ad83450f06182430989a119e216d4702898b17c229da702c4e312f9380e05484ae93a313dc4e84d2b92ba0bdc6954e01936e37044d9470f8796179438784b69bff1a4c3d44dbf84ae36fa180c3011bfb196c3c74dfb9bc2248a6fcc6210bb137de27f8d669beb16f433486231baa19126f9ccf30eb537c62da86329bdf2c74287c2470a1e0b5a6f6c2ff1bd7091c6f2414d8fd6202c17f8247029937a61d983f29bcf17642ee862f0781379615788289bc72974688414d942e053416c81a103a137861a28ad69bbf033c14f4abb817a2aea6eec3451a3b0bdc68e4dc99b9214a26edc6610bad37662ee8dd7912a19226eac8950bb1374e2d485e69ba3129412c87209b9f187c2da86730bb1373612b8dcb8b8a1c826e4c1650a61371e54989569b8b096412b842f10e1370e0de86069b830ac45604dbf836e0a72096c247025936f62788cf09b77188c53b4adb8e9e033456d8d6685fb19a43cf412d85fa04b26dcc6690bb92c9e12382fd164d36de4808db5893a359a6d9c34d069627226d8c61310f936be24e8d6e9b5b22e4004800d001620c26d5c539163936a61618da7819a1d3c14f414d829a0212094c24705fe2c743c7844105f6369409482d69907091c17f8b1d0f1e110417d8c831b4b150c3ef8818897b002c41340c3801621ba043c4bd096e021c0614da3813a09a26d0c62b04d5367e2db85dc9b3b08ec37c4d9b8d2a268a6ccc2c51701365e29a8b1c9b2b033407f47ff982a0bec086c1a113c1021612382fb04ca1f7c04287ff0219053e0a782d69b27298c3f78b1d0a7e150417d87e293971d0c24e8501139536462b08a8e9b1f1cfc3034d8d92621a2c4964d8b925e1a1c4984d89814e038a6c3c5b50bb136163138a769b071d0c67e4d818766176a6bfc5b70bb135f60ca81e49af702f425c4d799ab227745784d5d8a1235726bbc493132135d617b82649a131d042808d089ae7095c12c88569adf1d340668d6e9ae31d3c24e8d6d037613742bd8d4e9adf13fc1ec84d89adb06ec1f08d4e9ad701d403c81cc9ad3219c4708af49acf1d3c4e54d6589fa34126b1c3330f35358634589569abf34ec315868b12b53576317876a9ab706c459b4d598a9a2bca6abc853107631d6167874118e90bee17d81a31829125e24b85b10e2535562e281d90c89354e12382fd1aa302ac1324d4f801a002401847fd806a072a3f4c7fd0fd2074416c8085021935262da86611a9135362db866d0bb9352e2da8d498c3e1762691c7a71a4618ac31089b30d162692151c79b0f2e0a8c2964d47956a25426a2c9dd0f31350e2368c189a831a942fe4d3f848e0abc5c84d3d8c422be269dc62112ad34e606680fc9a6f2ad448549c58e9e271269ac8d3112e1f92699c2b10eb5272e06684d6836706d40d989ca9a6318743ad4d2f833e2c8a696c5db0bae081c0d74d2b923634744d84d29819a0a7a693c26505ea1e82692ccf1136d348e3d5834504d6257a690c493096d347e31585d89a3b08cc15483769a370b3c3ba4d198e861daa135c74304d5345e23983e29a2b16d4310873f0bf9344e2da85d69a230d341a587e49a1f1c7414f4d0d8e863422682c73f1a09342e3a1876f058a0b1c4784d09858e1dba683c0bd053d042e08589e09a0b18a43b54d0391a20034004800b10213406678897e99ff260c39c897499fb0b1c3b64cfb8f061e244ce4cf98f2e1e6c19689dc99ef06c40e54cf584ae06fa679ccf3056e0ab44834cf392160ac44914cf185621d72677c7830f022502676c5850b0e0032675c46708e2105a674c1e31899339e1128229033933960dc860699c7078c647864499c301c4236864b1132079266fc6270bf933763be87791289336e019802f09b1336623883ea99af1dec3bc8994966f16ac39b8b3699ab05940904c31804630c2669c02300420a02668c2510e41333e3be8777129930de0b480d695ff16fc2fe4ad980fa00e2563c86711c20152532c0d3053d28d63bd877d1281285611f820303ee1912142c0230042) (q (ReplayFast.packedGroup 6 0x158c3ef40859c3a0212094c5630ac2348a042cc8302522c742a08783154614fc17f8539048e053c04282d6829f1e0c0a74129954604a4641cbe31462234a5f1c60f108f1a2c71647eb85f6053417f82470fd6141c27c8d53108e0abc47a88731072208c6b44847848e0bfc6a98a3b0ffe208c42348618152037a423c2ff048e37944398d68904715846f288f68fff091c17f8d530f0623d44ba855919051fae0a682fb0fd20d146db8be3108e155417f8783163a1e3c6b485350a72193c2b08d99068a25644aa89530e8616dc24e87211b8a14a23f4c3450fd504b617f8783163a1e3c1808659025a1fa23f5cd9912a11fa66d2855d1a210bee0a6889f10c2236c3f4850711fe25f415782fa8fd3236c430889f0aaa25f417d82a9055e256c47f850f830e365c2d042fb85fe1e0c58e878f0a7e150417d87eb104619743c18247092e099405187fe82530bfc3c18b1d0a1e04a20a6c7830fd2141c68587ab048e0bfc6a9814d055e21cc41c8db311e9053612382ff1aa628ec0a64d53915e3794463414d8f060bfc3c7865906022c740968d53163a14e40a64d538f06222c4268de29a170bfc1238e0c8fd31e0c3d587e91aa637746854d539bba354c6dbcd99117d354e3c182ff0f1e196458e83011bba211c5f1812d1bc5211e6cc884697c73664441414d85fe2c743c1878f0602193c0968659069605323f4c7830f560d146cc895a82ef073c3f48be31b82219445188df02ee354c6db82af120213ec4c6897f0ac6158440cc783163a0c042a0853f1031354e6e08d531a7136de6e08d5311be228c43282ff0f06091c0948de50fbe24042b184fb1319364e2b08d689aa7237c451886505fe091c4bf8d690ac2383a2a1cde5120105de5f18dc111c215542a182a7055e382c4808d530ab226340bb8adb0e9e359c066803906b60d64250849f09b621bc1ea800a9aa72f8c6e082af120215544cc8db5131a158c2b088df1146219417f8783163a1e3c180865912fe150440cc7db1a45150e2a188191a730bfc3c18dee90332f8c6e088df1146219417f8783048e04a40a787df8f0638ac6c9454397c637042a182af1202237c45188650f062c7418087df11be228c432855512fe354c2b08db51319150e2a18be28fbf26642ae8d388a87370417d88df114621942aa82ff0f06091c58e878f025a19643ef8d11103215742b08543133226346f28db69beb137c6784be3936225f458e82b1048e0bfc13284a919e11fa60e787831c0e2f8c26f87e91be9383e6f2898d09f624026faccf113612f8e0e78be30f061fa63d587e90562237c451886512fe36ce3c187a70d2235a63c18b1d0602354e2a0853f1a2134e629d853d1a211fa63c187ab0fd22b046d5897e8fd3354c69c87e89aa72b0445147e98f061e9c3488b5f06960d3450b81a105f6091c17f82651b662b044bf8d530fd134e656088de97c726c46fa898b12fa0ac417f824704ca379404e88ff030e2c9e1618d38942b0ac41cfc61d10f9073e16981cf073e247445a883f142a155459384f90a0624442ac891315ea388a593c55505a636644858be3164e244c2ac890f12220bdc1238265015234244754d37830e168250ac9190f06285469b4b81855620a2593c2a717012346249890e873f073c1cf88d1164e15541698d691c1e13e42818e231c3237744a94e238a8e1e5c3cd8c3d04120ccc09981390a5e168c231848e9c1f35a42aa82d317c6383c70ec2a91a170abc6854e0f9c3a388c24a8e0f1462255c68582470f06379417a8a2f186a2562711ce0f12a1387670789549c3315646ee89549ad3091c4ad82f71ad2141c706c8ff1bca25f26b4c95b0aaa0b4c5f189970ab2262c17b824712fa379468488fe97c7151c2d087970f3604e4104833291a323445f14d238f0638ba5f1cd9910d2238c453878309be141c27c85031206260405fc98f017e25c2468cbe31ad2366427c8783048e23444ba8e1d131212541358621186a261a468cd990a0615542ac88d11c4a1a1c13586090c42348c57a885b190a212a691c967190a264a3fcc7f90ac928c639f8a3097c723744318d9909f2262c2ac8af5132d0e7e0e78be3073d2c9e4d98ddd12bd0e7e3c18e0d1bba211c45f88831a46137c28384f90a0623c44a88953129e02fe01a849301520abc1238713095e037c1338b2705f60edc1cf80bf021938061d4846b07c5357e2a8879a8e1f13a43874d238f061eac3d383451abe34625f1c1cf17c638043c18d229c0335a43c1881d1a5535a6710866913d61e5a695c7a716be1a2c4cf4af38a062e8c317876b0e2a30c4582855115e52f8e4d9886311ba1e0c70c89a91786268440ec62104d50b562818d98839f1e0c123881d123a24645f1890b068a0bdc3d486830d0e1a2c48b89150b7a19a432281cf05a92f8e40e8d2b12362464486861715b235a44888b8f17c623aa6b4c91b1232243430b8c5a9a57207448e8d2b0aaa35a448884f7160e20fc45a8b049ad320fc45a891d0ab22bd44894d2b942a24625f0c5750ae2353a50ac83f116a38645af8916903b28546958a1517c2380456c8e231b8225bc6b4881d12fd38be4e48db31bfd2076470886715ea26642af855d131a05dc46f88a310ca38ac5c7890109de0bec6a9881c9c5b01ec03c86da95f701fc0418afb0b4538ae3c1834b1bfd293633e8a4c9c53) (ReplayFast.packedGroup 6 0x37d62bb857906da01ca6f7c007000a000c142886f0e3220dc0128021003e137c27684f109c620cc41d8879091a040c5458573082605f450187b69bdb001c0028003050a21bc39887c905f620ec6f684df09c6365443c4ded800e0014001828510de1f2439882ad14bd35d635a86b300e50a161428db49aaf13e453842859aae0a1442780a91a1220ea6abc007000a000c4138ded10920a142598d57109e1cb412282551aea21126f6c2851bc713e46cc4d57800e001400182a9055e355c4384dd58d161b526cac021003e36526e2c30904c90a160028003000e0934418884f1b8a20bc142886b0e5209144138de505fe371e12a881e9b8b0b1c28387958e321dba142c719048a001c0028003050a1e6c42782f50f2a1dbc283882f049a20c46e082af107d37060548dbd8e5a09926dbc3cb16d316ac6b44795850a1e6c136804b009209541628332850b214c00380050006151c4088285109e124c38c871d004a001c00280030046176c3178621109620ac27083cb181e15542ac886d050e1eea142c853109e000c00380050a6a1c6438e804d00461dbc26f8507105e379c3ca828516d220c26dac24d108136ce24c8b169b5f17fc303862907c5273e1e589ce96c32d843db4dab8c9a17726cbc1890b2605743dd4d938e460aec52b4d698d0a273a6a9c66d0cd601524e9c72b13a5350639d84ba9a471cec6914d398c621062692c32f06620152561c7990f2e17640a08ac29a470f2c30a85e89a17124c2728e029a03123420b4cf987420faa650c48d0b4d320e184826298b70bb40fd82f297cf05642cf4bc18e22098a0afc15f03112b6e1b382ea955316f46a04aa385820a72547c72d05fe099251dc2c9154927963a385850d821efa24dc5bf0b8220d21e2c49b078a12ea0a7c09f049609920a6c5ab13c902fe2e885d308ad00e605f8129029e00e4169878b066a0cfc6fa886711c20534480850509f6061c1618ad912fe0e6c10082390676050409e80f90192031458e8539133220f4243856b197d20f6005800d005d053617f82471bca25fa01cc12905a602fc3c5814f066a2e8c19f814d107a00e4480483d829a0b4c05f878b029e0cd419f883d15b2285447982c3030e0e6c0818201027a0cea434c60910f920f6169878b10d20cd20a6c0bf05fe091c6f2814d12fd1fa62ae8a8e829b0b4c05f878b029e0cd40a68cf10ee713cc4b1414d9746036401b82ff02521e0c58e878f0a6a19340a6414f817e0bfc123814f0ee637941a2833f1bea1fa23b9c14f068a0cfc41e87730fd31fa44ae4773817e0d1419f8a3b142a1dcc4a74a3b817e0d1451d88f11b560ac44aa887d14c2184c27189571b5e254a51dc0bf10d304a45d1848d05fe1e0c58e878f0a6a19342d38187006e053241ec14f1bda02fa41cc3c10bbd053e0a784df1a01053e1a28951067e053c71447e99c4e24023b9ce2711e512a627984e9131905365d1848d0c5a105c2d386f90dde0534239817f047208ec00581ae829f04a45d180d9006e0abc05f82ff142e067c0a782af12fe258c2798a60829f1e0c246862d082e32840a6cd4b0df21bbc2ec823908e616dc36740bf868a04a4123814f0952257c4c080bf05ea36642838de5120502fe254834512be2604162886911c6229c19f8783029a0e5c0b7877309be13e428180be8ee702a416287430ee618c44b887df89de2bba254c345048e2f1417a84a91046141c3ef8de511e11f7e28382f517ce1f7c6f2883a8fbf0cb41958c3f15021e5a254cbc5068a1e0c3ef87e909f22324427895112ea2bdc1358cf90951208e3a188198c561daa254c9770c4a25ec2ac8bc312f1053e094814f09be12a469283451bea25741968e1e8fff15743d347df8a9e151c19b884f147a25422a1c06500c61b3c5e044a989be2f14692414f868a04a4123814f0952219c47089b712ba2f1417a8a3d0a9e122c2d381870a8512a61a2833f05a612a417d87df11ca257c4818039830e0b0c1cd82010676050409e85a70206123401c47eb8916169a3efcba305620bec1a282d30ce6144c2a781410fbe0ccc1028d4b1b8d1f7e51e801f004220ec0c382c30205144e339879689530d1419f8bc51b7a05320e7c23b073105de24a8512829f25fc1588345067e04a44c088c9109e25443398e170f4230fc11d83990b362b3437c414d92be389c481412d84761bd2094c783039e0214459883d10ee24640968129121e053448d84f90f56298c3ef8910829b137c5548a6111d6053467941298f0604a448d87a90d061a1c3458917122a16f417f87830f1e193432286211ba904a64878ad70aaa21dc41e88b305fe1e0c1238b1d060234e429f854112261f6c0a782b311d636d40948910829f0994254875c825b246443b883d11660d14485812d1b3213e448789111b2636ca096c3451216246448d814f02ee155419f891910ee20f4459812d054e0acc4758adb122215846b4890e825b04b42aa8877107a22cc58e8d690a72158448989111b6a23ac17dc4f1155104b643b883d116604b20bbc4df0eba0acc475814d8a0a05320a7c919121e21dc459883d1b65053656c890d171e185c62d8910810b073c1238177029a0bec3f580850a0e13e40a78839055e28ea0a7c24705fe354c0a782af10e623d447b88230fbf158c40c414f848e0bfc6a987ff05fe091c6f2887311ee)))) (q (q (ReplayFast.packedGroup 6 0x1c00180051056013442d88670c5e01cc41347fd90a60f2c6b44073909200140018007004220c4154884b0c121d0c00f8073053a0a9416380bd105e00d442784ef10c101ce0028003000e008441882a9046606c43fe82c700e51ff63a1801f053e02f43a1876f09be1ff442983cb1a82124c42747fd800a000c003802110620aa468480738ffa20ba026c85b10ce1d0c00f800500060b1414e829f0ede1db431081bf00da086c1cd80ed09f2035a025c0050006001c42d8867004220c43a1801f00960094026802310d61cac039886d196e00547308d310c121884413882b0e6e1a2c0428b67103e21c41628351053a06c40df8071045208846e985dd0d022aac32582f30a4e10c265bc07310da000c002800710d6216c4338021106200940118da1184a2124422c64d13fd01ce42d886700960094011884510c6368431585db15f236541b6836f047a01cc6ba8cb71401211642280070006001442d88670da23984310882b0c12209c4358d310e86007c01280231bde17742db885f0d0a2d9c43882c5053a1ee411481be8043007c01080231cc70b041404def9cc218843a1801f0096013400185c70d021c846f7829d054a0b1c3dd84cd186d37be0038005009a06fc038822904421efc6f7864a9cc3012c012804d0046177c2ed8e5d8b6e1a02422c003000a001c4358d31003e012c024802100460d741b3884906722114141877d13a620c26f7c5210861216e6f7885b0046009457c86231096001c0028003104e37f472e4e5f8586061c1c94e5d87e220fc3b04e5b83620a926f7c007000a000c41383f11bfa1ccc6f74e598efa1e3a6cac715003e00143dc87bb1aea1ad40b481bf054920ee0038005000620ec70c88529077137c42784f110760b0c6ca4e57803e008401182bd05010fc600f82a705620fc270dc35d0f7136e62db8db89c0f187c57c49e1876a2782698c007000a000c3278d310b6e20d2587c5771c0d20de41b8007000a000c248849509262c3c408887909a61edc3dd8e1b14da056c5014e558e4a21d2729c729177714e45dd4e51892a14e42564305860a068c13141ef83de0dda727c1e105e539363c287129c971f24276875c9c9308843224e4783c20da41794e458f8a14e45e44d5186121f141bb410d83460432183c72d060e35421e3c561078e12da721c68717f539062aa87b69c7f1eac53187f89c7b1f3c17d4e3b86121cac4144e398c5e291a71bc7c3151938d601280230c5e140c2ed8e338e2a1daa718c6310ee93876395878e8d371a6c3f7445d88ba11f26fec025004618243098e1c861f0c3c6fe4e2f8c122862714c007000a000c43a4e278a7e1e321bfc28106fe0a0a711c7170f6d387657c885a9c33138c43a4e0d8af21eea6f6c0a9151d371e1b087ba9b571cb443a4d638f9a334e391875a961f001c0028003092a124c6e3484186520a0a41fc4ed109d0fc66698840850f1b4c3ac83f10bc90a1618982ea803f20fc003800500060a144378287002a007c42787c710da1f4c4388aed0ae6214c2718005000e000c142886f050e005400f87d310e2388c1268e1d161e20c2571c21f047d007e5718e0d109e09541268dab000e0014001828510de012c024801f1c32138c41d8879171e358a571c84f0006001c002828510de008400f8e271076383426f84e310f203345718dec9c1b001c0028003050a21bc7118e0d0ec1389e003800500060a14437824d1062388c1598e190ec12d260038005000614d42a38b491021387e3928b569bdb1c6438f8dec9b8f21e42be88109b57001c002800310d636ac6e34a5d8ac229726dac56d0f7536ae3be8dab000e0014001828510de0a1c00a87cd0e461e3c17f8db49c3b001c0028003050a21bc38c87310e661cd4436885b10f22bb41ae85870b0a1ee436180729c33001c0028003050a21bc27888749c1b00140018007049a38644184def909e1c943ad4ded89f6135a6d5c71d1a6300940118daa986307843224287800e0014001828510de1c646f68c311a621cc41434d319bda30c438c8d31050f0a1c4364d319a622124003800500060a1443787c91bda0a9c6f78007000a000c142886f0e3a387c3ad4b718f062dc2618c71d004a008c2ee871d0dba30c26f7c007000a000c142886f0e3a009401187231c4d34c66f68d3110da37bc35a86b300e60d847064def8e320a1e14387b89a63001c0028003050a21bc70e8def0f8221ac339871d1a613876003800500060a1443780250042007c26f884f09da13c42718833107621e42468413030e03ec26885a49bdf37b41538dee9c2f1a946c24def800e0014001828510de1c7470f87609bdb001c002800310ea37b470e886d1bde001c0028003050a21bc38c873310b6292e1ae8a4a9bdf38744368def000a000c003824d10620a144378e171c46001c0028003050a28644374e1d800e0014001828510de1c7401280231c3a1f04713c86b0ce6177270ec007000a000c142886f0e62093470e88309c471c7470fc60918613876003800500060a144378727004a007c70e875d0eb6137c27686091066123420c4e1d800e00140018e19850a21bc70bc2b1107d380e0b5816505dd37b600380050006093441888491bda21b47018e0c9c1f15dc4fb4e0d8e321ee43dd86b50d66381e2bc80729c071c646facdf50f6e27dc35a836f00e5) (q (ReplayFast.packedGroup 6 0x3a6e2da88d517463a6c4644e9d8a721e3274dc4df13d6020c03f84f90b4623342aa8b6c9ce7047c2984b61846639ca2a1cb6111ca150c47089eb0f2e1c54041807f0b6a171c46a876b119213e428185070b46233446288b10aaa124c7384db38ab2340a5ccc4f91745150e5b088e5173223a43e388dd0b6a16dc2a14b999b6623743e988c10e2a2e6470d4db396c223943398c0b97da1e5a5b0c5b511aa302c47487150b5236cc47087cf0e6623045d18afb1d3622c428288c9118a18441e58b6115f60f2c2498ba309be15546074afb919a15cc57d4e9b8e66020403f806300c20194464835d07360af46d688b50c262e2274cc7331d2f18443af4db391aa302c474808300fe018c030806513d62e8c51685a309f2140c26f8d030aaa23346d988c498171c542d48083010201fc031806100ca1ddc3e087c30f8a238446e88c1181627ac5d185a309be13e428185551192233446284930e723a5c6d68713176e091c5d44e9789261c54165876d0c4a2f2a74ac64d0de5181638a86049d271d343904e91882e33e420c4e8f8cd60ef4321847307613a361a88e8b02622762745c2bd04fd3a2618f824f05d53a1e1508cb7053d3a1639b8bfa9d07004405a4e8183c6192273cc28104fa04f473c4e7f849e09f473ec31b063a015273dc2510b760a0413e85d90bb604f42298e798412015273bc36903c21afc6ffc7bf0e2a1912107c20f1bfd0c0e3c687910cb20c0c3f14e758e320bb4179814103f60152739c7d10da939c62748b169cdf16ec2ee4e6d88aa050402a4e6b9cd6154461c8a8106421e62735c79b0f2e0c8c5404e6993ba0cc43cd4e678d860d7c3dc4d578e82355a732ce6112be1f244dd4e618f821f3c4b0465d8e9a17fc2fe83d3037600ca020c041104a197272dc095186d38be458800b001a00244174d79811e02da5e0c6ff178135c64928b17125135b62058b009a4b0a040478b048007000c6924be180062f8241ec003107929360018a4c9aa7000c6a94d4580063512561c00315850a8e00182a29a9f000c6bc4af180062bc2674c0031ad9338e0018d4e99b7000c6b84c8f8006338a626c00319d101a6001806880cf000c033402f800600ba035c00300d500c60018030987f000c66d4033800600ca456c003115929ae0018a6a952b000c54a4c39800630fa5b2c00318992d6e0018c8e960b000c61c4a8180062a0257ac00315e92bde0018b04947b000c51e4ac780062bda4f4c00313d1283e0018a0e93db000c4f64055800601523f8c0030fe1277600189dc93cf000c4f34a2d810601fc5b241a5808e01140218ac7145a019403080631a06126426f87270966020c03e850b116202a45ad81a50e6a38ba516c06500c2018c68184990aaa137c39a8a2c9caf050409a82ee9c9318346db4ca38f02328a71ac445086138a609981209c2b07e40f24dd38006374a703c0b505052a460018329100e2a4452687989523000c403804f187e2a426fec137073137d62de874d0c0d37be2de87450c0d374e341868b115a20aa6cac74b0c0d35d62b183490f5d30460018031005e0914123881f0e9230426b4c63110a534162818d049a7b141c6864d3181aa0a7a5a4ce1910dd2c3e1ae8a8a956f1d24039486d8b7a1aec61848678f122ada431c16101ad217e2ac8b5e90b71b7c2d148538a061daa425c3e509b9212672d85e6907f03541524837906e06fa41dc21b073520de1148e4887e312641f847fd82b60e6a1f8c5590971052e24386ee829318243b0407386ce1ee200ec7810039012e24984ba809314a4012c4750c85008e0a4814b0f55008617f878e803f0b0c0668a58800f033427d8a6c800b138c52b4003804a001c002800300460084024886f003e21ac3e688631c0e001c0028003009221bc010801f10d61f3c438882707e237f441d8723164a20aa00fc007000a000c024886f00420094011801f10c619cc41385dd0bbe352c6fe83f10c5a20ac4258733107e012c039887080971c5400f88630f92012a039ce57143220c200fc01f000e001400187d30f8e21c4436874915da0d7458785790ae61ee4114829d054a013616180d6809300840038005000601cc415804d002a216c70a885f0b56219c16382c5104e212430787cb10da38d442587fd000e000c002882f1c5213bc4158743106e01242aa8573162e214a024c743009228043dd822b0d920dbc23481890b49219e00380050006013400a80731056216c70a885f0b561d0c3b6876f0c1218bc42587fd89f21ff242dc007000a000c026801500e61d0c010801f10d61f443e1887110da0b146cc8a1306ba13e414e829f037e01b406b404d80e61d0c0108025000e001400180231b42309431588490ce6176c43587c5009721b46fa8d9480430094011885b10ce012c01088630ce63092010c85b10ce1d0c010876d0046009401085df0c9a012c70a885f000e000c002885b10ce01cc4158685058a209c42788488043216c43380730096385442f8007000600144158685004220c4304862f104e212c02682c7058a20bc42482330daa193471487970e5a02a42778b48809b001442d886700e6013465b80030e86007c15081670ede13e428380d6996f089c0df4073804a008c69e404d809a21240258e1510be009401180730bbe19340038003000a20ac3428827109f08cc30786d480e7) (ReplayFast.packedGroup 6 0x1cb45c84b1b849a2c1419b800f1d0d00863be802095f7067c50b40218e560082568c7230f1928ce12a8aaa945b188439f877093d7127451948e9801e02e2472c0910a592386007818f1609237615c8bdc91ab34e467c8416919b093455148c9893a22c2462c3a907c923062508720917b198c3cb40438086232245cc7230eb122d630d864f16cd22c63a78c00900f156458b41a58796314a041c6cd0c8901160078120808706944728043008a23a404187c11746141c4704083810601144748043034a23943948ba30a0e141447088c50e62201a0a8c7ab02a212e2403cbff0eb1020e26f8ba281031ca4186807f8a821e42032c7290a7e0edc25540638eee1eaa030c29f19ea0a6a022c043034a23945d18afb0a0e141447088c50e6a011446e87cd16f9011602280610c3e2352030c04500862e8c28288c50a0e238457d84df034a2394030860909261ca445a8b17164a155415b87bd06ba2302030c043174614144628afb07960114304850711c21cd43418bb10bc9011657d80431746141c47087350a0a231404180810dee1a0c3568bb111aa0f2c30885e4808706944728081119a12cc0218ba3008a238428587cd0f822374474806111aa189c3568c5080c322c402181a511ca011447087c111d21f3c4608b83119a13943948b93164901160218ba3119a22c40d288e5010601fc4f585030b46231402288e90f861f1446e8da1118101162aa849309ca2ee446087d111ba2cac5e54043919a22c40d288e50e52020c03f804311d2011439787350e76238446a89eb0b463a8c2728806808b010c47488b1119a13940d288e50e52011447087d717b6295a022c04311d2233424988b109ca06944728729010601fc031806100ca27ac2d18a2d0aaa3a8c681877b097202f40224807963622e416080478c421db2022cbb911822e9c52788b9117a0d9c5284043919a06944728083010201fc39c87770086237402385a30aaa1e9c34186f70c560112023c9eb008b2e8c46684b30a16238402188dd034a23943bb873911621394394808100fe1f5c52b875911820a9c304839b18a20cfc3418a048087069447288cd11621394394804315a22382021c6d1034a23943bb88cd0e722e8c3948083010201fc4f585030b46155402188c1008a0b2c5d640458e72019403180611b5a020403f82c502522ea41cd40438e721ddc2aa8a8d11aa12cc3d1806500c216244f58063008636b44ff8621008d010e2aa87390f4612cc0218ab51179010e03280610b120114021824f140e12942518b6f016a201c731818f143d2dd62518720967f02a413049f1894a27c259dc1ab05052b465c28a5694fb186c46cc035056a29f2023c045008e193432788d90bae0f04251842f0a522e2c5374a238766175a466c8cd14462e644704aa787662b42511c8b1144613c40d28aa711c92cd63e08bba954f2bec55388e896431df417c878e95bf1c7c2508e0694472e14458445b88b611843694a218d0e2dc24efc42f0a5109b639887c717a5069613688e1034a23a43988c0b010601fc5f685a30aaa19cc33488dd11b21f1c5af45cd83ca192a0d2cbed034a1e6a258c7d317b9069613688e115f62fb4516808300fe168c5d184df1192069428288c509622e0c59d88c08963288c56f41a591c2232439284df1162069459a88b906522dfa136c08300fe2fb42d185551746137c27c85030a0e233446488c51162124c258879b17960bd439e80450b9a1884136876c8b9b2324032806300c236b439688cd008a18843b682a70b9a176c1d98d0a8b9b2324032806300c236b4054819f04c109b613a826d0bb628342a1c3a50e4112c65d188c909f2233424985071162140c605808300fe2fb42d1855500c201942c48b4d118a2334022806300ca288433486cb096239c446a8d150e7e0f8c3b684a307421c842ed826d16f512c63108e7111a90eb64008174866f0a040448b0483e30eb41f2407d83e20dda022cb3f11c22f3c59f88e10b6a235439985b711b2150c2d4808300fa011430485c90eb2137c4ef862d082623741e18bf4808b2cfc47085b511aa1ccc2db88d90a8616a4041808100fa01143ac84df13be106420b85cd078617943418685164101162da88d5008a239459f88e10c162dd446e40458b7616e4403804509620cdc38d804700ca16dc219853301162efc45e88d90ef214d459f88e10e46150c38e808301021fdc3c8878d163a237417a864d11720a0c2e586f8950b047c1784045810601fc022859f008a1c6c031806100ca011c26f85b70b7210cc2948d03150a232445885b90b76201c59f88e10b6a235439987230a862f943ae807f00fa0a9c06280f897cb2cfc4708723013a3942542cb3f11c22e1459f88e10b6a235439984df0e46150c3ae40f381e602ea022c04511d21ddc59f88e111d21cc42aa85430f4e16d42db8be493bf231459f8bf111c10116542878b0b6a011446a89df118a020c03e85b90c5a173420a8419098a3362022c045008e39724efcb3f11c21c8c2a187330c22277c5d14a859d4a3a8446e8e9b0c122cfc47087230a8615cc54288cc9d4b231445a8b3f11c2150c2b98ba30a0a233426f8d9311613a864648ea11d47018c03080650a7215b46814ea1967e238439185430fee16dc46c4e9f89ce2c5a74dc08301021be259fcba31d362cfa5d5c64f1755))) (q (q (ReplayFast.packedGroup 6 0x93406282a1053e3d1c1b78a7506da02bc3608b290e363c6c56c80ff01f2164c7114f479e8e0afc12687330e621cd43978991134e34a45b780cd037a06ec7a48031094202bc6b7809b15b2058c07c8cdb06e206040924f498e621ccc4d387351322033439783df1e913d1e15f824d0e661cc439a872f1e8e26444d38d2916de03340de81bb06ca33a47a588571e93127c7a44f4b96de0afc1268d2906ca06f467480cd09423d2627d84d89e8f0afc126836716f60a7c69480c9130e06f45d486c10aee0d9c3df4ed38ade3b4a7a2c25304a2215a7a1c4930e721c4a7a0c21b047d155e30e85568d371a7434d4f3f8586296279ecc270f721acc72544db816609fa26ac4d509b52b56282824d0e9e2dbc0668d2917f22b5453a4f3b864e0c9402a4f398a5a14a408b842700a93cde38d864b11322f2a79ac4a3094a20aa646c3211919057e2d3815f0b393cce3c38785128107a60fd81e89e631e6c3cb86790005345e2ff8d170c053c9e38b8f270d6a1acc0058f2f86c23832796c9c3130d3cae01b84129e53077c0054f278e2e388c3dc816b0aee0d7c0054f258e3e069c19782829e47181c2ff862307c53c8636187b89e3f06ec3194f1d862e0c5402a4f1b8c462b9a78cc79f1e2f0c8c19080549e2b1c5c38d86c10f7e11c43034f13861231fa788c35105391a8e48882b712a507d62ac8e9e83e71cc45028a630d4501f60fa807c83df07cc0f74f0f854e1d6a786cf0d0b8617144134f0d8c86192411286a9097939b624684f709b2105c06380368087010c7364e75808639d273cc0431cf139fe0218e7e9cd7010c7354e7b808639ea710c0431c41000e021800297c3010c5f0483d808620f2526c043149938960218e249aa7010c6a94d4580863512561c04315850a8e02182a295e3010c5784ce9808633a266dc04319b5323e0218c8e989b010c626400b8086002a004c04300110036021800c99db010c6764a9580862a52620c043188130e60218c3896cb010c5b24b5b80862d6a446c04311192a060218a8095cb010c5724af580862bd257bc04315ed28f60218a3c958f010c56349e9808627a2507c043141d280e0218a0280ab010c02a47f180861fc24eec04313b9279e02189e695271ccc5494f0b8c4e1abc1eb86009e13266c00e89ba9e0f010c5d48009001a002c019860097b3139c5ec4f058fa61c9c15689c29e0716e42dd886e8187010c00680c29e031f643ed824906093bfe3dc8d3505492f4e2768bd29dfb1bec37e8a689df71cac0944ef98b421694226848e9cfb010c73e4ef7840a050419c4ef59ca6244a779c04313ba191225ec043001a12f269cc0430e9a0a843018d390bfd3bc63278b209ddf11bc24e853313d614a409a8e5c93ab1ccc4ea4eed8f9a1f3c4ad4c9182d63242775cee9094a128c435877710ad3ba677489bb0ef62672774c7770f02266a773c9b30eee26d2772c6490c8608940f24ee38086002c004800d103d3b7e0218e691dbe0cbc61c4ee18446079276fc0431cd215446a2454d8086152c2a680031a8939a60218e690f2d3b7673289b69db724e43e489489db3010c3e08e211269353e0218d4e9daf010c3398c4f15853b5623583a908613b4e021842700aa1524088852c9da3034c1524ecf8022035a766c6c30f7d3b2e2d085a309ee123a72ec1611cb93b2609b81889d8f187c2ff4ec58c4617fa761c1db0c893b0634a892e9d4b05ac7524ebf86de0db46d64ebd830e169275dc00512513ae611d839c9d6f15643d84eb580861bc4377823b091630e451e87a09d67059c04d4eb18c9a2c5246ac8d5006f010c01b4eaf891e16723d6c33f0f593ab639b87a69d5707dc11e4ea989f2134a753c1bd0bfd3a962b58dac9d4714e458a4ea18eee1e9a74dcb1712593a3e29c8b629d0b1fdc4974e81888e10ca731c5330a5204d40904e5d81220482725c043001220f271dc13d0679387e1798195037d38561b68de49bdf16146f6c6bd0f6d379635f87b89bab08ac3644d938f0e1c4a6bec04300160034004886a9a73059c5014d3584522ea2685c0d509ad2ea60218ba899e300c401782a48073097c01c4bc38e6e2f0a20ec5c308392d0e3988cf094cb1cdc5a146c784b22992302c04302620152300c6050c011b1636280710d8d021e39a808697571de45d54cf58f863752547c247151d04a612f812897871dfc5e141b3805206ca20ec41d1d1d33c63928e4a99cb091c6f6470f8e761c3a671c72d1a15338642c8d3498a70aac71d43c78e720f1a187c72b061d0c16154830486031df41804c5189d6364a605c72d1bc92ffe23a8ce0968716ac5a14a7b8e8e29ea5fac6951d092fc62718e1e803b1ce400e4bed8e5239421f8c73907e1001639280048fd31e043f44bc98f8a2f225f2c5c119c929963a78a6497b717147404bcf8d6e37ba003c74f000d2b6e12a8ada979708846be48c588d623125ddc1911c29126e2de849a9773010c0058009001a20aa5d8c04300160024006887095cf2b9c5d648638122218a5d6c0430012003400588ac94eb010c53a4ba98016338a5d1c7431ab92cfe18482ab167d2e6618c879a97270af41ae829c9723003c0d58b0497170e941e04b8584b61c820e6c035056a07325c1c89505d52dfe3938cf096f71d2412a836705392dbe126874f019a0afc1504b2b8e9e03341618060964b) (ReplayFast.packedGroup 6 0x17d42fb8983164a067c50644c5837a003c5f044b18ea20b4414f82a102c606f45f08f6884f31ccc39887350e5e09347a3883d120a26444d387531bd23e4c25883e1098a13441ef83d9187e25cc48f8f8f02d63e8453a8f7512c20a841b185691c1a1f4c73289b504f2026c092813502663eae33987a084f31cc439989a704f202c45408d4a9c1b0aec7064f8f89a209347d744b18e6220f439a89911bd21d4c39989a7049a1cbc7d584b110ae3eb476844b1907a1cc439989a70e6a26447d587531e8e241439785bf1f6205a47d98973096215c472544b1934e247c30e82bb049a06f414e8607057a3e3c4b084b113693ece3a98fb102d21cc4399883d134e16fc39a89910e5e15c400681bd14493ec63988733107a269c39a89911bd23eac3a9824d0e5e3ebe1528fad837a2f827d5c731107a1cd44c8875302d63eac2b88a749f571cc441e87531bd23e9c39989a70e5e3ea62da86069f4f05ac23a822b1f4b002400688569f4723743034de98e621ccc41e89a70b8206ec3a98735132209343978de907c21344152816b0016088c7ccc1ab033937a62e081bb049a181c23a88dd101205a472581ab19cd36263118b4e91bb11d40b5822b00152306304861d169e0f644b947538e623d1c41e89050e5e230439a89910e66269c46e83e11f42258415c83d912e613cc3a98ac5123d05ce0b98d8891bb1d4c46087310e6620f44d3873513223d1c482872f1f3e37a44b082b911ba215c2df849f09ba134c14b84df1f0b052430148dd8e623d1c41e89051bd2258415c87530e66269c39a8991169e182446e8acb09a9237639787310e6620f44d38b4f1e8e24146f4896111821cd44c881671f2a26d431188dd12e537a641e87310e5e093439a89910e66269c46082bd06b63e644da8de90c323d1c48282bb0ea63e144c14f9f81a6128426e4de9907a1cc448f47538e6220f448f872f0e6220f439a89910e66269c4608f9f0eaa1d4c7a389050b6a3e8c1e183e107b225cc01a8fa112c21f4c4da861f0ce637a42eb4fa38b6a3e7c1268fa309ba22c40b380d3051a0a5c69c86070456392c1b8846f065209f45c885d30762215a7d1c24d0942127c42b8b4f1722187c15e8f8c9f430d6c53a824d057a0d6472582a09f3f09344dd8e650f9a0af41ad8359136a3e647cec3e11f37002c7ba4f999f2a137415084a1093e3e5e0dd88569f2b034c14b8f8f146f3dac30348c18e621ccc41e89a70e6a26447a38905049a1cbc4608f9501a63dac39080d31ed6035448f82bb049a127c4c1885709e206ec5a7829d0c0e182415e8f8f12c228dc4da4f95901213747c9c4a1093e215a460c24d07be3e4c15288090bee230442b4f93849a034c2678f6b0e413e4635d86b91c953e3e35786b11c953e364b087d313693e2e37b86ef040608f27c4c6191f0b13c43b04ced8b0e03541b7806d101217ec67684dd0942019a7bdca950de5383630e8bdc907b20f41b7872f1c193c9635687bc967310bc772483d8e661cd43978f7b06da20f44c38f591f0120f67bd836d06ce20f453f8f470e5e15cc59c8cc11eea33b426a84dd09ee12844178f2510e13e0e3278b609e4b3dd426a84df05723c927bac3df07c200240194f2599da137438d84a1115a1ab45728a37002933060dd85c100161b046604b398ae61ccc397895712862ee44bc8b3913d613747c1899309423e144d287b708d23dd47928c390b461e6c7c3c13903113e163e782f91ca52ce6501872f16713e0e67684dd094220aa7c0c00d0012002c43c45ef9e0e2eb42f7871b09b93df63e789a49ef70934397883d054a3dec643c1bd17521b046434f7b8e661cd454589869ed306f467484dc9eb7186448a483d9eb6034c39785731ed220f43db4f759d923dc42d1483d8d6a1acc41e4f699e8e1ccc7b48f5b1eea13dc5458969134223ec1ae895711bb1f4c30b88dc9eeb3d6c2b98f4701a609347ba8f7b07aa2ddc24f806b1efa0a345c84f7f806e105a7bec5730e5e1eea3fbc5390fed3dee7ad8e4b1ef30db45454f779a6a1ef27bac7331ed23d6c4b487331342245430b8f470e6623ec2798a8b06ba255c3e98b2e9ed33d6c069872f1ebe3da47b5860707c213447258f7386da1ef27b6cf6d1ee304fc05a4f6d816a014409b8f6c9edf0ce4028813902823db6247859e9ed717042df802e9ed33d7c7ad80d3052e06f441e85850f793d9e2ff81bd15cd3d6e7ad8f6906da3d9a7b4c7350e66261c7af872f0f713d9e2bb8e4a9ec307fc11f4f5d86ba1ef27adc72f0e6a1ccc4c38f5f0f6d3d3e1b68ecc9e9711941f14c43847a310a7a3c24d0e5e0afc7a38f4b1e9e3d6c0648f5f1ec220f47ae806b0376170430384710f6d3d9627687609ec706ac1404f5d9eb603247a5872f049a0afc7a38f4f1ec220f41ee8f5c9ec306f41b6829c9ebb3d3c7a38f5b01923d747afc6c10d86392a7aecf4f0b7e3d6c0648f4b1e8e1cbc3038297037a321c41e4f5b9e9e3d1c15f824d0e5e0a8414f836f14ea3d663608f578aee1eda7aacad902013d460d68e790bb933b6676849f09b93d3e7a382bf049a1ccc39a872f130e34a4066836d06de2ee47a88f4e9ea70f5426a4f518e661cd44c3858509f613542398e229e9f1ccc39a89871e8e0afc126872f1a520dbc1b68bb90b0a3d3627d8d669e970afc126872f001e0314743872f057e)) (q (ReplayFast.packedGroup 6 0x6f415285ef09a22f92693c259001206f476848c18ae62d5435688c094f700c415248c1918229ec57687bb160e33cc19f836706da0dbc75f8ee3198200245d888271c120052460ca7b15da1eec5aa8b0706da0dbc3568cc1001223025f0caed12ad2f7612b80668e672f743998735130e03dc3978d2715162bb41b6895717c21f4c4d04d278e662f7413c892d122a0ac439a898701ee1cbc5458aed067e0d9c1b6895712862f8470489a098b3033427d84d515162d541b78a0297c31eec4fb836f17712f763998735130e15cc07b4b59819a0b0c14d4b4b8d6a1ee2583c36d06de0032562cce511f52a3e7c089c786da1ee2460cbb10fa6005241fc0a912722a3c4af473187be00ca2fbc0d51ebd17be0a382a51da23d7c7b585f7005d052627884ed11e5051e1b7883e81ef1cc448f82790e621cd44c88733134e03dc7c981bb0e3e1cbc0a382a5029237a44b084cb0bde0f6415082a70e3623044e387d31cca26d4339861f158630f43cc49c793063d944b941498e5e1cc439989a70e6a264407b8f9303761c7c0a382a50e36181c51b84d5029213ec4824755876e27820a4c75101b21cd43988991028e1ccc4d380f71f2606ec38f872f054a1c6c3038a3704f224dc4c1822b05420a9c1688d2706a20e1c005894d08d233942d189bb0aa22bda0a3c7310e5e1ccc4d387351322035407b8f930376133c70689b50e36180c3048983019a241427884c3099a247c59787d30f9a25844dd8b0715ed03de3988733134e1cd44c8872f0eaa271c06a80f7037a33a462c8ba881ef271c3988733134e1cd44c880cd120a03dc4b983d9158a13c44c140f7938e1cc439989a70e6a2644066890504f224dc0a3896101ee1d4439784f302922b141ef8d7305a20a72562c72f0e621cd44c88733134e09e449b80f7028e25844e380d31ed60ab47c2414981a63dac1568295051a052469c49c78e5e1cd439889910eaa135c39989a709b20f7c6b98ac5054a05ac1f08279126e051c4b082ad1696271c42b4b4b8b82002c1b18223129a34bc0ce49c7867e1c2437d870500120d8c4a682f704ca271c16b4ac58e621ccc4d3873513221d5439784d7037a06ec5f045ef87c231041b183650bdd1d5613c8731126e051c4b080f7123e137c15687310eaa1cc439a84f7132128de46e8fa68eab2b144b944c59a6a180a0a3c0f70e621ccc4d3873513221cbc2628bdd028e06f40dd8a370eaa2b4c5d480d515972f8426e47558e621ccc4d3891f01ee13145ee873513221cbc304862712e61d5426f84f309b20334482475584f21cc43aa8936946f1cc439985b5134d051e07b84c517ba09e439889370e66269c39a89910e5e051c38e82570c06181c30486af0d62247c7d282b101aa2b2c26c414797ba1cc439989a70e6a26443978d271c1a051c7d283590d622d6451b82a4828f1cbc3988733134e2f7439a8991028e0b0c48282a70d5e3c2c5a586009c1b170430386af0d62002a693c0d506b60a925eec73104f224dc39989a70e6a264439783df07b235cc4b9891f05621874693814705862f726f4c3e106b60d647cd4d278e621ccc4d3873513220f644b9861d04f224dc15883df1ae61cbc0de8ce917f22f765ee8904969725cc3048bdc8eab0ac43b045f787be181a262c731136a03dc39989a70e6a264413c8983126e1d54482891f05663e2207bc7310e66269c39a899104f21cbc07b84c5136a1f4c4b08b4b001e1d5405d804f026e04f45ac823f07320d6c2fb4b5984b206f41ac8ed0969702dc05c80cd1ade13ec0c38051027e135c512c5a70ae2123a262c0f70e621ccc4d38735132209e42628e65144a1d5405b4a258e5e003c00887550176013c51283d90c4e39b2512c1af0b6a187c506475786a20bb23aacd6f0ea72b645c744c58e62260c07b809d0eaa1c1c37d8b4b0e6203dc04e875704f224dc38486fb0ce6349a0a3c2a1053a03541ac8f9507c2392a092c14701bd03de398891f0eaa09e439889370e66269c39a899101ee02f406680d31ed6241426281bb130602a43a98124907b1f344da47538e0e1bec5ac41258e6209e449b8733134e34b4311812512e513163988735132203dc066890501a61ccc4d38f6b017a260c3988279126e1ccc4d3873513221cbc092897307b22892092c0a90eae1d5401a80de81ef1d5c13c8731126e1ccc4d3873513221d4439781250e3a096412b82551ae625341ef84dd09b21d4c3038fa7053620f416880f7098920f623a82c3120a15d42c9800d1306087c672839913760cb61968af68ea7095c7d641258e621ccc4d38735132209e43a8872f024a1d4c41e82d1054206f40dd8be11492215a41ec7310e66269c39a89910e5e20f40dd85c110120d6c1ac800b07c23e8c26e483d8e62049439989a70e6a2644397885707be13747d787350e6226441ad83590ae200323a9c7310e66269c39a89910e5e35bc56c84c505860a847a48f96898b258473287d3136a13ec26b84d901f615c42ba83df0306165442b8a811012002c46e84b1843a1bd2092c7310e66269c39a89910e5e003c04d84b11ade2b6427d800709ae136407d81651eea060c0de812506c63b42258c00f0e621ccc4d38735132209e439784b1098a3b440b183590bef00247ba85711f3d1316397873104f21cd44c88733134e24140088757126e1c2426284dd07b2) (ReplayFast.packedGroup 6 0x1e1c7788fc30f5641964b984e113213bc64bd893d12a2260c4be89791dfa3bc27e1cfb50f563f0a831c64f13113f0e4b98fc313212ad682e8555209a1e1c19f8edd156a418c80f90538f56414a831c56920b9418607b875a956b413476e905d1cc2415c1b88227045601c43c385d30b920cfc3048569208a407c3038ab5057e2d04057806907763e9c6698d478e4a1c8c4c04cd38aaa1d647ff90291a8e24f255ac5c920ae0dc4115822700e24114303901f1dba15543c385d3067e182482f82a719a6252c4af8ab51375334e80f8cd31f4d417e12683370541417682b904d06e201c460c8e61203614a282dc9af0c9e26d2826c56d209941664a9894f12ae39244ad505780de30647fd5055891e168a829c98312c2264449b89b9055a0012828c9bb0e6e2692827d0210eb138f64c18961126e241471e89b8a09b174c2e48e6106de1d2404b871f09461294018802d005e412c150852f1fea04840288133025e0f046f38283081603ec16840978e4214b42948097209730641d1806a9d833b04496504981ee2982823c0d307b600ca822c3fb2081410e0108930a0830e841f1503f8122035a81ec949004224ca81dc9ad0d2a269281cc335041540de0048014a06b1d0c6005033805e3a1a818c7c110dd40be15b84bca05b1f3c60b502b8eb63e9a814cc1709da2592574c24d15d1409e25184a500d53ebe72586cf1f5e0a82812c56b0019408e714879e8f0f1e1c3c1877f12891e1e4a68787135d407e07b901f1371408607b89a30e6e26e241ec83d13721f0c4d84ff581163fd280fc7391319407666e894b0f0e26b280dc4a3094a01a280cc98312e6269c4428990a02f260460b898ea02b25ac276897aa0273e9c808c0f71be5403e60b897aa01b014402983389ffb26ec4d987cb12bd20f63e0883c9f2f3e5c391872b12653e5e4db87271269398673080131f2e16ec2e98ffd201a002c08e816b0a5e306421381e307821914311862d0d99403612d8227201707740ce4ffd86d20dac0054ff986c6002a7ddc7c31f793ece7dd8fb29f2f17247308ffd0812102c2e98ff9183240047cb800aa013333c3c1894aa00308ac11186449ff33fe4800816b001629d4111819d0e3e14c409785a6a00f02144995003923e26e449b82b120054016391872912fd400e48f89a7152626e2800c52f0222002c53a8223033a1c7c2944fb39f6626ea7ffcd5f13053e9e7d389b89ffb004c1e085bb0ba601442228ff99ff23fee0b581630a5d3fe6007800b14ea048411185310e3e06727fbc36f06da002a7fac13102413fce7f689309fe303dc3ac4fef84ae3a4a7f6c92d125224bc72489249fd71d243904e618026398420f846308da3e6e7cd83c09fd312743a784d29fcf09f414182bf1d91295e52b897b12fa25e448789811fca254252bcfcb14ae3f8c50484e31222263c4c3898912a63f963428f829fc7268c48d895d135626dc11986851fc3193c36a4a57936226cc48c895b13161c8c27182b714ad3f7e07f8101026e02e27e5c0f71f9626327eec97d0926262a7edc97b0b5625e27eac49d16ed3986730856b1fa93f6679d82bd04f93f5e49f849312793f560378013001e3f3e7e7852e8a57004c007849d0e9e14ac090805107823f4e20583fb09a53f3e0908051025e0f0420584090b3d3f2e07b873b13453efe2c0852e9f6f0f2c5324fb59f6e3efc4c84fb38eee1dfc4d64faf870a1bd276ece651db93e9e4d58bf51345366e6cd89aa9cc33ed4315856b1f6a3f3c009862d078211145ed844b00a2187c2e9825b001e0cfc7d78fb30a5e3e9c16f86831f920d442ce84df1cc23f2c4db898f13023b7467980049f973efc7e54fd1934628244bc4e61937226ec4c887231cc233cc52b4fcf8c5a16043598fb31f4d3f3659b89a29f973eec73287a89f9309f414182bf01693f164b88fc513653f1e2e08a069f8b263c4d68e4913493f0e5b689a69f8326841e5896c9f7f1cdc6254fbd936a1f144ad4fbb8eee1de44d74fb58ad63e8c7da4fb9881216727dbc73b18953ed67d985d30b760d9c12d801307823e9c2228bdb0a5e1b1417385f303393ece2dd88c89f6315ac2944faf9f5e107c78c4faf8a5e0b7c3cf4fad87962e827d3c5d30b76096c00983c1088a112c297847705ce0f9c7d2c5f503393e8e2048f9b8816167253cc74514f13e5e2b7815d0b3d101e2038dd388960f0224dcdd30d161a1c24d882a9f2b0a9c1504f938e9613627c7c7c30f4d3e263e087aa9f0b059c0b082f29eeb0144029833a9abf138c2b4899093bf128c4ef45e581ee1a142d5860b0bc92bde6af8af69d2f03dc1598e969ed706d434c85e69ecb15d42b88f5f80163e927a4c35907353d1e3e987cd12c22bd44dd4f1b8d521aac7254ed18dea08647554e6d85ea3cec3c88e659cc225743e289b89c1b015479d84da95d712345754e09953a134a6f4c6b70f7d2fa6390825104a600ca547c71d0501042e2b987bc820f041c08547358b0e16145d447338ae62fa213cc5b51e3503de399873504f21cbc07b8d2f1bd215dc5474de98e5e1eda697c36f0af21efa399c73504f21ccc07b872f0d821b0c7c0836f1a5e1eea6b9c0c905a134be07b873504f21ccc36186c10af23e0213cc73301ee09e439788c09a4f1ef42fb82a519da3da22f7c5870b0a349c0de85ef0e3a095c39886068bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x2e34270893e9fb313845044ec997ea25e252bd0210eb5103609f8141050503fe2e985c9012e11443048b011ada379c20683fb0812188c3168a570a8e03fa5cbc7270e4a249a5c6ca09127903fe22880ff027e0154139837f017202ec044818717190dfe1268fd884e716940ae8ec906e2089c111821d04160cd413980af033a01a207fcfe9107a1b1481084510a92015481c835906b603fc38f851b214903fe1ac883d20422e5c8498cc7051e0a641bf80ff1f36401c82790a7127a260c4c08efb124d429e27884e311ed413e41e904ea14b0dfc23b8ee31afa36b477d8f5ea07316940ae818906e2425c111821d2071428e126828294af151c52b50a18e4a2d8a52bc4511bce3f547e5854914ae407429a835d06da1d24849871f094a02e405a82bf213709f417a909b2133426484fceed13621f444ae509ba13642764c0898f182e26da84dd0050f2142664af89b70fa626ca58fcb1f0415295e7ea854906de0d741b687492126295c2d28e2303121a0c84b9099135626dc48d89b11f06257284cceed12be26944d98f051269425e15f8b4094af0d7452b5093972e331c390508f88ea0032662c1d900161714662508d82ce058c03382590135422e17f82f9124539864d289b715262472258c22b0961331e12b825900d52e5e51b8c19001222264448532946f01bc0b18c190a65222609a81630241025e04b8cc70b92222417e832106460b7402a84450c91222604b85c92002331c730833f2126422c0b5907b146e188c31783bb2042222442b4a37a11605ac66380970b9240048498e61067e41748478475146e00346be8777172e41f2845d093012e172480085d3198e398430489df13e24234845887500d600bc019842720ba379c20586230c5a030c26a9021107a425660b8878a1270d9c66350919cfa0a0a444c86b0eee2222847c6430c8e1c6c1738530a11b14a4297871b05ce192283ec009018603dc83e4b978c562e5a663c0970b9240047308609198e05ac5ff800d0012420c317862d002a42343cb8d7ca11b05ac00480c301ee00347718555067e1df43e690532103002406180f7001a21d42be90811411331e04b85c92002398430489df2106102c1fd862f0c5a422c663802f10de135407b87972111331e2528cc70011422e0b18067094a14b2844c87510d621bc00a88790e52138c3e68758a107417484183c0a10f04bc2cf50858f9a2822841c0531dc9025e3cb8096a0fb215c444c5551f5e1eaa04bce61012e172430488890c561884317905d1ce60d9c12a83510e861c842518f3510e221ac42b8835002a209c82bc6951f052226730809706a22222829c7ab10ad40964f8904b0a51222630485c906ce414c82b8363119241f481286230c5a0eec444907b801211b4739488990de215c4158015210233cc44450258aaa409483d507d8b9209541b186090ba60d9c829855520ae41dc83d840b08120efc73e8fe70b4d41ee2e488c920ba39cc437806b0f66187c3a69078a0ef095425183bd20c71c841478e7e9ce7129473947b390ea21e441987b31055414e4f8904b0a52128c24e887110d621bc43a8879203e40b204bc797012d40c64b9891f126e264415884e714bd3f764d5896f134626345a2c5ab16893f3e7ee849320c53e6e7cd89810e5a24d27cdc72b0e52249a752c94d137624dc82d8020956b1f044c0898f134a25c43d9c4931d3d025e3d98ab520ae174c730833f0c120d6404b87170e321cbc3a1874d0e9e0a3c7cd8ea5077e18b47ec907c9d4b3ebc82e85311fea2d047524faf8ad63d7c0068009206235f2752cf972105025e55a83590f66415c2e98e611f5e18ac310862f037e417404b85691f6a3f3c2b58ea51ebe00340048ee31afa00543e18efa9f9f0b1450f8b1b168203a468640978c4206fc162862f0b9214bc7e78d990a0e40fc150871f012d3f3e24e905309f2411a7d7cab506b21ecc82b85c91cc20cfc3048fcf0ad2407c83b8f971f5e20f483d90839f4e1d64840c56b20ff00340048e199c323e0283ec83d1f2e407c2b58ea51ebe04a4771507b8ad641e63658baca00f25244dc900712353ebe55a87b31f9e39842b4855506b218b430f81bf1f5e124425184a51e6a21e44378e9f10653ebe82e835920ae3ebc12c85310242014481283c09f5f0d642b5800d1ba63eba83bc56b1f4141d607b88b89f9f1ecc55a90570ba6398483a871f094612742528fcf203e215c437887510d600c401788310f820a8417d82c3105d41d62e48e61012d41ce814896309ce25d2838cfa30c6541ae835894aa0df139c2718962a0cb41944c1483d907a26ec4db87c7136541b64a589bb20d704a449a4d8b9b1624da82ec44507460f02823c4d7208e3fa2829ce4b153a13727e7cfd9057a11145a08ff50a5d3f0e4a589bb136e247449a80f701091ece73090570b923f3c7e187b31f3714a460c84450746118c7cd504d9e760a0a7e7c4a3094a412c2b68fce9f8715b404b4ab58f2e41742aa9057209a0dc40388c191cc2406c3c385d3067e2ad439787430e9e0a3c2988edd1fea2d048294ef1a052254255ad05d0aaa415c8268371044e174c19f8ab50c56188431785691f6a3f0c778894b1302257c4dd89b3126a1cb4834c7cb02513bc67788fbd9f7a3eec3e88960a0cf24fc77d89289f87287c1608b4120be03a45394ef19f6a) (q (ReplayFast.packedGroup 6 0x18b42e4905d0782420c321864908961aa486e8f28a207112c86ec56f0a5e05642d14049885a01227f3c2350415039688685c901ca43ec07285c9012e1d34658905d2106440c3248257101243740b4852e804b10b40124fc3926e0ab44b04d619ac2256a7d1cbb11dc637847af40e581ca443441e85d30c12102c2048623077e44148108fe706fe3f0c80383bf0ba60dfc7ec86091f4615a48334fe7a042441441e85a70b3a15bc2b4909b049a3f9a87dd05d0782420c321864921f2014400790fb00de1b32072c5c9012e039488986230e9a445479d824d057a111414e85f30c85444e8898632a22b3dd41e05113a21a4084072883d08160fec1df91051e763f648038fc322263fa62b48fe8a2270efc79d860920cd3ec62168fb0809b1c7c38b90d5009a43ba072d00d07820cd42e985c9012e102c2048fa30b4e15bc2b581390672057c0fd9097057e19140728d35053543be38f8717054a2ea4884803085b31efc877852e85af084c4c6897f09ca2402109d0a712ea13ac47a41d185b20b5c10981d083ab002408a81d500a944461848938a21f22e46be4f019e02272264dc1331935297e07b8a5ea21b025c2b6910d0e2e1eea886c56d0a523e8c82e510b8eb63f8e7f189b0a2131c7c38b81b70549441e38f8ce7203537f609e8dfca20b40146a389b6a207417484190f9001540c62c09030a203306487785810f7922b65d68be5115943fe044802ea1fb15bc5f350fb82423ca423a852ea1f3190c1128648a1ef263c4c0893514a6240a87ac06d0d99075635f81d50c892f7612c8bdc9bd31d146f450f38b4605640c450f181fe1e9a877c46f183143b62b5800aa1d70a04141900d071a169a874c56d0a51439e0bf8ca0a1cb0ac443e50e3854e0a6a870c4d9011230fa86fc5c51e5219126aac1110236355402a50dd82c2046c152819500cd436e2b78fa2a1b314a486985309aab355403350d79fea0a0a86ac29f053a00bc0db8e4a97cf14bc5f38120a1a705947fa50d191ee139c47950cf8d62413a866c57b0afe1d3c86386c71c9636fc61f50c78e9e1362858c94b068a257a847c94912ba0d147d35077928a0d144ac504f84721bd25d5c00902410a3e3d480ff81fe1a2c343899e81ff268434a89a8812f03fc04b83a7051e28de2519034911315ac23b4097812e114414785c90ba6379a173c7430e410a3e04b85471112174c07f84a3211e28dc1d1809708a21824858854900aa0b9c1474aaf92fe26ac4d88bab136d0a3e41e83a307420e9c2518a3707761524008833f06c6095486288c920ee003439086c51f4e3e6c05c856b051e0a6423b85970b3603f48279015214e258c4be8979155e25d2173c4a306d20d5c863853305ce0b7c120820aa183193c4ad50b18ba603fc44484a3211e28dc1d083a3012e11442a480552162128c29982e705be082c37690c0a11f0e9c1d184a30c9240043b182e70a6605ac84750cb8e96134a864c9b30fa6257a863c3690b020032862c2551d25430e0ed8648a143260c4c890a72141430610584b10dca42fe23b800ca16b1d644374a3782d628da848c57d1faa280c5aa4caf8b021af46574fd58afa3f52831c24f2121222604b80ff08a2182458085c90ba6188c31688890a92151c02a90bd20c61c7c25290b51cfa3f2285ed00103b642ee3228649217310b436650638a8e418c85ac83d20420d4485a90b784e626da85acf9b1be5418e1279062998b305c43a4bff93d22d261908b4c91130d9c07f42739356246c4d189b11fca25720ecc68516c103fe04b84510b92174c07f900104e6379c0ec4273802622245ff816b001907665a480ff0b92400404b845104e6146c58086430c92188c31686cd204e07648574273812e35b45a480ff0b9240042e984510c122c041fd84090c4618b48108cc50a92151c02a883d1fd209cc7cd909b9fb2401c7e19067982e2d06833899084e70dfc1398b40998b145c32184750d992d065f9828f16812d2607f85c90ba6025c2288cc51112379c5a44cc58a2e1ed43214b4981fe172404b84510a6a0ecc304909b111215242a380551602188c3168fcb1692129428d864903b242225a4c05520020dbc3a490b5198a1c84663825916923e02444c4a3111142d61b787490e42331c12b82591f02030c8508874a1571d245f9509b81fe025c24e909b111300442178888a1372c046b683fb1fa903fe2e9809708a203fc0b5909b215615ac2a485470b16003402a8223043a082c5398359066942ce48f893718162412855d09b077603fc04b90ab0c6605ac858c56b0b1a12c400650ad8f921f1c4ad50aba156426c1dd83a1012e03fc2e486090c3e42b48588547171942c628a8b28a15f152402a50ad82d61d2c2bd8a75001a08ac30350ab8ada03fa854cf970eb1426e07f80970ba617242288b011bce188c316856d0a8e40843c38609107a426c7cd8fd9200e3f0c60b87591ffe15a4833509b8a2a14d42b4824d20421c84147837f213542964c08493131d420638c825104a630fa818c069210103fe04b80ff0022128c1d188889ffb3ef47fe4fd9927a260c09489269dfb25f44c18efd12f13b264bd8ec913053a167428930971b3e6c7e1883d203e401c8188b8d20ce04a44938fd912493f0e41e8fc2a07325fc4c6896f09c240e2849c9812142263a81cc97f16c626325c6c93d1276) (ReplayFast.packedGroup 6 0x18ca263c0e5077e3c64316849d1f96129430490890e3e039404b8fb90ad615bc29189fd001509ce0eb805481eb03d44db8981134a26cc4c784e313a903d66f9827281e3078c17940e981ca025c0748451160239f45d7811f229103a604b80e5228e093c3048a991ce61ecc2058407078217242e9805100a628ec26380e90c42187c882850b048644545709151107a03c442b8827002a21ac438883504661a1c7f040f1849e03c42d1856b0be103c607880f51ec52b867398cb117b621bc07b8eed15c1131e24e84c70a5103a63d985d301ca025c8a38e73049e03a43b48507160903a604b80e5228e14ac73987b308160f0402885d31476172420384df153218248828fcb0c66457476e90b5049e4454074915b8ad6456a074c52b0a16093c2948717212e0afc074829ea2bb15b43dd87170a510b6608e858305b117c612785c1001606e40ee822d05e617c42918720a2b7002c8058ce704361bd284ad09510e9445608e9114a28b25e427189868f67039404b91470b92174c3d9862b0c4218bc6f3844b2289455617281dd05b23efc8aa51459ce63fa48a79145206945664dd87291305451629583e71fd21b144448e73049e16742b79144a2af406c0f351079ffa26ec4d389b5123e25844d7905b0d0a2d9a3d9c5d301ca025c8a38e73153244143d98623078201442258a3b22a2336a822c49d0ba61724822910699b7174c6a5883d0b920394739860919b6167486e901f0ad6411457091072189402e805800aa20f1c5c456910720f12b8687c8ae0a2ab160c00551518e8a36d23d9c0e5049e025c8a391511ce6174c31683c108961724295859d0aaa15ac2b787b322a7002c0ee81b703391ece3d9886e9c0f25a4273898695c312f45d88ae1018528ee12783131476381a8a8c0e5012e451c73991490c65453e5ed806b2295453607f8fb30f4d452e32190f90d9945262e9824f077e39f45d781171f91451e12784451cfa174c1758baf20c6047c30281db03ae412a86dd0db01ad450e0de829ca1f743fc743505796021e5a173c909128625344a3893920ae2512072c0e50c5e188431585d30b92450c04b8de7160243ec17350fd85fe302a173c44b0c5e417458085c905cd2f9e2838a7085cf01445fb82e717ee18ac31086c50c5e1c5c24e84a507ce22248a38be721fa45128a3c76921ba43528a2c71721aa43bc1638e5aa287025c7f480e4a2630a0c13e82cd01692fde38f85311b922fda7f4c73d1b690396072854701ca3fa43118b009fd303948988fe9228620f27f4c0e51fd2450e3168b009fd344c407284510a6a3fa44db89492042174c8829007149e0dfc4ae51418e3e42027f4d13101ca3fa45805067999e1e427f4c4510ba618247f49066a27f333c3c8908b129a24845e489389fd30fec6b68fe8a0cf4414810901720ce44ec1bf9138a27b24f460b893ea2771d6c15b912ca273254460b8952a0cf419c7ec513784b201a289ad08b22222482898c097226144ce527895ca19303247254eed9dda4322898c56d225f1d243dd4c338f221e34619864f128e293c4ad512d9222305c487512b96e22572891c7271242248c7608b70898f131c39040e58f2e039288ec68b16e135863c18de11ac21e9a663c12918332dc4491452b893a15a429440e5998e187c3168c19012e03942b4852aa21b09343a78d299a522c6a295c3c100a241743a7849d0a5614bc72e8bf709ba0a941f28071037d423e84789b881cf0a7407382a4a1d726e448f90d1926e0ac456744a9a1a212a42758964a19b24ec1a2894e9eeb26e4669c9731322139c88e40e5998e18b41e0844b20ba4414886861f20423064072901d0ba6172404b83b30c12334c7ba8fef219a32fc2aa856b21d62ad44a489ab134625fc4c68933048e16ac5a950eb9fde441481090eb2243252448d8fa7007224ca875d0eb04723c3c1ca50eb801600243d950cd9fde441481086091dba37cc8474ff58f5643ac83b4fefa04226e44c1891f12e6419449b82b10aad334e8828fef013a3fd4297856b219a448476e8cd2a243093415e910b04721bd469a8ce721fe0a6a885cba91c960a6a669d10520424074669908ea1d71a5488c50cd930641946bb84ae9fdf093484b850b21d53f4e26b847107c9357e140838b0505336e2b4852f0b3a13ec8794cc79832039488680971abe3f4c319849d0b92025c66380d31fde00ba663c74f2242336c83c8cc705493f4e3a7849d107a174c304840b07f6188c1df8fd3219a441481082a722160dfc891510ba042441441e910a9f5312948774d5f81ca443404b85c90ba630646af8fa8a253251c0948930a24f2514094892ea24b024401751238eb6401a7d4c3c10896014482e86330e9a448c72e852f0ad6411483c81bd1f52441c29851238e9a448483c856b198e16742d1829f01ea142a890c8090e9a06f403482590549357e88680e50ba6182420584090c460efc6af837f2135357e80f883d203a16742aa90f11abd426e882901f107a426a6afc83d137226ec4c18961123e357c15b8a60a23f1d847ee511da04226e4841875894831274520511b8e2e372288cc943068a255a60cc0e51831436e0b490daa20725344dd896120b62c8286dc1610a5d30660378c1921b6440c1e04d779aee260a88bc2f518fd44562b7852ea2273b44322508393721c8c4dd40e581ca))) (q (ReplayFast.packedGroup 6 0x42de3158d42a16b22144c750ada10a259427788f6a10b138427288f2a0471c641754d4381da0e8c2518d430a513fd671490d69a8703b41d184a30022350c7fa85311b92408a7f7cedd0ba60eec1de861f156a0dfc7f74ab5956a41127facff513de350c07683a30946004404b85311b923354714856d025e421476e50a3a04215ac2b7800d047215a4882908507363cec1538fef0eb640848905089a04244143ac4ff58ada3fd2790c7451e413fd607683a31a860e9c4fe80971fe9370e3a68dc2a10b15ac1cc823900193fd61d184a30c120eec7fa86330a562ca484d4ff58776174c00883a3094614c466a812f1b9238a486c861f0ad6003483c852b204240742aa8ff521463fba7facff50f4d41e611c8398a0e33e344dc904f93621f2c4ae4f8da15a3e32822c9a312de25fc442898c9a871e5c07683a3094614c408b8dc91a8615b400985d3077a015476e8faf1e3a3f9a6a1c56d1a853dd610d820a9a8703b47ba8d42a04b39f4175500b894643127f5c97d182e262a7f3c1d31fcd350e0768d43077618ca7e6c4e712a53dd625183a72189350e07683a3094614c46e483a713fa350a723c46708ea1bd26a1c1170c12174c1dd861f077a01542b5800d03a608dc1058e7d062a408488285691a863dd26dacc171305350e6f98fdc93fb128c6e4804921f200322f8c5c90e410b8e39e8c2681db0b8c07680e50b9240d2172c73d0f750b8e07680e5012e350c17182e50be236d479c89fd062a42626dac79713df15b441e45f18f4220f44f78db50f7a14a438c864105d50b961718d4301da039404b8e471f9a14b479c89fd05ca0c542f88edc9f9b025c07280ed1a860b8c72385c90f2e15b47f58edd088a3c72723cc630f4227bc4f88f3910de21ac0ed87c10be2215a4f7cc6313de39cc6e480690ada3eba4f7cc630a4a0bb4177825d03c2190403389ef1f5d318e12d8c629bff3fac29280f10092336c17981db03c2015409e84c71c8e41ea263d0211f2e131c4374cdb84ba0b84041c06901052f4e805914a898f336c3ad42e38ba617241718d43098e03b407280e9012e18247e682fd17a637fc12d81e318d606726ffc56d204237fc805c5251e1b09541764dff9f2e39cc6e48f0d10de34cc4184bd39a863f3417e80ed0b9201242e982e3098e039407480970c1237fc8a5852505da03c438c8bd29f9b17246a180ed01ca3f34316905d1fd714c417286489f9b174c2e482e31a86131c07680e901ca025c3048633081610241df8f17009237fc8a585251f9a03c612d80f09f9b2f4c38c82f303b6015409c85a69c8f05a404d4dff8b06391c818825b1bfd391e2c1825d023e391c83d4dff989a339c00545f18d4e37fa171c0e51a8603b479c81db012e2dac6a180e501da14a4216852d023a3ce40ed85c90c8a34d42e980e913fa3e5c4f8860905c60c5455585f10e5e37cc4374fa5922a1a5448b4f1983ba43b278ac6b5209d350e0728f191cd6131c2e485d31e2a3e9407280ed04b603a404b86091f9a350c6e4856b22a53f367cb825b0e421cbc80581d70be20bac0d883151dba37cc4d58fcd13713e9607280ed04b63faa78cc0e501da172478a825b0ba6131c07480971e323e943cf8321201615ac2b79152a01714a429684451f73045c02a4fa5907a3e5c2e4825b0e421cbc3048633077e41c46a18531022e01540eb82eb062a3e566f990b69e3303b404b910121d13c5607680e501d2025c30490251a8639cc6e4886f106201a43938cdb01ee15b43ad87971f5d336e017803121c52f4e7cb8bd293fb03b407289fd1e712f4e5e98cb184ba1c825e9c83d10de20c441380f71a652c1623884750c0d2b8612d85c1201606e400549fd86421e7a2f8c1d70339131e07280ed0b924312076c0ed094a1c7c38b80e5012e18bc82e84c717b633c2263c71b01da174c6f3844b093a188431783e720ba18ac07280970c12131c7f485f08f6726843e189a68be31b1438f871b222a22248a944c7894a12744198f3510f200546db883485b301a4035806720f103b625280e9098e102c076861f0f2e3e5c16c886f10ea20cc435801501ee1f345e942d981da1e5c30f80e5098e102c82e849d222a0f04029850b080e174c25280e9012e18245ed82d9208a01c42b5823f0f66397c26f85f1123626dc4dc89b112ba26ac327868716c117c641e849d203e42a2076c0e5098e102c24e84df094a1c7c38b80e90c123f2c2f88f9701da21bc018802f15c103b607280e90ba6131c205840720ba12742f891150782014c028871f0e36025c319915b197e1274285871f0e2e0cf463585a301da0a92263c4a5093a1824263861f0c461e5c4fe886f10ea20cc4358879002a03dc270908493fb03a426387971f2e188c1e0844b00a2417430f85d3094a12740728097076618245ed82d9203e20f488a8cdb208a15ac2cf818705ae1d644bf898d1266294c48047b38f661c7c38d852f08ee0b947d247b38e3e1c6c2f98475033a0b9429742d98e3e1c5c38d82d90f6631ac78a900a8f671c7c38b871b22aa0bcc0ce85230be61efa263c5d3094a127438f871701d218247e584c70f663e5c4fe886f10ea00c4419802f10f21384570cf950ebd27f6072905d222a0f04225805300a2127438f871b01d2025c31989fd067a456c65f49fd8e3e0bb4291859c8f67131c07285f19cd6) (q (ReplayFast.packedGroup 6 0x335630491051be510264f8910520421c5438b87190bba14a42968117081206b40d58055084621c489d886e8813441481088950be20bac19f8408995f17243904b2f8e2a17740d681ab00aa107c211806910de428c41384df09f62cbc71749ef898e1274316852b118a27c43a789ef09b92e364d2891d136e257c5c1c2b7152517c6102833c898f025c2a2854900aa131c76e8f1d0be22abc58fc0e91db9131e2a2854900aa025c2638f1d0be22abc074c35104763c741cc82551cbe05fc62d82eb207e075c0fc80e905492abe38a87190bba0d440d68b828be31d3c24e862d0be2134c520ca6d118a14cc08f89ee8be3151478e83510be1131e30480970c5a15142a48055098e29045579105204239f412781ad1cfe0a0c2ee82a70b7216ec87f80e9163e0cfc8154b1f849e0a92557d1052042440454fd021155e37cc4d183cb12dd290630480970c5a15142a48055098e12745208e7d049e06b439082830b7216ec87f84dd118a2a7c0194a418c12025c2a2854900aa131c8828a4107862abe8108df301da26e2520c49d09ba034c4f7c5c911911d8e10282ee8b9316e42dd802e898f1c5438c85dd035a225410282eb067e441480944099be63e9a076c9a314ca26aa04bc0e50c42025c07284c701da1d143dd42418946003408e853281db03b42a380e50c3e188c2e484c701da1144304905d0782004425183a10a6604d48058e5d024209045948b8c84831d2c520420b92f2305c4c341eb92ba0c2449940e581da151c20480971fd20392074c9ef037d03960768451098e174c07480e509460e8c1dd84090c56004c00885c9012e14cc09a8e5d02420154037806d02b2452c0df81eb04163be43b4839704020e6a105c2410416287c19a440981da151c20445f18a9216640e780548813131c2048097225d102607480e5077618cc81080e901ca0e8c25184c70a6600440768135024205642288055220a0eec1d08535012e18242f8876313c61b940fd83991dba102484e840b146f44cc4a445f1a04214cc09a812102b2114402a91050a6a0ecc20485f104760e6c153903905860b5c3af45f1a042441476e908f081744ec89c4409826a39743a784dc81d3025c51b8fe901d10fee38f851d18b503d603486c881d303a42a380ec81d328dc2f885c9098e03b422880970c123f2420583fb08120eec7ea80e91f9603d46578e770a922bb402a90992186147c66a8c5b04ba2c7a07acaed1f96441484c80f4946f174c2e480ed08a22abc51b8de699b739f41279130977f1d047544aaf81da151c81085f1098e03b422880970c1220f45578055022e050472b8e7505da1c7c12d825d0a66412c217842d03c235b461f8b1f80ce42fa557c5f10b92131c07680971f920fec20483bb19b61b1458f84770a36147c5574b1f812e03b42e485f11f920eec66d8fb301d2013c41e91052042174c26384510a6a18245df9093213a2c7c7f390bf023a335403350bf818633160058cc51f01424e2e488c89f9317c43194b498b360e6258fc7910f1a3a1485f8309218117c626380970c5644bc26380ed08a218b482e83c10022128c299813500aa2c7c5a485f0963f174c73e824f1f9117c607684510c5a417426383c1094614cc09a85c900aa430c8108535012e0ecc3048b1f1dba08ec78e88c91cbe0b5c2f88fdd0f82424a58fc5c911922c7a85fc9af125e2f244ac4b1fa20a1724316905d01da114426383c1094614cc09a8055218640842e980970c12427486c8b1f0d06440485f89a3182e25e2880c98d19e61d6c4c650bfa17e32144b78c1712c542fe80789aa963f3ecc88280ed08a2131c2518533026a015408e83a10a6a42fc880800d03a62c7a880c487111142fe3768237217d436622880550c5a408429a83b30c1208ec78e8399072a061c15382d7223e17c2812d063049e07e481250b78d661ef266dd0c303b6147c2168cd518b6336c17750a3806600bc26a4aaf8a66335462d825d2095131e26380971fd2131c55780ed0c56151c2c590a19b323ff2557c569155d3fbe4be89310e5a44a27bacf1d05dd2abe26380971fd22aba736cd7112592ffe39d8c84955f03b42a384c70c5e18842e48aaf01da145c2aa856b2296440480c4aaf8c56131e0768547098d27be1108f748b1f25a42768978898f182407685350ad215b480f8e6d13de11442a480550b1e131c8a4910517fe025c1dd8aaf21422e3489d9139046a3cec1cc4e6d898e4524076858d08a2152402a82370dea1ac41128bff0ada3ecc2b4901f0b1e44142aa8535012e18242e983bb041642847f790a3213a39b419a50a181da11442a480550a32025c12a8c5aa0631d3c5f94bff898e0e9c076851721f245222f8d0a11371131e076809701ca03a45ff84510a3239d428a8609078217c4316862304ba096c4f784c700ce40c266ac25b03ae0bca076c0ed09460e8c3cb8cd50a51350e64d87690b4133566a180971fd2436485b80ed07460e9c4fe8d43012e452403883a3094600441dd83bd091e45447fe8cd50a6145462b485550c42406480e90e8a1af0b2c13e4cd599aa435c09787690b4d23363a188cca29315ac2b7800ca28f093c3905059a0b22562880cfb321d1436607690d91a8543b67da90f12031436625190d8a1d33ed487850e385d608641ca50d9874e40d27f3cf1d1fce015286bcc9b19a9) (ReplayFast.packedGroup 6 0x2a123b1c763126d2a167cb883d204218247ca4a618b3a141487946e9804a17442e386610c5a19dc33a8a95022e1ba44e6cf1d0eaf09543ab46e9822e182437489cd049e39f42048c911e320bc24e6c55511923b748108e5f137226ec7e1906514c11ba637489cd049e418c20681370b45273676e81171f3e14b424e8a9e906316044fb452592e20f2c4c74517864227a2209c33f17f5009601282758a8e1e5a074c3651ff1025e12e8a84804b025c30480e904ea16dc20985250a2e131c42b825d094a047c56680252296109c5e9900102d63d7a263c4a3098d149641880252296109c292842f10de09744e68bd397a639f417649cda00205ac06144138b6e096c5ed81e30826109c2168645035201543668117200203c2418c831094612944374831898e2b34437451784ea16dc074883d2042025c3048831049e17740d681ab139a131c7ea8555004a452c21385170a4a39f46378c91175e41ec6be833f0eee414a418c2750b6e03a43048831004a452c2178bd3067e40040b5800b1afa1ddc83e4bd3804a452c21785210a2e109c41e8dff17a520c67cb82750b6e03a441e90210c121d6c6cf84a3094a453c21685271de220c26cfcf9701d220f481086090eb609d42db8097098e2b346cf883103523f52418c8310562209a778c1e301e2191480086cc959b097408f8e7513e214cc85e9001084e10b402a8fc90011131e21783b10c8611cc8a5441397b6078c0ce842d0c8a08a4366427581d220f413a9083082640844dc86091ffe1d62209c275204203a441e89b921061d8c49b860908261c6c2dc85bb0b96215c263875b00a60a9c73f441384ea4084074883d1372420c3b18937012e18242ee81ad0356104c31947638c121d6c158891e84eb3ecc074883d20421d8c13a8f1b049e03fc77885cb0b7616e438d8d47159a0a9c5528e7f00a6131c035806700d233c6817887084eb03a47d9883d20423c6c3b180970bba03a407f8fb3107a408466182748827104c4e6c4a3093a129484a4413898e104c6a38758898f093c08f84c713e1104e26f8f9f0a5a14a408b80550846110c019802d082509d60d5824f04ea1c5c25184a519e109d631981ab049e39d44e681ad1f3e14b42948117023a0154211806903ce0bac13a910a9e070f441d84ef19e06330c73a4a7b894614b42948117084601523b1c0e91f6620f48108ef10ec61c7453d8e751e3715548784e75823e27c462d8f9e94f716ec2dc871d0e2a17262e48a7a8ec703a43b18555107a40848a6476381d23bc404b8e75023a177444a876304b60bca778c0ff1f6620f48108cc29ceb3bc40748f1b035e096c44a82eb05e604cc2f88055035e063c44a86330d8a39d4005822d071e103a699c91d1a6624d2207cf9f081d39d604b8e749e37225407f8fb3107a40841028f1a96d70d445b54f1b99862daa4e6c9cd00d53bc604b85dc829b06c40a64e758902107c7cf8456881f168c20785a081d3025c07485b7156a30c47788f5f0ade16dc55a8c311ebe39d42db8ab518623d7c08e8f1b01e23f7278dd08306aa3b748014ef181d216dc6188ab5012e3bc478d80c3023a05ac0b480f1037e402c5d78faf0bb9402e0b58fdd8bba1d8e44a8763035d3c6e77880e90b6e30c431680970c123f7412785dd035606fc78d816b02d232447d7c27505353c6e2db8c31156a40846be8faf0e46402c78d8758a01716dc4644fe7859238327eec5b718622ad481088a913c615bc7cb800b001236b47d78d33104d3bc607485b718622ad404b8ef101863f7473ac24f0bba06b40d58e749f93059c7e44fdd8b6e2ad461880c30bba047444a89e31fba06bc1b280f09fbb08140d482f104ba21ba061c00901853bc607485b70c5a025c3048ef10bba06b40d58fdd0f823e7c4f889df10d53f7612785b718622ad48108fdd1cea3c6c7f34e759cea128c25280669ceb04745558f390a66109c1b28e749fcf16dc6188ab5221d3f7624e8fd59f3e3ce27e4c13f01353bc6074862d20423bc476e87c11db224744b88fb9856226042abc4ed0aad3e9e2498bd89de33e5c074862d204218247788d369e37002c00680091f02139c4194ef18b6e18b404b8ef109be22a424e8ab513c619141f284d309aa1c647c28f1a98631aac6184c6fa00231ba7cfc545215d3bc630490a89cef13ec75e4b2f918a1372425c00d1c96212a55ac42d0d52190a074c62d01d2155455a89b90ad235dc4d389731d3e264255ac0e90c5a40843048b2f1fba155455a8e769d530d4c83c4e77a042441483987589cbf3e5c55a90451a6f1d64896875b20520ac44934b2f8ad203a23b0c7590ec21c8c48e82bb120527be3a78f9f13dd2c7e15d875e955f10a400649ef8e2a172426e44c78a66111c73e8409975e0bc411181e681d318b404b84c701d23b744f78cbf0916121c557882d022e2c7c02a40e9898e18b404b8409165e32fc2458487155e20b408b80e900a92abe78e8717155e3ee42964b2f8812131c4f8862d012e182424e852b0a5a045c08e8d371cbe093c5978bd71475397e29588c5093a1d3c26e84d3017a137c844897f123625bc499890110c30abc01a88609a6f13ec69b4409898e27c4882862d2042025c30489ef08122a7c1278d6d1caf3c0c39085dd094606ac4374d6d8eb244ec7784cd59c0e3f4254fd1052042182466a8a9f1319)))) (q (q (ReplayFast.packedGroup 6 0x81433485b70356000c2138ee488ff2e5c8084213800e2bd410980251292021c07f90212255084e003821308fe093415e832904fa17440d689e90f3d11fe01280872042084c07f81fd0e4a117649e8b7112a107f6304875b054e07f42054213804a001c3048af52042448c6f94025800e009452683231699070e037856f1059021e003804d8ce609d2003c007009a021c84189b9107a408430481c3042616dc0d289910c1236d2109c91f137220f486841c3923e26ec4da89a70c1226bc82d8ea50d0a2d844b082bd03fa26443428c2f1fc2070c452420b8a8214fc3f14007841616dc0038087107a26dc810804d12923bec499824d134626c4345900901ca1ea45b887a7067e25742aa82bd0532131c2b38293035a06ac14e829b1f3e21bc38b88e48417021c00389b7009a402441e9021220a252477d8933123618cc4d889ab0c9e268c345860916c2257415e81fd131a0fb44d889ab0c9e268c34588df114643c47158d910ac61f844bf88150da6389c22e40079a8e11fc003824d009a4024043883d01ca408430487590eb60a9c0fe8213202e082c2db82990ace171c0d681ab20023b8477290b90c89171e2db84c70ace0a4c0d5829b096b0314017420b8416171c8788feb069a0d2c3ac850d0d32193c22d86e9096a1792374c8cb111e1fe234cd00f1311159e12685dd05021c542dc85bb21f511fe026894b0e46001c043883d204218243ad82a703fa44f214cc5d10cd639e2149c83708fe06dc85d41c189ba100c26b4007809a021c0034153918a14a429985491cb9001e7cb883d204218248948153025224b4483909b000e03b44e14153a252250c48489210562270a043c04d01ca408430480870b6e19840a989b9038217740d681ab1dca109c21780551e8a215c25281150162260c390809b034a0a4c4c8827f064e3b7460b41c1937626e433080e5123e24dc4a682ff048e16dc2ee82b113ad054e04386610b6e18b402680e52042054c2ee81ad03563b94213842f00aa07044bf89a312de21bc2528253022a02c404d80bd034a03144c682d70796012a0e0c0e502a6021c33085b70bba06b402681ab1dca109c02a9105085e18b48108609034a159c14c81c122590a663048cd4838306ac2db81ad0cc23b94213842f00aa159c1268a57054e0adc15d8699094a16dc3308ee5084e01540588115049a2fcc04d8299018a0704479469990e238344174567849a3b743e082bd1e7621ac058827e838316dc3308ee5156a06945f9824d084e01542178ed303820454058809b052609fc448832712a507064388069057a442a0d2c49d2061054e0269009010e19842db862d15b2039481086091f2e054c4d189b7123625bc499894905fe091c3b18edd0ace26343fd8699055e24040c386e9054e0f2c0d285eb017a07046d180f88acf24cc2b389488ff713844bf4567848e159c48d44398fc2205421c47639266252448d85b7204200e43d486e98d0622a4322469993ea285a2b3c0071202302c4bf4153810e18b4810860902a63b7476c87c1123a25c41588a1909da26020a9cf972042054c69b447f832a20da0a9cf9702a6247449a82b11cc1054e810800702a6241c47582b3159d054e43e80ed85620aec47640878c5a408430480ed0ec63b7437489a71372420c4d7891f12e60af40fe899109ce218434b8699010e35dc5ec8153162d021e4b9899109ce269c1e588ab11ce14343f0805f10421fec2b38b1f010d10e61f983f5087211fa430cc8513211ba631686090dd226944d689710d2a0af446446e98c5a18243e089a3135625bc34a82bd03fa1ba23b1c0ed0c5a408430487631372420c66986091e1e07f23b1c0ed009a18b481086090ec626944d689710d2a2184464c1fd190a263a430c2bd21622fd23b1c0ed009a18b481086090ec6268c4d5896f12921a5437489a313561a540fe82bd22551d8e31686090e4621f43ac82a720e607f6126849d0e9e2fcc2dc85bb0b9643ec54740e58b9e0392076c609009a18b40fe902101da26e448f8973126e0ac450c84f309ce241400389908dd332144c641fda04243ac7cb902103fa34cc4db41fd9f2e40848908f97204207f4492890710fa1d6415d84e711da001c49441fd9f2e408443e875905620acc48688eb09ce001c48840ed81da26dc48e89711f7224d2076c7c1134626ac48d896f126625fc34a80ed190a0f0c4c6849d0e9e15a400384d309ba240426f80bd10c1025e05482af01bd01368108609004a19342e886e9107a01343358d530cda045c04b8f97139a37cc4d189b1137226dc48d895d046633d204bc117049e39f420682f1012e18f42aa8e730a621c7c25182f105da078c19f8eeb20a5025e79c852f0e3e18f4178404d8dd200942e88609009a18cc04b8051089211542278e7314763ecc41e9021220e3c6c3b140978d0239f48318e7f009e07f415f80968ec729842974097812e02d22e3c0ff140901363748fb3107a00942e39021150a09544648351159a1a042248455009a268c4d889b913561d8c2aa8d2a8ec739cc1a882550c1214a438b8d5b17a501360128a9f150a171c374825506a22b3434084550892113c4648f970d8a3ecc41e9021009a15548788762809b39cc1a8852f0a520474251804d08ee100c2ce4bd3854a0a7416190da959b0c540fe82ea953f1ba43194a858dd2) (q (ReplayFast.packedGroup 6 0x3b8a7f1c24721f93c0e27084e911e93bc60c7803091a323444884ec1849a3e8486a4e5793962c6a6b9c62b000d35563e28b7082a71d0427c849d14da054c2694d3393221a544c44cb98a6a2dca5a3cec1126d29564b5869512e503464bd86951305001e00380d1146f151c4edc6690f2d21be0ff8205073105661af836108ee002c004800d0f9a0052003c0d1000e05646f9454b8cfa152a0acc0071e06034600380d102b221bc77887cf0e922bb455787bb10620dbc5d8486f81a2001c207caed2131084e4a387cd129507564d087cd1349056652a89b701a2001c576909e82371d1c20787b681a303440ac811b03aa001c3048aed1fc5075608d81591be6001a08dc0e501a2001c2db811b0cd232e42ee8213112a191435f8749168d046e2db80e502b203440038609136e046c38b871f0946129443781d50d061af435f80c31b8e246c4d8895d16c20dbc32685dd1cae063c14e8d730549075608d8e23000d046e08d8aed000d046e07280d1000e075435e86bf018628dc4ef852d0a52046c088842710de01540d48d4c83ab03444ae89b70b6e25240039105146e277c4ed852d0a52109c590864d03a928de88280d1136e14d451b41d59aaa075406141c19f9634ca068c159000e07040688df29ff319fc0d485dc9fd711bc2194df38a8e2f742018fdd0e2e12945a687bb1c5237cc6ea4fdd8a8e0a8a6f9c46f0a5d03d625284a3204e03d2662c9870d0a262a657c00512a5329e31c879697bb151c71182a291cb24f4205c005127d07060ac8633220a034400388e515da03dc30481c1093a102a0e0c60917ba1d1c0e04bdd81ee102a472d10501ee001c3048aed1be5070627b8ca7038231744728cae881f2ff46ea8a8a880701bc03686c881a3001c3a480071fd61afc2db81590c66100c072860901a233145ee840f1f93354c31c85491f91103e25184a500ce1afc2db85dd177606a4324842700aa05ec2074bdd8b6e1c847ee866d1a9a07e44f18bdc998b03dc006800919893fae00387490f6e001a201c6bd085a3ebc7cf840299731af465c4fdd9f3e3b4c2944fc9822214ba777c6091fe12ff62398eee91cb02445fe8533088e14b2068c5b7093a23940e087211c960584068802f0a66064c31c85dc9f7307e44f141d5a1be07540344faf885a22627cacd531e8d3d460978b5c965f1d243dd822b165d3d1607b913886731fc40fd83389e4f05740b381009cd303dc89e447786be0d846be4403890a01bc23b8fbf16ba100c8434e1181ee405a653c49d0e8e0f546534bab80a211545ae4159800e15b40ac8a55800e29545d54d6d8d6a0d7c3de4bab8e922abc5a3c7bb156b0dbc0614aaf8e920db43dd4a55800e1b963a4883082b3001c2b68f4502b11b762db8ab482b3001c2b6804d0c5a03940038609155e1eec38a87bd0dba1b8c37285dd220a1ef435986a70d6a1d1c38b81591f3e2d1c52a82051c212d1e07b8d6c82b314b42d18159025e2eaa557c00701ca3d448828e6901ee18b43048f9506c20d7c55784a3094a3c9c84a4aaf94aa32fc294848b090e2aba52acf9f0a92151433b823b14aa2d1a7cace6901ee18b43048d6c9f1b36b417f8ee29ea31a9c3308f46917303dc30488b89e8f16dc8008645177617727a2cf0f000d3ace35386631d661eda79ed12f0e920dbc1b6883101853c6612a8f189e572604271898e9e37234c5e988c29e330d9c3a48f3d1dfd3c3e1b3912e9e07151c7814b47975600345a34f039e061c5c1514f038f6e1b743cb4aaf955e10ca778c74910623bc2734c56d093a2a2c3a38e690afa424441886b509ee212a778c7490f6e1eec35a8b2f86de35f22bec57d02ce058c299874703822cba775c1850b453b863a48e149cb3422c72c4eb39d6627a43cb49fd8b8610bc4fe4ed98c8a1c741794eb3809e1a9c38a8ef303f61e6273ac71904fd39a62be8b5490c3128c4304e61818e00ba72fc7830f4d37fe08f806a8a97152c3cb4dfb92ae0ab4496454d8a9a39a26dac4790da5368e0f1819c9b3f04dc09c827e98bb1c6462e90809a6f096c1784d3396a62632695c3450f6133d611182ec96bb14a45ae852e99ab164c0c38f2a99a73c741a983989923003c05a4c4d85ee0ab41bb4c2f927e091c4944bd99bf624825e9c07b00ea232c1e583f496731a0c5b84b1f8026170c59c4acf830e0e7254fc5c3085e2262547c42717b52a1609f805494c3097473a8eb30011146e38d851b2185295e2e2825b189928ee5ed8c63084e3c724fac25d1ce9275e1b28363018523962e1842f1e0523263a7801e86f701dc03c837a897b002425e48a580061e7a450cf3b072d224615e824d0e9e0f541e88fa10d8e4352430c5c3114120860ed80548bd300ac01485e88ff7151c45e407f862201fa3cec5471e611dce0c38aea8ec70c643d0475b82b21d6609781888d33123427b859c8bcb034c1e88032829305243b988f48b8f3e8414f41fd80a63d42043c93b09da24f2012c2b7057223aa003c007004a26e40438f47009a26d2043c00715ea021c01289b92042260c39281fc810f00944b08087136a26e423fc9a71e0a24da109c5c70bc90096003802515ea01347c6904e804b001c8108087004a084c23f89a313621a2c710912b129111fe0728007042619a42db85dd004a1824710847e8bcb06b44f482fc88ff19a43ce847f0b8f) (ReplayFast.packedGroup 6 0x8ac281836f15ca099c4ab895b12a6253c5d883cb0d7a2da44ac4267800e1cf41f9876b0a063fa43db822b06de2b94283868305ce099c4c58f810d7a331a173c73d0f6e1a0c4a382e7128a3e0c484426786de1edc115800704ce16dc35e8dd11d7e2c1c7178ff710ea00543e88aa684cf1a0c6ea846908de23545c887590a6a099c5b98abc8eb3168c3ac852e972323fc47e8f8311d523565e0897c87e73e6c0038d4111aa1d0c6c1876d0ed60a9c26f8c15186a0fcc4a1897912ae24b45c888fa986b25d449f895312522e4447b43f39f6a0fcc4a7896112b2242c5a2c61516890fce7da83f3129a24ec4a2890916bb0f2c30a8a6487e73e6c8458b5d07e530562db86610bae176482e8dd696bb124c8458ccf182a2d74492892f120e2d1c30a8c84982b23b41238c3487e7260c4b1892711ea243c1e58615006a29941f98c1512f60ecc0cf85b70bb530d661a88fc91ab140c246876b0b4a167438a88d503063e7c5078a951ab307fc37c4d41800e1cf47f48a01181220c435a850706de3fdc75f8b071f1a38bc5d8800910ea30445c04d1b85ee2d72553cce3154e008262fc1ab1419314e82e8c4ba1f22eec3244afb95f628325f3c19f1b012f862838d1a97571d0c160876c97230be45aec24717012aee1238c0a91ab12342d2859d0276062403788d4955b254c5b988f0816b081402a408b811604c405a49cb848e314a2bec88512e1159e5b988ee898f115422686f884cf272c4984007800e151c5a6854b0f2e19a452681fd826604e4416852f08c6168a0a9cb4d0a96000a08dcb4d0a8e356451e89fb089e43745ae40f58a8e2d343cb80030892113c86e8baa81cb03fc5b84007823626944a18d731342001c30480e50e7a03d449682ff122a054c7f4833f0f6e1a0c11581fd133e193c5b08be083fb1af45dc8dc712ae1f44599415385522f8207ac0f501cb046c072892d1ae6046c4d287b3134e250c003862f02a6312c77d40e59ae6046c4d287b3134e250c3be89a1000e182472b899f01fe193c07281fd122a2d844ab8be712f2355c1658729049a2e44743857d0112445c13f414d921a159c488411b9ae6001c3178267023603940a6873d15da34f4263894b136626044b8891d131e24d4556895f048e1cec17b8c5e898f2bb439e87b70d063fa419f8609098e2aec55e8cc70e76350448489391f062512663ccc7122135063048bc105fe091c6da8cc71a82317c7b74db5921a244464289169a830bfc1238609198e317c68e894e998f254c7c1898898bf182460583cb174223f25e0cc5f20152af6483892f1f06248a55dc73d0f6e3fa41b78a0304561af417388611d7e3fdc7c680091c5e091c43a8c0b104d2ab63db86bd165d0b9e39e82e50f6e38541b78ffe8527392c0048fde84cf099c003862f02a5099e7da80070c5e05346b986091f36099c4a589b3130225c44c7893520da091c1e58ffd174226b449a891d01ca1d0c69e82c512060a4c605866d1aa60bd480b42679ae605340038f9b01ca099c17344c79b6a24c2173c62f1f363ed43048ffd1fb23db45a084c7157a2aec4a682e7121224ec49c868b0b6e0aa41848aad16c219342ee819f17812aee2498ffd1f6a18bc56c82ff1df63f3c4b9891f20ca258428382c707960aa4119837d157612ea55ec711048e253455e893a898f2484663893684cf001c69e84c71b6a099c3e1894d1306247c7f1890484cf18bc69e8db51b32137c16287431f6a03943048fd91682124c6a08fcf121224ec47783cb01520abc6058ba104ce0bd44a2819f052635346a99017830a3fbe1cb839d06b208fa7e7c2ff1df642ca6a0c247129a24ec34583cb1a8136d64a3897d12323f8c47f44c7800e0b143a18fb50c5e039430489371262363449289290f860f2c5d09127052619343368d531f3e06146da85a2852716dc2ee84c7052622543248645085a1b341ac8dbf226e0a726a0c2450e1a0cfc683cd071a81046e24e80070e7a046a7b7c7d1129d331e3458cc69edb3fbc4da4cd193661a2c4dd4bd780de43d2551c98313222dcc48249cb931625f45b988fe8ecf16ec66846e981fe1a144d7457d849a0b043a18e8701ae09343a1806d06b606fc55145679c92245a221c00b206d05360a680f5800e1cf46b982c1049a110c50987b716362e4407a8bd68887093407285b7053242ac2b384a5094606ac819414d800e05343a0862f1ae60b0412689cb0afa2e440d68e8701a6272c12682c1093a1d046ab84f9208e3dbc7b6827e829b395c003862f1ae63f1472b80070c5e03946b986090a1a05320fec62f0e2a1c5c38c87670eca07f47cf85290b3a118c221848e829b05344da899112e639244d7414d849a1d0c7da901d01fe405c3e1814d12d61ea419f8d5b1545053680e8fb5202e03fc16087431f9e1f0c0a6893f0f4e1ea4715845b069a1ba20a6c3cb029a2e844a2414d87961f0c5b8814d017a39244bd84e1009625ea0a6c24d05821d0c743814d17222f9c4ac4fcf849a1934327856712f626240d58fcf07961384609cc131d0d405e07f898b135232144b6414d829a287a72bc0071ae6395a809c2511721395e2db80e50e860b041268bf30532129425185dd052606ac425c02f143d15f63a082c11cad046e172811b16aa15f46f7822b1095403e2818a72a017243c5b08950a0072d9c4af4fff8d7a))) (q (q (ReplayFast.packedGroup 6 0x37ba68cc5030c5e34626fec951130625f43c183450d161ec2699c60d139d2d062a3879b04be1e5c104833302723ed4331878716822d4c6fe899112a634cc6954dfd910a253c4b98a551a552d4e2818ca0968325444c180d11a55046e003856d0ad615bc2aa825f02362bc45a0898f110a0b544b84509818a18c42844b4184be15bc2b5856d0aaa046c5788f9b1f6a2d046fe877d048e2d4c719c9910f86262a5a0c77d04be15bc2b5856d0aaa046c5788f9b1f6a37f45a08def9f6a37ba6fecda102351426281848d006e3a42062c187059e141c2848ad9020604040628e4b017208e41ac8dfc9bdf091c5a94af19306260457887c31b4225f2578cf9b1f6a36847ec411b84be3e6c7da8b69023626444a98af1131d046e7da811b1ffa38cc4af89bb0f060d1444287b112e21a0c81d848d1bdd38ce12382ff110a38cc72c87c51746253a72ccba312e538ce6c9862b0f8a253c718c5031a31364e4b08b811209046e1238fb504be046c17f88851cb23e8c3268d9315ba35844b08b811746241256ec631091a2b726f2c21f0df1364e4a78de112e52da64a8898313022bc63e28de0951b26ec66887a693b72a344a347ed970223ea1afc35f1bc9142616785091c611f9e1af8b4a880f002400684068fab0024006800b106515f6442896c8a83254c5c088f6880f002c43a43058d0a25ea132c2f71701046e4af8de11375028e2be898e803718ac2038e3316d1001e286800701ca268c00d80a30b56389408d826515da20f2134c4691c45099607280071f96268c00d80a3023625fc396825f15da401a08dc5ab135625242868e25136e0bfc123897f04be046c3b98c1482372404605891a8147006c07289491d82046c578401b81ca268c00d8547014616ac13240a38036151c0728949048e26344bf84930e5a3f2c051826593b626aa051cd931291006e07289a3000e3b5c2d485ab1356006c76e8eff2131006e07289a31dae16bc2d68949136e1df44ae897f0e5a028c4d88301010226dc3be801b0a7e2e9a00dc2f7048e228c46f88650035028e07289a31dae16ac4d585af0b5a16a44db894912ba0bdc123897f0e5a228c46f8865000e3bfc05189b91cce14fc2a0801a814703944a4897f048e1cb4182891a80371cb43f187e70faa1fb4051826504d20aa400d4eff8cc21a9c3de86ef0c863d1c246905c9daf03944a48ec1936e1df4123898d12fe124c3968fcb0e250c0e180830291831d2c4604d43826a350a6f7c6611d811de63e887788bdf0db42f74d8f8c5a3b5a6bac7cb1bb9155e07b8556990b1c9c6ba46e98da21ba25a8c74d16a12eb63a38dee95ef0c746424ab3956630e4798432d865a2bda111c6b70e7a1edc2b685bd0aee1ee40b58a751b1e2eb4111864b2002112476a42618e5a0982181c77d0605298608f8a609df71ce45464ecd8e5a2d5a762c7a321d1350e0c28d4299bb3e6c87b4c3399ba30ca760c5b72225349e3a48d26964b0abc5924ea38e923bfa6b1c0f71ac5297639c8a5c80731e8c01c4cd58b2a335274bc2bd1d811d8607b87608ef31de47894e8d86a6438a204c24f081139ee07b912c9ccf1f1452745ef8d8617ba72dc74f1ed1395e3e28b20810b097c04249c181ee27025bec0f716f92e063968b809c6b15bc7e4415982b23bb270ac73b1f4d01fe395807e9baf014c8124db581ee40b26c0c4a31f5133b612b91528bf317e46764d7f8b563daa660c749198135d62798e969ae71d247a74ad5857e2b526a7c7291d45350639c8d74958303dc5604b8981ee2e2262ec71f18b91ba62f086e899f31d348a149ef8e3627ba674c67b02590bee07b82fa93a31d2c4e84b518b822d42663c5b51d89051e3a3814698b315cc62c4c1781ee305a647c7451d9932161268e8c98ff06f46744b7f81ee2dfa629c5c5191d1f5e07b87d6943303dc50c475f81ee1d7a3aec0f70eb9282607b8a08986b16ec7fc4bdd8ada2f72574c2bd15d112a63a884a897cf1e8c7dd4bc18ae63d925c8c2511ec52b1e3a28e6693bb1e8c80444cd899a396a3fdc3a31c69010e10480428f3b01dc03c837c8d1b19a46bf42a38d1a272207ac3b316c5039600380e50f3a1fec6a7854701ea2d343cb82a3187a277438b813302721dac29785a30a0610b424749e98b6e19a42eb8c530bb117964c889a7135e26d4724897289fb1d0c27e84d70bca134a3fdc0e503fb151c07a8b4d0f2e082408d8c3d03fa0cca3cec0e50ff60394563879d0a8e2d343cb8c3d150204e409985a3090e20b2203cb4d0ce62da43cb85b913d208141008c25080e1be22b3c93f0ace24825b4c54b0ce62b0a072c007148e0392572c9bb20a241aa55ec60f0bd5294e52986150c1a2462529c96d0c1e243246ac1ab1cf51b7622885d681cb0394003826a87e72f842db8661182a1b742eb8503091a33e47bf42678d2a2fea072c007175603944af894b126a0bdc1238981000e360c48e8c0b120503960038bab000e3e6c1f98267199e3ff46c18c3501ca23bc49e893912420aac18488d50b6e098605484e514a62f9c13048d5928e31fc4a240e584ce3ed41f98ffd01ca248c77d896081cb3e6c1338fb5000e360c61a83f31ffa039455e88d512592af62db8d831df62a9e4c18aa7120903967da8f9b1ffa039417348d59262447449b42e79ffa440a133c3f3000e1cf47f487b70ed6) (ReplayFast.packedGroup 6 0x95439085b9170a20aa174c08307f60ba47d985551ffa43b22a5c43318b62e621fdc54b0f350ba62db80830ade15ac12a90351ba22114291870c840f0b2c73a40838e86020a075c2070bae112402a408381060d441fd808306a2020c17486c501d517967ed89cf12c503ae4f88255058a146c0758af114b2128c03381951f09118e3e18cac85d328ec041c74305d20cfc28b80831f663ff47da828f0bc90ba617483fb9f3e27d41fd851a85d3020c41782e90a2e3ff44f8833f1066128c1f3871f0e361b147d98fb501d2118c08b85271112120c1e08055040e1824147910688c727c428b852f20ba118c20f8681009e075c0d482f11bce336c6f7468180aa1a042ee85a3032204e4178483389463cd441a8bf510ad0ba641780830d8a3cc4075c4a307ce1c7c4f880eb022e149c17488331112120c02a83c103ae06a417582091cdd20ce38f90d521de0b1c43142e98946409c17440eb8e3e27c42978c5b05e6455c0ee819500162274578846301ae03ac2d1482f81062e1429681170a5227c4798882b0852108c24785a30312141c2ce482b906a20cc00a882b10f2215c1e585c98c1a299228dcb8504aa40d42dc85c8810716dc04185491f3e354c28d90c303b642f45c2842d0a3e10bc76c89f500d21b32041c5b713e2277c041882f022e149c6a9914e905f020c4ef89f10b6e3cc428b852f085a1c32011c02306f11c3638f8ffd1e720cfc07483631096005443a886b10e2215c6d1849b1b5a0b1c184870d097a302c4174f3981e20ba601790ee8107277c4f885b71f6214b479c8b8515560ba43368082840f176c10385d69e63145c41d4f13848204744fa80f100cd0906036806f048120ee08e806d04aa0d9444e82f318b627d417680c91f3e29ec86d8067107606540e188cd1733014419e45178a8e2d3428b8b9906463c5c22789fb0b46167488a850703113bfe114864a81a303444bc40f384ba047c004809b19ea04f407947e590ba226c46b87e49daf00cc01784dc9bb71d0406682c71bb6369a760c37122152e162dd8b8499eb33d41784e818df21bbc10f823c9cbf03547254dcb84b6372a72cc2f7216538de50f8a7514a1294e52989a1122a186c4b44dfd8a663a0429640e1806a03826f7c209067931be1028c6e9bb729d41504da3805e00c41504d93885a409c2984a3b8b6e1d0c1a88255058a21146e88a59053a00bc6358a3b062e354a0ecc60f03b135861b280cf14a1212e3a18dd1108a00c44254d338cea313a683c051009e1a02603c5b7049e06ac6d14bd9809e06b45074b758b5634ca5b4c24f1cfa39fc13f81ad016601525a9c8311af92d1e5d48e4b180d2d0662d81e695e31d0c12a829c95bb18ac08d4aa78b0627761b587ba93b72d342a5c54b1e2d145e3cb85170f3109062178240913b1d0c12a8e1f054921162e18b74907710bc0f180668eeb140c31787748a830b2c3a18d99049a3e8414e85931076442a1f9c15301ca15b47da8555126e1e0c57a893507e624c46c68f8e87e736840a9c0e50ada3ed42aa83f31286248449c894d02a6252c4ee87c50afa276a1f9c3f302a61504072856d1f6a15542be8ffd1ac115f63158baa8a8303942b685550e860b0480c8503113914263be878313750fce072856d1f6a248c072856d126e0d143c1855507e624d42a387b1126e2d1c45e8d8c87e7248c3e28bd8823716dc6ed40a397b224da00dc2390cc21aac3784007800e155412f856f0ad615b47da811b0e16028c4a1894d1dc616ac4a28a371296006c5a0862b07e5006e4a28a371296253412f893900361f144ed401b8036142455340a38dfe15b47da85550a822bd405189a7134a36843d9812881472bd437f825f15e2211416a8da101462a243e1857d1c652a267da8128908b097c57a8af11322346456e45418ada3ed42b5855504be21142a38b4d0f2e0bd41048c3d066604e400d85411342269c4ab87cb1ac1150637f870b1f6a16ac5448b6916a6123c2d385070a8219a44d489590f963bea5a9ca8916a619a44d4906912b12da63348fda951319a44d748458e1615b47da8555108a269c4ab89a522322a22422c5550ada3ed4385825f0b5621145538ffd1ac22da44c88add910a25ca553caa70c5630544d6907715122562553c9af0c563052422c5550ada3ed42d4856b0ade21147fe8d611ffa26444dd862f17462a9a422c5ab0dfe16a412f884515ba193433089ad1cae256256ec631091a2b7437c85d9001607fc0d748459ebe26bc284c66115b9046e003856d1f6a15ac2b785550236250c4d38509108a2bd44d2484592f23ed44a1824704be0bfc42280c511f6302c48a484592860bfc39689a70f06234c42c889713421ecc0108e5f20ce01fc18787ab08821a44688450992ae37843e587c51342006c4d2411b800e15b47da856b0ade155408d893f129a3b8c4228af5127a1cb47718fd7127e2774284893b079613847a182450e860b141ac8d068a1327744a5825f0a122d0671b8946908b253449e825f127221142a387970f3608241998139168225345a989470f961a2c3d386690f0d21164228b41910a24ea422c93912961f144ee89db1272252c4228adc8237001c2b6856b0aaa046c57a85470f2e1e6c10482f5048e3ed412f8c3d066604e45a08dfd1a32123c2d385070a8237bc3c18d928a83091c2a04def8e5a)) (q (ReplayFast.packedGroup 6 0x70e1539048809b2abc2b6804d093a1d1c5458b551eda21841b38bfc809b01340e189db0dca15b420749db809a2abc2c18d7c83872abc02681c30e92160c5a9901c838715b43a28581165e1eda026c56d0386276c0268df2905b15b47ee87bb0a8e2f742378fbf05be2d320e1c1c30a8e2abc2b68581154e00245a68e290a5e27ec41641c38ada3f743dd854702c63fec4fd81c2954f16047ee8aaf154e2d1a80ec9b3134a182c7085019856e2b02557c56d155d405e2b68bdd1fba08ac3dd500b951608ac5aa50099316305c801c61312313ffe27190489fbb1c5c2b68fdc9f5f25f44ad87d711fd2fa62da8be89cc72c844a44c238c261d7a2c1c7490b06308a6fec6b5138d17e61d483e2824300246fe8e630012048421941478bf2051a33bc6770de53dbe2da861f0bf93db624e816702c63db44f5486180122182181c42d0e2a1c5c7d7864b1ede003c0f2420b8602082c1814c058e8a30127fcc2f517793f5e1b78f349f8f1d2453c8fc70f753f3e0d58a3a9f931d244be87bb13ee3f1e1b784069f773c144c34d1d83f2079a583c36f1fee2c1c81b43418682347279ac24d01923cd2025c02b004e012c4474fb7982e223a7d4c6170c322432763c5b51d8d3c8e2da8f229f4f18842da883a9f472df44b449c78e92271a7c7c3c31a413e3600289809f0b3c4c4b48617134136de4ba897d12c636dc4bc4f6d9eda14ca7bec74906da06dc12b82a49edf01bc2168e629edb11ac1d48dfc82430144211806702413dae0d58e6e9ed326cc49882ff128d3d9615390609ec700dc20a4f4f8b7e17040344f4789be412279cc21917752a760d68d4c83e307c454e85d6968f1d245a34f35857e0a7a798cf7d12ad3c4e305861112d93b6630890609daf16ec0d485d89ce7293402a879f040a176272bc74913f1387e679875c9bbf16fc2e080669b5f26cc801891c94f71d142df8a7a9b030f4c2084d0d87522bfa66dc3e30bf9332e3568a0099630db47904c1585ee0dda600cddf00cd2fae15488ea93f3095c4fc47798e561de25f2c685109d2e6633685d896db2e9484591108b03160453c4b4187c620ea584ca0d1a5a06bc02983c0960b24ec4a3861b12112bc641783a910752aa63948e5690f31aec3254031806600c403488790c0216f436544fd89fa020a54bc3691e4129ee36083dd0bf9020e00385b50105199e036806704ba29822c8cb090015148e0fb81e684831f0c5af40838482001c39f85230c4a18a40418b090ade002a041c0070a4609042b7873f0c4a18a44fa859110f2002450380828b231cfc3128629001a1ac452085910ded18a623884750bf9148e3338241000e1cfc81a871f094612742918a7b0c5201b40b582f301e206543658dae8c531cfc00581dd05e627d4115862907c62f9253dd035000e1cfc3108a3a94c32d041794a41843e086c2ff45918b221daa503c221044a17fa333c241000e1cfc58290350376409a120c0070b6a001c3108667000e090439f81bb10552116422897c8ccf0904813903487e742145b14241800e1cfc120862507e6199c0098b09001604746fe849d0ed6140c1f18b4e8ccf001c39f82410c4a28ec60044c58b2e1daa1f9c6250e7e1a9455482d91faa0fcc24e8a0685b3076c33386448483001c12082d90026131424e86210e7e215c503c76b0a060f8a262ca4105b30904003873f05b2095450380068483001c12080e90989212e1fb859e898b3c4c4254241800e1884003873f14763f5412089f50cda1312120c0070e7e28ec1208cb100cd29560288cca9483096c7e3800685b3128c25282d89477128c252887893eb20ec53a8a030bfd227667a8a60911308ac3654879806200cc3014871844a1b2a430c00d00163b5a262c9f51e2621b4006800b0066131242bc6030bfa08a4365484b94ae1aec00544c5898a22b2422c68712f520ee3018d350bf920ce1e983bb10c11c362da83e30e1a2832417c46f08d617f2415c5ff08e6180a3acc3bf1e2d1c36778860281cb0b345094007800e15b407284fd86ce3fa2174c4650b4903ce52a8968800f001c2b480e5093a15a43a08b8509fa12743a08569177e13e452040c584320baa003cd19000d020e12e8a96800f1d4400380f30106093c18982cb04fe0d4418989d9072e061c045408381e60d4404180f30e1a01c403680c50e860b141748a5913ea035a386c0f30e8609541628d3d14b20a744318e1e8a971c6438a81e116c9146e152851990c60bca28ac23d03ee080417543f39f3e29ea0a9c0131a5903ce041862b1cd61d0c69e8bab0ed61db460a84df02a615542b5856f0b160e9c1b185150a360fcc5f580f28a2b13346c043f384aa1d0c81a851b0b72047c2a58e72874f02ec2034153810634f43158e6b1076054c03884871f1611bc3ac85450a923e7c54a86f903fe309450783a70781054e0418e6b107618ac5d58c151a7a054c1b180e9001a002441a8f5f17721f5425e86151f6e3e020a9c74313ea146c06b8d8081773e043ea8b6d1771020e3a88083000f001c07281530ad615bc2a083f31241020e041856b0ade0ba405d4235846a334a174cd9906a20b142c9839b15e2086c88540bb85d23e7c04185490a3214542c580ba87f716dc0ed8d530c9102ee3a182551a1a29cc3b78aab18b602ec146809b07f51a064b687cb129d0ba63a182e887f7) (ReplayFast.packedGroup 6 0x5e1d38f81002e3d7c39c80311762002c004800d005a00547258ba90e86126c5b8881f04aa0a9419f801d0f521ebc40887770aaa145c4354017801a002c0048827074e3e040268d03093200c45d8800b0012003401680150fea005c7258ba90eca2ee439d8b47143e207c6d68789048e0aa468c8d3d0faa38bc01a8bc108f636ac3894109821205c41a1855b0182055a23dc2a905ee183c11986ff0b5a178c23d814f0366156c387447b88f61b6a5e0c60f16f11d96006800b001200cc39e8fa680633664005800d001200cc018876518223d7c7d38bc0982300c43b48e4b17521eb2018ce4b1752284c016800d001600247af8bc10e7e00c25e0c3a71f02002c0068009005a00545dc80071a06286e3c08f06874f13e41d34a13858a1eb61ae829a874f002c00680090066392c26a8573074e36645d843a7801a1d04004800b187e12746818f5f0f0200b400a849b0066392c26a85550f961eb4877402d9b4200b47c08743185500b6005800d001221d450980331c4e12cc7af80071a061564005800d00120a4c019802d074e140c5e04a139c962ea450f8dad1762284c717800d0016002478c8c1104ca207a509c2c71426003400580090e86368c12a8ec08527386426f800b001a00240168e4b10ea286c7c084e51c5e340471b82929a03002c004800d1c3221d450d8f8109ca0b1c7174bc18c62340250dce190e82003426f80090016286c3b7876b21462f0474b87d50c6200543e58eac9d2f002400584df001a38643a08c3f0e3e3a5a50dce190e82286c61584429d5b0b145d84a1b801a137c004800b1c321d0461f871f14361f5474bc4ef1bb638ba50dc00d09be00240058e190e8230fc24e8d0321462f043c0849b0aaa392c5d48a1b1d5a2ee270cc4df001a002c00480c301ee3a5c00a8e190e2e3fa4851849d0aaa340c5e087c709363d4270cce1901853fa6061800b20fd386626f800b001a00240198e4b218e386274bc0c3001600340048e9710ea13b431687d49d2f030c005800d00123a5c3ea84ed10e93a5e26f800b001a0024019802d1a0133c6391800d001600248248cf11fe2003400580091d2e2ee430988269d2f00340058009104e00340048b7f1b5a1d3474b4ef3809e076c7794ec38cda3b0a7efc00b001a00243e0886b0f920cb45d84fdd89ee0f6426a4fd7926a1f344984fd5889611442d140c78196031c2c8802e9f7f1d2c268816910752e6e3a08b9a99d73a440378ceb1f7316742d28f73827606227b6c473082d2a6e3a18a9a9ea709347f343a3808605042e185dd08a20e8c02a81fb0c913d463c087a69e0f156477d4cdb9a1a377c4178cda9bbf17046ef8f4f00d63c1a79ec71b094628ec0dd8d169e0b15646904d779aee013462a4ee387c63d2c0388ee298ab315458389749dff24e43e2894a9dc71abc7c54c55960e3152759c95f0a722542731c98f0f8a254a71dc625175529065208afc9c4f1cfc7b786af1f4d37fe312873f145105e60648179016603e2546cee9151937ce62d8e3b05d937263bf8781132919c63cd86711871332e0668fde994f06b402a4c9f831e345a627c5711ea530ce3cc8797064230e2602c2f51ca52ff61fc83c097bb20bc2194b2d97963bfa58fc3d307761052240c055149a313a1d8c71d0e3e0ec21dcc3b9001a0f3c2404b07892a124c4c244818902105255acc1713152abe2da86230bad29b623484750b49218624a899c906b1e643cb854f000520c639f8b2c880b1cfc2da862110563c8a1fec4050e3a0ff469645838a722dca2c0c941004224aa0cbc1970e321c7c38e882b0bfe1aec31c8dc9001515b67dc8b1e8a9b16d464f416392a6138c4a8404d8ada013400384fd0e7a088c7f481fd199635cc2c087b702c62cbc71387d1160d101e4a589470fa224e20b1c04d0e7a15b43db80070b0235cc66584fd044607f47f48583165e389c5838fc7106a3b8c3278729164101362b6804d080e1d240b1856d009a1edc3dd86bf1569058e026856d02c6101e03886bd10620c0c3db4163809a058c2b687491dc2160c3db86a70885058e2b6804d180a058c2a69105080e21824f5c1ad0bb121867708e2682c715b424e87471516402c430816702c627aa203c7d30ada30147708583080e2ee24f5ca6d13d614cc27b88c48a9b15b47598fdd202e1eec55784430a9a38845d8454d8ada2f742a68fdd202e1adc3dd8aaf1b5a3c145dc4aaf8a8e2f746538ffa906310b435e856d1416409c7ea8533153e37fa221c00d0885101e203856d10621d244e182ad05722abc7c089291fae23da557c60b182d101e2b688310e92101c1b789c3055a0ae44938f3511e920c635f8f72905b00144c5404d8ada01344168f3d136120b602689ab10621b4441689b70c9e44142b68aed1e1e257484f8e62905b16042b6882d1be520c60268aaf0b06030a026c56d15da0132090d0030ebd01365fe856d0242013480287490f6e20c484f8f510a6a30ca7a8c46908de01bc2b68fbf1ea2168a090caaf0ada048424e874715163db44304121955e04847134f2d8ebe38a6309890a9c4f15b45768583176104860268bfd155e15b43e787490b06101c0068ba91c96002c7c081210e3e0a84153800497fb15b47874b53800a3cb241ac00d0012002c41a4aa792160aec47849db88fa1b4a372c6591c4d103e4bd84e31311)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec666408f93f609bc047862f0a062a6c7cd444b8c5e214a137c9fb1f36057c166826f1a2e0d7e653827c84df141c1668794811f27ec7cd824d0e8627ec7cd890f04de25f447a89630b6e260404784fd228e25dc1af89830f86112c0cf81ab1c9e25d450d8f0712f1112e4fd84a71f350d7e4fd8f9b06be254422584a7858209f2225c8f5121e088e30d819f11b1023e4fd8f9b0b6e319c4c1804d04461c841608bab14e62c6c13f85d109f206b4047844b094d319e137897d12c627ec487861b11ea057c6cb819f18ce35841e04d979f36365c783c62114fa28ac4a84d978c3625e43458f1912ea355c46c895098cf27ec4c087c31f36243c2db827d0bba176c165864d0c4225446338b669ac316dc2a1426f93f63e6c0af8add0c5633341e087430eda0e941378aaa9a3f1d0472791469a2f0b3426d4ccd8b6e198468f4a1f8d06273a4fdc15f0dfb16dc3348a2f0f2e050402a82050746379a337ca1b12f9057e0af86fd0a2f19bc3cb89fb08a2145a37ecd1702bd112e00983af1dc9057e33585b702be0efc31785d682bf35847cd85b70cd61d0c50f8ccd0c5625f42ee844b08a20ef4222896300a21bf44c180e506be43e4321815f1b2e1af42d18d298af2002237ec979121e18544c08f9b0df61bf434587c31e3225d427c91410f523e6c19f82c11a51287e7cd81ab0b6e19ac6b08f070d0620dc321842500ce094c3908095143d3c6637f89ce9e0f3e6c0d58d6112f216dc335890f12c6185437f8f19084a019c1298f070e413c660d589790b6e243c30a86ff1896451c783ce4f139e25d26b0c5bd1e0e3e6c33586210bae176422283bd0356019c6498c4b21f21ae46b080089e0f188424d4d178cde20d212ec25d00cd1fee37786f1090e1fec79c864682a720ac3018d172082054a355c013001e3bc42f985d88d531aa435580088cbb003c5a7865d08e61b2a760ce4f0a99056e0ae815b05493ab600e898a9d43093c1784e978e363956322846f0c91393e250849f00cd392e1b18e4e9c8301bc03883708b0f161c0044acd85da2b3409a805493e3277c4f88066951b0c2472949e1951a2692053c743049a0b04743806d02ce06fc46640a18b6a2be42ec84531cf10196394849509de2fb42558065014e02844f04a3f894628fa69bc1e31a6d0d2e350834b140938de38b8e0e9c5f0e0c7c34e27936e26e44ae8e67129138662df83df1bdb432c2b88db39f263efc86544a98952263448084e912dd368e0ad859e9b130b5c6d181491b66127c2508d8900cd376647f84f112f911e623c86da9b67052416b874b1b46137c26c90cb02d236b62da86231b5718a441d4d258e3e34926d1c2d707b205260a4890112fe13bc4b745cd8b7a01c435c85cc977316f42248ed5177135f639f8a2a9a9b35344bf906f0a5625d26a6cd4d20de13b429589649a9b25bc270852b1319340e4d9899717da25f2680c6b90d760022678c355001130fe4c18c1f96fa25ca035c7311b2a01ac53a4c118bfe20ac3654c0f894a128c033406b82d6307a034c6871361019e033806b00d200225e0c4a91fe12ee631c85fc976326445d4c00513052d1e4828ce513052c0e78e835507312a46271875e947313b43af4a138a0e28724f3c97f0a72266243ac6b10d5e0022435c5a30b42123428548278ab2266a40fca3d072d20461eb8cde8feb1ce425b8f03210a258a3eac9b71d4226e23d7c1f7047d1eb615f8da68ecb1c8c830470f8c3a4182371c0090ae23ee2338cf730b39179e275875e842f1e9c10b87aa86bf1cf4797835f0bc700242bb8dec8ab702a45f644c5986629342a883230f3512f62ac8c0e893716dc334847b8f2e175c221c45115850e9e1b78008860b156444240c38dc61312019c30512f900b6160827e802f093c18f87990f3628bc526867f026a10340d58408802b345c1d5860280130024005800d002e030c0168f5f093600cc00a834317621f4c23d4343801600340048293065a21aa149c00d0012002c0198015002e030c1498342806700b47af800b001a002401983a717721d143568f6e805b005c0618fdf002e030c149802d097a005c0618293001a002c004844317622a445bf8dac888712f400b80c3056e11ea1d3c017018612f41d38bb1056e184c149844314723d7a1d3c4bd002e030c3098293001a002c00483a70ab621ac5488dad05621d7a2adc3a708863d7c25e80170186184c14982498f823fc20d9c7110492092c3ee81b30fe61a842f3449b897a005c0618e4b17520adc24d8bb0888712f400b80c30c260a4c006800b0012110c50488748a2f19a42db8dd8888712f400b80c30c260a4c7258ba908862ec41d3875f09370a9c3d64443897a005c061829306e60adc2218a191b59110e5d880170186003400580090f9e1f4c4358ab30885055e0ab8c3288f7002c0068009002e030c1498e550eb90e9e00b80c3001a002c00487230e4e21ac5488dac86871f3467840bb8f8e2752016ccf11af9005e005800d001200b400a801706863d7c3e58bb100620e9c7c082931b3221d400385031b6602ea1a1ce4b1752284c006800b0012013400b802d002a2ec43e8886b160634f45a38e2f1a321f541a186690b6e1e5c6258ee5160235321a1c3a71f02013468184990e7a00c45dc802d0d923904738415793ce19c2018c00b001a0024019873f1f4d) (q (ReplayFast.packedGroup 6 0x2d2c6c5c8530f75351e3c28d469ac30d841cc40cf929a091c49b402f819e00ba6aecf33128a1e244ca486190c2260a6a3c0330e2534ce31586731a66351c38a876d0f2e1e640a08201071601542268e809a8f19cc315847a8887110c3cb4d338ce618ac37c8d330e2a1dac2cb87969a6719cc31586f9161a2b0a68bcef900a204ec7574acd8c5a34ca550c24d06ba1d2414e8aa110a63c940df818f16352a861ae82391ada34a41ca859502722a5478a481f9bfa150a1c9c203187107de22a8043159902e648382b319e60a9c68b80b8818b09541c980c503ee0baa062c255018a08fa05cc8eb030e241c39380f70172207c1cd8397045e03dc393881f040208fc5718f411542247c3a487b8954303dc393881f123204a44848255063233e414e891d122a152c305868b1fc2245a40fc35d06a2247c0948908817323ac0c380b911a2207c48748d19aba30e240fc8eb030e02e429a8907123a207c1cb8351163a242240fc91d11d6061c69488d10012121c05c80f70086207c19f835d0702247c37a86831959207e17a891d11d6061c40f839a91a323ac05c818706b6351c1cb839b123a0bd440fc2011f3e3bd205cc1871a52241c40f88d100120d6c064839707360a6c1008aa10a0a2b6407c813d067602e479f800f0e9a06fa550c18719423d52468c91d030e1c9c2438b9b0b4e168c48684df09f615ac2bb891111a2243c489891f0a7203dc2558f0507de282240fc1871a521c9c07b8d470012121c2d385a309be15ac2bb84751226247c3c08aa1103e19e47778eb4954315545504d17920e0acc4758cf3054e345c48f87c1065a24726aec32b1d71351e0c3835b103e153c33c87969a5308e47a44d17830e0d7468b839a8a871d245768f2f0a85345e3a4835d15da3cbc3dc857719d7087c0044b9b830e14142d347fb9232242448b868714cd1cb64b6896b219a390a380c5bd1d251bf63118856894f0ca43d0403380661c9439684a712660cc488246fb84660ad41bb45438aee0022253c5430f2a00cc39687fb126e150c019872d0ff63e6c25386d10df6131427c8a31124236345338d991245150e019872d0ff63e6c25386d10a2e1bf439e85430aaa28043dd87010c4218bc7f9470180661cb439e84a70da21dac2818ebf0d823fca2a1c7fb00661cb437e873d125234f447684e50e022e6c3b6876b0a0635c449685b502a606ec1448b090a8634b25cdc0330e5a1fec4948d3d11da13943808cea8dfb1fec7cd8517098a00cc3968929126e1bf4019872d0ff61c044948d3d11da139425386d11b162e6c675c6210c5e39b25cdc0330e5a1fec49b8f9b098a248425386fb04d6299c49146fd8aaa15640fe892a8a2f145c37e47fba01e1fea579c3c315e51fee3fd8baa96f313e460447fb866200cc3948971173633ac6ab874100661ca4198891d0c12257c019872912060ad401a84a711b22de40cf81b10ff533ae01983310e5225c45cd890309de18844d287010df6263c1e58743058232c6126901318252e6e0198729066218844d289711736263c27083cb00661ca4003899b0df63c14072915897d30f7c5f44c5f802616ec62f4c25877a0152579c6831a29299e3e58b70894f00cc394872d094e24c419889b2894f299c01987290e4a129c4db4a6780661c943968ab31266299c6128d5d0e2a363a533c0330e4a1cb44998cb11a0a299c01b862b15e612342818cea996300cc39687251266309631586730f2e1e646588a3d0656114461285d70b7606ba658c6730f3239ac3398797028218ac61e8333158608142dc8b011849319e0ff823c81133dc400880891fa643825eac5b517a92e5e11e86f284a70944129806686630cc44fd4a2d816628b254dcc391d021e842458002945b0afc13f40338066351c5cb8a2d06630cbc1988c39149a1e5a516c0331a8e27ee3cc879b0cfe30e2058c0b100cd030e33f89ea811f0fdc6e9403392fe00cc047897d018638ec7cd40c392fe00cc047897d0b6a189433985d90bae341439f8a291c76054c0dd8b09035e0e8410281ff1ede1e8406186f8811f00cc047898319623f1c429c5771a5120d65e88b848ff70b0482f42cd859a141c516408f8ff625443e5897f011e25ec34380330df62dc45af893d09fa25dc2ac826f12e91fee4bf881d006509be3108a46806725fc0198979121e09bc4be860f011e25ec3fd8d98806725fc019879510a5174669e874305822eac41a85d11635214e487897904de25f4307808f12f634646db47958e862a2c27c857306de1dbc3db828d14061352019c26f12fa25444c187cb121e08cc4bc860f011e25ec01987950ff7140c27c8db68f2b09bc539892712fa25444878d75098a24f2019c979121e09bc4be860f011e00cc4bd8fe1130109be41184f9000e25dc26f897512f2140c4b18701079612f44c1873d04dd129e2be8f9a84df1b447078dfd001215e47e4415f943625d2047cd1912c6057c4fd8f9b011e3cec487826f0c4238ec12682c10142067c4be895114fa360c47a426f93f63e6c12687430b6e09bc3908d1913f63e6c0af8b8b1c9e06ac73782c11cf109be68c8963121e25e430a80070e8627ec7cd85b7058209bc8558bd11d0e029c04a80e501ad09be4ba800712f234644b189fb1f36057c0478f3b12a239f449e898113061f141a28f191dfa1a0c3308add0c56) (ReplayFast.packedGroup 6 0x49c0dc80191c5a305c6d241b9806625d44a9892913aa3d4c85341a591be219402689b90ac615843f7820a832f00cc018804d001619a4330883d04ba04bc336866b0c9a065c4d989b11342251c3c78b211ed206944ad4115822a019a0d2c97d009a26d4019875d000a21f426f8dd913163c4c7f3856918b9065e0198197009a002c33480311346198441e819b958224520cbc0330cd219840268031107a065c4e1897e832f00cc018804d0cd2198441e825d032e1984334804d006200cc41e819b0cc219a4026825d025e00c40059021107a1a2c3d48031009a1934330866904ba04bc01981b91aa620f42db89c303490c0e46a80b104fd069646f8865114600cc09386e5060200846888933034a36444c641b9907a270c4db419b938626e20cbc9c3129104be2848ccf129504463368f9f1aa619ac330849d0ad23ec4296812f1d95002e0888197085a18e40cd800b093a1d2c6e6400b801606e4009874d1e45066e0cb8639085a0444009866d1f3e354c33586610b6e05ec2b78ed30e2e1274791818f0336283457c85fd03bf0fdc1fc859e8337188c82a41978066044400786690cc20134018883d0cda3e7c12e85b70a56407c0cb81df0c962eec5e5819b080a01bc2b5852f06063fd42ff82790c12401c6a68ff0880b004c005911b1e45077e08886b91c6a002a0cbc1df10f104463348661009a00c441e866d1f3e09742db80330222019c25189df085e45244198569165a1aec6a6901f16521d342ff8eef200d04462db874d1ba100c63368f9f1aa616dc0188011094a04542968fb10ad215bc003873f0c4234145a040318cda3e7c2db803100ce277c2179149000e1cfc3108a0710f100c6202866d1f3e09746a985b70222001c39f8621032e1c8429380310d723cdc41544058cda3e7c6a985b711ba1c5c24e80070c4227c4297842d0c72336c5ef8d15080a140c0c7800b15f205ec42549f18ade15ac290803180623ca443c48dd8cda3e7c298852d1f623b4c31c85690012001c202c0130372101212ec25d1aa6045c3368f9f0ade15ac00488dd085e096c72548dd913a406c298489d81e22374505425d9aa6045c12e80f11a6e050429780e9885a03a212ecd53022e28fc12d866d13e209740338043027e129444e425d93e2409c2168533026a047c02a841d00cd096e12d825c969b0eec6c04af5830e14142cf4ae980121ae45734ac989ee313a22ac455064a1d247a0829c88ab1d2414e839504363d8413e420388aa0e5c1ca813b040601520ccc7150e3a0a840cc8e86947702cc574448f8b42169c2bb848e940718245ff46c793661dec773804d132d14065bd836705ca32642bc85771a69134629c897c808f1cfc023406b8e7e0b1c066806b0e3e2b24727406b858e14046b389c507c213440b5806b0e3a376a268c6c709a101ae28089c507c2359c0b58ddb1406095c12c806a8e631cc44da8737134203dc51889b08e6326d439c898b01ee13e44d844d18e62134440448ad82d627d2386c8750c0111262818a1c8107151c04141fd8a0e28c2041c083000e1cfc2da8dd081072bd400388ad08921cfc02680830c4207f45268bf71ce61e7c2ec87211f9e30f20fec0070c4222b439f804d01061c3431481fc8e1b001c2248a3b0026001c310873f0a5634143864a3b8c4222b439f8a3b0a6204cc5a648ad8b7e170403344498f2e34cc003873f009a112431088ad1a1a377c5ee4af187be2bfa456c46f0d963fac0368f4f15e11b262aa8ec486d30da402684fd0f0d0da66ae88ad14da1b2456d836919973c8442943699aba22b453686c906d22b6e1728a791ae60dac0044a6d99ae3afc4d646c99aba22b439e8d3301210da61b48852812309541b38f0f0f7211d420186c91d46089456d82f30646024409148ad9b9226bc3c2899c8ed7132c56c850109420b1c66544cb89f23664265467f8cfe241449b8ce5129919fe3e188ff126233944a344cb8e8228a4315844d0ae215d427c84cb0cfe1daa265c44d0ae215d426684cb0942127c727871b0e8222b446e88088ed73ae47fe84cd093a128424f8e4f0ed603a4877444d89f23ae4727844d148e29b468b80e907c23bf2536c6251c9e13e440484cf01aa2d440c4867194da11a43384d178c4a13e4720818902ba3be23b5c76b17d7345c4788beb11d9345e68b82af0556242a68bc923056a241a3b5c0331e31113627c87410ed6127c78384d501aa3bf4226862b03133be468b8188889b13e43a0876f054e3ae4019849d0e3e11342ce85a1090e1d6c7c3879b05da3ff478ccae5107e3c6479c85391e6623e279cc033130625e439b8fd89e6714e449589cb1281113627c8eb9093a1c7c79981890b4a113433f85529e6714d42a8813b026a05042d282ed090e3c660198ffd227e2b92783c3e508ca01bc7dc4eb99c9e3ae427c857316aa3fdc2398efd8e821354146876e9deb16143598b549d7f1e144cd4eb98ae60b9241fc95111e220fc4914eaf8d7a1afc0044de7821e0bca512cff707c22d4233fcde70cfe293433e8d3318721e6c09c8a250b41379e38d849f0f2e1e642a78c39040a379a749cedf0a2d39be39d87129cdb137c2564c37853e0a7461b800f037d383e2cc88d09bfb153c51e4dd3801203241ad80609b6f13e45394d9780de01b43674d8f9c1e2d2e5a58dfd074d026e04d80669697))) (q (ReplayFast.packedGroup 6 0x141c1e6894b1a66251c1b98517022625142478941129a2c9c4ea43cd91de0f340724407980603921e6c92119c62cfc1d9819f15f1039668c80e4876f291c49f40e5800e250449e844b12720394593894d037234f424788ef1296101c29c862b16f22eac421893e849735fc1e640e5889624e40038941127a039429c894b0662092a072c007128224f443f80e505ea394c198894a81cb21fc12682c10ace251c3a1844b127224ec003894112862cf40cf81ab12123a1c53e88ef01ca03341db894c90ff09d422589391242092c5d3894a8acf1d0c0038941127a34cc315894b0a7228a46c18bab0acd210e5b989208897250c49d8de3127e0f2c49e84e1000e250446e8885129a155457643cd89d20f2c24c873b09760f3406084388497001c4a1824b0a2e2f7a1dbca1b127d092e4a68cef128224245938921127a00cc69989470e86210c45d887f1a7a145c47789450496112c49d424b8b560aa43458737092a13bc01a87a902e60d1c1a48a27076e0ed438987e904963c02513c4ef0152289a5efc32d091d28060c382c30735123e484848f129224e45c389470fa60adc19889210e4e2b023cac4f11381123e49c804d128234cc1988795127e346424c893b17be1e5c3cd8a4d0cfa0bd409c848f0a0e23bc5fb89431ce2155450082e50b4611a46ea4bf7924223bc49e8b810c4216d439e804d048a1c841fb840497bf0cc429a8921127a34f43ca88ef16e624fa13acbad04ea1e1e3c38d5c975b252c097804d146909d613a8b2d129909d6334827519dd2cb63a48b2c9747138c49f446188c208443f74b8d8aea032c7ee4b878e92363a5bdc349188d2d0634983470f511e1e0268786965b06947708d8a964f0dcc77f8edb0f9634cc4a34ae5835a0efc7f34acb806612b43c9898083671c240d94a378e56320a516c72b1b89024602680908113393c04447359f2e2e32396ca530e691a06340872c84171ca410549f180663f624f0ce4f1595277e2768a0886971e0c1a549d58e72217a46ec7391e09236624e8f3c8dcb1ca437246678232199a43cc2511f31212e1268a2c893f127c70c482b8e72328a3d6c2551c951d9e12687ac84b31adc5c34113946e020a05bc257016d019e08980668233046403340d381a6019a056c0ad00cd02be0578066823f047c033408d811a019a04cc09900cd024e0498066816f09640334095812a019a008c011016d048e0088122801f003c09140d7801e035a39ac91511f625a44d088d912ad19c64d98735123912862b9824d0e9e1284338829f01aa3dda338c36f14e9128603884cd202609342508671052e349c0df473591b225c2338c4cd00de404c12684a10e9e396c74344cd849a12843a787ad019a2dbc1b7836d0e6a396c3b381be89431d3c38d871f0942393c24f84cd05420a7c7be8ef11fee1cd43388d250eea31e4415477587aa13fc26a46719c9e1c7c3a784cd05420a7c7fb86710942127c7788e4f0e3638dc3ba483380661d72415ca0d1dea3c7a3bacac91e3e2832338cb950ed5133606a80cd099a130c3a787bb1c9e1d3c1ae8ff70ce21eda35fc7d31385178e0b7859e88ef270c801906082b304443348661136626dc4d2860b02b23bb44af803320c20adc48e41598cd2198408889b70bc605640058d53130200cc4d989a501ee2754278890308ee061427d86bf0b4215544f046bf827e2c9a23bca8b175a11da0acc83d175a0564545467f80661d7a25cc5550971178e334898f0016266c4d28111136e19844d985e30cfe286c2a189ba8cff20f42a1cee10a85178e776901c8a57265c4cd87c31339142612d8aaa822314240dc8111001619b46a9866b0cd219842958ffd1b3234f40c282c509be3fbc17a8f1d0bc61f0c49888ff12fa02a468145e3806624d448e8981120637ac4a5452b806619a40dc81110cda354c33586610c9a14ac4d989a5123a3344572860f0bc636ba295c50900160444326852b1256353c493452b8a1214ac33f800b0c9a27fc3ba82c51a9e255233fc52b174614243a181b9022219ac330864d12fa25e479c890f0d16183c5b08951058a273452c8b9510c514ae28481b9022219b46a9866b0cc21934529852b12fa25e479c890f0d162d844a885e3858a061478e8fee8b0334f447f452b8c9a19843348d53001606e42848a530e863ba4088866b0b6e353c4cb8913132614ac34584b31df616045b08555206a20d44aa840506a2350c4e6452b930a1dac81a85808a1319a400581b91dd204446a9866d0cd6198432689bb126e267439589830a721e3448f893713763ef469e82c5030a24147f782af1e3a19fa252c955092a2542202cb09074a34b21fbcbd11cad0c0606a806083731cf40cb81a59dc20dbc2f141978e7a0b943dc86bf10a50446126874305820a643b64031932e244c47c895514fa259a00cc74d1ba23734033400b806201343348661107a0974336866b0c9a065c00589b31362251c8218919056e0aec4ad8f5311fd002e01981110062013400590210cd2198441e825d025e00644db88a3137225244bf89a3131a3bec71581a480330444018804d001640843348661107a09746a9866d0cd600644bc898709c63d6c7e84019809a20f4097850d0c1600640268983182e264200cc60b1c22182c734864d00661e34345860b1aaa0c04010801908761b4a00cc68b0c16) (q (ReplayFast.packedGroup 6 0x3f944b884c50662039449283f7048e0422172c7d11fc10a8e00081d1009a024439e881914623024304862f07960a8a0ecc64f03b10a8e39d8ba111b60b920e8c091181218bc4b580911812182439e8a1f02190006048873d0ede28c438880010b56245c4ac88fd0582024c49780e502123f6a000c0010e22024451889a511f6255c48a84c506620394496897902130bdc60540018e7a02443b78c090c1228c440c804d0002024c07240018e221bfc1b482a70582422c1a085ab0b5a16bc44d88d710ba26544d489171312256447e892f029e04243ec800110160a8c5b086590cb6041c0e842a38d1e0a8a1a0d08b0dfe261c44b885911a6264c4cf89a1125a23ec4ab8915029e16c42d9864f0fa204245b087d906821a244e443b182ba2a2a086cf571a5e271c00440938e7a0d9c2808f0f0f722a2c1638579012502460868091032f0db41b7885314f20022086c4f9021a141c47b8975032e0394048835d0372254c4c4826517560ec4304898f0c5624444c58cc51f050ec627c8091032e039408689750a0e23dc1ae89530ba209964948c2f04c90436048836d10a61cf41d887b70d0634cc0dc835d032e039401985030a0e137c2e88a5307ee100c08688f3129e346c492410d97d6273c38885ab0b5a226c46b885d11fa245c4978959006a0bdc0a78ce302e62dcc21e810d1649100e0cb80e501220ec42e8835d12ae24b417b8c7a87ef17944bc43b181220db41b7800910a606e41ae8197067e13e4281850709be1cf44fb80e50f4635dc39e804d1f8a294c78d905905f20b943e883b111f61bec48a43b18fa21cec1fb82c1049a404c74380bd09760f2c486896b0c9e2f92172ca531342265c47f889f12da26a448c873b04950b8e29c8c0c832f0d9c048c4f90a0e1cf40cb8091152e1ee417182e50806024e4298577044a095428c8ea2812302440cb87a309f235dc281850709be01340728adb01260ec465184b907ee24b447d82af12290fde7f6873b0a821e2c1b482ff07ee25ac4b188f30c9e14e40548aca87ef1cec2c983cb17420fda2a0c9670b26150225cc4b90b26162c39d83cb0b9e2e844bd45cf9fda2e8467288fc8b271b44529458b925a2b144bc454193263eb44ca44b9924a258c67288f2886b3a9c43f43f792f623f44978fe3122d0ec665183b115b61b442818507119a0b041268a51066e067c0c780a7037e01c411487bd0a821cb21f4c17f072e0e6c192823e80cb14e403243b181221cec2f087a309f235dc28384df119a0b041268a51017a0cdc0c781bf045212e43de409395b61b440cb84f90a06328c7e280911956328c56d819709f2140c2838c9905ca214c2bb858b0b26087c114879b0f2e08241f482e50aaa1b4464c84030d061cec3d18d7709be1cf402688cd176e30f41fb843514a606bc04987691ae20ec46bd8ea287631c742ed83b3076223f45ff88f28763338c738896281271db414e829b0b9e0ec40494cab994603944d28c9905ca214c2c582290f360bd44668c7b925a091c28388fb12f20cb45c0895695b72b6c63d8ca31341320e2aa888498f7065c4d485ab0122140c3d184f91aee137c4b685e1162e15543de868314a6273a56dc0e5032e141c39e8d3315b626b44bd88fd0c561db41538ce5175624ba56dcadb1892141c048804d132631ec2be892c98f734cc4d289790b0623ea56dc0e50122065c1b487a309f235dc2818507009a320c63d82c115b6091c6554ccf91f202a44bb4cab806616ac7374adb8e7621ec45b892b11da2b6c4924c7b8c5631ea641cd330122141c39e804d190618ac3b64c838582241c48e8913121e160c4754adb8c2a092a048c4f90a0e1cf44ba88f701222b6c4c5862b0eda0a9c17180e519ca2eac49442e385c6320a56dc4f9032e25d40488ca3130e262428388f709be1cf43428cab12522b6c6c54cab809a156c4c24091832e13e44c48ca30a0e23dc4ba873d131e34cc1728cc510a6162c56d879b12520bd40488c2f065a2e044a94ca39e42320e42982e495b713e456d857d13152b6e56d86c319312b6e27c898715b60cc44c74adb89f2140c4b281971312193c488860d00da01c45b08953119a150411487bc952f2b6c54b885299031e8c3989128849700d41254c799eda1b3a62ec74f0aea342a627c4730d9d008e1a480228b0f16142c34c47984e214c3db4c0382fe1b9c2458b0296f315e45bc4af18e7232022dfcb510e9a034c14b85bf0c0d18065a8874d15e2034c3a68601037a27825dac7c117692db63788cb50d9d052e43a814b16d92fde1628a5896f30d847924b6d90ea0a4c11c86f0967f15d400440c787be0f843a580c6964f141465041518ac60542582c1871a512afe1ac835b0011171e12685c6944f1d3c7d08766938b1d0c1e649459e760e5c1ca818511bb08ec02a487f90a61ef2421c84302c2003a421d12502c2048a34fc7151a1d15b60bf8d608acf3af478a88528a2f34e414e448f89f62712225c69f07910ede2af83490f55006600580190ada1762166c94b16da248200cc5bd00310396072893c82cf059c06b41cb831e06ba072c0e51a0a072c07283b70596011a0e5c93b127203941db8e3b128e1cfc4848b05046618842da82cd11de00d415a8a7d0396067c0d88a0d1956176a203c033095d0f362838abe876f039431083b7079a09ac49c43cd880e) (ReplayFast.packedGroup 6 0x794471879d06f60bd417c833f117600b46c1808b175d079647181e5117e0d043e78e3b11bd07966be88df0f8210aa033c9ed13d6126c47188b70e560fd42de89f300ce0bd41be85d903ca07ec326800b1aa617fc5e588cf062e1dec1a0878e93e727b446d849b11c622dc395873f0e8a237c41e89fc80cf019c1bec9ed11b627ac24d88e307ea16f403c807b06fa176434186b70c9a27cc473437d93d60fd42de85d900162ee4325406793da22dc24d88e307ea16f403c807703ca17fc03388bf06820c24154837c83cb27ac1fa85bd1949019e2de83f5140e27ac0ca81e503b61d5c03386b90c7634d42ef8119021e3092033c5bd0bfa28446a98067021e0f740044a118bbe190c1d08445023e3b520f2c195173207924fec2b1158127d664d884293db27ac6a449b98cc226e24f5c895116e0fd44f689eb0236236a4f5c8b7112a27b424d88e307ea16f403c807b13d6237c39f846d0b5a19342ff86830d6e024c4f9c7c30db127b62ea849b11c626e446d89eb11be16f43248d1920b927ae39582b1138f1f3456049b98b7a1a94322449b87ea126a47ec2bb056222bc45b8a3b06523512479c1fb1871181e06a8f908be72264461442b8ffe239a210c4e3118d0fd63a686230c42237c30483f5116e0ac450c88c31132237a1fac62111be188c461860907ea226421043f58c42237c15d83f5115d108633f88de87eb0fd431088df054e0adc45f824d05322fe430385f3037606f42158009050209fc0d683131e76079421086468c0f16f43038f91054110ae2de85f3037606f405780090856190a1fac3c30c46230c31088df0c12226403a807b07e9226627688c68b9b1c8472783ab07c611ac44c85cc8ac315842ae898491af266c578898e91a716dc4f548ad849a3a2a430c5bd1c2d21761648ace90b3076c17848238b8610bc4fe90c31f3d202e3eb890487ef13cc1fb40f981f203f42828ad88fff1d1435b8e1a852735b4359885b02fe0a4a3ecc7450f7a3bac24389f48fa31d14697476d93321f3c4aa410d8e920432314c62911591da66d089548eab25f45c085808e7b1f0c396c00111cd1c4611c8187159e0e6c02184b08dff393c6b746fb923e184c54846e9849a2dbc65b8da68d3b13c4824468f8c221d92344c2bf0115196600289908c5f155c4b945e590da00222e8c093137116c63a680cd054a20240de85b10011173e3a68cf921920a7a2d8c4fb1c9e3172042c913125602144a045af9dd213f409745938e6e299a2bec5391ccd106624483bf0831146664e897489cb25f44bd8cff16bd07361b28008812707340498823136907364c18093136a13e42838991120a0734003899d09ca15f449b44e5936a34cc2c189ba839b3464283890509f2260c04989b50e7e189471d85b50b5e2642084c59302a5024e36881cd1d2626ec4c184e509f228c40038093133a14e46cc8a7312c23ff408444e59a3234f436881cd1d2613944b08ffd1322260c48286d1039a16dc3a185190c422eac2d7c153126e164e2c985ac8a331d0c482891f12e6260c4dd80071dd2267429c8ba7126e0b041118b1a89cb35dc4c88d1912e6260c69e890509de1b440e68e9313761d0c13582c50c42269c7da8007079626742c18cb1126d12b60bf8b0286d31fc469b436385d60d941b1800885cf01c40368588854718c471841cd839a260a103c61b16cd07364da820713760cb44b082a30c121314310862f123e25cc11987431a7a24140e682e701c907361608b1b033e0732173c937019e3962151c9af136a03fc7188973148e2644151873f16ea269a151c4c501ca0cb44b0876d19fa0a8c5d58e59126d0a8e16080ce840f00cc4d789b501fe0da432782e7054616bc3c982f50a32081c30486210c5e269c4b98bff1bc62642103c861148e2f84482899109ca00cc55184ad126e02741038a2a8a33001c27e873f01ca0bfc28c89368b5f0a8c29c899d0b17207400342e7935e26d4327878b00660da43c68539133a001c27e873f05ce3a9428cc621145503fe2c580ff0e7e14643418d05175616d468a81530b5a06ec1d08b088b5b176c0c78d2c8b17162c07f45938766338a0b8c34902e22a1a2c5c73f0a3228a2167c2cf1421146631080fe8a031ce45bd40ff8a3203fc28080010dd1146607f80011369140600089a6897333444d2446d8c42344a226cc05005910f62eb83271aa5100e2018cf50a5a14c42368008880704744f9423f86ba0b0c0c38a01072e080411f8ae3138d0fde30e82bb0ebd0d06151909885d30d1c34e87a885cb0edc3f7869b0ffd0a8e3c581d180023ff20dcca071d561bca016c24d0059068e029867d13d9062652687a0829f13c43af414d90a627740044109974e24da049c001000e3ba2000cd3d000102462b98b7705d23be2000c0911b3206e4000857301223024317873d0ede2064160844d18ba2efc0c484651f7100060488a310002261c0488c09146224544ab873d103223ec31789690ede0a9c1608093125a039439681a303420bdc274803511a6216444b803312f2053c67181730ea900060488c090c5e28c439e881920b20244604862f0e7a2064000814d123100060488c090c1228c439e8819000226244c58cc504660b9447b898f098a0cc40728c2f125204244ba400180020244604862f0c1228c439e881903a20a8c479896d0d0a)))) (q (q (ReplayFast.packedGroup 6 0x22fc02b8059007a016c01d803f005a338403b8075116e030c11088c30c2a3c6c63a88af118e02a457742218c6209aa061c4df1b3101d603388bf00ae016401e805b007600fc0168ce104d63664304863109be230c6ab8bd280cf00b41408341116e01d44638007119e394c15a88af054e0a0401682f506ea0be459e88bb00ce0d9c473801d11961ba40c78b6e80eb0d0445b8281005a1e741bd82f505f20cfc45d8067849e2cf4466818f037e01c41108362805b11ec45b802d117e098446f80671a660d04471406784c2237c01688bf08f6019c38e88db0506030c0c986211a5a175403a844311c501d613088df005a22fc23d80748187098406188de84c300b445f847b116e1c9c13088db0c321f4c808426188f622dc01688bf04c20df4206842a86fb11ec45b802d117e09841be842b91c60c243e7879c86fb11ec03381930c3e1c7469685d5088500b61be88db08f600b446f80670e3a187c224861d118610ac0c984819a5a0eec05b442b88f622dc206842b11c511261be88db08f622dc01688df0e4e09840338719089219cc471848120c111261be88db0c3e11ec45b802d11be1c9c13080670e321c746a58193035e418402984811586238a1bec47b116e00b446f872704c21b64560402d80ce1c7401e805b007e016401d8057005a1f9424d837d11b603fc03c807b0891126e24d837d84c211ec1be88b68937236c30d8d051185112622486d689031f343e088db1496239a23dc24d00cd1126326864f11c6188423d426180ce070c22488de83870ac412688b680eb0d0445b406780ce067c03a88c30386237c13088db0c3611246b542618386237c310873f0b6a34cc71d88e3116e11241be8a13145222fc45788c711960c241304449854e011a0e1c1c30db2236c240874d0891120603a88c30c3a019c0cf8d6a8893187c03385b505620adc15d88b7117e22bc0d68bf91fce21d458686750ddd070e03a88c30c3a019c2da803320c20ac445b81ab0e9a2fcc72788cb182e231a03ac74d038600b40338075089216d4311860319be1a0c43a86b1031e1ab4473803d00b600fc02c803b00ae1f943bf84811196237c3ec87c9093622fc471817f06b6296c420c86f035d1f663ec8559119e303c39047d981ee1e9a240c0d513c101d60cf80751a32237a03ac8db0c4616d430c874d00e907260198ac080eb01e403a8603036207220e1c3d707b2232c0e188db118e346446f861900ce067c2408c170e8a1f1c47346d98f9a1f4c1fa88e2890301e403a8d6b03920a9c15b81b1117e2afc14e41c38386112446f41c387a616d40338acd0c46231c0e188e30ce6175c04783f90902356402a4481809e3a040c28c391941070e1ec88cb0b6a019c56683d30c46070c45b81ad03560154058848109360012240c2a7056e09fc19388be8857231c0e1c2b10e4e271c46d86d90aae230a033c1c311be019c45b82b10e4e10ac47189c711b6120430e88c3118e1b6630f85b509360bec00288af119617ce5c688751c25126e24687c10f9e239c45f87450d5a2de45208ae68903070c46f8067116e0ac4393842b11c6271c46d861f0b6a01e403a887d11ce1d143568cf70bfd10ae03388b70386237c206c40d1b9e236a206c72705622b043e983f5865a22fa0e1c1c3005a0fd44718d3301fe236c03c807b1a0a230c30d86d68187236c01680c287eb019c45b802d038610341a088bf07ea01e403d837d11b603fc36c440d855e34f445743f58e7a236c1fa82a710610fd639e88db06fb189403a807717c2112445788c3118e02a427780e286830c24154879d05031f1439641c38c9a16d46fc406780ce237c0e18e3b11b61cf44718281117e0a0e3e5872c85030ca486b41c380ce237c01680c31c76236a061c6d101fe01e403d86d91c5a19343048d8680cf019c47180c3050222e40e180a0850316d414087c10f9a22fc47388db0e8a1ab430f8a0f16f217f42ed840d0fb20e840478a4110a5019e033809d018601d403b81fb05060a0445f832904fa0b2407188ae850707ec061883283f70a9c15b827d065222fa033c1fb115e0aec1418067050607ec45782bb01864122141c281117e0a0c42088e285070a0445f87c10f9a239c46d8b7910ea41346af861f18f907ee0fd88bf056e0a0414182f50f390a063e7837d11c507ee16482808187030c15b82bb117e22bc0f2c4211132232c56a88c281871d440f28899118607ec47185b51b12188c05980c3090107ee44c88c303f61084465872306822e3470988751582236a1a0c7511b1107ee21088cb09be07ec47187c10f9a1f3c47388db117e2de435685731c4635b47ce8b7683f71d441be88bf065207ec13e41e583ca0d044718283065222fc1bec7d31566236a1a0c7510f9e22fc14081fb859236220f2c75103ca18246c482bf014107963b2806791c60a0c17a83290f3a22fa016c74d0936238c1fa806703ca00b40fd8d7d11be1c8c7f888df0be6137c46f85bd118e362427188cb07b229dc5c68dab1f2213520fdc02d00ce0fd40fd8d7d11bd07ee01683f50936019c0f288e30b7a186430e88db118619841268acd10c2234c7f388cb18a222ba016c3f50936019c0f288e3117e00b446f8723056e2b0446d90610c3a230c43088cb000a231a016c73f117e0fd401682a7056a1dc428388ae805b019c45f83f50936) (q (ReplayFast.packedGroup 6 0x344239fc0270fb91cf6013802d13911cb6013802d0fe51c4601680270fdd1b6e013802d0fc1017e013802d00bd1b6601687da8daf00b43f146b18c2a273a318c6b5021517a62828f6282cf0a840b3829c834b1d243538ee1034a21fa27fce8321fd0df60c384ff06fa3282130c2611759176e30989a0897f094c25f404b9dea012a26dc84309b1134626d8054897f02bc13f449b84321eba240c60b200511f6702898a887710ec23e447b89a2265a215c9110c32262a210c03308422444560898a884300cc0029061121e18644be437d891a3af438883038ae22cfa0c4c187164d040630b8c44809735b4004402984a60c0a013c877009622ac44580291146009c44b81010c12187430c8887113e06241be88830f92108400285f3111d108601488a3009622ac1be88830f92222c3eb887286fb04043048029114618744438619113e062401388970b6a012c455888b00660df443984f1159a1d743e088a70ce628f424687a10df208ec61c43f58f823ffa1bec027112e04043048029114618744438619113e04442da82ad04ae1202194c6ab0c050ab63a68bf910ea3d9a088c5b50221062601388970b6a00a445182bb05620adc439887b110604461268acd17b23f9a080c04b1156222c0198029114604044478fb709c61d7c3e387c10f920a9c15d82b1113e229c441887310f628ec194818711a20622080c0291146009c44b874b02020aec15882b710e621ec44180cd144e2dbc03883e103762782080c027112e1d2c02588ab111600cc01488a3188a155c3af9061113e221c27887c907b221cc4418773171a36b2025c04b111e009c44b8101055a221a080c04b111e21dc080887b06fa0444445437d8052228c1fa82b706ba220a156c57313a23f746b98e4f01aa3302088c0290aae228a080c04b111e00a44518027112e097c460404b911600a445180f7009500ae061823e8053009c44b80291a0a221a014c029111e222c00088ab0e720df2014c02704de225a013c1010842009c4478101005238e4443861510ed00a6013888f02021d042f08029005617a42d485ab113604442f58683055a22ac345842a855b1ee45aa90010b0d04060198027111e228c08088ab1516228c08088ab055a009c447874706de0db42c389f7001110362c290b6855b04044558027111e227c1568873081a2c3c441440d85721afa156c1011156009c62c888e8203009c447847b055a040443b8ad918460adc5c7888282030ab4013888f08f613fc0808c2310ed0ab623d82ad004e223c0668ac9093600240be857515d6103443b449b88f6009c44784df055a04040668ac9093641843e387c9113e220c55f82391401126e3098876855b221c276888a82030a9c013888f019a2b24156817d0aea04042d2840109a90ab6013888f00120ab43b38cf316b2086c50042ad957e29d44418b6f055911ee43988770576308c278888a87eb0aec1fa440d881a227a224c5b917e50ce63f881e3067110ae615889e881b1cdc014802b0819108639b8001115510363458abc87eb1d9c439404b8966012a013c3f51126126439d80270056103445184bf0ab2000404943f587ea228c206c73b0966222c025c4e300950ab6156887a87eb1784003437d89661384025437b8c4616d43a583d914ee180c2088af9031e11a47278db286eb262c548897c8683189c57e821d18910a0e26f8a430291098651a878913350886837896509da25d20fdc6090bad05de0378362820b04140bb41e5932e34cc4cc41c3904e263a0a6c5db0742283201fc745007d01de01989c280cf03dc3418a6f10b5016e38d8e4f031e176202cc4ed0eb9005638d801480af110c557403f988e309c359814c807b1f043ae403b8f8e270a016c8b300ce237c0e188cb0842070c465806711be088415d88af056e22fc153807701ee015c02c803d00b600ec01f802d19c2061c0f287e5168a230c28281fb0f8e1f0446d88e311a232820fdc05700b200f402d803b007e00b4670806711be184c50488c683cb019c46f8221056e22fc02b8059007a016c01d803f005a338430981e51c4241d447141e580ce237c11082b7117e01dc3e088fd11c5070e03388df04420aec45782b1116e070c153807700ae016401e805b007600fc0168ce10c262dbc374818f03f6238c39187c11fe2019c46f8221057622bc15b88bf0562079445b422180ee015c02c803d00b600ec01f802d19c2019c46f861304c2088443e88e285030954788426180ee015c02c803d00b600ec01f802d19c2019c46f861311b61f1c423422184422acc45b422180ce237c393807700ae016401e805b007600fc0168ce10c2641843e483f480ef01dc46d8b8711cd030e15e8aa115da01ee582885280f31d241268b9280ef01dc47188e700f222fc368806711be01ec15d823f115d01ee03388df0f9a1c8c02b8059007a016c01d803f005a270c670407980ce237c03b88e30f9a1c8c02b8059007a016c01d803f005a338415b89c280ef0cc403388df116e1b6403388df0e4e0ac402b8059007a016c01d803f005a2a4c67040678e5a019c4718d3311b601dc033832d11c501de45f828300ae016401e805b007600fc0168ce100ce238c6998be311b5019e03388db0e7a015c02c803d00b600ec01f802d19c2183c03c807b0002239c34586da80eb02a43ef406780ce) (ReplayFast.packedGroup 6 0x2a34236456191ee286c47d426f802e14e424a872901b202a41378e6d1b3112961f9862b04ca005c68c800101261d0c3c5876b1bc634f45f58561151a20fc12a8aab0949158668c83f30c56378c3b5862104ca005c29c80010126248c4968d8d0e6e15845b885b7206a03921f9ca4707e515863948e84894b256c4ac864f1a9d0fce1358d8307e511b64a98a1b12ad0fce13280170a72125468c800101261ca41378925125223b4277855907e62c541d9864d08da3a6a137c0170a722a3455642659a3200040498743000e13f431085b501ca099440e8d8304de054c0dd85ad16120ecc1d08d150d0630645b888f119c6254a137c26f000d099600080930e721c24003862109fa1d0c6c1826b226a28a449488f7181624420ccd1351ca5044e3a182c506a2066414f829d062e210c07887ad037d03fe2f7858681070064252858b04ca020c07f800101261f2c07283450e86044c00b85611d2628a4497862117ea24b22b0c0930f9603941a2856081ff000404980e51a663b7c07f8a73058213e40238fb514cd020e1328001094a162c07280191a6624c476f8db71a66020c00b80ff0e62024c1a287830b2509962c580e5094a006468c8d3304ca0bdc123875484cb000404980e504be34f469987cb006616bc2f089e901fe299c39c8cff04ca23da2f0c0930c422a222d7c0330002024c3e580e505ee091c12f8d330e8628a431081291e721cdc3f645939d6e262a2c5c4c50031129600c84c50032346419681131a7a23c44a780170b1612944a884ef0002024c5398bab09f234ec40389528b1727ec69e88f105ea25440728923048e302c4854561803a24a2292c11905d912e61db82170e79070e0e1817483a310b400441c380be201200cc5250b6a18842b08001137612e44c787391a321d0c2c581d10386164c27e88d9003226b407f8bfa8b27070c2b0858b03a212e44c780011e11070e2b0858b03a234644b884b9131e26042708525000226ec39c90b109fa005c0e1854b1a41162e2928a131c7634644b884b9131e260427085b50c421d0c0a985ad07663372292c9a50ac212e44c7800113761d0c00380170a4a137c40c89b303a2286a292c4b90002001c4dd8d19134a149446b4561930220740008d1912e2269425c858b1376070c85a454b95e620aa25cc743185609bc68c8971136626943068d3d120613e43a184b914e2257c1608b1b033e19c225ccd191a7a240c4b8891d006a26042778935055e02a43fc87431a3213e469e8001099612e482885af1376135c2aa90a10f4d063e0c781be84a3094459d45418cea1b72284c133108512b667d8cef12990f6e1ed8c56888336344154341933225543e48b8713390ce631386ad06823e2a165c977002e26645048c1709da259c56a898480e73ba45368073104e152c43f41e58b8a0ce20d9c6f5090e122c256800883331d0c1628a5906a227d43ab40e1a026347a042c5bb0b6a0662018c0bd01c1005e0008031133634cc3a881e501260b2c4aa8e9301fe02141608017008e03942c98992810b24ac018899b0002024c16589550ea207943e58913010a37740724085806213144cd40319226000404982cb12aa1d0c3c587c50882265c68c80311a1213e45188a7313261fbc265873703b2021451989948063110468c82cb0e8606cc1608047079a2c6c0cf8030876b025428441b38002110468c8967130a024c39c8913132e186c16589550f8a1ddc3c5874310aa24ac3f78085055209543bc89950b6e2aac5e8897714ba101469e862111f2333c516899319c614041da81b28883000404982cb12aa1f143bb87430c56360c5d588f9125628a44bb89850a02272c07280010126261439c897712560b2c4aa87c50eee21544ff8bc9010211042a082e90f7214ac2b087108a831b443a18855132a00b466681ed106a06ba295c7390f8a1ddc3dc869b0f4d0b2e00087511a320b2c42d89928597259c4cc8093108e0b3c2958d570e860b2c809897711f213bc2f08c55130a0f2c1268c12859f1d0c167452b92ce26643a189130c2a17840198093108e0dcc430898507961da416289970d1614ac5f782808a57265c04980850a82388429548619bc6266242dc81d1331211e39b881d1325209e3c58ee906ce28d2142c24f0509204e2da8c9f0bb1203e51e87a08ff302f406f47f18d061ac212bc7f10d7a0db20b3c25702cd1fce05b80d31d0d1fc65eb837088f311e422b41998b7212d40cc47ef93361cac49547e592ca18544c347e38d0620aa33bc04f0cee07fc50747e18e9a17fa1d3cca706fd0db61b683a68fbf17746f885de8da7184c486445b95a621d4753800888a71714324428788a617541bf42678c1610ec2d5868b0e6e1c8c143826688771dfc345873708b61e9a133c7230efe182c34582670f1a10ec36942678c161f7c3bf868b0e6e204c3d387370e22055413347df8efe1a2c39b820f1fc101a607f80688fb709543ed80088fbb39f467a47db86ca2982034c06913551f66607811f0a611ee632b86550dad010673084d6805b00b40204027804e00b471f424b804e00b412542e5804e00b41724461805a009c23047af804e00b44074065804e00b403241b3805a009c0d9420b805a082a3cec02d004e1fe221cc02d004e10e20f9c02d004e07ca083c027005a041a34dc027005a1a6a3a0c02d004e))) (q (q (ReplayFast.packedGroup 6 0x61454a428382020b2c495801713320e144b3891305620c644cd832b0c26264c4bb86ad10ea26740bf87c107261dcc14189c08727005c4cc831913360404489832b0c26264c356899d0f8201cc34180f714dd0cae18c899b002e2664165892b070a259c48982b1091a21f450c899d09be159c4bb84f111f10c66165892b070a259c489848d06561e845cd82f5063223e44a08abb12ed0cae00b8999059624ac1c2896712260ac42468101187225dc195823b0df2182450c84f109c623e44c281870ee60e641158302870b0b2c49580171332244c4bb82b10aad08763e08ed88203040410e899712260e144cd82cb1256005c4cc8393097a264c309867112ce185e246862d0ddd12f610e899712260e144cd82cb1256005c4cc861f02961bbc3e8848d133a28544b34393820208744cb839312260e144cd801713322a540c28399097a26743e086170c3a184c4b389930b6a36143a889848c2f005c4cc83851336040410e899707262a540c28399097a20144ce4393870a266c10e899702020b2c4958393091a259c30b86718222005c4cc8a1910fa139c4ce810b1309185e10e8997072612344b38017104e26621c9c3851336044410e89970202005c4cc82cb12561c9c1c98043152a06142d384df14be1f043af899d0c1212f437b446d830e23e21c9c21d132e0e144cd81110202005c4cc86ef0dea182411c887f10fa26721c2c21d132e04041c286731d6a18b430f8967072628f424586f504720c0c4c289930aaa005c4cc8c551d3d0e4e33983930ce10e161c28a3d0a9e122c33c85a3071e1bd21c2c38507262a043758c728727122c75a880f0dda2d221c2c46d0f423bac540421d802e26641b0821d0f8e04344ce436185961de210ec01706c22662080c01713320b2c495877702020d741c2899b133a005c4cc82cb12561c9c10e89970076264c4cb801713321f0443e861712ce384c3b5421d802e26641ae899d070a266c10e88690ded0e1610e82cb1256005c4cc8101070a265c37a86f708da2a0430481850b4e137c50c438586ba267400b89990f8e0d86165876882030d744ce8101157d0d4e1a98cf08203005c4cc82cb12561c9c2438485132e04044b3421d802e2664165892b0e4e08741c083850f1e0d840048487090a265c4b386170726266c3e690608f1f0e1419f8017133203dc4ce878f132e1f1c3cd8e431c491e6e4ce83850f1e0b2c3f6899a8f1f0b2c49580171332123437686eb1226259c75a861d21ca266a1c9c79b07261e621c2c78f070a265c1c4821d002e26643e687ab10a620fa3d5c385132e1e2c1c4833f133a3ba400b89990f9a03dc3d58555107f3d1c2d247ed802e26644cb87cd0ed31da449543858702087419f8017133203dc1c2855510a626741a884ad0ce23e244cd467188da3eaa1c2c91307120e1400b8999059624ac2d285a309be383c4cd8f5d133a1f045bf45e78bce23e2165c7ed132e0b2c3c78111002e266443e87ed132e11ec15e801713321824489861d0c26259c4c985b50e9a2b345208671106b0d6c4a248278c3a244a402c11110f91fe604587568fdf1d145638f2f1c361b0400447ed8f1e005c4cc87cd02221c8c3aa47b3802e266430c89128f1f0cb44cd476d948a2bdc42189d8822304443bc801713321f343e0876d132e0b2e061899c8223005c4cc878f11f21de439881110595082e715871104151e3e15d89128e63005c4cc873112a904464898017022226623bcc92b002e26643bbc2b112251d4600b89991226314447c8751056e0ac44aa892b12ee305c088c6090c321874309899712ce04444c94751802e1d444cc476f802e26644c28913056e1d423b5c01713321d444c247698e4e1d5656089128ea300144bb407380e628d2398c2b712251c2672784dc8dbb0014493467190ea09e2323c8751d8d0a5e14b8d388c5705a46d145f98c222ffa2f7c78b0105178608480828b5f093438045ad952a04b22c9c7471dea309c004858713b9162e3398dcf0c3e06b454d458180661e3c3c98e65009a279a012c025154d01ce3c58ee919ae1a9c039453789ee14da0dcc5b513721a940dc4561830e0afc1898351072d14de3a783d90c4e2d3c24f8e4f01a61362288c1d90105141e4b4861d122912f611c86e110fd129611d8b028837106c29b851088f70af42458487157e2512236cce9187107460e88646889b0d245fa41d98212001c4bc844d021225444bb846d0c5611ec69e81d888db04244bb8001012625443a18d8303b225f440c8a290546137c4ba8cbb12c50766084890f0002024c39b87c504be1d0c36881d91a3227c44bd825514362aac2658974889b0004049810917922542132c0010126137c27c8cbc8213000404982650e86042427c88190ede0b145f341098002024c13287c51a321e2c3a1844d17ce253c73188190c56141c478846d0b6a38ec084892288db1384249800712ae201c00b444d903a36840038b070002099468c8d3d1c6642b4000809304ca1f0c68c80070f663f0425e8016879b20bc2fc426584ca1d0c1e6846d0c42001c00b824d058229cc80984f9014e3a1c76790ff089911b65d58264888304fc2d343f38012121c2b88e7684df10fc255426584ca005c000809307e6188431584a504de1104494426f80020fcc31084a50c56099400b809304de16042b085071b32) (ReplayFast.packedGroup 6 0x8241778e0304560032005c04d025e002c023811e8017147c026812f03c6002c2294019810601340978019023e147c50540198a920134097801903c617141b44019981e0064026812f0f5a0022041c04d025e011c51f804d025e020c54f8f9e81073e7c8a4882303b6082411582ee808f047408b84a3085e170c12e83fb21f2015420e8008803310b42b58532800f042c20686b50011000600080470002020c084809f0e8629c4072800712f2099400b40018002207404f4001800e044c2f089790002024c27c85e10e6e05c404180010126006436887c313e105c62f08743103225f2089c5e112f2005c00080930bc225d4072809f19760b3c78140e59a3217844b140db809a005a023c2c1008d027e0418109013e044c4a8409f803203940008093010604244a8890f0482249c2888d7512fa027c50988f4813f020c084801901ca25444878241124e00040498d7512fa0a8c4b1834505f20aa41bb823106f2091c288884d0efa05c46ff8cff12ea298c51b8a2d09d21cb40d0809f01b60f1439f424181060424487801901ca254417c800101260d144e288f5056a09ac041824109f21392120c0830212243c4a88241056a34f447a424181060424487801901ca254417c800101260d141208e3b04d50906041810912a225d4000801901ca024c1a28007048109ae599897c8483007400b41fd836e0c0a0ecc1911a39044e00080830f8a024a070c7e51221030623a84690b3d029e0ed82eb05de1c7412d90c313c60ea426d406b912a17c4177401f8f8a20aa00cc5ef003204240358113003e0764493401f822603843a184fd0182007c25e82c1014e0e1476783b483b300641b981d88227038400080930bde0064035874309fa030400f84bd0212146462a801704aa1c042de81fd0582346408941fd8032042431080930f8a25d43a187710a06152c3fa40e183fa0382089c6210809038616380010bde0064035874309fa030400f84bd021225d400b82551d0e12d42e18721074a2b7400c810912f2024c3e2866e80d713f406085ef0032042412a895102261d0c27e80c1003e12f42f78019021225441628a5900d612d412a85c30e420eac5fc8f911a2901ae3a185ef003204244a882c514b20a041a884fd0182007c25e825510c61eb417981bf0e0220c404a849b0ffa3b3a00fc0c10bde006408484fd04aa1d0c0358951058a0d4400f82d50eda132c81a8701095901ae06085ef0032042412a806b058234f42db80e080d70dcc493851100d635942658700818300042f780190212243c04980c104d609041b984f909ca34641f844e58212287453981d9124d0fc6084896312f625f442288b4848317bc00c80c10212090216ac2c5172909ae04981090f8a09066f189508183024c2f78019021213f400b8c5512ea03043e287c312a225f41358d9905aa189426f8963100e25e2060c4fd0bde00640848cff12ea024c28c897b0182249c2b6824112f9030627e80170bde006404981090a3213944ba897b018227544be40c189fa005c2f7801902121d0c6b48d3d12c623d478183f109fa005c00c853d021221343a180bd018214ac5fb8eb28a571dec29589d289cb04244ba809309ca159c2b68bc9124d15b63a18d6912c625ec71d8bab12f203445014567821236844a8450980de01b43ed44bd97a23732256cdcb0b861fca236c0e512910e4e324864508de0d8a1c2c24d0542238474343619cb60a921afc2bf049a000c425835e868716ec2da8715096a0afc74343418ece0db406685850ee9085610a87ae863300cc7f8404b8e8e012c3f3858680971d1c6e3804a85270af4126829c8223393c0f18e9680e7078c744406783763b0200bc0171332019c4aa80730fa625dc3929019122504060ed8c3880e7005c0338955132e0d043b7806712aa265c039899d002e0d044cc897718b20402039c0730222005c4cc887d068601cc088899712ee019c4aa801713320a4c4c9853706310d0e4cb8067002e0d043b789548527005c149899882031f5c47c4073933604040394339891a13dc7dc4073932e019c00b8341133225dc392807320c10c665a1896685cf123419c42cb83c216dc5b242938c26244a0abc25506c61424179410180ce1cc2039c91300ce005c4cc86090c3a184c4b38993091a19cc6e78d591d01019e080807300ce11d4115816b0685019e0338997002e2664149899d0f8e040403984750aaa1a0c07b82cb05ce1b2c3d384ad02ae3ba2165c36100ce265c00b8999052626743e3807302020b2c49587270606087c18c8f6507350d860338997002e2664149899d0f8e0b2c4958727030e23e4159906106331ecc4cb429380e6019c4cb8101002e2664165892b0e4e15cc42989850d86264c30582930bce04040398853043e1ed45004293820201cc429821f0f6a0b2c495801713320a9c159846d073501ce0398aed13390a0e16182550b9d01ce0338997002e26643e382cb12561c9c1b0875480cf040414186df070a266c149853500ce0c642d140678202019c4ce86b510a5019e0808283070a266c149853500e6005c4cc87c10632019a1c2c6df0dc219e45408a3d0aa206141cc85a304560cae0b5847500110a4e08082830dc2005c4cc832b0f82267435a86b310a6002414980430ad90cae03982830c9a005c4cc82cb12561c9c3c643198506)) (q (ReplayFast.packedGroup 6 0x125e2468bc686230c440558dbc85b718840f282310c9a1a0c201861f02961bc437781450476122c34d8055024e1ee2040c0810f71041e24a84970e2616cc31b810705b51c961df80028e3b2b345ec8e0c8e1733940894705983a05c237fc2bf11aa152a0a3c625028d1bde3a5883b01aa080a223c41d0a5a111c5ee46c184b600242c88a070d8115fe446857f08b51bb6672810a8dd73b042a68b4f099e2022374c6790a59147618482550e9e22c45c2851d19ea1f6c33c89ef083a0f5446246ab8e221aaa36fce4902e11b1e5b8846c8d87393c6b343298b6a188c3a586ff1c260f6419446c1823e0bca35fc3090a991af6023846c8d57194c32886d688932ca43a784490acd147608f851d0b721c82291c35105d60a04746839518d6148a353cea119ea076234bc06d03b205da33cc57f0af60022338c2af021519be5fa80e88cbb14a486980168c8f2f0c0744641822618fe13082408c7300144bc46339f52246430e896c8c4b0db4360874901fe0f8451285bf0e11065e0cb85e8828f1d2407f89e50f7e323c0a380088c43079432781d08be3263c7c681cc839307245c389308bd31d1466587ba80af188c2da80568393044c48385e919e6248c3e981c88bdf0f645a786fe85732e1c15c43c98b561a5c1e444a39ca6249a15cc931094624b408985e912461f4c01989270d7e0ae44768c59182e24a22f4c0330226207c498832d09f208fc483861901da41822f3cc17124d17863598f5c8b8329d432345178e9a17040dd8516844f2dbc11387668b13060c2a4859e84971cec1254455857a11520dcc61f037103161a880c488371e1420d4297851a0a5a133c64f04cd05e615f8178868716e41a143fb809e0fea286c50d0b11154e2868552801f143400741238a1a048a298c50d17a110c62868430802f14c400b45298a52005a296c52d002d047e08f8016822b045400b44298852005a28fc51f002d045e08b8016823b047400b45278a4e005a290c521002d147628e80168847108c00b457f8afe005a2b7c56f002d15ae2b580168ad315a400b45498a92005a2a3c547002d15162a28016885b10b400b457b8af6005a20fc41f002d10be2178016884f109c00b449d981e005a184c49d002d024e39583090f16024a2e3c78b00162c42125c61504951156126845482a716d40a941b98cc206e225cc7810971161e009881287d301b41f442e58efe0b920a8c73902a110d63a68434818b0b0c06243e78b821972166cee307cd095e00582cc845708ac12b42ad8c4e0ab22c2c2c31ba516061d08bfc8adb1d2c5f4441b892a106a14bc295052d099e3e682668acf1d3c3f9445b8e9a116a2a5c2bf0dd110462f4841085c71ca4171444b8e6e112a1dbc781076d14f63e58b408a6716f4574452f8b821aaa1a1c25306850a0e55f828287b7170c1ed40158e2e00521b1c25506c5080e15e85c68087010c101452b8c462d32292c74d1d4d146635788108a23188c58f423580a608d2215c42b02e1142e33688d28a0716ec43c44fd9bb2074227ccfd70225058e0b1820889d33cc407444e59bf603a226dcf2b0399084e109846c83ab07540744087810e11b2265d01503c912f670380e8895b3f0c2e840ff8e8a03fa254c9bd025d128e4df8112811f0e84047449b82ba38ba05cc0b90481119660b895088a714bc00b441d8a66005a1ffc4dd08ca0ffc1f2440d81d22f0c0f244058b7216ec069400180021602201c0011b350fc600087de879b000483843c58002389a1dac00110d50ea600087d486d700042544149800205221b4c0011b110cae000903c85e300044eb41c18002070216ec0010e6907ae00081ea85af000484c42d5800232fa168c00110790b3e0009020858f000480f42c580020b5a160c0011c790aa6000909e85470004803426b80023f2a132c0011db909860008e0a8073000401c425d80020b42120c001123508c60008864841300044ae41e5800226aa0e8c0011361073600089b6834300044b74171800226320abc0010a1504be000897e82270004499410b80022402084c0010c6503a600089a281cb0f342fe409f8f9e1d92049c00b0f2101363098b88808f011c036807106ce09540268ab71d4608940ab408389121052023c8531e1d00660008e11136d002e0058a6d009a3eca005c0010e161c1400580171dd209843bd89b700321a0c75786b70d4e0dac4d286c70c1609543a480471091012612d8524808f002c77480170ef6006475786bd02d22cba00cc00b04c22adc774400d90a637a2005c04d025e003400c825b023e078c2e2800b0c9603a45b2400b801a01340978019023e096c08e8117001609745ed85270b8a2a3c0248055001231bc6734019809a04bc023800d801a0134097825b00320bc469b81db181e3e7c2014019809a027c041812f00320c6c73e831d084e0794049409f8106013409783151e3a109c50580928033020c026812f04b61eb404f8c0f0032026c09e8df31bde0b741b281d0803301340978083013e1eb401780090032364a04fca0b01d203c2041c04d025e096c041842d0c7e190431c82f320020732041c04d025e020c299852f181e078c22980431a6d020e026812f04b6020c44e80939f3e1f62041c1db18b60bc411582090c921c6c1958532801b0134097842f094628fc2988f9f153e11d42e181db2186) (ReplayFast.packedGroup 6 0x16ac0b884e102c209043f88f5d025a174465d82ef8a8a152402a41618916121c2cd8abf073208ec37380551eba152465d85d081eb1ac412040b5839a0184003864d091a18b430b87730df2042c01b8239016a05c416280d70b3203d455f86cf072e3c3c06182a70e1611b207ac48d0a6a00cc23980f50821035e20b84731d2102d6316848d0df208e43b980370c2e207c27b8c7880c3001c326816100c202d406b848d0c5a13dc37c838f0b49035e17a8ad9171e042c06b8315064a11b4125811281af035c0a08ad9171e05240858dfd039a14d43a780550a8a0bbc1c08b1b06010bbe56c8b8f0292042c0e685cb05de0e0615e83018ab6044a177c49500aa122c56c8b8f0e9e0bbc1a88383067616941c284c317e50bbe56c8b8f021605240198b1902cd035e0a0881f1bfa1d3c06b816704be0bbc02a833b08a2131c12a85df0716072c14e42ef9bfa0504029823b040a2c2c37c8cb50bbe165c70440b58c9a16d405a406182c21d3c003864d05de018429b85b508b60d6c0bf80d50b462914404888d0916210441c406185de193440f806101af0d641c08b6c80c30bbc0b0874f0c9a018437786f1090e08e41c5830100110186326816102ce090440f874f05ea00cc6cb8061047208a450080d7021637ac236406182c2001c0048b2b00620182177c16105ea001c326861f0c5a090456c8b8f021600c42368061157e2aec0b3424b957609020b3c74f02260af423d910d05260ffc0c7406188da042c120874f05ea01c424385a30b3a126c1c68061080a130c55d8bf302250586003864d02c2121c125864d000e058424381670bc217440b88141036603a420182ef090e32d4377823b08e601542a284510ab210441b5c88503410bbe31682db84820a1635881a08367121c32686af0c3e1bba0b3c1e50b5216ac12580e9016b050430f8d4b0a8202d20b0c171025e124c00381611e1e030c2368167022505860b880070c9a06cc089847b1e76092c0b084df1d7a0b12125c5a305aa0e3c5e341618ba21514228855917aa058454186ef04721b3a0d9c5d102e2001c0b3846d1e3a06cc0858cb9006106ce2458283030e2bac07485a303420c142a2416784be0bd455f800705a6091c0d981670216061c1618a011a5208ec004833b0192326c0b641b385ea28f4245854f0b46061c085816798160902052cabf0731001e19686d103ca029430f862d01d209040d0816700da0d6411c8a01021606cc06d8007049605c20d9c0a50c5a187c074816706b208e45008149014a182430f80e90ba207946ad81cd014a18b430f80e90482059c0d9874f0ad20d6411c8a0102160a4c0898f9b055e0a1429a8c29025d0a16089810b006211b40ebcce5025d06ce2e882db034207942d586b102e1059e0d08555060606cc0b840a5839a0794326816701d2079c55f80a50d061a5437885d1047221fa052c64d03ce2afc0f281cd02ce03a432a86570016155411881d7001208e450086f90de2042c246847b0b1a165435a81a102263e6c0188d2907321744167846d04820a9c17a861507921ec43a080a51799079e24384750ddd075e07485550af215d46cb81710c2e06840d9c885025d059e2da814b0e9a18a40bf8169148a202442085d882c3187c31680e9162e0682018c64d04aa0d443b181cd008e174416d803102ce1cb43ab82eb022e058402a823b03a6075c0d98009093a11d4237852882c30d4412a816705d61d5c39681e500a6122c1c8824103ce00240b08c6b0ad6107c152859d0a52130c4314167808e0d4412a81e51e3a122c120816102ce0bcc08e828510c615a418480d70a520ffc20f8008850b122c14f82a507160e341ff82ef0b45058638a874d0e9e2b340748171034216ac35840318c9a011c2e881611e3a00c438a874d0e9e2b34074817103420dac65d40319e3a122c3b182851f36044c0e6810b0062035c1ff83030b3a137c09780a91ca10ffe11c82290de9035e78e848b06a2095414082a5071a1fac26485a280633c7424580470ba2042c0b884990ab200c411c90cf150603a4316873e80630a14089810b04820abc78e848b0ec6011c0e683ff0b4605bc0bf838d071e00c406b8a5887ff3c741a8825505de0e2c52c8c3702d20e5630f814a85df122c54186f51c8e187c36741679e3a122c18a835104aa0e440f382ef032a059c152838d01ae05a42d143918472089437a42ef862a079c18181950b460e3414041618c9a0a1402385d106a2095408581e50eae0bac177823b0472225463481e718d60e5429182a507220584431800906061c0a177c351073206140bf800f0246225404c82ef0e2a0e563a6874f0bb203a40b8862d0932156439f42ef86a20e5412082a7073205fc0c2816f006211a437a848b00aa074c177822d024606c414885950de2187c31680e9034216ac69183ff02e111a603882551a6a089415282ef02464492018c24106a209540d980090d5e11a423a8cb5037e167431682a509be00c40d0473f9ce20682142c351057a0c4c5528395035a06ac11c81e705091cee2a2854911ba1cea204c08b1922102239dccb50df20d4c5a440eba0ba03aa39ac11d0ade05fc296830907691cc6243856b0b451cb608e856f05da1c7c296472b8cde1742393c54715311a6e75480088c6f01940d04119823205b22d9cb7302e1043e02a810f05d9))))) (q (q (q (ReplayFast.packedGroup 6 0xb942da832502ee2f640e681d300da07640378241022609840cf8363142e11b20bbc64d000e16d430f82e5064a08f43568bd502ee1744037874d00c205ec38f81cb0bf6056c1379041159a0fe412286290b3d09be2ba84c10b3d072e097864d00d616d430f81cd0e9a180c5a7805b04de12720bdc64d0b6a187c1728bd50e9a05ec3018b29039505ee3a683a1016e1c820bbc64d000e01ac2da861f05ca0c94245805502f608f424686ad0ba2074c0e6874d00c22f5419781710b0e06bc425812f076a05dc2b7432f81aa15d45c584dd0b02168211ec5b50c3e0c94036823d0de10c9643a85250012121c63386f285cb19346a5426f82ee05c20e9c64d03a6352a122c74d0742023c2fd83c1054a0fe431541d380d6001c3268205048a09bc0e98bd484df1934003806b048a05c4102812f039a01b40ec826f165206ac0cb849d0ba205de29c817684df01bc19a833d04aa09ba122c61f0b6a14dc56980890aea09145ea426f85e2379a122c0d50e9a09141e08b8b149109168068a55077a0bc462f866683a7187c2da874d10ea3dbc2928ae720820f74621418d9702042a035c64d0f2e0186003864d00c2121c0c6806b0a8e04bc24a8033187207945c385d10efe03a416785ab1cd611b40e9832f0403306c08941d38c9a1e64035cb870ba2018424380070c9a09940c6840300d615ac2b88104831b01c435785b50c3e1bcc33b823c80d707940038061170e03a416785d1080601aa0c5c18b031a393c63b888083672dcc0854127857e2da2035c5ab039a09942e880710a6a193401983c504aa01ac0b880f5034218b465a8cb30a2901ae29a85d104ca00cc1e28459015606840358107896609940e685d104120ea4656844d068e1e72055c06f1592033419c406b88b201bc1f6874f046208240e68657025e00cc29a864d076e2fd419f83470e221ee4093855308a202ac26f81491e9a03343b3871b18ca01ac2ee40ab846201945f6810b01561d9c0894065892a16ac3bf871300ca12ac0c68b3707de2202082c82b02e10186030858d0aaa14d4003820903ca1934019812f020e15a42b983030aea1e1424a85d1036630e411b86f50d0621d407482cf0b5604120d9c5d1000e079413280890c8d041e5c38007041201842aa8033036605c429a85d1020e05de0f287850066001c1048177039906ce29a80db0a8e0bbc2e882c703a5041672681051a5611b2030c0610ba21d240d941ed80a6013c2a9406180c2041c0e6800b02e200cc29a8007041207943e281770a8a0bbc5e48bbd149e044c17a824d08da06b4178906304fa1a2462d41d3839a1f143d18e6708da09541788c5b023a00240e9823707521a0c20181bd045905de3e28739046215640bb830d0f72085c17241778f8a2ef2083c12f02e200cc003820903ca08c45c38547187213142e882c70f0a07b42368559068a2acc08982470836041a082c24503ca1e14178810518b505861238106817f052425540618c9a018405f81610c3e14dc5ea888d1601058600480d518722e1c367861702c21bd42cb8c5d02cf13541d583e482c308044fd40bf970e17440038209098a11b41a28c3903da04bc2a3849503ca1e143c580330a6a1b44036820d01120b3c201816109be02fa0b0cb8700da0224167820d0ba230e42a385350c9a05847a680cd0e3e393c0b384d5186a023c258416184121314236834503da04bc24a878b00661b447dc848d029202fe3d8855d0abe1b6c412826f0cbd0186097800704120794326800b039a02fc17781610012022410680610ba20994167840302ed092e281825c82ef08c43d380818aba157c388808082cf1d3c15281b70452086c72784d70b2e1bd20b0c64d000e02fc17781cd0e9e00cc29a820900da03540b081670aa611440bb81b386da1eea0bbc1cd0e9e079413283c504aa0bc41528bbd05ea31a40c785dc82cf14d40bd813502da0bc41b7846d1cce17420b0c0d50c9a001c0e680330a6a08240b0817b026a05b4178862508da099452741618c3e16d405f82ef0a82154a05fc74f006614d4029804f1616154c05f80d518ba13742cb84f702c2187c1ef86f9160207fc2ef416181b6365c76886f5078a080412a8176817f036c13281cd0066079400483c504aa0bc40e98ff905d502262da861f08b501861b68630800f001c0974031939e05c2003c0070c9a018404487a1039a02fc2d1847b090e044c55f8397054e0b0c085803119ca11b205fc0610c9a02243d081cd000e06140bf8187021600c4236839502c20d741ac8abf07120e1c5b684870dea11bc1258113049a09f405f83a682c3061c0c2816102260af4126847b04fa0e9c0d588ad02ce3a0c16a90ff0d3e2b320b0c18702161e8412540b580ea0902044c061011229ac0448c390476151c24a853500c200cc003839916620e7455f81130586121c08585a5015239b2052c6f9196a166c05240898a6a0184003864d039a02240d9861f02962afc0bf839705860af408581130b6605fc30f853701aa22344048b011082177a044c061000e193405a81a102c22b645c7810b0292022411d82ef064a044c15e824d04fa06ac7278448864b156c0e640898482068456c8b8f021600d40a4808901520abc125846d06a22ae41cc424b839a0bfc12540898e9e044c15e824d166209f40d588ad0b3202220b0c1e501d2) (q (ReplayFast.packedGroup 6 0xf34034874d1ed62d440c8819313f230f444482f30a4e11e205fc5b50e9a41041de8857016e174c390849d03762d44438819c812f00c431081cd0ba201a402d8171065a025a035c0310ba201a402d82c702e2193431081cd006601aa04bc5d1079a20aa035c5d1065a0f3441585470f3e229478b82a280cb00c431081cd00ca1934619846c80cb00c403285d100d2016c16381d10c4201ac0e6406580ca016c01981e50062074432886530c420734118864d01b61d24619857717be0cc43dd80570f0a044c19f826b02c1019602d803103a201943a68f59006218840e6805b0ba20b1c034864d186611b42e881d100d70cb4533820880cb05c40d081e51c9203a202dc0310c42073402d807100de019424284f71592033419686e280cb07940188621039a016c032857100e2193407a80bf012e0ecc82e817702e6044c03580cd021602a40a4840680d715c44f7874f09ba04341d2806a82e72a2c4f781e5094e2a640b98209079a11b4086821882ef124424a852882e7033454581e5049a129c54c8209079a11b410c8173066e0a443cf824d000607a41de819d01a505ce12685d30dd5025e0d0824113de074432683f10bae067c084810d017a033408580350292025c08984a714fa0822086c74f10121c2205fc2410ae227bc0198c39017e0fc461a819f035a393c089848f1162042c69f846c817f151c24a854f0a6a00cc1d98b8b091e02fa07ac03100b615c40f2806513de1d3c07a80131c9e137414a872081eb00c402d857103ca18840e6806513de19340358625065a30cc720406b8212415c2eb406587860f8423983d5021a07440d080e90c1a03d202dc03103a21934032805b00d605cc084874f07be17d405b82a5099e15320b9c1a1078607c42da83df0bae090405b83b30c3616c40c541078e9e33e40bb406b878601840f283d901d2174453281d10c1e090202dc03100c21d3c02d806b0b6a1bf2035c0310c42073403086c5065a00c402d84f70482019403085d103a20824106817301aa1014004810700620f3410485d108da0d1403541738e9e136415284d503fa393a02dc065006218840e680610ba21d3c0e8864d034209041968209079a08340e5810902e6042c24780cd00b60a920b9c03100c20b3c07481d10c3617440f28231056a00d45fa8347069213bc0b983c90d5508662e883450e5508361268255022635d423641cb806218840e6806500c20cb43a785b11d8206ec5a8829d0d96089412541779cbe0a7a083c1d3116101960188621039a01842e881e5067e2afc44483cd00ca19bc3a785b51b2a16fc5a88dc313c101ae2e881e51c2619ba032c061157e0f3419f85d10c9a01941ec866e80cb0f0c0308abf079a0824178846d067e17440e881a10b9203a41ef824104660194066828d01a6042c80982b5182a044a032c33f157e0bc42368061079a07442e883c30342172407483df00ca01ac120861b0412041c1d983c100a205dc2fa81cb16de0ccc3d041cb848206840c5c10b029230b20bbc0b70b6a1d3c2ff805b0a99041e0d081d1048208cc1e185c901d20f7c05b85b50e9e0fc42eb819f0bea0a84153837705ee044c15f8a7d021501960e88209048208cc02983c100c901ae0e88209048208cc61c8b0100cb0fc40d6811305ee09841bb406186da2a2a018c64d000e018403581cb043604bc0bb806b0ba2100c326800700c200c43cb82cf0396079410d80e900ca041c003820900c201ac07480310c9a1e5c00581cb0ba20b3c13284030e9e07945b887a90f4e11b419f845f04aa22040d882a50103101439040658ba2073432b800b010212543948f4d02161d3c2d582310e26019462e84d3031600241ea863680cb14e4394823109be13dc03281a0810307342e8820904ca002c118820d0102086210dc79701d207942aa8573043317441328bc28397193400380610f2e2e1c2e8826500d6072c2aa840c83971934003806100d61e5c0e681cb08da08640bb85d0843309ac10481d9880635520e5c26b02e21e5c0e680e9008e174420181cb03ca06841e58b9f0c2a09020e5c5d108060824246862d0c2e168c2ce86f91b2e141410f875b001211bc00f845282f7047c29641778e921eec08686b306d903d653285d081df12343168bd91d0102ae18281a0812b391409740318c9a001c030817701de07943cb81cd0cae01ac2e88403059e1c6c074809502f6121c01886090bb22db40ff8e808063121c0bb80ef0f2e07342e8877f0e3629bc2d1859d09be00c40d0862d0156185c2828033025e175c0b8846f0eb60ecc7478452806316ac01884df04620c2427d8033025e042c29c8064812b05dc16785d101d201c40e5809501ea0682077c79704c9035e729812e812b1c7c38b871b091a18b42eb83a501ae1bcc10c821b054a0a7404a824b0a0a03340778e9081af1c7c38b822504520a9414e80950496141406680ef01ad05ee03581770ba2100c16780e900c2001c0f2864d0f2e09940bd81cb01ea0684246862d1bca185a07ac5ab04122dc423681d301ea05c20e9c7171c9e077488481b71b7e033412541cb82ee104c2e8417b82ee1e5c13285d1080607943bf82cf00121b3c30b81a1198605dc2e8871f0e2e03a40f2817b0c1209046ad82a501aa2d740b8417b8e362db463385d882ef1c5c71b8b4a80d71934003806b0c3e) (ReplayFast.packedGroup 6 0x1c947b541df80e6000c09c803b079a00cc122810103be097e23f896083bf33cc0ef413989ee188c24f80b702710916001803b00e60f34019824d027208ac012838d03bf11dc0ef422b86be152c33e83bf1ed5077e3c380f722320a3a080cc81136900ee0018073007619a42db83830202068e1c38bd70346400445881110d99068e136866909ee068c17e8c63187215447278c8d0e32029a0d1c5b71e2e0c8c1df81a3001e03c201dc03b03be33ca0cdc9c3033500ee001807304aa04e41e68033071a00cc115803b033508ae01982d883f71d3c18485691162101426b41398c460f645a78ec0800701cc1e682c7000613140fd8139045608242e881d108da03a419a834514d108ae03984c5000607ec67981390b6e19a4153802506be01442a78489077e3dac22b8837084a12d414d822b1f2907ee16383cd03f6082413a85d083f733cc16383cd004a0d0c1af867d077e07ec12186a308ca0adc3fd41df84aa0a9c18f827f04fa009405986a703561a5c25f81230529000e1638073079a000c10485d103a2131423681df0272447407441df8ba20824236834503a20b1c1464003879a000c5d8413984c204e2001c2c700e60f3401982450666000c0ef825f16a609862db86690c461d34557868d077e0eec625882f0861097e4a8897510ce24f20efc3cd12b6098412f40038666091433482c700e60f340198547065e0d24001838106c62d4c09cc5470cd20d2419785b70c462abc3468e730776312c09c80b70e02127429081df169d0d8e1e689f0866709141e6803307060d8c5a98390848b0b1c1e684c5066632bc26283cd058e0ccc1c9839d048a26221cec4c5079a0b1c002833287270f34416439192fa0e3e0198cc8869312241df8348851b0f34146438d934e0e264e189b4870f16dc3348ef30c8a30e4454875905f90e0e2db8669020201cc3118aaf0d1a0efc1dd8f1704b622541c94381879a0d8e416897c842b055410a4359861215a4269435786ae0d6435d830286b30d5c3038fdc86af16f46dd4349884e115a1a3c30913a10cce422845c84eb01a436342079e8a0adc73d41f9956a25f2080c24f063e2a64080839283a7299c2364073840e01cc0e885d10412131423682411dbe069e6ba81128323393c3cf8c390aa2069c56f4015893a06ec00a4073879a01cc4c18c1f136901ce1e6807312a2253c5be895a80e70f341998191068a01cc49e8b7d127501ce0fc82070b6e19a40c8833f04aa22c40888e4f03a6002452b807304ea2f5a0fcc3cd044207e2170c11700a909d635c81070b620972138c56f0011064619980f7040e0f340c88a670f521e04136827483f318cc18c41918b6e19a407b86830d16190c322905d1b7207e40c88c3905fa0d1c1708fa31d8209c40d742e1832225e4760827105c227c21a3c6690b6e1a0c321905d0bae1824172433d822a14b219ac78304e90cce4be896d16860bce15b891884db16dc334810d0a8e0cbc0f484271e2d081e019820703ca26bc4b589a9099609b2103c3cd05e6081c61f85d0865f151c3cf420785e60f34343832f01ee082401881a1040e0902197c4c505e61a1c1e6832f0d021a1c5be845c865f1b1c10442f392da07444be84ed0c660bcc0e8429d8e9e3b040dd829d10110c8615b890e853b0a74066825c85e70f3418c4295852a1c9a172c221063105ee24e817a85b311dc4d040ff8e8a051c07f8625016e1efc1ef85f709b9086e10d811d0d5107d624c81f481470b1c494855901450ad649284f311d90ac62da90c4852b045c52642918f1209d2146ce4303c909864da8345128d097e75689b4849710c43254245944224fa05fc429017d090e4b082b7123d07fe09784951a8d0296122846d048603a461c867b0066373c30f819f035a07fc102824102260294123820904c22e72122cc390cf630ca121c7370b56151c097849500661dfc3898c390cf639ac61c846d048e2ac4089423d885a14a2116c0551fce09fc0ab8440844b109c324421f9b3e2a5210dc1170432314c08f4219885e170c321420d83b6430c1a9851f1ee90806216835283fb3f541e041f186ae2a2a04bc539025d010627d83031c9e025c3a5804083d343e45ed8009093a15bc294410d885a0fec5ed810c80bb01742b241cb9e3a01220bbc5bd0d7205da0dbc64305b2109c02a41938a721cc20c5c1171a6e050c24e80ad085e005a0bbc42d0c8505ce2da8ad282c3015408b852c821b0bbc24e80f5885a02fe2b58528812f13ec24f406b884e14a2032c117002d016e307860b0481015e12f82b1017100c6097864d006218840e681e503a2016c0b8849300ca015c135806b0ba2025c178846d065a02fc10440978c9a00c431081cd03ca074402d81710926019402b826b00d60cb41e682090ba21b1407480970a8e1e7c05f846d1e2e1c9c19080f51c92068207ac77f077e122422b842301ea22a438d85bb0d9205ea07ac25505e6047408f8009036e090c11640bf81d21a141358a66812f19340188621039a07940e8805b02e2124c02b826b00d60cb41e685d101d21a14415406b83ca03a42d5803301b630cc5ef83310f0a080202bc06500ae0db42f440578c9a00c431081cd00b6019402b81a103a2090430d806b0a9e025c196879f041208cc05f810d00260f8c07a410d8b6a068c24e8b2881eb16d42ee85d103a2))) (q (ReplayFast.packedGroup 6 0x1a840e141c1848e03a426482e903ca16ac0e0400b801611cc280450984ca1d72280c221083614041c98e99071d140611084f3883600f2239c00b091a18b4239826509e613e61ce8005070d13ce89a841b11ca1d7426f82c502c60d146f08b7106ee1554341822f0b123dea239c41b09960e8c1c9847306c6091c17483c907df16ac1f742e98c5a1234330832f092e05fc2b7823b05d1132e20d87c1025b12343ae82c50ee606242aa854905de0f7c54a868302590ba617785a28017132c005826505b9002e2658265001624b4491841b004f2e0c483400b899644d413283090ad212cc20d800b20c213cc4cf895722320ba4013400b899644d413283090ad21b4420d863520c213cc4ab8023001513ce309890f1e9a0bec47540278046009a265c4c909e6249c1d1892d124a1f0426544f38992106c26d84c90ad2106c3e0875d09be05242878086899315a434c84c90a922a52277c92509d3184443e44db87260e7426cc38f099f184451c44cb8c22277a264c5690d32125c11d82ee888b0e4c1c78387088a17e41e444c58c26184448640e1a0c21d7407084bd09ce1b4a1cdc731157e0e6a197c661065d130e3a6811d0a12004c22344c1937222546a444bf92a22e0c487433188361d720f0c21b01e2191432181b7043207842168317066112c64b084ad9706247a14ac939052a250a255c53508d108565fa8bc3042a2cda1ffc55f15ad064601883fe8017002c0c844a780163a720f6c00b0e09000e00181ec8937000c2a94491800617c212bc00304ad00060058000890b002c56840278016009a174c00b05d111fe0018ef688fb002c2804479801614f21e2c00307890ea600183a888eb000c27c447380064292237c00b0dc911a60058ba488cb000c274445f8006341a22ec00309b5084e001821283ab000c0ea41c18016070222dc00b1d890b7600182dc8033000c00c42d780060b5a22cc00b21e111360018760888b000c81d42d180060b42221c00319b9110600190b08863000c806441b80063e6a132c00304c9104e0058efa841f002c107440d80163872187c00b061d101e0058a5c87ff002c4e943f98016298a1f7c00b0e250f960018b0a87c7002c50243df80161e9a1e6c00b0f510f2600189ac8783002c3d841cd800607321d5c00312bd0e8e00189348743000c481439d800626021ccc00313650e4e00189a48723000c4dd438f800625c21c3c003131d0cee001833a8707002c3c6438180161e4a1b7c00312390d8e001894a81bb28b406e8a8686bf000c123804712950cbe35486ef0de2121c1974347800606943ff82d6866b05dc2f243339f9a253a196c6a506590cc60248008847b061411e432f84720022196c48d0c4e1bba011c00b00450c8e12386bc855f042c157824080ff002c03f421b822e2d6c10d41938a6a064a18fc00b1e850bf60bb821907c602dc5a8849d0e010b662b4830909ad0b26294842f02f50a462b48346847b0c5c11e428f823a1cd462d82ee8017000c005428d82721d4a13fc35d1891000e196800284db0b0c1be41ff83ca03a42d581fe84c305fc1ad839a847b0d4c1cc41818c661d7a081c2c9030202cc081422b861237da10bcac1121d08463199060840b2afc08341f38b6e083421683fa83bf089c0c78b6e831b2afc2e74151861219e40a84159885e10720a8c23d0a5a0474004414792fa13b44b6414181da02e2094c62f123d01863c083730ab2054400e821702521eba001c1410006036c0308146814b111421840618662000c0e48cf3014a065c030816308fa1f4c1c784e31f75029600180db014a051e09782090662072401984c513f6065c596846d05220bd407481e5048e16ac0ac8c59031905065c38002814b000c0528bc50a2605043398331039233cc2628c391842081450c8609141e1be42ef85b9091a2c02052c0a5066233cc019814712ae256c305875e828f02941988cf30066051c3e981211341051e198828c81ff03fc38f814682b3091c0e040a5832e000a030c4df00062a2c62c80611ef20dbc0a484850dc500ee28b849c8007000c0ac803b000617440f280a50a2500ee0018159007506463e49119128624b40f98a05042231320acc66303bd00ee0018191130619cc01d84e309da13c4115899112e609b4482403b832200cc01d84ad02b2269c611891e82b306440018e6b129a05644b0422b89c613b44c8853712e506460018673032208ac4a8826102c613b4278894f11e209b6246862d0c2e033437c8d97159233aa130c22b000606444ab8ab319e600cc796422b800619cc0c88e6b01ee00cc3e48261007609b4276822b051e2dc413f429597062422147c7c920210a360198e1e84ff250c13ac613121109863e48003032239ac130426d99e61f24419426181ee097e068845c848b05243ae41df8f2e151c55986631cd616dc5178797048a30f40ef8c38848b22f44798a2e84571a0c30b80f282b3373c2c5819f02b1077e1028e550c920e8c21841a384421d720c8c6730c3e16d42218bd482b32c8c49b4073823a15bc296403b9566000e01983cd00e6000c01d82090ba2074409c82cf02b219a42db819103460a8a0acc13901d200c43458101909e090201dc00300e60f34019878b007604e40ef81590b6e0644080825f19e603dc23b8943025224b20c8c1390e9e08ac5f98e4f0322) (q (ReplayFast.packedGroup 6 0x1e00585b50c3e031c00380e300ca01bc2b7811d04aa070417884c318b6005417781fa800f031c089800b0836033c29a83c5039a11b417f801b000e0e02067c0c7019e039608581cd022611b417f8247083620a409740cf818e106c005811301ca033c0a281cd08da091c2e880d9025e0c44096826504120d146a88de1035e2dc2096c5b50c3e02d40fb40cf88da0a440b8812f019e14d45b9810b025a0f12067c12f052215bc0e680cf0216272c104817f0769039606381cd0016187c20d822b01ca14d42a48a9502960f120d7ca8708c20eb2072c00b10ea187c2da85250012187c2da848715a615ac3a687e101ca17f40dd845307ba045433b81af141d08ae43a861f0b6a06de3a68f66819f12340e685d1025a14141328209068a378454385550bc5031e00580c7036e099406780e3039d07ee08e856f0c3e16d403984530e2e0ebc5668bdd01d719841964065819e038c30f887500ca0054075854905de2a5414282370011005630f801481d70194147861f0ad608aa032c8750c3e16d424680eb04e60192075c7170a320a92032c48d10ea187c2da80370a222b34260867700aa045c03281fb0a59033e071861f0b6a033c2b7811d056a0054039841d0a9203aa15ac17d023a15bc24685050a56167c12d82ef06ca316a067c875019e0a141474237846e1bc2152c7170b221272147c8750b6a187c2928008850b038c30f85b5090e15ac00a822b04e719dc177422b8b6a14b4294811701d5033e43a861f0b6a1234282852b019e1c5c566867709820bbc02a858900ca07ee2b58432819f16d428c80ce836f08ac0db835504aa0a3a0dbc61f10ea06dc0c281fa8457038c30f85b5030e08d40db822b0a8a1294177422b823a15bc03982d508a61c5c60180e4836f187c43a81b703f72a5437786f1091623720dbc549062e1cc434d40e38c3e16d43a5856906122b4c2bf80cf023a01cc22385490d4a19840db40cf8c3e16d42e086c0818f031c0718991019e09945d440cf818e0e4449b894d05fe033c0fd89051b82260a0fdc0c7001604b4094c1291305038e063800b0c3e16d420d8291016a25cc48283f7123d031e00580c701c6068e49483a302eb1f0436e40e387461f0430f85b508360a4405a82b50eb9031e005841b018e099407181a307560e1c1b1844105ee37845b8847d048e31341bc8461100205d45d983a082eb03640ba83070739068e071800b018e099420d81a2839f106c0e741a38346187c24681c791ca1d740b18345189a2dc411786831d2a0082071c00b0b6a187c05a8291018e099420d8244816b0c243a584fb0169031e063839d038e038c1c741f7830e1cc41618d2904e20b0c3a681870e620e6c2d18abf0b9e1b9c38f80e50a51071e30f85b5091a1d3428c8a41001205fc2b785a30a920bbc54a8d9c825b12343b981890ade152417788750b59031e063841b0f8204b40d140c7818e0a440c8c38f073a038e2ab836e818f16d430f84f306120a443a584df029202d66f680c705b1006e30f89b90cc2006c5dd8d4a8017002c05a81cd0226038c13282090322070612a85b70cc2086c0868c3105e2002462d80f105de127403940e3816a03a42e88113001607840f284030b5609040e08171050a04bc12081c102e2124c0f081e50b561234316823502160b1401b80a9036210541e184b70aaa038c53241b1877e0eec78e89cd16d6045c139811e81c70d4412a8235058a18b425d85ed017a06c40e382a501c61c540b78acd076a3c740fb873a838307840f2812f099207040d0814902161854054803501be2cdc05e81b104aa0d443a782a481c318542d5844b042902d620d80e1134e02d44b08265083612b205ac983016a269a0c9c4cf12e50386070892707461f0475d80e107461f044968927083615a40c98923099e1f5c492822b11d9064e496841b0992133c49240e1883603841328193088a11ca0c9c0e104ca064c4ab897903f62d0c4b441fb8ad20bec11588fa832703840c983ab073a07ec5a1838e83f715a413282fb04560e820c9c3090ad20384132841b03261d747a681488327002c070819304ca21f417d861311d615a41154193832613dc0fd44738c72261a222c4f9097e0fbe43e80050c2624420e7c2c50eb903860708393122a25e43e081cf073f00144c341cf872613241cf896881c3002c0f081cf07de111420d87c101c10fbe00581cf083608d416283ef07f3308c1b743ef839e132a11ac773030e06242b5856f05de08d4004429b873a36c448741e18b6e198410d810d06a6078407886a9093a01cc2a281f383e60bba0e7c00b099207040a484f30742070e642838e838315a40c38e7709f61684245848705de3c741a981ce832713a44b1400b8836002c4d385d10326099425841939306174405ac4cf12e6132437d89908017106c005811301d204bc23682470046070c0b88493016a0fbc0f240b5825e05c42498113083607040d084e101d20f2c25d80bd110a15541fc87a50326042c0ab8b730a6a16840b780b4832704bc0d08187079613840e682c3048203e430a809d0bd63b340d88193157e0a6a1fcc6610b6e106c089812f03820fe41e686830c8a190c44a905d0bb90fe601c8240838704bc18485690836044c23681cd05fe091c7a688290215008e0e682ff04ca082403f89cb068a2dc4011837907f2) (ReplayFast.packedGroup 6 0xf413280270082187c02c814908361d740724059891a13dc1ec8f7e808315d4036861f0be613ec0be80cb00822b6407d88e9027e168201ec00b000e009c0958135007a04bc08581490602073201ec0070016009c09a812b007a24dc4c18973120a2e2430e891e807b009c095841b007a0e8c49289270f82016201ec0270aea05fc30f8173007a0d4c446808781aa202408c403d804e04ac20d861f032216d401e84df010e127c57d41358c3e05cc55f8134804f187c0b9874b0b6a002441d85911482023c696400b800e009c0e681130016099400ac209151a04ba005c02701d217440058007002a05c42ac812f06d6010e0e6812f0a7205c408981b30c5a12340c48773030e052c1aa816502ce365c02186ee82cf0d54316866101e221042ef83bf0776072a0a5c773031218b40b885d10ab20cbc286840303ce0f0419f80438586010a00ac027022607340058007002a04bc032c8c9021605242ad405f80ca017c0328a8d097d01960b1875c80bf031c4bc402780be009c1c8893712c209940038a8d1305009e02f8265083601944968027124504b630988ea818f14e42e3406580be09940038065072625e4546895680cb017c13282dd0836001c02f8265097e21f43098a8d1215017e20d805f134e06bc02f89a7000e002c00a89730836066202fc00b000e031c1d1892d025a24a40fa892500be0192096c3a3125a005427740c78836001c06381f7018e002c003812d06aa04d40a583a103860e4a0a5c14909e504d62ba817f09f6032c73b85a102da122c09a849a825b031c20d84db018e002c20d87c1048a061c1f9823919a62a0c3048764818f002c00380c7002a11741c9841b07f100560958014818f002c00387c1018e04ac239805f8256017a063c7c1002a11cc032c01500bf1f041f7829a802b18b400a8065006e0df402f8f1d0716131a032c01509ee18b4246841708320f5424d8009047208f202fc773030e3aa4181400b80be044c2e880e908da002c011812e8017017c236811301d21744005800700ca052c0d0406582fe0734089812b025e05c429c8b73021606243b9800302d205ac16180f9072e04fc19d405f800e031c132805f00c9033e29c846880bf017c063839304ca106c115405f818e099400391350946033c063826500160514003841b007a137c43e805f01b212f41998611068a00744b240d980de15d462e80d502cd017e20d803d226a0fb406c812d00be12cc2ac8de102c504b689a8e5312f1017e01e834b0fd2017c40b8e5309e9033e0638265019e001a063c00b0836031c4d381a3134e04ac0d740c78016031c1d1892d0f82249c1fa892902561a3c492412b82fe123400d40c78016001c20d80c702560e4c1ce84d9025605fc246801b08ba0e1c1ce812d0a6a3b345b9809d074214143b98169058603f2096c17f091a006c1c3862d073a062409683a10b6e19845118ce282571f0401e82ff10fa04ac2c786111ca6258a095c4df05fe12ac87340c782fe106c1b187c1018e24f4246840b003715d427b85a48017001c00581cd0462044c2e8846d048e0bfc00d826504120d146f083b716e228b451b8a8706ee07bc09584610dae14ec58e401b800e044c00d81a101d217440a5c12f060a05c43a9812f0dda073206ec0310701006e12380e90ba218b40978023065e07fa005c41b0016136c005841b0036073c49b401b8016106c0e0800b00361f0429a8b1d128613a449d400b883618b400580dd07460e1c1ce814b065e0994002414b86c6091c0a5839081bb002c06e893702ea24a206ec00b083603744d381af93221bec4c140dd801618b4246801b0a6a001c20d87c1035e1f04316832f025a1dcc2868eb103cd002e00d8535000e106c06e8391126e25344c182ff00160994729400b87220bfc4c18bcd015224141c087730c9a002c18140dd883603741d1839303f60994115c21d20c107ee1ce839303f60876309836e83f72e2413683a081bb006c29a80dd125a21f4309890681bb1f0458e81fa81b31f0406c84f101b907ee4a1827510f907de0688393070e07d41c740d1844200f200dc0d104ca006c20d81f7134e3b644b941f781a2099400d841b03ee0e4c76c838e83ef006c20d803d0b1e131443e41cf925a087449240d18036106c06881c1934e068e4b98199899e260a068c01b0836136c00d841b0f8200f426f8149030e21f42d086090aaa0cbc1ef80f309da0342063c943127a133c49d401b8036031c0d18936818f0664132801b1762073c282862d091a06bc0638362835f106c0e34199803618b420d832f031204b449b83a312522ed4476412d825a0e440b7cb47129904b6162812d048e00f40a5c393070e0e741e485ab063d04b61b188ef176a24fa00dc0070836005400d893707462484493857d1245006e00a826509ee001c00d812d05820e42096c0cf0836031c89a875d1ca60376123895111ea0d1406e40cf86c624f429c8256803700541328007003601961c881991305006e00a826509ee001c00d80c7226a01942db8e5304bd031e316848d07260eac22082f7189a0de4117816f0b3e15545e183c90cc21aa43784065800e0054132801b226a01942aa8de11ca62542032c4f70c5a12342cf8183152a1b0c76b8acd00a9006e1b1894304ea1d9200ac4f7091a32842ce818506062a54005c239092d)))) (q (q (ReplayFast.packedGroup 6 0xdcc04a80e103c902562b485b70096014c1fd866d085e10b41a980ac801f000c02181d101d2016c12080d505a6174434582d1039a0dcc27b8095001e18840f283df08c610ec2af8d7f0f5d003e00185b706a222c47278a5718c603c45eb8317001d02561698003008607440e68373012a18840f2843b04290256025809504020fea04ac30900960c5404a404b861215a4177804b02c1038e053873c81ab010c00182d108360a8a060ce4903c902e619f83cc80af0dbc30c875e8087010c3f780d50182000c1688057126224a405c86190bcd015e02b80d481bb0d341ff40d58182000c1688420817f0b0c3a6818714b20a0c06282811e3a06ec2a284b5093a02fa060c04301820a340a040c18182037406a40c180060b440018043030e030420d8210818313ec2da874b0181035600182d101aa000c16880430b6a1d2c20d818709f61d740a380c1971a188c70983d91ade0dec1948d0110760efc22f83e50181037600182d1083603743ca821681bb2b0447540d591fe1e544be40d195820dba067c6230bdd010e001841b019e0e8c1c983990c16010c02b845d0ebd010e06783930086000c16883a30732182c62c83a117120e72067c043019e000c23a87cd11fe0b4406d80d1042607c44c5858312f903461598ce512f9033e00180430f9a075423a80cf00ae246400186130f9a106c1ba40cf8006010c62c82d08087025c02180571259010e067804301a224a430585e681a3025c153874f02822e3c0668ad915922afc2c28da91b7e1c7c1fe848e819f015c04b40b784423fc205ac3090ad23d32056c315041a318c0bd40a7861e11bc03f86d880bb0554406881b00ba0d3a04bc0430836066a021c00308362684021893080e701cc07a8008812b013c0ed866d2046029a035c563069a2b5a025c30900d5010e02b8476807b0b844e640079f0a4182001c007000619040038cf30007001c05c8003004f03b43388112800700f4003841b0006036c0d281c9004e33cc27282090646079415585ab0216316401cc26b03d9009e00181c9000e009c05c80570ce1000e003809502260abc04a8113000e18fc025809502e203a42e882cf000e1b4405c8003034204bc01c849309c218541e58d21078e158c3d285eb036a071421c4039809602540b88007000603a405c81a10c2a0f2c2e882cf007229940f24039825e124c27083cb000e0a9c04281871a5202e4089841b0cc2348425d83050aaa02f40f080f908da31b401c83cd0d06190c2168009157e05b2001c007054e021404a8113039a106c0c48535008611b417f80dd0c5a14140c48187065e0ba4064800301fa2b345424043812a012c16780430469025604a893707461f040258929125a001c05c86130bcd025602b8006809b0bac5308f1d023a0ee408f404b800e012c089863f0226001c1538021055d012e00382a719e60504010c37d0ea5001e003804b039a00840f581a50062036c04b804c8097012c00380878d5a16d430f807d8e8a17a431487b680bf1d143568f6f0c3e16d421a82e7059a29ec1b6404b80fa106c025800701b60724010807d0836021c20d805e810f1f3c23281631e5901f60038733000e072401080870756164c1b182f706be15cc06d841b07260e745e684cf01520e3c13183a10c5a1a64575819f0006060c03e4087800e164c2b980210392021c04a81490037123419c83b10035025619887cf12a224e467288f0810f3164003407d952a325402a407b97060dba036cf8f1edd013620d83810399008600381c9034a036c20d804700420734018846d025e0bfc016c53907010086003835d1892001c01081c9083600b4025c39308ba0fe2016c047004e0b14016804b19ca25e4611890e809723ec61188ea805b250c49e88ef009a2422013caed058601ea010c04b000d002e1e88c96800f106c003872f0e0e03dc16382cf039a044c2e8808901aa002c132820903d60084067812e8043187c2da8231039a1b4407182d9016a11b426f810b068a04bc054807f004212bc018843f00fa18d4016400b800e0b1c16780890aea187c07b803d02fe0d6c446808701c9001e013800b000e01b41328095015a097401b80b704aa187c28b874d0b6a1234051851106ca3002056c09500da09940058027000e02b405bc0b7039a005408940b78836088470f40ad8c3e1d342da848d0a0a06e429580a301920d944048666814721d40db4095804e01b413280ad000e106c05b80a301f6034404a40fb888200741c340b7804e01b413280ad091a0994013800b0c3e001c05184910836071c04ac095041102b65d885d080db01b4013800b007a01041ad817f0e9a187c2da8153037621046968d4b141a05341d28aff0e421b84144826080db002c013803d008205fc01b848d0a2202dc036835b0b6a2b345818f1d0476043a036c48d001600f401b8511016e009c3a6800700da0e440b7893680db187c2da82c50e4214c469683b3015a13cc036846c815b0b14221406d8226075c08540418e9a187c2da8875036e14947b7815700120f742388f4b0b3a1694377813b152900f60c382c31a5200f4037835b019209841cb80f9047604f4141833a807b1d3430f85b510ea00243f08f6f090e06ec1ee86ef096a2a5405680f8804f002c30f874b007a009c2ba804100da223412e825b01970d94698406d8016) (q (ReplayFast.packedGroup 6 0x21f2013c051004e260c132865912c2099405a880a818f000c33085b70432190c1298721093a06ac7b585d90c5a417205fc2ef067a0152013c05104ca02fc4ab8979073e02d401340bf80a2099405f80c701ab088482440c790fa184c028826501ee031448589091f4a2dc2062c0030b6e198407740bf80a2099407b887d0c26025448589091f4a0d14656405180a20e4c05f82d100ef01dc1cc40bf80a20e7401983930052136204ac3090b6e0052028c72300a2269c05f80948183000c29c88ad013a2fb45f884f1132201fc48240bf80a2260c4d387230052064a04ac2d10711014605f80950f821082011c54500a2008a022c045085e1972022c45b0aaa14b2011c5b70046109c0228d5322950116037856b008a114a05fc029010221f201bc00300a2013c0c28327045900a6001847b057a18b404b8037017e01441938029128a0eec55f83cf082902fe0018097006e18b423d8a95074e185c24b83bf0472105408d8c4e810702a404140ad885e094a054c003057a01440c28549128a1cc455f40838006025c01b82e90c5a11ec54a83a7092e185c2a283bf0472020c22b846b0d9d029e0018023074d025e00182bd0c5a09341a1871c812b21f430480211f0a000c27b82bd11aa393c62e8891002a101486340938bb62462040c4c50a0d002e00185b71c9e0af43a784f718ba159c44883bb0016134c1ed842519aa2afc450407f80062b543a94021800609343a782bd0042404c1c28e4f010101d60018309057a02d4809844880c310bc08a404b800615a43a782bd016a11ec1c28b1b2026159c0d682ef1dd60e9c72e842308a500b600182bd049a013c1938d9f1fdd008e02985b71aa6109c7724015a062000a008c55505a9003e00183090e9e13dc62e889106b1000e008800f022618fc0018011039a003c0f582d7002a174406b80da802b003c0088209039a00543d18003058e0b5c09781d1022605c4118847d080e11e40714015800600440e881cd001e082408982410466008c2368d51067e0052011c0030022074400781a704110056007801504aa0a72008c00f19e6008c0018931002218644834023800600b41cc8023008718641b7402d805a003c679800300730b5c21040118006003c008402d805a003c679801500060b5c01186190c66243c067879511d500b6021802d000600e2021c00f19e6000c16b84210046005400182910c6500b6007800312b6008c30c890a8047003c0018cf300210056001800f05ae008c06d82b9005a00540e64039818e25f2011c02d0226003c31f802d0ba203a40078113059e04bc011846d007200b40e6800f041203a400181d10ba205c4345811304620b3c16b80a708f23504203873c8073095409781cd001e07ac104811300060b5c0008093151a188429a8569061200e42178528807316dc2b4804b02a205ec76181a919cd00b60078cf30006003c16b8096804f1f5c47d401185ae106c830400f8006010c0078011048208fc0134011801e010c0088043007205c4163800305a200b420d82a300c202fa01cc02d001e010c1468010805b010c089841b01d200b406d854303ca0c8c2d580390086003c0168c59002100b6021800f00220b3c00182d10086174407481d1039a106c0c3802d02e20a8c50d80c505ea3c74072862118e100b600182d10086106c016403587ba12d2016c8c9054500460138240801f003c023800f01b6010c0018113039a106c23682ff005a1884008402d8a86003a008c02d025d003e0218113039a000c20d85d105a2003c39782c7059e0a34120810b002204bc05480750c42103417a8d4f06a209540858291061215a40d081490eae00d408e80df017a0d8203ac09506ae0302008c043001e0b3c163828d0216090400182d103a2044c11881cd06e611b4097807f01522c7419585390a7e196c14886d9034205244018035024a01d2007c043001e004406a80ad02e2018609780430ba2000c168841b03a2217c0f2855909320b4c08983730e9a09541a883a90d061a4c34882cb003a01843d784e1028a09e40d040ad8086106c2e8800305a2003c00880d5015a044c060c1cd025e14e424a828d0216052458c40ad8e9616d40e6862309ee0f6453b837b1bda180c34183bf1c9e3c746598c6a80bb1884026cd4f025d004602185d1009a068402e817100060b440e884070482186c008806901aa0b4c0f281cd0c420dcc5af85631c861ebc10786d4809b017400780030022035431185b50e9a09541a880bf006e01340de8a070a3501360d8835104aa188c2da83e7009a32242eb405d8086000c2e8801101aa079416881d1022612cc1698231039a0dcc0978b5f1c86029c02e4011801e03540728f1d0022043419a835303e61cb2008c0e51e3a19b46a982ef030a045c0a1818b0021003e00182d1008617440e880e9001e05c450d8043000607442e882d1025e003c056846d02e203a407081a1018200f4072c5450b6e19ac213810d03d10386021800303a21744168812f001e02b40b880e906e603840f2805b080e0852070c043000607442e882d1025e003c056846d011a00f678e803d03b62daa046c54501c1004669b8d790022023467a807281c319ac1a440ad82e208c40e6806580d6101c105400f8086174400180e905a2044c06a8241001e0684056812f00ca0732056c2d30086) (ReplayFast.packedGroup 6 0xb44078914504ce103c011815f09c6214407b87e90167037410540af80fe00d416889a1201225f2051c481182d0216001824d074e013c7f3407789023d6a037c8ff0576246201ac003010a0014153874d049a01bc01285b50c3e03d446a807715b200d42e785c1052e05f40bc80f9152a015405783bd17a900d6001861f11aa09343a686af1c823dbc01a829e80ef000c30f88d50b6a12342828077014502266d3822716de390461d81bb1c9e03343a68a4901f901be001824d010a1d3400282a708f601bc2da861f01ea006c01b8055152a150437782d50d5e048443a406f810e01bc0444087800609341024085810e099400282a7004a090c06080d10122000c00280d5004a0a9c04290750c12020430988d517b22b344858909121e0154059818301f212d4020864d1551035648a82b712ad034635184e30642058a060c003049a077c3a782270ece033427d909704fa0c0c1b8815d1e4e135c26a80b30862036420083e504dd02461d582b706dd021e00280870122025e1d082bb06dd02460438393000a0a9c04b838f072201fc03e81f5070d021e0108723000a021c001847b049a02440108005054e061c04b8081010a00dc54a83a700a2269c4c889731306034422885dd018209ec07c80bd817a3852068cc830b4501461108050812300843918005054e01f4043c0570f8200a40408bc080fb000c23d81871a5201f42d1854505de3cec11d885c80fb15ac1384057923e0aec48240518e460922020c62d18c1001e001874f1cbe080a002c051000a010403e8387000e0b5c1cc807b074213ac0198056800f0104043800680fb001c020800500fa1fbc16b407d80821ccc003404180a201f41c38041071e139c1b7861d0cfd0106002826500820b4203ec00500a20b440038537032100160198051000a03441cc400580a200141c7836f00661c3a02cc13308a5001602880070c4e0e7400283870be60162028c0070b6a024402882650552187c356807c80a3014439180d5042102b600180ad0e9a03ec081849d1aa6004c0dd82511096140c09b81570c76169c2d084671e45040e001874d049a03ec04a82fd093a340429780131ed615bc0ad81fc81ab0144003861f2092000c62f85b509be0884727856d1bd9024602880d502060b4404887230301040e06a80510e460842048c14901220882056c003061215a435f80ad0a5103be08c800281ab01440038ad901de09fc09487c101aa2a54081904881ab000c00380510c3e317c13f80ef02521f041ca806f024a0352094c91f0c3a25ca077c00700a209fc07741258006187c2da8e4f0ada1bda013c003057a009c1ad8396824305a4101402780061d3430f85b50bae3cec58683bd0dde1abc01388748207000c26f810306d1046615e835d00f20fa4643411580060af4126874b0542291426e835b18fd044e001874d17e5043e1a382d081df03bc3b240fd80061d9c5b781bb14ea02bc84640ef8f8204a2076c003057a093407e81770319027e001874501b6188c2da86b70a16324c66385fd17960f5c1e9824a80a3027c02882a90842001c04f805105521c8c06780ef158203b2083c0030c4616d43a680fb093a06ec0d58cc7194a140a07dc5af0005014600387ef01f6027c168800700a2000c31185b508be0a1c1d38b0d19521082028c00301f6027c16880070cda19ac1268fe700a100ee00182bd00762ca207dc09f05a2001c07d805081fb000c15e824d0e9a05dc55f8203052633e408388630376002424e802f02d2056207dc003000e09342da80030c462abc57285d8813f001c02082e7013d03d600185b517b103c65d1893c813f0104132800700a2000c003824d091a189c2da8505057e028c28b807782fa032407e852b015d0106003801b8006006c15e85370b6a0104566883480a30da48244027805e080a00dc003049a16d41564007800e009c1d0801b07320e4c3058033029e0e72013c0270036001c1c9807b05ae01da003c01b0e46027c1548051000d038e00181090dfd0146071805081df0aa47d740518036027c154872301da066c04f801b1342184c02840e38036027c154842101de009a04fc0e30f9a006c04f8d630c1612a434e88fa81c7006c04f8723134213f409040df8006093415e835d00f229fc016845509420cdc1d38b1304c2063c1df8ecf00e208a41f58cd50f7902460c3857309f6024473b82691df1027e013807b8056000a028c09f12b5006e013807b072601441b780df0742006c1c7803307ed006e1b7801b01c5037e03d836f00a20e4c05a838f01be13b41ce40ef8682000a071c2c501bf00cc611407b80f6020406f807b00a2009c00d82c501da184c07140ed91d6243c48587cf0fad038e232904881bf014403d8081016b000c282848d0c5a09341a182bf01de2b345ec821f1cf2134423f85a680f7009c028872300f602d400d81490ebd006e2b9801a816b1c8c162875e80f7009c028872320c21d7c3e78c5902c5014600180c3004f00cc013805107560e4c132807a804f009c0288265016a25344b082f91ca6260a05ac0270e46014405a894312ae0be459a8978816b009c391805104ca037c05a8b830afa243a070cac914e9037e714887c816b1c8c02882650529009e391805104ca009c1c680270e46014413280b50336268206bc97909e223ea05ac0270902))) (q (q (ReplayFast.packedGroup 6 0x100c01a802b017203bc78681170116044c02a402b891a18b433a8545077e01040a3841119b205ea012c0050ba20b3c23680110412099459c800508da004410480250cc216dc13285d1059e031c32182190e2e109c062905d1bc204fc0a38555017d0046002801902e204bc24980e9018201f405480830286042c09e81a10a8a004473840198032005c0274019800a0064104846d012a009200cc0190095007e341801e804b001400485d1059e076200cc01701020274060875700fa148c0458120802b00141184009839a001600a8009000a010c1cc40058032001401f802b0013006400483690e4600140448025008e142200cc005008e005400c821d0725006601c826500120094824801500be002400c84f1025901062dc804081231adc04e82cb001900560028047002a00ae00483a1073a00e4015401580121c8c00a8765001200e40124089800a0204004874d0182037409d80f309fe296200ec61f0b6a0274061849d00e606ec0958b4f141e00743f0808918820bb2047c74d0b6a187c35281b90236023c2fe40678186127402bc1bb0249014e077809d1e1a0bac08b8820809f1d3c04e8309009e2e142dc8405023e026c0a280b50a3a33d4374405180a601dc067404f861222c2009c5b7012a22c472781110026051c0528bda8073001404080090ff204ea015c3ab04ca1f5a00bc017012e027410d8859002d007608e86271e161c3457083d3023d006600480d6802b1f044c1890500ae053a004c02b00120e640218009002a00ac01982d701224182004c0090c1200e40158005013a01442da874d0032028409c8129089e17543198411036e036462085ce803300243048039005600142da81270bae0efc31940098e46005401582d70012305c02740098012024c00e801500560b5c00c89748013007400280390e9a04a42da80670c9e193400a802b05ae028c093800912f6245c20782b7138100264368d0119160022051c01d002a00ac16b8f448127001401c809d00a216d43a681290186049c24e807301f206ec67680b701ce0b7c0574039807200ac0494039800a011c00e8015014600e44b08db5132100e6033801d0e46005401c80d10176035201cc01d002a00ac01c40a38e46005401582d7009f013c8304067803a005401582d703f10076002809d00ce0014015801c80cf019c07840938146024a00ec01d01c504a61b2812880570014023802a8007102400141479ed6000a0a2c4490005049e093800281430284001414388f6000a0a0c561000504fe54e8002827b0e9c001413b915a000a03cc079000504e65b48002826f142c00141358406000a058c0b1000504ae62f800282533cd40014125980e000a090ce750005046614c80028227375c00140fda156000a07ccb91000503de1bf800281eb3cec00140f3a026000a078cb6f000503be73e800281c30cdc00140dd95ee000a067ce7f0005032e46a800281872ca400140c1857a000a05ec24d000502de13e8002816b09dc001409d849e000a04bc31b0005022618e800281030c4c0014077835a000a039c1ab0005014615f800280570054002802b006601441b78015075609945c1839280a30054132872300e60144094824320c101460398005002a0144015808080a3001400a80510057000c30f85b5049e0afc093874d014219d4015832480a3000c0398005049e005413282bf0686049c33a80510a96077c5b7874f1b4e032c6768195067e39541f18ec913be03ca039c035000901be00186610b6e30c42858b9680bf243c3098978802f0bbc00b403580060d0c5668126803b000c15f824f16de1d3c6d380cd0196038200bc003049e086c00e801680570d9479a4017893a005c03984270fb90076001821b03c634dc2e28e7d0cca089200cc539090900560018561000b001400e8025003a00540028035003200ac0cb80768057001400e803505ae0a9c00a802b040d00d600a803500be065c040405f800600d400a8005003a0a9c01580d10d46036c048804f0e92093450487cf129e017c06a8bed013a2e4405e8e86806b007405a402b899a000a00ec003002a0014153801d012e0d7403c80c301de01bc3e680df0c66042446a81bf04521ef42b982e4803b000c0158015800a0a9c01a82d1002a009405b801d0c66081c001824d0111007606080b7000a005401280350032090c16880f7019e034435183190c32242c1a287fb003a041a060c015000a24e415b8908816f001400a803500320b4403b8207000a005401282a70181013e190895080330bcc4ad4015800600d41688005054e03dc019801900ae025c0379013009e00542da8369016e1134304842b0c32037429c885f16ae2d8c48b809d076610f445640dd8b6a127408940b7803200541b4803505a204e4319844c802b001401a801900de0054051c60b1eb5005600c8015058a00d4168844c809f243c15d88f4808b000c24e83a71e76013c2a488ad0c0a011405840158006001415380192026159c72785b90029006601a80a307320dbc30c82d100fe0062051c003010a0934019803505a2001415380a3031a0a3406c8633016d0366241862307ae0efc20840af8a8a15ac20f8452814700d4168807f015e269c4c880a3130502be01a82d1015e01dc06c83188047122416880230a8a11642aa8af481b300d4057808500fe) (ReplayFast.packedGroup 5 0x11b4005801304120d140078001000a002400180bd0ba2043c2de809501f6040c163849d1aa601cc0dd80630a9206742aa80ad0c7a0162009c001000a004400185d1021e001c0b882c7080e0014009812f08da000400180110012005408780b28027000c06080bd01da046401d40078006030405e807f010e03cc03886b90ae20f8472781150c02001c2e980e08017000400280090006174408785bd0c46041c1ab8033025e14e40b88e670412030406587e300061d342fe81b707ae0f4c01781348007001400586bd0012004400280030412002c06d800f85c604ba005c001000a0044001820905ae03a42e8868b020200040028009002204bc01980e90ba21a2c167800305ae1934310800b02e2003c415800501ca04341788052801f0014008820903a61742005c00100120014310864d012a004c29c83c48007000400880050016079400180e901820d7403c800f0342042406581bf04521ef42b986de801f0004001807b01bd002e2a18002800f034c0038e4f07b5000e00080050022002c07485d10d160b4408280010182000c08480cb1c9e0512005c011000a002c0f28003034203a403a86de8017000400280110006042409b82d10ba203a40608095019605c424e82ef08261554164852d0a52018405340038012000400280030ba20b4402e8001000a004400180e90ba21a2c1688105018201fc079800a80070064060801b001e020406e8051000604ea007c00500020044060801b01e6174400b801903ca0b44074805b08760b3c007817107da1a2c2368e2b008a01ac36d8437102a276a00dc00500020b3c2e881410046021200cc001011a00b409e401780020024002864d0c42023407a85b7018204ec09e808501ee00f40798c4b085e02c2008c001000a0742000c001032e001400c8001025e1744132801702e20b1c00e855900220684270882b0d061d340364011800a006400e8265003600c4008401d800a0024000801904ca0824019808f003a00c4590846c803703ac00040198012005c000861f017a006c0608143025600dc54a839502fe009a00bc0010c3e14dc05e812b1d8100460048005025e14e40198382800300140048011002e08240d28031008e11b417c8000802f207c008c00501d20b3c2e88011003204bc00b8265004a05c42ac8021000a02ac0028009041218b4246801f00dd00960028009002e0994008812f0ba200940188d4e804b006433080128043100c1ef4019800a00240088033025e14e41e28017800a00442e8802102e204bc07480290155004600285d101d200640b88025002e079420185ab05b600141678019004a004413280170ba2)) (q (ReplayFast.packedGroup 4 0x400285d105a20134003800300020014008800b048216d4007874d017a174403482d10562127403981bb033a0774608860900262d9c104401380061d340608280801f0014000800b0012003c2e882d10099003e0038009000a0004001846d017a1744034800f0412355435f82c6801f0014236812f001e000c06080bd0612021c2bd8115019a03cc07080d300ee10a417784531cba04c4099813a801f00040028011001200542e882d102e20b1c032400d800e00140f2400b800e002400080050c41001e001800700160d9c04840078002000c0028009001e043c019812f000e1934253400780020014008800900060054007800b0562003429881710ba2156416380070412043c0098407002e0c2c1868019086e1b6425c40198006001400080110342002c1588241024e2e2c085822307e1005e0008003000a0024007812f021e394a009c003001621b43a68623155e14cc1df83bb06ca03bc024400f8006019c005400d8006002c04e80571d81001e0018007001602043a680670562030406e83510eae2964631809902460324431400b8006004c007800b013e1adc3a280db0b7a02f407e85310b9a2f3c6e185fd001a0a2c08c40138006003c005809f0d6e16f412c86451c0237d45e5905d027d003e00180ff0017004400480050ba2) (ReplayFast.packedGroup 1 0x300021fbc0034001800a000416b4005801a00240088005001600cc3fb812e8017036c003c0090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h84 h91 h106 h112 h114 h122 h125 h128 h181
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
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
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),Z1832,Z2643⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3952,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1319 u122 122),Z2038,Z2803⟩,⟨⟨Z578,Z4029,Z578,Z578⟩,Z1490,Z2259,(R u57 Z2917 57)⟩,⟨⟨Z777,(R Z4121 u106 106),Z777,Z777⟩,Z1615,Z2422,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3757,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1148 71),Z1881,(R u114 Z2675 114)⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,(R u91 Z1372 91),(R u121 Z2106 121),Z2824⟩,⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2313,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,(R u65 Z1670 65),(R (R u112 Z2484 112) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1214 u84 84),(R u6 Z1925 6),Z2742⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,(R u91 Z1405 91),Z2198,Z2849⟩,⟨⟨(R u70 Z679 70),Z4081,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1536,Z2348,(R u121 Z3028 121)⟩,⟨Z953,(R Z1741 u106 106),(R u121 Z2529 121),Z3265⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1290 u154 154),(R u7 Z1978 7),(R u114 Z2780 114)⟩,⟨⟨(R Z552 u140 140),Z4010,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1459,Z2225,Z2889⟩,⟨⟨(R u71 Z723 71),Z4101,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,Z2399,(R Z3077 u188 188)⟩,⟨Z1045,Z1789,Z2594,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),Z1837,Z2647⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1350 91),(R u112 Z2048 112),Z2809⟩,⟨⟨Z596,(R Z4034 u84 84),Z596,Z596⟩,Z1494,Z2269,(R u57 Z2922 57)⟩,⟨⟨Z786,Z4127,Z786,Z786⟩,Z1621,Z2434,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),Z1889,Z2681⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,Z1386,Z2130,Z2835⟩,⟨⟨(R u6 Z642 6),Z4053,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1520,(R Z2323 u125 125),(R u57 Z2952 57)⟩,⟨⟨(R u114 Z878 114),Z4158,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u65 Z1679 65),Z2488,(R Z3233 u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3914,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R Z2751 u125 125)⟩,⟨⟨(R u91 Z506 91),(R Z3994 u106 106),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1413,Z2203,Z2855⟩,⟨⟨(R u7 Z694 7),Z4087,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1544,(R u112 Z2359 112),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z974 u148 148),Z1752,(R u114 Z2570 114),Z3271⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3935,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1294 u154 154),(R u71 Z1994 71),(R u114 Z2784 114)⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,Z1471,Z2232,Z2897⟩,⟨⟨(R u71 Z730 71),Z4107,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,(R u112 Z2409 112),Z3098⟩,⟨(R Z1054 u69 69),Z1797,(R Z2618 u179 179),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),Z1846,Z2655⟩,⟨⟨(R u65 Z405 65),Z3960,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1356 91),Z2064,Z2814⟩,⟨⟨Z610,(R Z4038 u84 84),Z610,Z610⟩,Z1500,(R Z2297 u173 173),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1630,(R u112 Z2466 112),(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1168,(R Z1900 u69 69),Z2690⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,Z1390,(R Z2142 u170 170),Z2839⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,(R Z2327 u125 125),(R u57 Z3000 57)⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,Z1687,(R u57 Z2505 57),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3919,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),(R u70 Z1949 70),Z2756⟩,⟨⟨Z513,Z3998,Z513,Z513⟩,(R Z1427 u84 84),Z2214,Z2859⟩,⟨⟨(R u7 Z703 7),(R Z4091 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1561 91),(R u112 Z2371 112),Z3052⟩,⟨(R Z1027 u5 5),Z1774,(R u114 Z2580 114),Z3279⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1300,(R u71 Z2002 71),Z2788⟩,⟨⟨Z566,Z4019,Z566,Z566⟩,(R Z1479 u125 125),Z2239,(R Z2907 u128 128)⟩,⟨⟨Z745,Z4111,Z745,Z745⟩,Z1584,(R u112 Z2413 112),(R Z3102 u122 122)⟩,⟨(R u6 Z1073 6),Z1804,Z2625,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3746,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1139 71),Z1851,Z2665⟩,⟨⟨(R u65 Z412 65),Z3968,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1367 91),(R u57 Z2076 57),Z2819⟩,⟨⟨Z618,(R Z4044 u84 84),Z618,Z618⟩,Z1511,Z2306,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z834 65),Z4137,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1637 u128 128),(R u112 Z2474 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3903,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1198,(R u6 Z1918 6),Z2729⟩,⟨⟨(R Z472 u106 106),Z3984,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1394,(R Z2193 u171 171),Z2844⟩,⟨⟨(R u70 Z673 70),Z4077,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1531,Z2335,(R u57 Z3011 57)⟩,⟨⟨Z937,Z4166,Z937,Z937⟩,Z1720,(R u121 (R u114 Z2522 114) 121),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 (R u91 Z1258 91) 121),Z1958,Z2767⟩,⟨⟨Z527,Z4006,Z527,Z527⟩,(R Z1453 u157 157),Z2220,(R Z2883 u184 184)⟩,⟨⟨(R u71 Z714 71),Z4097,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1565 91),Z2394,(R Z3073 u188 188)⟩,⟨Z1037,Z1780,(R (R u114 Z2589 114) u122 122),Z3319⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3946 u84 84),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1309,Z2011,Z2793⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1485,(R u112 Z2255 112),(R Z2911 u128 128)⟩,⟨⟨Z766,(R Z4117 u106 106),Z766,Z766⟩,(R Z1610 u160 160),(R u112 Z2418 112),(R u57 Z3110 57)⟩,⟨(R u70 Z1089 70),Z1827,Z2638,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1099 70),Z1833,Z2644⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3953,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1320 u122 122),(R u112 Z2039 112),Z2806⟩,⟨⟨Z579,Z4030,Z579,Z579⟩,Z1491,(R u112 Z2266 112),(R u57 Z2918 57)⟩,⟨⟨(R u112 Z778 112),(R Z4122 u106 106),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1616,Z2424,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1150 71),Z1883,(R u114 Z2676 114)⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,(R u91 Z1373 91),(R u121 Z2107 121),Z2829⟩,⟨⟨(R Z628 u69 69),Z4050,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,Z2315,(R u57 Z2947 57)⟩,⟨⟨Z856,Z4155,Z856,Z856⟩,(R u65 Z1673 65),(R (R u112 Z2485 112) u128 128),Z3211⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1215 u84 84),(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨(R Z495 u27 27),Z3991,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1407 91),Z2200,Z2850⟩,⟨⟨Z682,Z4084,Z682,Z682⟩,Z1537,(R Z2351 u48 48),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z956,Z1746,(R u121 Z2531 121),Z3266⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1291 u154 154),(R u71 Z1988 71),Z2781⟩,⟨⟨(R Z553 u140 140),Z4011,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1460,Z2226,Z2891⟩,⟨⟨(R u71 Z726 71),(R Z4102 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1571 91),Z2401,(R Z3078 u188 188)⟩,⟨Z1048,Z1794,Z2607,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,Z1839,Z2652⟩,⟨⟨(R u65 Z399 65),(R Z3957 u106 106),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1353 91),(R u112 Z2051 112),Z2811⟩,⟨⟨Z599,(R Z4035 u84 84),Z599,Z599⟩,Z1496,(R Z2273 u106 106),(R u57 Z2923 57)⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,Z1624,(R u112 Z2462 112),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),Z1890,(R u114 Z2684 114)⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,Z1387,(R Z2138 u170 170),Z2836⟩,⟨⟨(R u6 Z644 6),Z4054,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1522,Z2324,(R u57 Z2953 57)⟩,⟨⟨(R u114 Z880 114),Z4159,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u65 Z1681 65),(R u57 Z2499 57),(R Z3234 u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3916,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R Z2752 u125 125)⟩,⟨⟨Z507,Z3995,Z507,Z507⟩,Z1414,Z2207,Z2856⟩,⟨⟨(R u7 Z695 7),Z4088,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1549,Z2363,(R u121 Z3039 121)⟩,⟨(R Z976 u148 148),Z1754,(R u114 Z2571 114),Z3273⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1295 u154 154),(R u71 Z1997 71),(R u114 Z2785 114)⟩,⟨⟨Z559,(R Z4015 u84 84),Z559,Z559⟩,(R Z1476 u125 125),Z2233,Z2901⟩,⟨⟨(R u71 Z732 71),Z4108,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,(R u112 Z2410 112),(R (R Z3099 u122 122) u128 128)⟩,⟨(R Z1056 u69 69),Z1798,(R Z2619 u179 179),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),Z1847,Z2656⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u91 Z1358 91),(R u57 Z2067 57),Z2815⟩,⟨⟨Z612,(R Z4039 u84 84),Z612,Z612⟩,Z1508,(R Z2299 u173 173),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u65 Z826 65),Z4134,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1634,(R u112 Z2468 112),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1181,(R Z1901 u69 69),(R Z2698 u84 84)⟩,⟨⟨Z459,(R Z3981 u84 84),Z459,Z459⟩,Z1391,Z2170,Z2840⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,(R Z2328 u125 125),(R u57 Z3001 57)⟩,⟨⟨Z902,Z4163,Z902,Z902⟩,Z1693,(R u57 Z2506 57),Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3920,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),(R u70 Z1950 70),Z2757⟩,⟨⟨(R u91 Z516 91),Z4003,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1428,Z2217,(R Z2880 u184 184)⟩,⟨⟨(R u7 Z704 7),Z4092,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1562,(R Z2380 u106 106),Z3057⟩,⟨Z1032,Z1775,(R u114 Z2583 114),Z3282⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1301,(R u71 Z2003 71),(R u114 Z2790 114)⟩,⟨⟨Z569,Z4020,Z569,Z569⟩,(R Z1480 u125 125),Z2243,Z2908⟩,⟨⟨Z751,Z4112,Z751,Z751⟩,Z1587,(R u112 Z2414 112),(R Z3103 u128 128)⟩,⟨(R u6 Z1074 6),(R Z1823 u164 164),Z2627,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3752,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1142 71),Z1860,Z2666⟩,⟨⟨Z417,Z3969,Z417,Z417⟩,(R u91 Z1369 91),(R u57 Z2078 57),Z2820⟩,⟨⟨Z619,(R Z4045 u84 84),Z619,Z619⟩,Z1512,Z2307,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z835 65),Z4138,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1638 u128 128),(R u112 Z2476 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3904,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1204,(R u6 Z1920 6),Z2730⟩,⟨⟨(R Z473 u106 106),Z3987,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1395,(R Z2194 u171 171),Z2845⟩,⟨⟨(R u70 Z674 70),Z4078,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1532,Z2337,(R u57 Z3013 57)⟩,⟨⟨(R u91 Z939 91),Z4167,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u114 Z1722 114),(R u121 (R u114 Z2523 114) 121),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2768⟩,⟨⟨Z528,Z4007,Z528,Z528⟩,(R Z1454 u157 157),Z2221,(R Z2884 u184 184)⟩,⟨⟨(R u71 Z717 71),Z4098,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1566 91),Z2395,(R Z3074 u188 188)⟩,⟨Z1039,Z1783,(R (R u114 Z2591 114) u122 122),Z3320⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3947,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1312,Z2017,Z2794⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,Z1486,(R u112 Z2256 112),(R u57 Z2914 57)⟩,⟨⟨(R u112 Z769 112),(R Z4118 u106 106),(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1612 u160 160),Z2419,(R u57 Z3111 57)⟩,⟨(R u70 Z1091 70),Z1828,Z2639,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),Z1835,Z2645⟩,⟨⟨(R u1 Z373 1),Z3954,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1321 u122 122),(R u112 Z2042 112),Z2807⟩,⟨⟨Z580,Z4031,Z580,Z580⟩,Z1492,(R u112 Z2267 112),(R u57 Z2919 57)⟩,⟨⟨(R u112 Z781 112),Z4123,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1618,Z2425,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1152 71),Z1884,Z2678⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R u91 Z1374 91),(R u121 Z2109 121),Z2833⟩,⟨⟨(R Z630 u69 69),Z4051,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1518,Z2317,(R u57 Z2949 57)⟩,⟨⟨(R Z868 u50 50),Z4156,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u65 Z1675 65),(R (R u112 Z2486 112) u128 128),Z3219⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1216,(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨(R u91 Z503 91),Z3992,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1408 91),Z2201,Z2853⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,Z1538,(R u112 Z2357 112),(R u121 Z3036 121)⟩,⟨Z959,Z1748,(R u121 Z2532 121),Z3268⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1292 u154 154),(R u71 Z1991 71),Z2782⟩,⟨⟨Z554,Z4012,Z554,Z554⟩,Z1462,Z2227,Z2892⟩,⟨⟨(R u71 Z727 71),Z4103,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1572 91),(R Z2404 u48 48),Z3086⟩,⟨(R Z1051 u69 69),Z1795,(R Z2615 u179 179),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3608,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,Z1841,Z2653⟩,⟨⟨(R u65 Z402 65),(R Z3958 u106 106),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 Z1354 91),(R u112 Z2054 112),Z2812⟩,⟨⟨(R Z602 u5 5),(R Z4036 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1497,Z2276,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z806 1),Z4129,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1625,(R u112 Z2463 112),(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,Z1892,(R u114 Z2685 114)⟩,⟨⟨Z448,Z3978,Z448,Z448⟩,Z1388,(R Z2140 u170 170),Z2837⟩,⟨⟨(R u6 Z651 6),Z4057,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1523,(R Z2325 u125 125),(R u57 Z2956 57)⟩,⟨⟨(R u114 Z889 114),Z4160,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u65 Z1682 65),(R u57 Z2502 57),(R Z3235 u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3917 u106 106),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1946 70),Z2753⟩,⟨⟨(R u91 Z510 91),Z3996,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1417,Z2209,Z2857⟩,⟨⟨(R u7 Z700 7),Z4089,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,Z2365,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z977 u148 148),Z1763,(R u114 Z2573 114),Z3275⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1296,(R u71 Z1999 71),(R u114 Z2786 114)⟩,⟨⟨Z560,Z4016,Z560,Z560⟩,(R Z1477 u125 125),Z2237,Z2904⟩,⟨⟨Z735,Z4109,Z735,Z735⟩,(R u91 Z1578 91),(R u112 Z2411 112),(R (R Z3100 u122 122) u128 128)⟩,⟨Z1057,Z1799,(R Z2620 u179 179),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1127 7),Z1848,Z2657⟩,⟨⟨(R u65 Z409 65),Z3962,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1360 91),(R u57 Z2070 57),Z2817⟩,⟨⟨Z613,(R Z4042 u84 84),Z613,Z613⟩,Z1509,Z2303,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z830 65),Z4135,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1635 u128 128),(R u112 Z2470 112),Z3204⟩⟩,⟨⟨⟨Z161,Z3901,Z161,Z161⟩,Z1191,(R Z1902 u69 69),Z2700⟩,⟨⟨(R Z469 u106 106),(R Z3982 u84 84),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1392,Z2175,Z2841⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1529,Z2329,(R u57 Z3002 57)⟩,⟨⟨Z905,Z4164,Z905,Z905⟩,Z1695,(R u121 (R u114 Z2516 114) 121),Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1951 70),Z2761⟩,⟨⟨(R u91 Z519 91),Z4004,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1450 u157 157),Z2218,(R Z2881 u184 184)⟩,⟨⟨(R u7 Z706 7),Z4093,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1563,Z2382,Z3058⟩,⟨Z1034,Z1777,(R u114 Z2586 114),Z3317⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3944,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1306,(R u71 Z2004 71),(R u114 Z2791 114)⟩,⟨⟨Z572,(R Z4021 u106 106),Z572,Z572⟩,Z1481,(R Z2245 u48 48),(R Z2909 u128 128)⟩,⟨⟨(R Z761 u48 48),(R Z4113 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1588,(R u112 Z2415 112),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u6 Z1077 6),(R Z1824 u164 164),Z2630,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3754,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1144 71),Z1879,Z2667⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R u91 Z1370 91),(R u121 Z2102 121),Z2821⟩,⟨⟨Z622,(R Z4046 u84 84),Z622,Z622⟩,Z1513,Z2309,(R u121 Z2943 121)⟩,⟨⟨Z840,Z4139,Z840,Z840⟩,(R Z1639 u128 128),(R (R u112 Z2482 112) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3905 u84 84),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1210 u84 84),(R u6 Z1923 6),Z2736⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R u91 Z1402 91),(R Z2195 u171 171),Z2846⟩,⟨⟨(R u70 Z676 70),(R Z4079 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1533,Z2339,(R u121 Z3026 121)⟩,⟨(R u91 Z942 91),(R u114 Z1725 114),(R u121 Z2525 121),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3929,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1261 121),(R u7 Z1968 7),(R Z2776 u50 50)⟩,⟨⟨Z540,Z4008,Z540,Z540⟩,Z1456,Z2222,Z2886⟩,⟨⟨(R u71 Z720 71),Z4099,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1567 91),Z2396,(R Z3075 u188 188)⟩,⟨Z1041,Z1784,(R (R u114 Z2592 114) u122 122),Z3321⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3948,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1317 u122 122),(R Z2033 u48 48),(R u114 Z2796 114)⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,Z1487,Z2257,(R u57 Z2915 57)⟩,⟨⟨(R u112 Z772 112),(R Z4119 u106 106),(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1613 u160 160),Z2420,(R u57 Z3112 57)⟩,⟨(R u70 Z1093 70),Z1829,Z2641,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1102 70),Z1836,Z2646⟩,⟨⟨(R u1 Z383 1),Z3955,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u91 Z1349 91),(R u112 Z2045 112),Z2808⟩,⟨⟨Z590,(R Z4032 u84 84),Z590,Z590⟩,Z1493,(R u112 Z2268 112),(R u57 Z2921 57)⟩,⟨⟨(R u112 Z784 112),Z4126,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1619,Z2427,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),Z1886,Z2679⟩,⟨⟨Z434,Z3975,Z434,Z434⟩,Z1375,(R Z2112 u106 106),Z2834⟩,⟨⟨Z633,(R Z4052 u106 106),Z633,Z633⟩,Z1519,Z2320,(R u57 Z2950 57)⟩,⟨⟨Z876,Z4157,Z876,Z876⟩,(R u65 Z1676 65),(R (R u112 Z2487 112) u128 128),(R Z3232 u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3913,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨Z504,(R Z3993 u106 106),Z504,Z504⟩,(R u91 Z1411 91),Z2202,Z2854⟩,⟨⟨(R u7 Z691 7),Z4086,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1543,(R u112 Z2358 112),(R u121 Z3037 121)⟩,⟨Z961,Z1751,(R u114 Z2568 114),Z3269⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1293 u154 154),(R u71 Z1993 71),Z2783⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,Z1468,Z2231,Z2895⟩,⟨⟨(R u71 Z729 71),Z4104,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1573 91),(R Z2406 u48 48),Z3087⟩,⟨(R Z1053 u69 69),Z1796,(R Z2616 u179 179),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z1842,Z2654⟩,⟨⟨(R u65 Z403 65),Z3959,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1355 91),Z2060,Z2813⟩,⟨⟨Z609,(R (R Z4037 u84 84) u106 106),Z609,Z609⟩,Z1499,Z2280,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1627,(R u112 Z2465 112),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,Z1895,(R u114 Z2687 114)⟩,⟨⟨Z450,Z3979,Z450,Z450⟩,Z1389,(R Z2141 u170 170),Z2838⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,(R Z2326 u125 125),Z2999⟩,⟨⟨(R Z892 u84 84),Z4161,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1684 65),(R u57 Z2503 57),(R Z3236 u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3918 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2755⟩,⟨⟨(R u91 Z512 91),Z3997,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1420,Z2211,Z2858⟩,⟨⟨(R u7 Z701 7),Z4090,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1555 u27 27),(R u112 Z2369 112),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z1004,Z1773,(R u114 Z2579 114),Z3277⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1297,(R u71 Z2000 71),Z2787⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,(R Z1478 u125 125),Z2238,(R Z2906 u128 128)⟩,⟨⟨Z739,Z4110,Z739,Z739⟩,(R u91 Z1579 91),(R u112 Z2412 112),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u6 Z1069 6),Z1802,Z2623,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3729,Z35,Z35⟩,(R u7 Z1130 7),Z1850,Z2664⟩,⟨⟨(R u65 Z411 65),Z3967,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1365 91),(R u57 Z2072 57),Z2818⟩,⟨⟨Z616,(R Z4043 u84 84),Z616,Z616⟩,Z1510,Z2304,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z832 65),Z4136,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1636 u128 128),(R u112 Z2472 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3902,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1193,Z1905,Z2707⟩,⟨⟨(R Z471 u106 106),Z3983,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1393,(R Z2191 u171 171),Z2843⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1530,Z2334,(R u57 Z3010 57)⟩,⟨⟨(R u91 Z935 91),Z4165,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1704,(R u121 (R u114 Z2519 114) 121),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3922,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 (R u91 Z1257 91) 121),Z1952,Z2762⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,(R Z1451 u157 157),Z2219,(R Z2882 u184 184)⟩,⟨⟨(R Z709 u143 143),Z4096,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1564,Z2393,Z3059⟩,⟨Z1035,Z1778,(R (R u114 Z2588 114) u122 122),Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3945 u84 84),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1307,Z2005,(R u114 Z2792 114)⟩,⟨⟨Z573,Z4022,Z573,Z573⟩,Z1482,(R u112 Z2254 112),(R Z2910 u128 128)⟩,⟨⟨(R Z763 u48 48),(R Z4114 u106 106),(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1609 u160 160),(R u112 Z2416 112),(R u57 Z3106 57)⟩,⟨(R u70 Z1086 70),Z1826,Z2636,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1146 71),Z1880,(R u114 Z2674 114)⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,(R u91 Z1371 91),(R u121 Z2104 121),Z2823⟩,⟨⟨Z625,(R Z4047 u84 84),Z625,Z625⟩,Z1514,Z2311,(R u121 Z2944 121)⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,(R u1 Z1650 1),(R u112 Z2483 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3906 u84 84),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1212 u84 84),(R u6 Z1924 6),Z2738⟩,⟨⟨Z478,Z3989,Z478,Z478⟩,(R u91 Z1404 91),(R Z2196 u171 171),Z2847⟩,⟨⟨(R u70 Z677 70),Z4080,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2346,(R u121 Z3027 121)⟩,⟨(R Z947 u84 84),(R u114 Z1731 114),(R u121 Z2528 121),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1269,(R u7 Z1976 7),(R Z2779 u50 50)⟩,⟨⟨(R Z551 u140 140),Z4009,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1457,Z2223,Z2888⟩,⟨⟨(R u71 Z721 71),Z4100,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,Z2398,(R Z3076 u188 188)⟩,⟨Z1043,Z1786,(R (R u114 Z2593 114) u122 122),Z3325⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3951,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1318 u122 122),(R Z2035 u48 48),(R u114 Z2797 114)⟩,⟨⟨Z577,Z4028,Z577,Z577⟩,Z1488,Z2258,(R u57 Z2916 57)⟩,⟨⟨(R u112 Z775 112),(R Z4120 u106 106),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1614,Z2421,(R u57 Z3116 57)⟩,⟨(R u70 Z1095 70),Z1830,Z2642,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
