import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2476733 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (lf 3557187619) (lf 69825498701855) (lf 141304358969537)) (node (lf 12013756563) (lf 8523341879) (lf 15638225095) (lf 3309873)) (node (lf 14966579355) (lf 114912455614661) (lf 139104127639781) (lf 3391869)) (node (lf 1044931881915957384) (lf 8855378520966094717072) (lf 974931) (lf 138549740404776))) (node (node (lf 1351813) (lf 7986470967) (lf 17114587295) (lf 9482770504547611443392)) (node (lf 10671546515) (lf 106115557105825) (lf 16712016073) (lf 3227975)) (node (lf 2885984291) (lf 129207314800843) (lf 9298226494919463764140) (lf 12080685108)) (node (lf 7315267629) (lf 14899789974) (lf 17181909224) (lf 15033172022))) (node (node (lf 1417373) (lf 11585104751533025017898) (lf 1013431976714698912) (lf 3195149)) (node (lf 120407194837147) (lf 15235326147) (lf 59930565173291) (lf 3440993)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 140203907735759) (lf 14630469639)) (node (lf 4228259887) (lf 122060556427466) (lf 1711436586065690684) (lf 119860189937736))) (node (node (lf 139273) (lf 106115557138605) (lf 15772442819) (lf 3162395)) (node (lf 12684894365) (lf 1630279) (lf 59930565189709) (lf 3457393)) (node (lf 96218610196643) (lf 14966972615) (lf 141303419363565) (lf 13422362641)) (node (lf 62125695672361) (lf 16980353243) (lf 14093884496544365527102) (lf 131956428636256)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 15101321435) (lf 141304224751841)) (node (lf 10537312403) (lf 69823216672799) (lf 130857454813382) (lf 3473717)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 139104127639725) (lf 3506557)) (node (lf 7181033515) (lf 1522266157645053970) (lf 811091) (lf 109963242962996))) (node (node (lf 319495) (lf 8120623157) (lf 53332690051153) (lf 3195139)) (node (lf 87970997764232) (lf 1153027620231151792) (lf 132506789388489) (lf 3490121)) (node (lf 11476967587) (lf 1053962173398212802) (lf 62129856929871) (lf 15301640197)) (node (lf 11611234469) (lf 189124053770312) (lf 8523849851) (lf 16643981366))) (node (node (lf 253959) (lf 1548349) (lf 1153045214430625952) (lf 3326221)) (node (lf 1286173) (lf 55530236715075) (lf 109412288176133265261609002) (lf 3391845)) (node (lf 125905424130211) (lf 1695823) (lf 16040943791) (lf 16107044871)) (node (lf 11879702695) (lf 122060489179290) (lf 141304224522429) (lf 136352864600136))) (node (node (lf 1187977) (lf 139101174472861) (lf 1603340847750594628) (lf 3244321)) (node (lf 14832607389) (lf 13490512067) (lf 68727060930661) (lf 3424627)) (node (lf 783718705347707014) (lf 53331750412361) (lf 132507057856721) (lf 16643981329)) (node (lf 106114751783085) (lf 15101305037) (lf 140203773386943) (lf 131956697071716)))) (node (node (node (lf 1597587) (lf 4094074917) (lf 140202833862863) (lf 141304224555201)) (node (lf 10537312403) (lf 139650863194286) (lf 130857051930790) (lf 3359035)) (node (lf 12953329823) (lf 1663051) (lf 139104396091597) (lf 3408255)) (node (lf 129204227498147) (lf 1802388) (lf 1859763) (lf 128654940913716))) (node (node (lf 1368199) (lf 4362510377) (lf 12986944728738600517664) (lf 3449251)) (node (lf 10738630792) (lf 1597507) (lf 128108474212521) (lf 3342681)) (node (lf 12013854883) (lf 7315628109) (lf 69826438324271) (lf 11274616839)) (node (lf 12685025453) (lf 51133398278171) (lf 8523833451) (lf 119859653066816))) (node (node (lf 1433745) (lf 8389140541) (lf 7181459491) (lf 3260687)) (node (lf 2214830101) (lf 125907571876035) (lf 1071986469458690218) (lf 3359083)) (node (lf 125905692598437) (lf 7449862223) (lf 17114718383) (lf 17046683655)) (node (lf 12819226795) (lf 53332555816989) (lf 139104060407996) (lf 125358956118106))) (node (node (lf 1204243) (lf 1135012671898615964) (lf 130307497681093) (lf 3309861)) (node (lf 6375612447) (lf 1630403) (lf 68727060930605) (lf 3408249)) (node (lf 97318121824421) (lf 62128917192781) (lf 9445818464107210014928) (lf 105564391079976)) (node (lf 106114751766697) (lf 139103322218653) (lf 1153061708313116862) (lf 131957099724906)))) (node (node (node (lf 172037) (lf 103366241173652) (lf 14967070879) (lf 141303419248833)) (node (lf 1482901) (lf 106115691421857) (lf 15638241449) (lf 3350935)) (node (lf 123708011454621) (lf 120410282221763) (lf 9298240007368016167116) (lf 3539327)) (node (lf 1417261) (lf 14966907031) (lf 8523800631) (lf 139650057355316))) (node (node (lf 13490266249) (lf 1405189058732671016) (lf 123710025212113) (lf 3178761)) (node (lf 6107160603) (lf 5570650179) (lf 9150666052578913616040) (lf 3318163)) (node (lf 55528894275619) (lf 15906480331) (lf 132507192090799) (lf 442375)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 1007723) (lf 131954281152576))) (node (node (lf 1433759) (lf 8389107741) (lf 15369789603) (lf 3178773)) (node (lf 10805813403) (lf 125907840344261) (lf 1941613) (lf 3285391)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 1657386792662171696) (lf 12080783412)) (node (lf 16040583343) (lf 68725987057693) (lf 69826438225983) (lf 138553095848026))) (node (node (lf 82814444134824463330082835) (lf 8523358271) (lf 1062977070778040516) (lf 3244331)) (node (lf 10805829783) (lf 12101460473106039095364) (lf 132507057873125) (lf 3506553)) (node (lf 128104447385737) (lf 132505178579145) (lf 9445818464106941382832) (lf 125355600674856)) (node (lf 7084346957107568115856) (lf 1826911) (lf 141304359002337) (lf 136355548954736))))) (node (node (node (node (node (lf 286727) (lf 139654889193596) (lf 286727) (lf 286727)) (lf 450611) (lf 69825364451407) (lf 141304358904033)) (node (lf 801725406134829203) (lf 8523341871) (lf 16040927431) (lf 3326257)) (node (lf 12819095703) (lf 128106595147973) (lf 130307900350669) (lf 3416479)) (node (lf 1044931881915941000) (lf 8855446076609906966672) (lf 974899) (lf 139649252048936))) (node (node (lf 1613957) (lf 93696104730988573316399126) (lf 9371954918371161129118) (lf 9482761497348356702400)) (node (lf 1237139) (lf 141300197728433) (lf 16712016041) (lf 3408201)) (node (lf 6644080675) (lf 129207314768067) (lf 9298240007367613317292) (lf 442373)) (node (lf 4094009381) (lf 14899789974) (lf 2097401) (lf 15301640246))) (node (node (lf 1679517) (lf 11585104751533025017882) (lf 1153045214564941984) (lf 3244301)) (node (lf 120407060603027) (lf 13624729795) (lf 59930564976683) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 140203907735727) (lf 15033171975)) (node (lf 7449485359) (lf 122060556427418) (lf 1711436586065559612) (lf 125357748158536))) (node (node (lf 270353) (lf 106115557138589) (lf 15772442787) (lf 3195163)) (node (lf 14832378013) (lf 43435608825923) (lf 59930565189677) (lf 3482023)) (node (lf 11342766243) (lf 16040714439) (lf 132507192107217) (lf 15033171985)) (node (lf 62126769446953) (lf 14832853149) (lf 14093884494345342271550) (lf 136354475212896)))) (node (node (node (lf 1335431) (lf 98968060313746) (lf 15101321423) (lf 141304224751809)) (node (lf 12147925139) (lf 140200686117039) (lf 130857454813350) (lf 3408183)) (node (lf 1318945) (lf 1044945627757707400) (lf 139104396091621) (lf 3539325)) (node (lf 7181000739) (lf 14832672917) (lf 811059) (lf 119858847760436))) (node (node (lf 581639) (lf 4362526761) (lf 53332690051105) (lf 3219847)) (node (lf 10738647188) (lf 1153027620231151776) (lf 132506789388457) (lf 3342667)) (node (lf 12013838499) (lf 1679437) (lf 69826572574799) (lf 15704342533)) (node (lf 12684992683) (lf 1794139) (lf 8389615723) (lf 16912449590))) (node (node (lf 385055) (lf 4362575925) (lf 7181475939) (lf 3162383)) (node (lf 2214830107) (lf 55530505183301) (lf 109412288176132714901618730) (lf 3424613)) (node (lf 125905692565667) (lf 5436465227) (lf 140203773485263) (lf 16643981319)) (node (lf 12819243183) (lf 1810525) (lf 140754468831452) (lf 138551887888456))) (node (node (lf 1319057) (lf 139100905971885) (lf 1603340847750594596) (lf 3277089)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 62129722662989) (lf 3473779)) (node (lf 1384489) (lf 62128917192783) (lf 141303419347153) (lf 16644186232)) (node (lf 106114751783081) (lf 16980386013) (lf 140754603065566) (lf 136354743648356)))) (node (node (node (lf 1597603) (lf 3557072917) (lf 140202833862815) (lf 141303956250849)) (node (lf 12147925139) (lf 139650863194270) (lf 16175145189) (lf 3391803)) (node (lf 15100813471) (lf 58829979623499) (lf 139104396091565) (lf 3441023)) (node (lf 129204361715875) (lf 1605780) (lf 1851570) (lf 131953475846196))) (node (node (lf 1630343) (lf 8120705077) (lf 12986944728738600452128) (lf 3482023)) (node (lf 1269787) (lf 4765294659) (lf 136905372803273) (lf 3391835)) (node (lf 12013887651) (lf 14027432139) (lf 16175194347) (lf 11275395112)) (node (lf 15906250925) (lf 52232909905947) (lf 8523833435) (lf 123158187999296))) (node (node (lf 1695889) (lf 4094074925) (lf 1876195) (lf 3293455)) (node (lf 4093911069) (lf 13758931139) (lf 1071986469458493610) (lf 3391851)) (node (lf 125906229469349) (lf 14027448523) (lf 9372026984762365821102) (lf 11274616849)) (node (lf 16040452267) (lf 68725718605901) (lf 1153060608667254972) (lf 128657491050586))) (node (node (lf 1812111379) (lf 1135011022027194524) (lf 130307766132933) (lf 3227943)) (node (lf 4228112411) (lf 1695943) (lf 68726792429645) (lf 3424633)) (node (lf 92919941079177) (lf 62128917192777) (lf 9445818464107210014896) (lf 109962437656616)) (node (lf 132503030833321) (lf 16980353229) (lf 140203706269886) (lf 136355146301546)))) (node (node (node (lf 303109) (lf 99517749035156) (lf 140202699612367) (lf 9482770506747171700960)) (node (lf 12147990677) (lf 141300197744829) (lf 16712081641) (lf 3547567)) (node (lf 15101075617) (lf 129207314784459) (lf 9298240007368016167084) (lf 11274616837)) (node (lf 3020251173) (lf 1818822) (lf 2039929) (lf 12885426230))) (node (node (lf 7379454313395251101828) (lf 4094058539) (lf 141302345490653) (lf 3211529)) (node (lf 6107127827) (lf 97322144410151951708749891) (lf 1925227) (lf 3342687)) (node (lf 29140078370853) (lf 14027432133) (lf 17114734831) (lf 1105974)) (node (lf 8707709976289488486564) (lf 104576584825608357357895706) (lf 1007707) (lf 136352327729216))) (node (node (lf 1695903) (lf 68723839311925) (lf 1925347) (lf 3227925)) (node (lf 10537361557) (lf 15369576645) (lf 62129722712165) (lf 3375473)) (node (lf 8412526040113556504708) (lf 13893198023) (lf 13577312605488510795824) (lf 442385)) (node (lf 8781505959783715651750) (lf 12839366271999406604316) (lf 14093884496544902529118) (lf 139652607492186))) (node (node (lf 10403094675) (lf 69823350956087) (lf 1062977070778040484) (lf 3309867)) (node (lf 12819112095) (lf 12101460469257547055112) (lf 139104396091627) (lf 3187075)) (node (lf 792726454291169416) (lf 132506252353741) (lf 9445818463007429755056) (lf 128654135607336)) (node (lf 8855234388183685070992) (lf 69825498701915) (lf 141304359002305) (lf 138554572243056))))) (node (node (node (node (lf 286739) (lf 3691405347) (lf 69825364451359) (lf 141304358904001)) (node (lf 1220629) (lf 8523341855) (lf 15235342503) (lf 3391797)) (node (lf 14966579351) (lf 128106595131529) (lf 130307900350637) (lf 3441021)) (node (lf 1400875) (lf 6107586627) (lf 1007715) (lf 12080037940))) (node (node (lf 73735) (lf 4362526773) (lf 1843297) (lf 3162371)) (node (lf 1302679) (lf 141300197728417) (lf 15638012073) (lf 3424585)) (node (lf 6644129827) (lf 981897982156300482) (lf 1957999) (lf 1089590)) (node (lf 7315234853) (lf 66526963769417) (lf 2040040) (lf 15704342582))) (node (node (lf 1679533) (lf 11585104750432842235930) (lf 9445746397716005126304) (lf 3260685)) (node (lf 86871888846994) (lf 1017924579749298371) (lf 61030076801067) (lf 3514795)) (node (lf 95119098552483) (lf 15906611405) (lf 17114718443) (lf 15301640199)) (node (lf 4228243499) (lf 999920078253801626) (lf 14020088513050138345532) (lf 128656283091016))) (node (node (lf 401425) (lf 139101174472885) (lf 1876069) (lf 3244315)) (node (lf 12684861589) (lf 1468216364241534982) (lf 68726792478797) (lf 3359091)) (node (lf 11745435815) (lf 16040845519) (lf 141303419363537) (lf 15301640209)) (node (lf 91880723694654925561987088) (lf 139103053766861) (lf 115457101795695841518534718) (lf 139653010145376)))) (node (node (node (lf 1597575) (lf 1482805) (lf 17114603743) (lf 141304224686305)) (node (lf 1220755) (lf 140200686117023) (lf 127558517047462) (lf 3424567)) (node (lf 10625612834976808796176) (lf 1044949476249747592) (lf 132507057823949) (lf 3359103)) (node (lf 10994736874783114616866) (lf 1802436) (lf 679987) (lf 123157382692916))) (node (node (lf 1122439) (lf 8120705079) (lf 53332555800609) (lf 3227907)) (node (lf 10067542152) (lf 1153027620231053472) (lf 136904835899593) (lf 3227987)) (node (lf 15235063971) (lf 6241755211) (lf 69826572574767) (lf 16643981317)) (node (lf 15906218155) (lf 52233044189211) (lf 8389615707) (lf 17046683702))) (node (node (lf 9961593105864873607174) (lf 4362575917) (lf 6778806339) (lf 3211535)) (node (lf 1946378261) (lf 11953940561512599404548) (lf 131407546245323) (lf 3457381)) (node (lf 125906229436579) (lf 6376005711) (lf 140203773485231) (lf 16644104312)) (node (lf 16040468655) (lf 53332555817037) (lf 140754468831420) (lf 139651399532616))) (node (node (lf 1450129) (lf 139100905971869) (lf 1603340847750348836) (lf 3178789)) (node (lf 1302559) (lf 13893181639) (lf 62129722662957) (lf 3252619)) (node (lf 3288670247) (lf 53331750395977) (lf 141303419347121) (lf 98967321215016)) (node (lf 132503030849705) (lf 15101304989) (lf 140754603065534) (lf 138553766936676)))) (node (node (node (lf 873787397950718084) (lf 11363464594523139899412) (lf 14967070927) (lf 141303956250817)) (node (lf 12147990677) (lf 139650795946142) (lf 16712016101) (lf 3506491)) (node (lf 123708011454623) (lf 58829979607107) (lf 139104127590605) (lf 3473791)) (node (lf 95669055742114) (lf 14765555860) (lf 8523817079) (lf 136351522422836))) (node (node (lf 1122313) (lf 8120606761) (lf 12986944728738332016672) (lf 3514795)) (node (lf 50029725442067) (lf 5570601027) (lf 136905372803241) (lf 3490139)) (node (lf 1351717) (lf 13758980293) (lf 140203907735787) (lf 12080021511)) (node (lf 12684992677) (lf 50033349713947) (lf 1040507) (lf 125357211287616))) (node (node (lf 1302663) (lf 8389107765) (lf 15772459235) (lf 3326223)) (node (lf 6241394717) (lf 15369543875) (lf 1062978719843958954) (lf 3457387)) (node (lf 125906229502117) (lf 14027448519) (lf 1974385) (lf 11275477032)) (node (lf 12819226791) (lf 68725718605853) (lf 2089087) (lf 131956025983066))) (node (node (lf 5570207763) (lf 1564735) (lf 128108474179749) (lf 3162411)) (node (lf 6375596059) (lf 1646665) (lf 68726792429613) (lf 3449251)) (node (lf 97318121808009) (lf 132505178595529) (lf 8892402629997261095088) (lf 119858042454056)) (node (lf 132504104607917) (lf 16980353181) (lf 141304359002361) (lf 138554169589866)))) (node (node (node (lf 1122437) (lf 846776247694688404) (lf 140202699612319) (lf 9482770506747171569856)) (node (lf 1237015) (lf 141300197744817) (lf 16175145161) (lf 3424579)) (node (lf 8265006124671624773776) (lf 120410416439491) (lf 8855504637150434525356) (lf 11275378728)) (node (lf 7315234859) (lf 1818774) (lf 206716307161176) (lf 13422362678))) (node (node (lf 368669) (lf 4093992987) (lf 141302345474209) (lf 3227913)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 61030211084363) (lf 3375457)) (node (lf 55528894308389) (lf 14832771277) (lf 16175194319) (lf 12885426183)) (node (lf 1433647) (lf 104576584825607806998102042) (lf 2072701) (lf 138551351017536))) (node (node (lf 1695919) (lf 68723570810925) (lf 1859779) (lf 3277077)) (node (lf 12684861595) (lf 15369609413) (lf 68727060930667) (lf 3408241)) (node (lf 1368103) (lf 14966972619) (lf 1657386792661942320) (lf 1187894)) (node (lf 1450033) (lf 15101305051) (lf 14093884496544902529086) (lf 125359358771296))) (node (node (lf 10403111059) (lf 4228309039) (lf 1044961022799544484) (lf 3178801)) (node (lf 10671579287) (lf 12101460473106039095304) (lf 132507057873101) (lf 3219847)) (node (lf 1044931881915957412) (lf 132506252353737) (lf 1007735) (lf 131952670539816)) (node (lf 3691421747) (lf 53332690034719) (lf 141304358969585) (lf 139654083887216))))) (node (node (node (node (lf 9518817198302440767492) (lf 12148170915) (lf 12913153249393756454942) (lf 141304358772929)) (node (lf 1243008891726479364) (lf 69823216672815) (lf 16040648871) (lf 3424565)) (node (lf 14966841503) (lf 936859236700815496) (lf 139104127639757) (lf 3473789)) (node (lf 7181017131) (lf 6107586579) (lf 1007699) (lf 105565196386356))) (node (node (lf 188423) (lf 3691421737) (lf 53332690051161) (lf 3187075)) (node (lf 10805764245) (lf 869299194305052832) (lf 136905372803301) (lf 3457353)) (node (lf 11208532131) (lf 1053955576194228418) (lf 69826572574827) (lf 14630469637)) (node (lf 7315365933) (lf 189124053827673) (lf 17181909224) (lf 16107044918))) (node (node (lf 918828892453732484) (lf 11585104751532353863706) (lf 1153045214564843680) (lf 3293453)) (node (lf 119857371906203) (lf 1613893) (lf 109412288176133265261609034) (lf 3375461)) (node (lf 99517145063587) (lf 8707854109071898132676) (lf 16040943823) (lf 15704342535)) (node (lf 7449600047) (lf 120960977551514) (lf 141304224653533) (lf 131954818023496))) (node (node (lf 663569) (lf 139101174472877) (lf 59930162520101) (lf 3277083)) (node (lf 14832345237) (lf 13490512067) (lf 68726792478765) (lf 3391859)) (node (lf 11745419427) (lf 1712209) (lf 141303419347177) (lf 15704342545)) (node (lf 91882494649641645356941328) (lf 139103053766813) (lf 141304358756543) (lf 128658162139236)))) (node (node (node (lf 1335443) (lf 3557187621) (lf 15101321375) (lf 141304224686273)) (node (lf 99516339626131) (lf 105565935485086) (lf 130857454583974) (lf 3277113)) (node (lf 106113677910173) (lf 1044949476249731208) (lf 132507057823917) (lf 3383707)) (node (lf 129204361732267) (lf 14765555860) (lf 13651140118577370775602) (lf 125356405981236))) (node (node (lf 1237127) (lf 8120623145) (lf 12986944728738600517712) (lf 3350935)) (node (lf 10738647176) (lf 1153027620096835744) (lf 136904835899561) (lf 3178841)) (node (lf 11476983971) (lf 6241787981) (lf 69826438324303) (lf 16644087928)) (node (lf 11879686309) (lf 51133398278219) (lf 1024123) (lf 109964048269376))) (node (node (lf 1302673) (lf 4362575901) (lf 6778806307) (lf 3244303)) (node (lf 6241361947) (lf 13490495683) (lf 1071986469458690250) (lf 3506533)) (node (lf 99517413531813) (lf 7449747535) (lf 17114718415) (lf 16912449543)) (node (lf 11745452199) (lf 68725987057755) (lf 140754468700348) (lf 123159932829786))) (node (node (lf 1712273) (lf 864795044384964764) (lf 128108474425541) (lf 3227941)) (node (lf 4228128799) (lf 1646791) (lf 68727060930637) (lf 3375481)) (node (lf 3288670245) (lf 62127843418185) (lf 141303419314353) (lf 11274731560)) (node (lf 132504104607919) (lf 139103322218701) (lf 140754602934462) (lf 139653278580836)))) (node (node (node (lf 73733) (lf 103366241173668) (lf 17114587355) (lf 141303956119745)) (node (lf 1286293) (lf 1581121) (lf 15638241481) (lf 3522875)) (node (lf 12953329821) (lf 12175256455500821782594) (lf 139104127590573) (lf 3506559)) (node (lf 128654538793122) (lf 14765555860) (lf 8121147447) (lf 138550545711156))) (node (node (lf 9740061023700435124228) (lf 8120705065) (lf 12986944727638820388896) (lf 3383707)) (node (lf 6107144219) (lf 6644342851) (lf 132506789159081) (lf 3277149)) (node (lf 29139809902627) (lf 14832738507) (lf 132507192090831) (lf 12080701492)) (node (lf 15906218149) (lf 104576584825608357357961290) (lf 8255266907) (lf 128655746220096))) (node (node (lf 1695879) (lf 8389107757) (lf 15369789635) (lf 3490067)) (node (lf 6241361941) (lf 13758963909) (lf 1071985919098699946) (lf 3342701)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 1657386792662171728) (lf 12080021521)) (node (lf 16040452263) (lf 68725987057741) (lf 69827243532351) (lf 136354072559706))) (node (node (lf 5570256915) (lf 4362592311) (lf 130307497435301) (lf 3195179)) (node (lf 10805829787) (lf 48933703852101) (lf 110016382146554406048989228) (lf 3473785)) (node (lf 128104984289445) (lf 132506252353743) (lf 9445818464107209818288) (lf 123156577386536)) (node (lf 132504104607913) (lf 9298167940976811278492) (lf 141304359002353) (lf 139653681234026)))) (node (node (node (lf 1220741) (lf 103366241058964) (lf 17114587343) (lf 9482770506746634698944)) (node (lf 1252030385236402182) (lf 141300197744801) (lf 16175145129) (lf 3227973)) (node (lf 1335331) (lf 129206509461699) (lf 9298240007368015970476) (lf 12080021509)) (node (lf 4094042157) (lf 1622166) (lf 17181909224) (lf 14630469686))) (node (node (lf 9887797121271134814212) (lf 3422904347) (lf 1153045214564942032) (lf 3178765)) (node (lf 87421711769747) (lf 13624713411) (lf 61030211084331) (lf 3408225)) (node (lf 55528894341157) (lf 15906513101) (lf 16175194287) (lf 13422362631)) (node (lf 3288719403) (lf 122610379350219) (lf 1711436586065690716) (lf 139650862661696))) (node (node (lf 927837191354318982) (lf 68723570810909) (lf 1859747) (lf 3227927)) (node (lf 14832345243) (lf 8412634141899923931268) (lf 68726792478821) (lf 3441009)) (node (lf 10846892702916925472774) (lf 16040714443) (lf 1657386792527724592) (lf 12885426193)) (node (lf 62125695688745) (lf 14832853197) (lf 14093884496544902398014) (lf 128657893703776))) (node (node (lf 12013723795) (lf 4228309023) (lf 1062975421309026468) (lf 3211569)) (node (lf 12819095707) (lf 12101460473106039078920) (lf 132507057873069) (lf 3375485)) (node (lf 1044928033423917192) (lf 8265082710607389065360) (lf 974947) (lf 136350717116456)) (node (lf 434227) (lf 69825498701903) (lf 141304358969569) (lf 138555109113976))))))
set_option maxRecDepth 524288 in
private def p2476733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230a0f2c45b1061019603281e6821b018c08640878032021a0afc5b51031050e03281e48283006c0a0409f8036050a013c027013d00a6014815e806f00ac1724017802e00da256c5a9105d0e0e2d5882c86ff12b42d2403b83522542016c02d007501be037837e870301bc1c141fb80de0e02036c06d03f507e603681f885bf00cc4154169806205a208ec06b0239008e01182de82b700840ad4159804205620abc02102ad24b619a892c895f12bc2d2496d807202ba4b5c32109a925a627d85cc92cf045c157496586ca0d5c2bc495f8ae60d642bd46e38642116c2a384ce8dab1b8c36a46d3807202c2343c6f50d0d193638186d28c8316a44b0852f009a193437e864112be139c272803e8e031c04378496386f6111243dc5cd10f6173a41cc4fd09fe011a40ac5a90a5614b441c895d102a257a325c64b009920e62d4895d12c220e2166c40d0bdd0ace17e82ff05660b324b0c3d904be170a4afc5c10b7e097c12e83d7007d2576144895b8802177a41cc8151071191e01f86b90c8d25662d5895789ba17024aac573067e15e24a0c9410aad254e2d485c08c5318a4003462b83ca00fc315867e8d3f1bb434f49518252056a4a7c03901511b6e36d8558929b16b41e785be8e031c0c38085c0922b0fec48a494b87f2176a4a4c4170be5251e12485c0928b13a42e049438ab225062e0893f90d21b7244bc4d909a1146e28788968a331464022851a927b080c1408242927720642ee893984f21e6a49bc04300821472149c103020e0e72148c29300b20a4249ac7050d820f642e180d308611c36386881892670fd41f9804692630fbc1f8804684df010c022826e8b3f17f42cf46e78dce163a497c14908f521fe018887e803f007c01183928c971bec325492d857e0c9a495c5ab09be16fa494c5a90b7d249e0f1855e924b16fc407846a8d971bd436549238c02168a490c6150b451a9637a86a4923f026410c491d8126086248dc5b10bb9246604080c4922f15142f549058bee241248ac5b30b3a214c2ed491382c6122a488c7150aba1b8637186e0921f120c1cd490d88a6054c24c847c921709e42ee490989b6238a327c64f00992046408859c920f124c23c49058a7617aa440c88108611b0e36286c2920716ac26e85be8da31b44264490180d601a447d48ff8b5e170a466c5af119923f629284d90aed1c362ab86db8e1a1c3c36d48fb813202c247cc8a10b8523de45085da91eb21a435f430787160c1a475c3a511d623ce1b983a5085d23c62fa85a291df024c10e48ed88a6164a472c5b111c923ae318859c8d1b1bd434648e988b6133a379c2790bbd18c631886f291cf078c2ac48e58a4e176a366c6cd08d5238e225846a91c30c9c1e448df8bee172a407c80f0d9523761b9855691b70dcc2af48d9859611a246bc60d0ba523562d584df0b81234e22584db08d118a637e8628904b209402648d1894a122231fc63f007d233e114875c9023204437948cd84aa170a40ac8150c81189e12a85c08c4b189c31248cb88d2204436548c9830e062c1dc83b7016e02ec18a8313104121b630788c710aa144443648c78b9e17341fa888a8c6f16a42e186ff0c6e1c3440c485584d22152462c33f067611e2461c53f02ce122a45fc8bf11830fbc28a85ca917f21c42e585cd07e2215245ec829064922ee2f585ef051a20aa454c2f3115122e61a2804707e2148245bc01305e21224246853f02d122d629f85789167099410c48b18b2a1672457c49d091521ee071834510f522b60fb82a88d9b1b342ce427b8b6609ea455c71310f21672353c6e30d4d0bae17583a0915314f424448a7893e15d2452c1b5008d228e2df88a190a21bfa13dc59904f6177a1a7c34d069d195614085de8c5f01343178654913f0954121489d86e610d244dc2071133117c2c948978a1a011a44ac4950e51224e42886c69123128c2d2488f87fe178a446c2db08f1222e288887a9113107c443c54f0bd5221617784889107176c440c8510d7921fe0ea805e8c6318c4360434f869e176a342c7030d0921f6204839c8d931c0c364487b8a26011a43cc6310de5198637d866090ef177c1a885dc8cc71bf4331487583ee0ab2439c2dd008d21c628b804690df14ec2f6486d87e6172a435c6f110d31c0c38048678c2e167a432c4950b49218e1fc85de90c30fec2ef485f881a0e7242ec4190745216e0fb82ae90b31494245485787ba0f0a42ac267008d182630485a290a71bbc428c70f0e191b7e37986f50dbd213e1e785c2909b1a9c37186f68ce71bb433946918c6e1a42425c5fb0b95212630585a2908f0bbc1cf46a9892a167a31ac6350d511a8637686a0908b126c421c6130b3d21062fd883f84ca173241ec0e907ee0cdc1a284d4907717fc2d1483989de13c401f483784c2011a414c337105120d623e847b0686143c023482b86c620aa419c44b09b61322418c53309ad20be2ca85dc905b112c26f84c68da31bfc38786d09057076402f48298672172a366c6c90e061bc2319c6330d99209e22d8592904b1934411c03f0c5718ac32046258c4a001a410c007007e189437d863e903f14242838046903b0c8440dc41b078120662cc82810bb9205e177839a902b18ac409c64d009920462df880f8c621c12406c0990725202e119879a90131e6c403c2370edd2016114822d0f0d) (ReplayFast.packedGroup 6 0x191c33786670cf6078405e800500e6027c10a41e1809606341c8812113a504ee01e89d4826f089c3ad403d93e216f44db89b5007a187c068c49b0b4900f64db89f1136a034430a81e10d12089c1ff840107f60a5c12a85b503fe1d6c39c855b119a1c1437f86870d22214412182410bba14b4293804d0c8a19ec333813b017a00f4066818d026e085209dc00500e604ec0c6455b8e721d6c1ff840104aa16d40ff83cb07ae0f642138429072202142ad85dd0e261c5434386e1042a05bc2ae455b84aa16d40ff852d1026169435785c10e0a1bfc384868710a21b0c2ad813b069d1abe27884e9112a208a344c2270f4d078614085d90f4e1ce40f088cd0e0e1b8434484e90d5d1a262ab83730d661e722adc019003608520f0c2810e4610a41ec83d70eb617641ff89df130e27f40f084f10d121b842ad43a9879e2332068c9b7136a18544f8825501a21c4c388868710d223341e583a90b6a09542e084e9044e1abe4fc85a486d7019c1b543a983fe0e440428215027a21943f440d18b6a195439c85b50caa177c2ed8615052e166c4fb88e50a5627ec38286ff0e121a1c34886c30eb60a0c14282550b6a277c32586770d5e27fc1ec83a9007a07fc06880cb042a091409b818c93ff192c357866b13fa0ea6219843106e60ea24fec3cb07ae0e4439180850276208a4fdc5a504aa170427489f9892a1e8a4fbc5b50caa1e9a4f8c9f1136a26dc3c0860b13eb1dc4112876e93e708c43de49f193e2089c3d549f1936a26dc30582538462089c3cd413b83fe094c09d49ef85021eaa49dc5b5127527b61ad83268dcf1b9c4f4c9e90781196e32d808687730f441dc49eb8fe6112c3f543b9816e0ee24f4c101078d19ae08686450cd5279e1dd8311099d26160158025130a1cfa4f2c79b0c1e1e9a442c453092e22124f1c5010ba126de4d989b693c3095c2e0819d0481277e14282831025277604e839c93b70ccc03747598eb20024006800b00751b16362859293b3038c05846b7879e0fec46688a10bbd198e33180bc87b70f6c31686b693af002c02f436d87ae0db24eac2810edd274e042821493a30c6c01149cf901e17021a7c823069e204a4e6c2810f5104ee09d821486d30da421a434f87fe26c41a783d712f610d24e5c4c1031927260428390938f0bfc3b049c585b60e324e1c2d5071926c61ff89b0936b26d44bb85a30f2927063c885270f251aee24e8884889b113c22686288c5f08c43d944078c5e1aec20349bf8fc2149c3ef49bd88aa11ea4ddc12f032926e63df82770f5926d62d189b5136f25dc3bf49b58b4626ce11382350f510ade15b869a93630d3c21749af8fd2149c3f349ad8f6e149c3dc49ab827a11aa4d4c463032213424d3c00d001200c24d1c45309f2268a4d2c4531347124c23d49a185e212424cfc81f0b9926761ae892c933714cc24449998a4e057a4cbc4950f6926564bb879493270e1c003499186e6149c2ab436d86da10ba4c7c8c500dd263638885da9317078c46d498986aa01ba4c3c28505062092410c0bb104126161b982fc930725fc1fa83f3103e21542e649818b6a16ec3ed497f8b96173c134881e92fb195434d871092f70434316866a92f325e411b82330ed925e63b882350f0d25de4bb822f046a1e124bbc76d04521dba4bac5b50e7525ce0c784d292e31f8c1e787d692df107c210800c86e30d5c1b0830c86d70dc41b5882490d721ac46a495d8136098c10c49518f4a137c3d149398eee0e943b949258b3a16542cb87ac922b1f941e787da9193059c24848c39072133a45fc05d06ba22ee26b81ad032922de24e848890f700cc017839e905b16b42d587d28e9b09e4140879a8e77177c32a89388e4b1c9439bc7f709be1fba399c6550f4e23943d2472f82020312392c7f70fde1c8622584688dfb1bf43f884df0fd119562cc86548e3b118c10385928e1f11842c9470388ba1222034c219043e081c0ac401d80d2007237ec4dd09d21f9a376c6e90dda13a43ee83cf0fa11bee1c980e707191bd610485928ddb1ba42e082550f1a0f3c3c546eb857e0b4c36c46b9801e082435c46e98b5e23342df84e90f1d1b9e1e386d900860312372c0330062124236cc4cf035a148a356c1290d591b1622a84d108f604cc35646b981261ad610d8219036a0562359c4a10b4906b626781ad09ad1ab60d481568d3b184445f469988ba20b200ac7250029017e39786ac80771c8434e402d8e3a1a62010c0210075007600e802c802f01840128016801b003402f400b8016017a004c00900bd005639d80148d5b1d3400a469d8e6e005234cc7330029015602a8014806700cc00a40318062005202bc057002900be0178014807f1a6401f46838d321a0a026c6b90099191636c86448c5b1b6431643898dda0e22003c6ed000d19be376866e8cbf1bb432f465b8dda196a31ec6ed0c7919de37e86768ceb1bec33a458f8dea163a15dc6f505751a6e38186e68d2f1c0c35946938e061a4a328c70f0ca1195e34d869680f31b1403c46538d8a1ad22c7c6e90b1d1946372858e8c931bac2c743898d5a0e2215dc69d057501e632b8078809b194c02646458ca2013201fc649007d190e321803e8c5b191401f40078c5a001a418c5b9119120be2748924905b003445b406b80d621ea415c5951229206601988ba85cb16644ae41e788be)) (q (ReplayFast.packedGroup 6 0x274e2d789d2877316ec1dc48bf86ca22fa313c5af0c4d286e29f8a329193117c46446558b6a195249ec5b5127900f60ce803c9377073c4dd447188e22912094c1291435269e0278009001a002c372487f809e21fa480c00b134d233e1fd83cf085d22be2d789608ed716541ff852b0bb51d5604c821a826304c40b4415982520562366c0990729014e22584db0d99014629d88ae809f014c028804f12021d643aa88cf0ed51d76177849d13351d56480805300a2013c3ac875d1122089c3aa416f82de236a52cc8f90bb90da61ff836894af060c0c0812702b509ee1fd827a8dd70b543754311862213642674a558a5a0a1c2564a53829a0872408c4e910212946163847886a316bc12885c0869b0d341a88556949f0c8c1e04a4d8b2a27d2525c4df08d529262ca8672919713a44654a478582008a522c2c11445290e04c8390948307dc2b94a3f84d2207a51dc21b042e039451d4a3d840e116410d821708f611f40728343147706e402341c18382156a51cc1d9052a016c2a94a37868a03a40234993870a264a51ac2ef108e1aec24787030146117c0184a33893e28c60b2848a91b313cc46c4a2f8bf622245148837145b1084515c28d0bdd28a62fd8a278aa2289614585ec906f1d740058009001a005236bc20908b6081c372871b06720afc1618489092205a4486849f0a4513de01f86d709ed0d761ae83c2803f007c41b426d803e09b2322c01f0c89077e00f81de9393007c4e4499f803e267a4c1c01f1305229600f88a490e3007c43849a7803e269a461c01f1185015600f8054805f007c0174057803e015a018c01f006100ce00f803280d7007c0354933803e24ca28dc01f0a3524c600f89309073007c41c48c7803e231a45cc01f1171222e00f888a90db007c436469d803e1a7242ac01f10a920d600f8834808f007c023481f803e207a511c3430045288606e80c4943f14942484a1d87d618342e546e5803e1b9250dc1a9032928661328a178132087a50ac153043d284e22d8545092128461b9870c90f7007c43d416d803e18440b64a0f896a169a506c5450bd9158e2b184448adf0aac153856f0c35282e1bb8570922f1034301891694130f041b284ce81e303bc07885de940f16bc2e04a05822a1102501c49f09152806337809e93ff149c48d44078bbe21dc20349fd827a20ba4fdc1690921272e12e89ca915b183c456495b8b6a0a144ad488f8a56223a4fcc6ef10a2057a4fbc5f90bd527d62da85de93e705940f581da93e318442e7490b8b6a242a4efc11b05592066206881893ab02c405680f981f204721aec35d078d274609f88e2939314142818046938f010c020852084db09ac1368046914b17342e5847b01d222924dbc15308f5239e47389b38d921b72324c64908d1080622782010b1d266e22d899a932f097427a85c0903320641cd48bb883e153c2f948738c0e0b32438c391072603a4439483792ba20da38dc59111751b1616b838c8c8b002c006802e875b14cc245406785ba241a030c06700c2271a092c37b0891033601d8871080a1df44ea87310e361d4c12a85b503fe10944bb877f024a0eb438882830bba21dc29285270ef61b1438286ff0d0e1a44120824301ea1914026865d0cf61c6410a8073019a021a38cc12103360632362c45b04aa16d42e084d909d21de424a86c4824b1c6c3a982550b6a07fc2ef87130e221a1c4348693119a17044e9824104860f2c06784ef09d20f6c32383b10ce2163c092809f0caf272410a41238246027a202c03b136608c411386e70f350eb612a85b503fe21a434988cd0b82274c1d6824309de033c1ed4403932e16921d6c405080609542da81ff119a274c1d683d307aa090c411865710261c6414149b589d2155a385c6570e1521c601d89b710e218243c0497f8606244615e802290e326dc01d88710c1227ca484c3f10b9d2256221844906ae07ea438c9b70dce00ea40ac13d12111b9e30b85a28d5f046c221416d92fe0fc40b6467391a6224c47246498c661922141c5b50506156e29685dc83bf1454438416d92fe267c1338930807726d42ad876d0ce600ec30a8814807722542ad87990b6a1d5c39a871f0f1a1db43c986e707f210041ff88170f120dcc35781df0c96261c38287070dfe1a3437088510bba1494293879108b61e141cd839d04060bc4179809d014a028c1118759007605b40c988970abd077e29681df1221261e4e986ed0c7e0f5c27785be8ddb0f6412c85c28dcf22542ad87930ce61e642da878d130e0dcc4ef85df0e2a1b84373855709d221943c746e78b6a1e4c2ef871110d2261c17a85bd0a4a149c3c8845b0b4a125437486ed07960e441c6808d0dd6274437349df8ab61abc3cc49d384ae272e27885c0930f1acc3c448958ab626d43cb86730c162252488c9110bb922563b688158f0e08ac3c246af85021e12344c2bf066a008a339c9950ab700a40f0c7830277089c3d6402d91ea10ca014c029005a1dda01ec125139500b611387a0805300f44f889b7136a04ec014877d0c2a27d2014c5b50d6e1cc438d875303fe07842ef88770bba0fe4200852d0a4e0e6c1ce864f0ef60bc404e867308b6164c03f802d023e00a43b78223102a21a434541e18e361d4c12a81ff0e261c4434388690d2623344b085c1048609044f083cb07ae137427486430c5a) (ReplayFast.packedGroup 6 0x4743d385950f5a154400a819b02ca20843d185f90f3a0c4416687a10be60fe41d283730f3608cc2cd878505f21b0421785e78796290a17cc6cb0d4a234c17c8a790f490b362cb811d0f4e0c443cd85950f5a15440cd816510421e8c00a857f059a1eac27483510e0a1b2c2cd84688623165c08e87a70b2a1eb42a8819b02ca20843d18a2f0f5613a42fc879d002a25243cf85f310e60fe43d083cf129a23d4479419b802a16542cb87ad0aa2066c3cd8311081a181c2f843118b2e16543d6819b0f3628bc3d58551002a25243cf87a10bce114c442879d0b2e16543d68551002a25243cf83cf023a1e9c2c0857d0be60fe447986bf10d21a5c48185bf076e0c443d245e78b2e16543d68a2f0f560f3c08e87a70ede15fc2be87a309d2232c4a682c70e0a1b2c4d5880d0f09066e2cb8806802b16542cb87ad05161e6c00a8806818f12442478453097100560ea85950b2e1eb42a88ab50b2e16543d68551018e179c13a81d5051620843d1819b0f5627dc3d0811d0f4e07441b983a50b36165c44b86cf0c6a0be41708491002a2b7e05183a2912f165c08e87a70afe11a446984d90f4a116c268459b8f3608cc56e87848337165c08e87a70f36166c2c1857f0afa16f4128862309d20d4438286ff0d9611a440b86910f3a09040cd82429043114c24c848a8337165c08e87a701661ce43ad87230afe13a416582c906a21c14365846b0336048411b88570f3d08de05b8820818f165c2ca87ad051607440ea8551018e122c24882370f4210342f542378b2e0bbc3ce82e10f3604743d3857f06e60e9411982370f0a1dbc24c87a315ba0be435186c911a611a444b87a495bb0b1c40640c78b2e16543d6828b0aa201642c880150bd6105c0634ab58f3a17e61778ab4818f1e6c11987850146022c10c808301ba031a08ec5950b2e1eb429d811d0f36181444485ed0bf20a2c41b4abd83aa05a251ac817108e108420f8644890b127451a401588be117400a411d852e16542cb87ad0a7608cc11b87850ede127c242848b091e164422f8ad50116028c041821b0432053c06e811d120a09c208ec40d0842047405544858b2e08dc3b782330f0a16543d6816502c62b742c8845d090a005404580a301060e8c0808abc95bb165c11b876f02c6059424f85950f5a14ec2448abf0842297a4d5c57f1355125e22984971389239e40a84db11cd2b6e12a862715b31c2c1214ad79096173c13481de82f707ac0bd4a038a76280a56ac2f100652b4e55c89a1005d2b4624c848c959f102c0fd4acd839615da565c5490a8e1912564c53d0a7e1912563c66f0c852b1629d8948958714ec30285f09583078c4a14abf85e20bcc0048032955b2ab44d3848107452af620f89009577011c16e838c9573117c22e802e956f21a44a64ab5894a123a559ca9707212ac608d80aa9107220c21945f9851a17b22cfc7b5045a1e8a130c26304c2011a166c5f90599132646384c9156112ce259859e956317342e583f304d92abe3058982947f173c2e584c98a2209b211dc7130e2219342c7823b0991064e0c9800a8da3112c46a84df0da1213e2d7884e809f013c51f4a37809e28da51ec04f147905b6027816c84db013c13641df809e077a4e4c04f1391267e027899e9307013c4c14819809e2062452c04f114921c602788709187013c461400b809e002a004c04f00110036027800c92df013c4b74933809e24ca28dc04f0a3524c602789309073013c41c48c7809e231a45cc04f1171222e027888a90db013c436469d809e1a7242ac04f10a920d6027883485bf013c16f4047809e011a40fc04f103d2ab60278901001200340058033091d2aae02783e307be011a554c09901c60e4200fc099003d292e2258a4a954f06d40ad49d7809e00344eb4aa5809e2a94210841f00112a960278421083e002c4b7805e95470d0c1a283949477013c0a989b708fa0d0c51d4aa18886111c19e81fa803f013c48f821b003e2a7e0da80e904e12a760dc81b7043d01a604a80688ac7013c40f84d08ac315842b14a9b927e155a54cc0df00f9075e0eb8168952f013c1f483ed008d2a561ef83c695272a4c40185ad0fb52a4e2d485b30fb12a4626a84cf03a60652546c4cf151a134a547c45b0a8a133a546c463151707440ca49c5809e0b6c4e2847908fa1bec1a281b7008d283e30a8a0e95130d6c1618324950f128c2454a858aa217ca03ec0fd00f915ae221856b08812a0e26e87909503124c2454a7f87f227d21b8c4a506e128ce25b8a3294fb023405180aa94f718645204a7985c2284a3acc28d05161d6253bc1f5055d1116083844494eb26ec0f249db86a6276a539c71102bd088e1408203044529c6050805491ef16a4494859911ed242e48588a106a129be38286cb08d129b60b1817e8bcb1a6c38885e494d70d8443f4a6986a222843794a6784061e1219bc337064d29961128a6384621dba03ec07d0189191602780090c8929861a983330701297e052839c94bb107c2a585ea94b715342f64a458072060a519c039030127860eb8901809e24024c3c5af130d10160b58404819b17540664029841a00a24e8c4e313a10d3e2d4834e880b175420240cd841a0332399c5af13c11ade2d786b680531754014466b8b6a1cca031c0630cd51bae16086ea8de716d437946ed8b5e1bb2033c50d00cd))) (q (q (ReplayFast.packedGroup 6 0x12641c583dd11de11bc4008b0f00be2bda587c77f0f762c3c1188794961f1b9410d446f91de0c0c37183dd071612641a0847508de00545998b0f00752cce24c8979160f1b942c948ef801e154c241894880bf23bc583820700bd2c3e3728b0695f716bc57d85c28b2f165c3d646e38606124c37183030932290c5874b31819a1e4a597c0cd0f212a0e5418792874703f41d14b2d812e0e42504c32114112cae0d882729637090407980bc834315740d0855695eb091412181c5031923d62d78b1a8dc71b8c00784170b291b8e0078af482832b1c0a046b984061ea2181c8f50d721b8c18148f591ea0f844054a498f461e943d48a490f4d2ca626781d309a92c960af87a291eb23d43718b24964f1e9c1148792952b13a431346e3894a1b8c22d868900462c042678a95008615240808afe964b23d435c830389720c0c22d86e30736211c20c864515961344248818f13752c8e407862695eb105c57a4b218aa205942484af58be62c7c1e048f591ea202c1a084a50045085e0a7821694db10241cd4a39900a29b247acadb0d720b1c25c830315ea202c1e58a39002a0f7401d889b163a0e7a405c80b11ea2c341c84b1f86be24b258ec0a3005d2bd635c8af509712c6e12a8244962f0f0458683c694cf07fc5334b0d82022b9235ccb0d08121ae253cc7eb0fe61ffc3d484df0caa224c39046b9961a29e424e86890046010c54a872f093e2c2c35c803a962b27bc562c28116210d763e6880106ba1f9400a8633074a2b12589c7ef0fee200c1ae880f12552c463d187a512a21c82586c49d16031a24011834107812bfe00480c495eb0c0c2a94ac58dee167253cc00f158917a61cd85e9073d28e63f587f308962bd250ac79d074a1e824b5c7a304521e3a2f4c4150c8915fe568857e8aa7105c1cd41d582061912007c00f14f211bc0ea8ae90bd212542a945e980260a3c45f81070019154e00783dd0aa6075453c846f15d20a544b58499161600ea2a9c1d514f211bc0078553077e17a4267496b8b261c7410480548aa7075453c846f15d2003c2c9828f15560e74081807f12d600ba147c01106462bfa0eaca790aa60af4147846f03a9154e53c849514f2124c50a828f020e11bc20a887f0aa6076424885f11619285620b828e8dcb081c104887a851f003c58a828e85231e4c481879081cf039c074821c851f29e4007828f162612541ee838b08ea11bc1a08499052228e4585803b11de086c10386e4851f2c4c147429d84c22852147cb01001e2aac1f083dd14f211d423784950b260a3c1458b11110e0a7414d81bb0266065a147c623051e07642f54b13892629e24b5c1910016118c4b54afb84aa09443c34ae386821a2401183e3079200445714a7994f2003c1a0897f1626041c1df841512e62bea53cca791626041c007834112fe105443f839f0c8a07642508b169633098410c4b1792fe2c6253ccb1307f22c5c00783e115b60f2c13a82c7163615fe5088a790b7e1c1437f86cb10a20d742ef857f002a2bd258dcb13020e105443f800f068225fc1cf849d15922c665238490959b07645664b17882e2c4e0078b13162b004415f8afe9627003c1a0802306060e6a588cb01125a002457fcaff07912c0602d80ff125a0f2257ac7eb0ffe232c3fc41d5820e2bd40ea81d909212bfe06f8ae381fe0312546c02f0741003e5718af9151a003c5718afe95f32be41e14a8d9602116c574497383b225cc5464aed8fe61ffc3fc8aed0f2923be130820911dd2c3e585897716112c365858499081200ea585c01515e220022a9c553134d27064e08798961320040668794960f098410e424b83fe092c1214b0580ba0a3a581c57f0b3211a43d14b0195c60e4457288f495ff105457ecabf15f719141cf4af995ca0e4257bcaf10075202e1e0892d06b60e6a402c8050f5208943dd4805900a202a57ac41500192bbe2da85b90fed2b9603d8ae495b716bc2dc87f4919307fc56d47258dfa17021aec725100509c6021804504e1003e1ae8ae3001607440ec88c908b213440074ae3820e03fc1e148c995de2322007c00f15c623d2576c4dd0c4d23260ec8aed06062322576c0590026003c0118043018a23d2508c6fd15da1fb23f4caf508da1fa43d187e70fba1f0c2938a1095eb1b1c36488510dba177c2cc879d0f4a1e844c887a695e71eb4114879895e300542cc87a895df118c5744aed8fea136c3fd4aeb8f7e08b43d64ad1956a2b42574c1d903a21342568cad110052b9e02d805d05292b9606d80c486bb016c007835d15c7031406d8390913f07fc44f4ae190aa1742568c5a90b621fd255ac5a90b561fda455c8ab0bbd29e63fd88030ffe1fd452487ec94db1e544028784865f0cbc1ed42238b32088a484c3e307212236021804504e512be05884af003912a6254888c84fb09f413f88128d3b1844484869c824b18640924a2f86760d0422449f783ee127c0c0451384d6144c2e648f586ba24b41e345978452200200ac5970029225e0a38a6c910b0cec0fd4837868209822fcc37d088d16562a285f2802b00542ca87ad0bf2047231ac2f3073517e620f8421106d17c62c98207041200ca2cdc591043510be229816315a10c462298489092212640b442f98412081c56a42cd901a02641c88341126609b40cdc14f043d04761cd839d05e6029432240158b2e) (ReplayFast.packedGroup 6 0xe6c178807d07392b465368ad1082e18d420b8a2714da00342578a8507c22d12536c41710fa29b417982f100f92b4620b8ad1121e0f840068417150a25245248623051a18d42574ad1882e0f041e1868915a2120c1d18af895a3105c58b49a78b2a29e4412c5450bd6165422d800d15560f845688a850c460a344d3435b88a60d6c496847914b62092513c05b144d238643c859c818f003454285f313f604c447089191666031a095c01302562bfc19c847e968f11cc0074b458782017402c892d14c127ee02d80ff066e0f24009845d058627ea542c551150a17ac1458622962f29e42f9405786b6117c02b4a8782220a9a515c7f30fd6137c3ff432782ca2082149c417102d00360068417073a0e6c17982f100fa116c2a288270b2a1b94149887f150e0c9c3cd8771044e1e1a193cb370bd101f654c8327066e010c03e448f82ca123a513c5f301fe0cdc1e482c30e0520de2a78b168bd3298c3c2420b89d21e8a008c0110026082c387441d9486026441b880d001e169220dc68909a600ce344847109ad0036300800d0836221a006c601144e1074005800d001200cc2f4441d8c0210745154a318a9228c24d7c54909ad249e49f892683cf079c00548f98b5223e42ed448b86c20d9424441c9839a0724245485d935e1fba243c4870ae90b7e59f887f05be122a263c5270b62136c22584c710ba246a018c031006612325a1c00d00160d725a0c45d08be0d724dfc9bf0fc92cfe24689e109110d6e1af835b09110d8e24583630919254e1aa8446914316a42ef88a112a529662d48a58904b11f423c8339008d15fe2d4857e88fb11f40db84788ecf010c02085228e571cac3a3876710491d9639487450eca209259ec57b0ae207340fc4b3b81460e7a59cc4df0f210cde1e4833707852cde112822b0ed92cd63d187a509b61e9a599c35b07912ab60a8847a94b7010c020851e949f01040aa8834947f16bc2da880292fb16d4101897c93af0a2c52d48c191421952430c45509f22ba21c0c33f0701044e08984428c8314c4320423b89ba08ea034c26300d1183600a886083a31514524845b141a22242f5842103a1144e3068513126228fa34ec6110d3a230442a41d190fe12444d381d109ae2ba419c8a88847716e411d481b8b5e206a386c5b50e1912be3228aac86ff0dfc2574069808201a2202c20d080916ae2d589d6818b106c06246d18b561b42430c5b310c1014e00a80529023005440848eb802a23aa47ac1ff11e90a3e1478a4e913f16bc44f48198c0e20622cec0150b39052e22c814a900b0834402406788a6019a51bc1b9146d26f628089bc965301cc57a4b258af6257c037407f873a115427c859308f601fc095835c947b053451e4b23965204a426a4b1795ca17ca58ac70b12792c4e1a28522961f2c943f74a9b953616fa582c1270061203e40787209607089c3ca4a9987822a641e44ad98bf617ba06cc28b051a036213bc2030b5e09441a8827715b1052e28b814b08fd2bfe1af832695ef1edc11687a495cb016c5824adb81ba011a568c32103592b1607d8103015d2b060a3821e951b07c415348c98b5e232230fc5af0c3d29e61e1839501fe2b92530c3c30e9b2b941ca40c5864203143a6881c818b20e406249ef8b7227ba470caff001a23820bcc0b102f2087a524c4170bd52886530838106b2133a50ac2c708d920de54e8aaa82f720340bd82cf0dc905ee4068a43106e247a0b0c16102f5282630785d3055e045c44549ef83fe19424ebc9d1101e265a4dcc3d709e624a24abc4f504ae254a49cc61910b505160a28191037523be08d82ae8bf30de41a34159835205622b7c619023617e211dc711047615ba451c2e70065217636a87149037094456047e9812a087a3a6c0df07911cbe3c482290f39187e12a81ff0481015e02b881a8aff228c2ee456f90d2255a18ec43f054a110206cc00913ad03161908537099d015e18e805680bf25fc1cd400f81b2003c1a0856f12fe017c00882bf018915be16a805e818b0f2406f807d10ba03122a9c7bb04b61e5223ac74d13710efe3e283a50fbd0d760198a8c83d306ac26a40d981b20b3c02f40d9801e0f84555838b01b2105c204835d077e0d041e582c708ea25fc5238a091652128c2d1861f03d200741608ad11626154c15280b08aa728441fc81bb026a1fa44f78929101e2b1223ac49501b10d7624d80d88583074c0e7849081b30b0402f82bd001e0fe41e582c705aa0b3c1f083dd01b2154c1ae857f0502292206cc00f07ba0f8402f82cf05aa0b0415e83f9058e154c1ae8adb14f22c2c06c859d093e24e41178a148583017c160800f077e2ca4510400f80be004415f856f001e0af41cd400f882e1cbc02f82bf058223bc00783f9058e0b542518a43142211d409d4a21882a10640064a09883217a2397c49b001f017c00782bf0781003e02f82bf0022003c2b7c3c713d228842e840d98de21bbc3648851162a177a007c41700be0afc1e389e9001e03645218a3881b3004439780d9144210242b74809901208b4117877091df27a45048b2900191fee3fd8527100511be3da84df0f6d017e237805f09421a2401183410dc72c5c1c8447588ea166458187ab16461e1223ac66b165e1c4c3658721019a1e3a09dc78302761e62237c49500bd0c0e02d8ae480bf1b8c1a0830308ea)) (q (ReplayFast.packedGroup 6 0xa8c2b848b18ef6137c3bc4631916218c444e426784ce24c247bc52514b1099e1338a7691af0fac46b44898a4e1c320ebc1d709110afe10382be918b18442e945f58bea0742460c09513b122ce17885f09133114c48341f983f215d2047c08f10f51c6e4628b3c8823104438d42bf84122a4415f887a80db0aac15781cb00d91ab635684d08e37104c00545398ca61a5229bc5370a72002a380c107001503a604b80e907211086210800a8d9b0fec47b41db812221ea03ec40100f9059e0058167032615240ed45e1881e2812243c45d05e20e6c205839f090e0e6a283ca97157513f623d847902aa0b7402343ed81360fb41c844cd89162cfa07fc45b06722a2407f444587f6230218fc3fb0ca90b46380859c858b152400541778c22045422282aa8127149c3fc4031806200cc1a18345012622640bb429d893e07dc0be409381260e520bbc03100660d0c19c887b08ba0b12019c95d04c20b42018c591040e0824019803102ee0c7c26682d506860a72266c507063e05dc486829d938e0a7218fc03302ee08241038591006221b418f890d126e0a7419c84fc863f0b541a1831e8067127c24c84cd06861b3418f85e100651b3624c849f02ee1462266c4cd0a0f0d1436644fd8412081c2c8887b058b2b5416244cd8932127c0bb831f926e0a7604c898682ef026401940ff899a1222019c45b02ee28c40198aa3153a0a7458c85230a661b5a019c177153a116c280881f009e24cc459821f1582082443d8129072a0b3c15e8033091a151c0b889e1021e03ac07f82a682ef2a7427e831f13ee01ec40f804f1266087c0758177054e03fc14a44fd8932127c54e854902ca13f454e845b0a0e24cc248897f07290c7e24f849913ae002c2a389f7009e22cc560820910f60c7c38d49f78932127c54e84fd962613f429149d7953a043c40f8987162613f61a18394866714cc02284fd0aea0ccc26989bb075914fe08d896c8a7b14fc29e800a875b116c1d648f98ffe23e440049b78136011a186c0390619211e05288468a070e942ce44d7801a135c26884cf1516011454444d7801a140c2828a891516135a0e3c5db038e177a066c49b094603324d3c373079e2a6a452c3411149178e1a1838c8bc3026c40f457d8bc615f42f049698c02275c52e8a2d00152546274894c8de70fec379494f84d61732480c7c309b61f12431c27510c5228e40f85d0912f26c40318430861b0df425b830c8e6f1664066400b80162bf20f3c60f12d100be05280a303ce00ba305c48915be2d02243c399020a2cfa07cc90f0132121c05680b10c1603e20ebc1d709191aee42386bb014a2b220f4ca3701d211841a082bf03d2011a369c2d5072a28dc23f46458f5a00343cf4487921e10744068a4306820fda127c1890481038612780e088a3245440143a192a21eaa1cbc73710050dc63e887d909be1f4a1aec05d03f10c2e346822285db103421f42eb8f420fec3cf42d987960e32168c217008d0586118878282b7114434d40e5923e02642e4826d05ae0e5a054c85d161d022601c89b303ee27dc5228901022202240da8ac51519022601c805503ee27dc522816302c204444d9804702b6022458282e905a20c2416c8807055e040c07280a885b3159418840898112253a0b0c043008a0de40ad82d90a36121c184408b811621ea02ac055007202b44b6808b02220bb4175816107420b9c1ae42eb85da015417542ed80720dc402a896d022200e4056808b02c2228c02a839e82c3051c0b0800a8143045c3694055807212944d980550c8a0bb404c89a680ab129401c88970142040c08880550da60ba404a830d06160cec1308a8d008d26ce0b281eb030126a602e805903d6060443f82a6934f00e4369830d0616045c19d898784c2066c023494f814204444a7494986b20d94223490f81362aa405848e181462b4a004c39d014a002243ec6270f15215e3138784906f23843894825817a2bd240ec499136d17c622985f0900f0444156450f8a1e15d23a6c45309261222257c2290f4d123e11487a4801300245a14417825e05a21d1c53b0c0a17aa1adc45f0d690cde2298a8085271ee411687a6851f08b43da424d906a0544023412b845a201a070c24d1045031e15482ad04c206e40708272818b26cc46d4081894a123a03fc15102f90036149800c80fb192c4c3407b8bf6260a02bc2ab16560ab2006c417001a1654147805700f6124c03f407b801a015c22d80c5082e16541478545160201ec1f18aab107226a4574835d095e03ec53e407b94f2165202bc00d082e015c03d83dd104901ee2ca845b103a0f0c53c80ff168e0b7a02bc00d082e16541478b01134e0f7443e885702061d32006c41700f6114c006853b092625244548a2705bd003603d8417001a015c1f0807d06b62a641ce407d801a105c487405788a6164c1e083c3163e04ac0408a6115aa0e8a006c07b08a6164c5368417001a2524524805707c60f7c1f080c7150a188c24c882102c60a3455f848880af25242298593082e0f041e18b4514f203fc04084af168e015a03dc41700fa14ec4a4807b00b2289c24f89fa80f7105c03e853b12922b445718a490c0a20dc57c845d16820cdc03d8392906f105c41b4af9929221fc1f1841709220bc419b89190b252b4603e853b1292105c1e0868914f101f656884170a9e) (q (ReplayFast.packedGroup 6 0x58630b86a910d20834433849b09460584313473791222992395c2b70ed21d6c11386fc8e1f127c52046fd91221d4a15bc2290eb5048e2338122856b0ad415b46e7801a1b16448813a8c8318243d6462f8d8a2152304c22f0f0517a62ce86df0abd12861c8839303d2008a228ca9308a2170c401446f8eea10143c5441d811a0e4a009c01308c6078a209ca7112f904ee359813a86bf1c1436589aa85b302641bf413b803a1bac09d42258c2e00ea0f1c4d109aa0d7c192416f8d661df2062c5a5018a05bc0f188491359078e0628225018a078c2cc87a483c70b6406284a3052e128400e842509ea2cba062c16f11e205bc30487f70ffa125442e84a10f9a128c3c1801d02de26fc42487bf09ea03143cc416f892a05bc237822503c50b6602f87de83c705bc006849510ba1fd42518519001e284416c88150b7e1c14365800d0fee1dec20e879113562cba0b7c4a3094205bc3bd801d0dd61e94113879082df078c0b789230ff505be0f1892302de089629380f882df125442e844b1422128425188150ffa1e0c3e6805f122a26fc495882f0e0e1b840b741e380be125450884a30942078c3f887f50fce1f143bd87d30f6e19043ef41e3892a284425184a1102a03e42f4862f03c61e043ba87710eda253438386e1044a25ba0f1c1e30da61b9c20983cf0fa203143c546d38f620f3c3de41e383c61ed43de8787089627f20f1c1e30da61b9e3f687cb018a1e5a369c4130e1e240a2f4c4a1094617a2320c95106e6249a2f4c01d09eb243c4e7446f88de202c28c800f071911be00687fd10ba1fdc22588910f06202c4018815079620bc09e841d138110f604b838e88431e843f289bf02bd0dfe10e815510e20e4c10c82d50dc9087610d821d043d09ae0438005165108762c886d30dc9052e499826b0295082e22c898a82970fd449981df02aa052c10e85910dca0b5423f414b926605541fa81df071611fc0a5898a82c31084237820a80bf05842d185a51486203404c843d08760fa41bf805e82c3169437384a3107613d423787bf02c21e62237c73708dd13d62f4879a89e70f5432144df881a12161cd8953154107560ec81d488df26542ea876d0f0a1664115803b0dce1e1a210c5d513b1093e12788cc883f1c1438982e50c81104e3b987af04621e221d0c10b08650e5e20f842083df2a5c35740818b7a1bf40408a04811310442f540818b7a0e84040822d08dd020604081ef09ea02241d28847148902262de86fd011214ec1cb8525074227e42ce41ef8b7a1bf40408a270742136430c8115141607dc2bd837b04520abc1308a1e8113289c2de86fd09b2022427a861903dd0dc6209872a8113289c37e84d90b7a02241cb860503df290445840898b7a07bc1b884250102016c51385bd0dfa136445881f70aea02244ed806f067a27a20f7c4850102016c51385bd07421bf40f788b10112140c52241ef87f60f3c2d480150dde1be443c88510d8624d44d884de8103289c37e84d90b7a07bc0408396890b1bf41d28485148907be30289f703dd02062de83a109b21bf4513876509ea02041b883cf105a14f41fd88950caa287c388870310d21b942e18249123d020626c86fd144e1d9427a8081148a0e9441b85bd001a0e5c55a83a105021bf429e80150bbe0fe43058375805e0e72040c4d90dfa289c2de82ef116214f40fb80810aea0dd400544df89e60b9426f44f389e613943f34a278dfa127c50544df838e137a415c3a51055282e2de88b08ecb186429e8a0b03dd1cae1468ac2840b1864205840f03df14f400581ef0ae5056e102815a828f051c14e40a3873e0e6c05280a3099900be17882f3005d13d652487dc89bf137c3f384f50e55137e27384df0ec922c65168a271161292626f87de948b1f1426f87c2945b1e04513ca11074208bc5024a1f96721e3a502c0d1145527de302853b0ae20d5c1d14635881618d24f0c3410045275624f81f7148215d430c89da933f046c30c8874824f049c0ab498b88ae022a1a6c3e115c218842e541c386e623742af834d0386192a385c83504c61fa21ccc3f90732287c2ed4629880203c4218427d8c4e093e385861e800f080c00386290c9e09f41274105820a2b2a4bec0bf010518c61d28630913b16644be48958b32278243dc3a5113902fe05f887a811b023443d407180e221ea08cc119112925be3b7898b0f3924fe4b7839a8e1f24fc46d46f58dea1c3c43d40c3818621ea217ca3d011e0862048c87b01220e42071c34505560aa407181b3008d0c4621783109213025c484477d803a1bae4fb85a28c031a2430046cd879e1b32300c6eb1446133a2ffc5cf07ea267a07cc6b313aa1694251877d003a168c30085ff0f7208c407c87928147028c55c49d593aa27ee2d18891003a27de52180f9087a23ea4eac7fd13aa224459849d9966227563fe85990f4d273e04c89d492bb273c236491d8b2224744ae42098b22081c104448192ba120459d495d88ba117c43d470385e21c0a405c3e110160f841c6481592ba003457740c583c6136c0628814905b20b44ec87f493c30a0435b49d98b6e1f624d3c5ad134d152e2a5854d0015275e3ee87df09b61f82104c20915aa075a1f7c3ef10a9020e041887a92ff17b408385ea8c5f1e34317877692bb16e42dd87d2914b22942e549378236186415749078aea) (ReplayFast.packedGroup 6 0x5861178738829f12ac0a98a3d04c620d422b808b0b3504f622c8457083904de24e88b5039621ba091c5af0b761f62090c2a3023b06040c18163154d015e1cb811c8033015c3b480190df90416285885511ad03e622f841c81e701fc0f740cf87d2049205ec60709bd01860fb8a3280af033c02b82b70ead015e05e876300321d4c02a80570b3a1bdc3538add00c1035e04c8755029e2aca05ec0bd019f1d7c116875a817b00643a9875b04521d5c053c09914860fb41f48986803304dc3ab80190ed205ac0b7407590d6167202bc3a502f61d82024c2cf072500a622d82f109220e6c082839e803308bc3ad400f8382050a001c6e5006500060538001001e165a000c00f100a003c09180010ff2006409a869310d216bc12a86270b86136401480490c3e048406b88690c4e16bc12a85c3066200640d2801b0e56190c007874b014e07fc2018b0b01f2000c34d40498032006c43486270b5e09542e18331034a1cac00080290c5a1a3c26c800f02461fe414b8281027a08e2014c00f02461fe434985af04aa16f40ff820d01920f6406787e30486186408d827500ad000614b869310d216bc12a81ff0b86058400083d9019e090c13a81c4800321a431385af04aa170c1988019034a005400d872b0d2607fc31686430c8e199c337867b033a00a40b584030d36000403a8003000a04841208245050a02f2001c01910d2189c0d285af04aa170c198872b0036191c33d86430cde18b4333869303fe027c46a8af500ee02f402580f305d900062d780010092000c3a1809f109e2354412419d8032006c43486270b5e09542e18331034a1cac0b080150d2607fc10684250c32046c11a84030d3625dc43a8275113e0ec41ed4161824612ba09ec13501af04f44d287ea80eb00644348627034a16bc12a85c30662006c39580f909e501ce08d893706ee257c2bc8965146e158200cc68503fe095410a801902461cac34988690b5e189c2e1833101ae05842328075033a18b427b865d0466005434d84c1048a01cc04342338e56048c43485af04aa170c31383310d0a07fc10a801902c2119406b819d09ee01d4053800f0d26200457887a90d360a04260861e83c308cc0e2c20d12ee08a4135419d8d0a07fc12a82150b5e1a4c4348627033a0914039873301e609d42e180d7038a08340f08233045225dc04386590cc202f4427826b8f42267c3cd41e183fe1a4c4348733014e003c4e6880080eb1a140ff8255042a21a42d785c301ae189c395869300ea07840ce8733048a03cc1d880bd0cb619920f0c07501ae0cc400c862d0cba021a0b0c1ff10d2189c04084bb0d0a095410a800f041a05844b587ea82c321a42d782550b86035c313833100321cac34981ff132e05820e2c123001e12bc3fc41238e561a4c34288690b5e09540ff86270b8625644e5833104d60f54091821500320582091c00f014e2c2c135869310d2095405389590b5e272c2e1862706621cac1ea801b0c8e19ec0e283b10ce207fc34d812302d610140f0426b84d608d420d8869001e029c31384e90b5e09542e18b0b13962564349846684d708342de8869001e029c2aa862709b213a42d782550b862c2c19889cb12b21cac349868503fe1cb457687eb1612115424c847b026a09ac10a446788ce033c47a81c50242280433c4467803621a431384e90b5e09542e1833113962564395869303fe18b432384030cce19c433d869b013e071403b81211635106e43485af04aa170c31383311396256439586930d0a07fc10a801904d7035c0b0c62d0c8e197433d826a81f321a42d782550b860f5431383310e561a4c0ff816101f10bb638c861e838b16bc12a81ff048623d40e2871881f3100c34d40a7801e201400780a7083603e443485af04aa1fe4303840d01121fcc26e85c507960e6c176838d06020d5444240898c0e1514044441b84aa16bc43480f90c0e08344bb85c308361044228c28b03d6277a20dc3cb0c0e1aba053c8690b5e09542e183cb01f2180c206885f0886029c1c84089811217b21b8c3710ec9022614580888753115429a84d082c30ec44c9812111e903e612a886902c2213c2d785c3001a003c07c4161801a21a42d782550b86003c4b8813b84521e7a07cc97104521e82007c00f10ca21a4313808102c220ec34985af04aa170c1e5813b01f213a43ee83a90fa1100e0d28ac7024504ee2fe84b30a6a17b413a861f030a106c1c6400f82c22194007886904aa16f43f7813b0c4e114427487fd096a210a0b0c00f0dcd03e63f083a90fa9003e007816101f21cdc43487b90c4e13a420140f9908a003e39b80f9001e24843d9400f81f2003c25385a4801f21a42d782550b860f2c313833109b2258442780f90aaa1cdc395868503fe020425d84670f6a1f44394861509ee069410a8085072a003c2d0446790d2189c04084bb0b5e09542e1833112c2213c07c87370e56265c23387270f62191c316867b0cba126c09e8a0f0ee9126e34986850b5e09540ff826b0429119e4348627010216bc12a85c3079603e434281ff0cae21a431385af04aa170c1e5899709760cc44b0884f0e6e1cac34981ff003604f409c84670c8e18b433d866715ea02cc1e183f909360a0444e861f00ee185a24dc79b141e1dba07cc86909362a5407c46178e32012c05e449b90ca1e8c2cc80cd0b49))))) (q (q (q (ReplayFast.packedGroup 6 0x179c2e182490432066c2c882bf1019105e2de8123013216fc50383cb0492285c09a8a1507290fd61a68055018b0314521434d869a1e2a1b1c46b06bf08442e0434d809204ec3eb43078822188a182c0490fae0e9405f87c085cf12c422a89c4841b14cc2ba40eb90f2083407542d389b2215a155c1f70a660ccc019837f000503ee0fb82a910b6290407d853c84df0f3c475421b8dca1bd20cec5350bee29740ce85ec819b22442d184af0f0a086c3cd86150f4e248c3d685a510921eac3b784950f4613a4066835f10ad086e4488a62810b02141c741b190de24cc0d884c904de0394572821b0016041c482421b8a862b342b9849d00dd067600684fb0a6a25fc0ce800b08c222f44b9404d809a1a02106c6f90d861bbc4288628840f0a9c2b682aa83c7117c22e808b06b506a61fd88810ca903361068225019a169a0c7c1cf082d05be1038a5282b319dc0fa415187a6060209ec35104ee1c141d9858e82670a3440340138b3a214c0a8401193060d8c0ac816f002217441c6839110aa0b4c19a808d09aa04cc2c9401182de04f449983f30026063c008808c831f043c0088b1d03c6063c00588bf073905be22a846108c6023420f841c82b305b40ac80390142207c0d4801302de11840468b1d015906a631788a282df0fcc0098a2102de0e4c05682cf163905be04682e7060d0566557807b161605b401d40a1812e028209ec3e112121b8c451831b10a903f613280310ba103de03d816d155e115428089bd08f20b7416a8855069a078c4f181a9126503961fa888a81a30b6c09e84a880270fcc49983e10322004a062c0391182273a057c0f701fa02ba024c0490fa603443ea88650fa222443ba846f0f620314473816f0f15012607280490bea1f62024c0e508f625a4448877510ca1ec4118878b01ca11ec2de883b09ea026400e85a500920c1448f821b0d6a0e3c0ac812d107911ee06887d510ca1f4427488910eea0314237881b0f6111be49180e480bf017c2d140e588f621943e880e50fb213a436288910eea12bc3c5846f06be21f2257c6b313f5129e29581f481cb21243d888910eea08c43c585a301ca1df224dc0170c7a07ba247c2870ab511ee06887d488cf17ec5148889154a03642f7444d90aa2312217c10714d5039602480e48853026449985c9033507e602e854103f1107e52383f30721106e045839086c7171c596881e826301742c9813106c5102e11b8242880f09944f8440387e6144416b85f8843b02640a9821c86bb2cf4592835d00dd0fb6020850f035e20d21edc53b066d0e7e0a58a428717212c2e683f310a9024e062809286ff164417488b686d71fcc24787908127024c3f9434f877a0eec13583d103690cc64bb877f16061ea2197cb1d073903ae36080ea85f7056426842ef87e624cc42a85170b9908ce119818085db072c0c04019803225ea175c019065d00960128019080d0ade0128019083d070e01280190385001e0128019000d038600c80e080fb009400c807c828300640a04285803218aa11bc025003208da135c02513250916012844c8473009400c834e80c700940314235804a0daa119c0250c4907d60128019102507be01280190c9d072e00c80250c9501360128019009900fe00c803e836b006432141a58032208a0c0c0190c7d058601280191061055e04085be82a316d400a85db02be0baa087c111014a02aa048c6bb05de1a641cf845f163901b6132806d0122253a075c025038e24d444b40bf8092247a048c2af036601b2024c6e50132012202dc40b081e002a012c2b7004a09ac0bd873c804b06943a5802504d61cf41428735006208e2012c2850e6a290c39f802503021d0c142873507da09ac39e83e90236026447d89870039009601287488057140c00086f0804b1cfc02d80250e8600ac2078a5e80571cfc02d80250e8609ac39e8765093e058439840258e8a06943a581ef0e9e09ac39e85030de221a40128751001a18140e8874101022532012c1a50e960e9428186ef004a00ac37b86a705fa0d9c17d82c710a21bc443480bf0122072c3988233101a1cd205fc1ef0e9e16a40d2874b002a149429985db0e8e10a4495409184d61cf40d2874b0aea07dc11c405b88a6124c4d2809100b614f407580bf1152263a05fc453092611e416a89a500ce09ac39e81b50aea0bb40fb804702ae1b94217405b812208d4229849308f20b544d2806704d61cf402d898f036a03ac0878735017e13f2087c26b0e7a03ac119873102a2011c05fc10f017d06d6249806704d61cf40d2874b002a0984483853b048a00ea048c493046a114c23c82d5134a019c135873d0eca06d4023809101d705240a6873104661cd205fc1db017e03aa0dac26b0e7a045430c81f5036a0aba11ac453092611e41c5826b0e7a06943a5837f0e6a08d4122873085db06943a5849308a6293c0a88735046a1cc215bc735050b1ce40d282290e9507be0d2874b047206943a582cd03dd09ae0d2874b045a1ce2122c453093e06943a5873904521cd40a9870a82c306940b0874a847305843984233834a08d43a541ef8e6a08a439c4181834a06043a541cb834a1d2c24f84a50e92060439f41c5894a0bbc05141a5834a224439841a582d61acc00e87390dd6089c39a405f8c26017a0cec5ed0bd62ba41cb418185ea0e94281884d1309) (ReplayFast.packedGroup 6 0x62c05c823704d607d416482e30575058611983f504f216c427184e10896106c20381cf03fe058411586930482092c25f83b1083e1792115c2330b621c441ad416183fe09e42d881610e221bcc2be8581097e12f41208539076d05860ff86930d2e0904125816103160e1411b41b188ca07e423784d90bee21b446381b111bd074e2a7874d06c20d5456181d283f30ef41d484db0339074e25a8493149e07e20d3c3bd09ba0ea20cbc08106a103b607684a88253074c0cb40ed839e10643c680ed0a061e240e2897681db0734378886908321e340e783450f260334115879702521e3c4a6829108aa136407683a50f120b9c16d8a3508fe153435640ed8f2603343cb84190f1a1bc44348345129a13bc09181290b86069c37c86c3052e1c7c07683fd08a20064198843706e607143c44451819a1e5c378886908321bb43c640ed8df21b0c1a284190f260334094878d0f2e1bc4434894d09de048c2e181a709b20a44115878f08aa1a5c43c82970e3e24d42188019068a03b405c854b13cd108e4cf8330883321cc3ac828b0822046c30389490bd50fde198860708a108ae1a286f1019a21a44a88796825704ac1d6822b0839078e22981e280cb0054455400f801e019207dc49f01f503e622e80f886230c9c18841418b2205021c5c5fb07150eae1d583f6878f0eac211432587560c92194c3ab0651004e1e3801287830f0400943c38786004a061c0c300250f7e1ef801287c70f8c00943e787ce004a060c0c100250f861f0801286330c6400943e587ca004a20ac41900251026204801287bb0f7400943218642004a191c41500250c6e1918012860b0c6c009425b84b623fa003c5b9000d0ade2d482b6855716b41824119896e0aaa048c1c5012101ce30c80728087010c08c44d788aa135a279c59f033910d621a866a86b710d439d424d89560932133c61104cd0506229835a8037006c0a044df886a25d226ac4351275132622e89a081c728dc07144c188b628c225cc45b135d0a4e14983a8896b114c40e44b395ee0ef2257c72f03a10f264b5819c877f0efc1de41c795e608ca078c0150a0623ac31886f10dde1be41ec83d710d2214436189cb038e03c411c43c5878a004a1b5c3c90025020e58e808280bf017c1b544a980be28e2198c05f0661119e02f84668947017c35c449580be27aa23dc05f11f111be02f8a2a81b3017c06c446380be154a21ac05f15e1107e02f8b0a883b017c3bf441b80be1f8a203c05f0e590fd602f87ba879b017c31043bd80be1fca1d6c05f0f510ea602f87f88747017c30d436580be18721a7c05f0ffd074602f87c8839f017c3ca419d80be1faa097c05f097104a63cb83cf0f1903fe045841b13c20e4a028c5030f39003607f8a8f0a6a116c268800d00a226ec0e7812f008a2a244cd849f02d1014602f80ff151e116c0ce812900a2284c5018689058607443bf8231160e1e520e8c297101a25e207fc00d09fe07442b380ff14ea0eb20cec05f033a0b040e687ba866f089452142c1839a245c00687b30da61ef419b86f110d20b0457d4337922e1ecc281875d0f5d0b063de845b001a245c3d9853500261bc4434894d09b21344413889b0dca1c0c17889a1093e0b040b441298a6a0cdc2f98861069e04a44d143378a6a0d3c1cb81cf066d0d3e27c83a883b7017c3ff87f30da21faa091c34f0245020e0ed8082860f017c50683070b290d3e0068a3e851b16cc1de42278a86002a0ddc05f0e5a1fcc05d80b70375089648f8755059a2a7a0f3c2650296173a066c28d03cd017e02f8923069e169425180cc80fb0ffc03e40cd80be248c2d184af0449017e448836500be1e1c06682270ee10d96448805f166e03321acc23706290d3e362859901990d3648087c6868b00340094315869e0f341dd405f8d661694251801d00be13d20f1c59103c50c4e0008710860b0fec55b898c85df0d941ac8440857f0d142f14087810e0852119c6c5100106ee18a8313046501260f981ba802701243eb8013083e1ec2146ca29072d080e11a80190869004e009834c83cf17ec514828c827717ec17780d38bf62b5a03dc3d700d7018c21b4013857e01ec09d87cf04ca0c1402487d700d61f4c0f387d5083a116c01889250df21b0c37788510de21a4c07e83cb0f3e1f6c14b801507ea1f04479837308020ffc21b898100260a0c10182810a4a13440c2824101a6018a03dc06b00f61f4a035c06b057d073630283a3072e150c512406b839a01243eb879f08de183c132806b10b5073609d87cf0faa1e7c15f8265060a101c0e682bf0fb60e5c2fd828d8bde0a34443800a839b0afc09d87cf0faa1e7c1328305039a101e2ea840708c507363ed828b0399118e02489250fad07362fd8463039a17b2237c22f0ee9118e13285fb0551079e13281e685f30be41cd413b8f3e01243eb813b045a1ec2226c61912c6113215fc2bf0fb1101e4298998827701243eb840702761e2a20bc4ef05d9101e15f87d914321f6434e861102da20fc20381b711710afe02487d7082e0d3415f8463014e1ec205fc11b019e23ec1308939017e0072231c0490fae107e116879e883b012420b87d6857f01243eb82bf082f1dd4117879e87eb01243eb822d00aa1ec215fc0490f9e0d343eb85bd07ea1f0410e80990fa2048c28186f10d9221a420b84d90102)) (q (ReplayFast.packedGroup 6 0x42c0888431086e0fec1b3811d115a048c3d5892902ae136429b88a6823b12a41e5833103ee09d414f83e1075a005409187ab0bba23f44944035875a039c257802109520cc40fb89370f42140c378878502e20aba010c331004200d424f87a6806f186442a826911160fbc1bd8ae7159a1c0422640358492039c25783ad07920054198816b095204743d083a50a060dcc37886f70dde21a435388510242299c01a80cd038e1dac4ad8283039607bc31c86a1002e0bfc17e82b5006d05fe00a876b12b60a0c031411d8952047442a83ef0952184408d8a2f07190476254802101ce15541d6811b049212bc1e487ab02421c1438386cb10f21b842ce80bd038e047402f8b110a4e0bdc4da411d8aaa039c25482490242046c05e81c70c6a120437f885102460cc408e817f111a07ea0bfc63502360eb400a831d0bc2112402d82a3053605942a4816709920e640468ab0823b120419884a9146e2a5c0f881ab023a10ec1cd848309a1047607384a9075a046c05e81c7002a121443189de806b16ec2da864480430f2419884a9023a008408d8111022e0a9414c82a10f4200d429e870f12aa222c0634021823a0f2419884a900421e840bf803510ea09d419884a903ee1e8412480e7095e0eb400a85030de21bbc4348851032a2c9442a84d9024617043d54195866212a40fb833312aa017c292853b1236071a01ac0e7095e0eb41d28035049212a4593850306e61bc437b88690d4e048417f8855058e0fcc1c6417f81ce12bc1d683a5006a092428186f10dee21a4353817f164e0dcc17f82c7024217241c6417f89521e140b8c60f029b00043d5402187920eb419884a9029207ac0b2817d026a0084553812d02d2108c4ef814d164d05a602c805d05bd0536254833103d6016402e824901ce12bc1d686110536048c3d589f302ce13a4292805f12ba250417b80748293016c31a8008824f09241d680150796099c51b87ab11ee15ca090c123128a1eaa08ec24907920eb419884a91366048408e81dd03ee07c41508b27020a09a4093816308be05fc09a802102921e841f7811482930eb459380e7095e0e94281837300a61bdc02f86e10291049e25483c904920eb4593810504d2039c2578195024e1e841d2850306e617a437b8b350dc2116c0a4c55d0a4a158a093c0e700b6121208ac05b0885041607384af075a048c3d584e90b821c1438388790dc2140c2af87a106ce016c22340af814a044456280af082a0422079c61112621122073c1c50661018619884a9084615bc186842f00c1037e25581ed0ae503060608108816f0b0c4f6407180e2136405b80e701be114c24989a50296293c0a6808b1565039e03881a7069e0fac52180df895202dc03880df034e1a741a740df89b202dc44c80b700e2136406f861909261d9408a80e714ee2a5a073c765022a1864102844281bf01c405b84d901be08cc249837081bf0b74082834f04c2073c00087110d160eb432a83f913ba18641d6822302ba0cc425581f701e502de03884d908de28740fc4083901a0b54372880d14860d041d580e701be05340414071816e06742298071046613640a48169092626941ed853b08f21d340938355035d049e1f6857502e2049a0b4c0710466069c1a78149016e067422984d902d2126423c88a50bf612a20b4c14900e208cc0d3834f083a073c233823107e9052605b819d00e208cc26c8149096a114c24989a507b614ec23c814d157a05a43a681d3039215d40d7c301131d05260388233016e067426c81a7069e21041fa84d9096a04aa038c0b7033a13640388149069e069c1a7849700ce124c0a581af000607dc0e780010e22124c22988a9131e15d4292815f075906be4d285d5035e053420f803a835f175424984530296107c0eb85f10075055622c892e8297115c16a8478829301c405b819d09b2052422985d104ca215416e847909320cc20a4c0b7033a24cc0a581cf0baa1364068841d083e1012068c45309322ab2038c071069e02dc0ce839f095101c605b84d9034e01c41e5819d01a217542de836500ce124c4d28b25035e2cb40234071877a139427381a707ea02dc0ce84a3080e13640aa81cf08c6096c382868704a61074255845300ce26941268479026a052406482d5042a01c432d81b482ab17542de8365092e12d40aa423d892e07420aac9a500ce124c0aa835c81231274048422b882a0c8c00541ff8b9a172c1f2885482c3183c38740b788ca07e4237886d08ca11bc05b80e187c203840d88161071906c61e08b0d002505864ce892d06060f0a070c3e1072102de20d81b104660fec1fa83bd0b62138c270840704f202dc38886f30afa16042c1852f0a6212fc25e82430482091c070822a816f06c41de844b04d606c411983f504f2106c1fd8407077a138427180b70afa1c4c32686970d26119423785b103f2112c26c84cb049606240c583cb07a20d6418a85d1034a0ac405c823f047a07d40b081ff069209b40e88329080502de34b869307f616c42978531097e12f405b83d1034a07d405c828d0b1a091a135c4c3083608cc1fd83bd0b620fd413c869304d622741d6426b8b1a0ed4123424b89960edc0c5838506b102de2d8852f0a6212f41dd80b9016e0bb2121c6950ca60ee414681a5045702e40fa41ff89c2138c0da81a50896090412184c30312) (q (ReplayFast.packedGroup 6 0x17741fc852501dd034e01b83310952077c28a826901aa034c30883f111de07ac0058177020614fc0fd40d38a02031c01b80d504ea071c02f85b10952077c08b809304d20ea420f84d90836177438a86e101a623740e840d3866212a401c84b11352034c00540d5818e071c280805f095200840ef8117012609a41d484d9054e077436d899881a702944b640c78952119c254803701b20cc406981f70a1a181406340d38662034c071839681a713641d484a9066200dc06c80d308360d3c1a2894d0e0e1b841c080f103ba07c4082834301aa236c0e841058b2a147a078c4a9066200dc06c80f1020a038c005410582222a1c05281b915b60422078c4a9066200dc06c80e30016223454340e38aa20c9a06ac03909620c3a069c11b0c0e0ab407181eb0016104408940bd867e07ea05ac1f1037223ba035c373074a109409187970746140c2f486f103ba21a44a382ae8083140c36f88dc804f010401340378662126417980a2805709a44b3402189520a5c198878501ce12bc010802b0f4e07dc25580370f5a0d14006860500be04cc03d84d90a16146c28680c7019209d4145800b069215042bc836700d601cc3d0406b8f560eb41d283cf129a1c2413e88c90d86062405c806a80f718140fb8a4112be089a01bc331004200ac3d384ab095207dc073807b084a02d401b85250aea114c069898e806f00dc1988021005602f43d340d38662008401587a70956034a060c321099d02f63d5812309561e1406080bd01a7114c45440c1875a005418985da817b0fe42298a1b001102d603d83ad006e1eac198802100561e9c25580150952136428d811701a61bfc42884531152286c00580a5016a12b415582750456030205ac02b0f4e008401b87ab00f612a419884f900be146c08b80c909b2048c0fb80b5054e09d405e40d385a61eaa05ec5310a5e0eb43c2801514ce215c12a86b704fa232437f88a1098a03d432881f500ee198a05ac3ad01ce00dc03d84d9095e0e943d5812304920b4203dc3ad006e1eac198802100561e9c25584a903ee1e1400a87a103c2046c30c893704ea049c000871113ea0fe422140378baa0cc4010802b0f4e12ac25481f701ce12bc1d68785052e2794285857303fe149403d87a103c2046c01b893680f720ac1d6402b89520a5c3c283ad01ce12bc01580b50f42155405e81c700f61eac28186ef10a2005408e407b875a140c3778851002a223c37c86c30de221a41b983a50e4616a407888af139612b4200852d00f608e205ec3ad01ce12bc3c280b50f42140c37c86c30de221a41b983a50e4612a414b8345017a048c3d583cf04de22bc4e5894d086e0ff42778018817b008409d84a8816b12a408d80e70aaa02d405e87ac816b00ac1d680b50f56034c256852501a903be24c87031042058c19740d580420cc4193814881a702d43d583130f0902d6254811b01ce1554010861107d60e34357844905ba2b3a015c021095200ac34e80210056039c25783ad002a0cc40b584a9052e1e841d2850306e61bdc37786f90dc21a9c42886c3016a23ac43d83cb01aa03bc08680d30cd2071c31e849908a6239400b805f05fe140452840b58f4209d41d68015052e0fe40268ad90f5900ae07384af075a1e143d580b500561e82078c3ad074a1c8c13780f10c8902d6254811b04ea00841988035151a06e40684053888207ec1a982ef09a500d62838027812e2aca010c33109520084082811b004e09d415381eb0291009e25481050236008419880270c2223bc0f881eb12620452013c3ad006a2c9c02981c707921e1400a87ab09d2009c042c2551141009e1d68035164e0f243d584e9004e1c444348856804f0eb401a8b2707921eac2748785004e03d44644027875a00d45938053038e005409185dd0a5a21dc3c280e7095e0f2408287ab09d202142128723066205ac25482970396009c36e8869024216fc012825f02a102160cc899704ba04fc382895d0d961a1c163846b0b162a5c03cc0850429009e00a85dd0a5a21dc0f7865f039619f40fa84e9001e157c1b781a504be170438287090d9621e42ce8025004e0bdc234895d0b12162c1228213016a01e2082c3ad006a2c9c02981c70042039c25783c90f0a0054391833102d612a43d085030de21bdc37788690dc22144082814d02461eac2ef84e91372265c457840103860602082c275020905361d680e7095e00d459387a10a061bbc4288053038e0054254811d93fe004402f41058a061be436186ef10a21bdc3708373074a005414b804d11d621ec08580d501de0a9c0ee85e90aba13b4275852d0405013620083ff0bae17642ae81a1038201340074053875a00d4593802101ce12bc1e487850e4612a41a281050f5617ec08e87a1074a140c37886c90d2617fc1c5805f0b9e038c46980530b6e274413a82cb0592084409c820f0815047640c84a8820b0d141d68035164e00841e480e7095e1e1425485bd023a1e8408d860707ee23bc0ee8255020904762d683a5079e204201ac02101ce12bc1d683c90f0a0cc425481f7126e1e841d280350f5a003402f886d0f56095403a403581ce12bc1d6802109520cc40fb89370f421e1428186f1006a28240a640eb8dde21441fd83cf01d500d61d680e7095e0084254833103ee24dc3d085030df21b0c37788510de221a41d283cb006a) (ReplayFast.packedGroup 6 0x22414a887f02fa2a9c0968168805f046c0678027008d00a6198800f095207dc16380290c32046c49b80b5019e28dc21e8046805300dc198800f09520b1c0158029001a271c0178344805312a4198800f0042106c163802b069e048c26c81c7083e010402c88390051016604b8281071e177c1f18ab70e21010600780410ace013e1fc804386ea028a020c04109520cc4007802b037228dc163838f012e09ca020c4a90662003c0fb82c7055e0aa4088849f01f222a416f402b83ee222c307802a807300e425b8a57036e060a017c2bf07560e32014c00f00520d3c01b849500be073c1e484d9066212a40e3841f0b62027c388849f01f2028c4548a1b05e200bc005839d021e0fe404685db02c62162014c0e50719003e01b84d900420cc425480410752039c0e880ab038e003c02f807f08360dcc244400f89520cc407380ab00b2107c0e38037008207440e783c90042031c16382f700220d3c014841b000200441a78123039e07f41d484d902d60a5c36e871111ba157c02782e50a5603540e587050cfa1a1c007819904ba04fc589807880530d3c09183a909b205ac14b8425008618d41d38589017a1ac404f86830dba1c442af8029001e066458940c78156107c0e3803701ce01040e883a9039e0f2426c8021066205ac254829701ba16142c480d308360dcc008834f0206013c17280f10dba237406a855f0a561c140e586cb0cfa031c23640f18d9203c2081c7130e221b2c078c86906be11b2069c0ab083e071c01b80e70082073c1e48021066212a4021c043069e12ec0e880d307510376055841f038e00dc073804103a200840e781fd07520f2426c833102d612a423486c70c661b2442887070dba013c06a841b0086048c1a780dd0c9103561d481cf080e0a5c1b9855f0022048c1a78997137222bc142405989520164008804101ce07441d484a9066200dc02c804308360dcc01080ab038e1364244805e8087046c021807e80b303542c485870156107c0e3803701ce01040e883a9039e0f2426c8021066212a41a78519013e1c4402c8635017a0374163802907ba0a042ef83b3119100a631a811b0bc211041c7800b07f207ac0b285df005209d40b3808c81bb162423486330e0e2a5206ac0ab083e071c01b80e7008207440e783c900420cc425480dd00b2010407381d1075212a41988021006e0f240e780ab038e107c06e841b09b2035436e88dd0022024a06ac4a9008202ac0e385b5083e00dc01081cf03fa1a6c008849480b30ea420d8373039e13640b58123069e14641d1845b00b203c400580d5037a05942a4810b09220b8400080f38d461afc38882fd06d20b9424d40f180ba0bcc078839a81ab0d3c0e7800b03d6000438880d480b30164052839d01e308ac4678ab70d7d036606c800a81bb07441d4811b00fe12ec0218123069e034e06982bf0a4503660c984b881a713640cc82810002095454a88c904fa1c444508705009e21dc07a820102b20632021c5090085013e0278123091d013e2da84d90a5a123c38887150c9a1b8446e8559083607740df8611106623bc02783bc818f04fc00740ab806e039c02081d1079212a423385190156022420d40ab88ce0d3c1a283a909b20dcc4a883cf134e1c1c38485250dc21b0c46d81dd0156030c1458056818717cc15383f9074102ae3b381b904e501fe08d807f0a31027e364886906c501fe30880b50a3a0cfc079404181ce12a4010822901da027c3c68b27095e01fc26c8041014300444e0409f80fe0cc4254811b0c2202d4021c9310c2203cc021833f008d01fe2548331006e00545938021045203b43cc8797052e05ac26c83c90e3e12bc09180770f1a046c03f80a10a32057c010822909520a5c198816b09b200dc1e480ed0f321c7c25781230f2e01dc3c687110e2a21a4370855706ce18d404f85e10589028626c83cb146e2c4c2bf8275151901fe254802104520a5c198816b09b200dc1e48b2701da1e6438f84af02461e5c03b878d0236146422d85250c6a02f404f86ff10a201fc1ee8b1307d202d421d839b05e20c9436c407f81da01fa04fc63501da1e6426c89290796178400581650992288c1c6407f8f3219541fc844080ef0dcc02083a50a0617a429688110de20f641eb8869050a067c2e0403789b2008419884a900ee08a4076803709f227242808505164e045c04b80a1095e01ac559878c806f12a41988021006e01dc11480ed00fe270428d8097022e02ac07486fb040e11dc081887f053901fe03f8497095d01fe063802100ee08a401b8331095201fc28d809f01da1e6428587970a36025c26c86cd07c60e5423b892d05aa0a740b180c3002501fe17a8331004201dc11480c7006e13642548b2700fe01043c6407f823601fc28b851503f603ca03fc11b14b61264229850703e206e403f847d054e058c16a887f0206023405540c7804201dc11484d9066212a427c89c9164e02842578041013f009c3c64087838a12ba03bc46500420cc40e781fd018e071c20f80d30a16146c27c8123069e0a0402f80c909b205ac00082550c4e232413e871111421c1407a81870316062448d88770d0e072c26286590cda163c04f8077010d035620d8123055e0ab451b81b904ea177c13983f907f603741e140d3839e034c09180c7069e008419880010e22107c0e382810bbe)))) (q (q (ReplayFast.packedGroup 6 0xd3c1d484e903a2000436e86bf068a0224547845b09a2106c0c28373079e236c13e81dd04ea030c45d8057111a2c841618324802f00241a78123075200840e781fd080e001419881c7083e005c21280190a5a14ac01383c909d20a040008255152a232438888a1004a1c12013c02701a22a5a013c39101a2025c2834019838e00241a781cf0626057c0104017883e071c004834f02460ea401081cf09520cc420d8017003210041ff802703ea0c4c24740278952001400481cf069e071c20d83310042107c09180170032009c1d481d106e6101c01483d907ae069412e84f1128100a625480050012073c1a781c708360cc4010841f052e048c00b8019004e0ea40e88373080e05ac54d84ef09e2069412f88af14b21c1c37f86e110a20132013c40107f60fe41d4852501261764015845b09a20614127840707960f641eb83c3034a02cc27888c880330ea40e8841b06e60d3c09184070032009c1eb8029034a09742788281114100a61d4841b069e048c1898028805714b42534029891e0b9425385da804f006421988830d7e1af4296852b10d221444e5892905ca105a00cc8af07b200b200bc41b069e005c12f88af01962c5200bc41b069e0ea42038297002e10ac20083ff00c614b4143857f09de13c400c401788360d3c09183a9052e009c01487130e221c5438b86a510d21b844e586c30752074420d8373080e05ac00b4029891e0b942ed852b00c5009e1a78123052e10b412a85c308f61bfc296852b10a20b94031401786da06940da80190c7619fc34f804b002e050c15984e911b5008e22d85470181006e01384ce801f0d5c1aa860a8013008411480ed0f320a04004801b049212a419881f7126e00ac24f8021045203b43cc800f0246013c032400980420cc411480ed0f320a0400787970036092400284a900521e3401184ad0caa14944e083f9038a18d4077839b073a002417880a5163a07ac0a28193152e134c01bc6890719008e010822900521e34254811b164e006c007879704b20cc4124816b0e261c443658869038a18d400481eb02ca0a9c0ec832709920f2437484e907960e34163802306560102014c33100521c4c43c8503010d00a6593801b004208a4007879704b2095c19880ed0f32048c38f816b09520a5c52a82e501ce19540bf8235095e0fe403e839b074a21a417080f2801f008411480ed0f3212a401486ef10a2003c050815e801f0cc401082290952001400d8249005e00ac007402f8c2223bc2e981f11261009e1828046803700dc01383c900360cc4010822901da1e640b584a9038a12bc01c8b27005e270201cc0270792008411480370f1a0cc425480050036071425783a50a4a05844ea879700ea23a402f40378662008411480ed0952001400d8525006e29ec4e086350982002201bc331093e009c1e4801b004208a438f833101da1e6400a816b09522c9c4e0852d0a561294257802f084a05b4091879709d2170438286ff10a21a445338281127a1954012c0f503ea009405d83b3048a163a004c05b001100be14b878d00221c7c091879709d201da013c3310932006c01082290e3e0cc40768799002a00142548297029605540468027164e270429680f708aa125c06881230f2e11e42578ab305ba1e3402383a50a06032408b86ef0df201ac42886c309de13c41728238804f00140a5833102aa023400d8525004208a425481f70ae61864307802b02461e5c2ce86f110d2170c1e583908037006c198802104521674013878d074a021a013c331010e008411480290f2e00e40178b2702460bd401e805b004e00da01cc0ed00721e6201ec4a9023600142208367128213a454183c9006a270c1c88045011a06440294037804208a4076879900521e5c01b8039879618da01bc021045203b43cc80290f2e0bd4254811b005e2c9c0918015006e011401a83c909d217044a086ff06ce21444a58440806f06f402e871f008e07ec0cc844114ce0fe420482810caa18dc45083d507a61c440c086930cea24f4120803d07621792017c0290662008411480ed0f321e5c2ce8123002a001425481f7005601842118619023624dc13a8a59095a0f2c38880e9071a110c434827300b617040d581d901be020434484d280570084114878d074a02442574029804208a400284a901ce12bc281878d0c220fac2e5401b804208a4377885101da057c3cc400f83ee24dc3c680ed0f32183c50482af0796042c0d481fe800b008419884a9001e00a411480050f1a186405a802e800b00a41988021045203b43cc84a9001e00ac3cb871f006e0f240fb8039095e005409184d902d60a5c1d285030de203ac3648869125217044dc83cb07b2010416382c9087a20e402f8a4b0346006c0da80050712056a020c46908da113c0d1801a805312a4198800f005600dc1e484d9069e00a4020841b00b20d14006805f101e253202cc4a90662003c0158041083e071c20d834f039e00dc0fb803909b2008402c8839012e0a0404283f907f60f8c1e080798d120e3a02cc4a90662003c0158041083e071c20d8029069e00dc0e7840702460f2426c8021052e017c39086c70d9e18cc36588510d861c1c15b85db132e24a44dc88af084e17741438289047101062548331001e00dc0fb8937146e186405a899f023600ac092856b0892148408383770ad2) (ReplayFast.packedGroup 6 0x13cc1fc86730965005e3b9822f0f39004603b8001001e004403d812f148620341a08209003d004e0538000800f000404c80010062116c00b8033130e0f8c003401180020264521880d0112043c1a085910dca0be4130898705e2133408b8178801f004423a8aeb001e202403a8050801f00440138aea8017000424f870300121b94045800b00be0862005c49f001e15e42b881f30016013a007c00f00dd000e000805503ee004c24f80310232020401682610066000c48e80fb05d20dfc1678565091a0c240948173009226dc10f402d80020de416b85750a4a0aac1ef802c802300040088057092628f40214057800200440bd86410002010400e81e30132290c4068069021e02b41e582c70d12226c29e809d118623840ae8094808301041178056812b019438286cb0d1a088c588408f80021c0c07f40558002058c0a3401180020154009801100e501d600080d7043a0264521880d0dca2acc15e839b03e6066c1fc840f087610e403a808e80a301441168056804f00044048091018a203437282bd07360fe426f8713004b21e4013802481230cdc000408f84920054450408d8002007403b8a43101a01a405783cb07be1a24523804700ca14dc0d64089800200cc52183411019021e02c871b06b90216018800080bb000400984930087114c45981d68027000425a8153029e1fa428d40118002127c018880d1486004404c83410086043c523848b078d002e00084ff107214cc22d849f143622a4004870300ba002c0478412800f0004372831b0026098c0034005800214cc22d80310009020e000853308b61c7410d84c90e060c6c24f818f03c9011600084a508b61514468800905d2086a00bc45b008a0f7c00b407f8002114c527407d86a225343d9407b82f6000203cc0010132290c406810f07960d040328a470a96018a009c0010636004a016c347005a0e5203bc2d9000101d626c80810a6e15da039c0010132290c1f183df130d006600c808280db0064160406b80320c1a010c02102790196010815680c70064300406180421c9202fc01904e1007e00c801e80bb006436b405b8042232a02cc01906c9015e00c87aa80a700641a7405180321ef2027c0190a41013601085c4808300643c0403b881a205a014c6030a76003424e837d026e15e42b88411036622e421f40218246006601480cd083e0064000803b00521844010804e8077010400cc03b00320e7c014886d00a1006601d805300520164026860f00320ea41d6841b00e20ef402b823280b3014c0708059077a067420d803b04660fec02d83a915ba19ca02dc86d00510166014886d0031015e4cc87150dc2264411e403b80ae016401d40578032015c01dc02100750166233802880af073401440198032014e0668028805f045c04a80b0803300643d6860900430b34000401980320e7c000401b8f4208bc3bb4019805e00a400d87e1000205ec3e385030dde214400c401b805e00a402987dd0f46006c42e80a90e2a1b84000826502f61f0c46e84d9045e20fc2e884290ef1006e02987a3005e1f74014800102f61f0c1d2859d00421bbc4288b0f0a4a006c117877880a7014c014800102f609940178a17026a015c02c87130d9621e42ce8503077e0d344714059886a0fec07040578fbe275c210889311c5014e014800100a305ec0148265123e0144097820880a300a44c1842901f900863778851063d006e014826508b600c407e802107ce1b9410b801a80331e9c3f08281003100be017800100521844027402f800200a4132802e809f046c036402f806200ba026c1e70051012e22d82090b2501062898000807b000451d80228037207c00d402b848a00aa014c029095100e629284d4806f0b1c390402d8632022a014c2cd0045009e11680510f4100961fa87b30a061eba011c12b10120fd200cc0150c1a0f8400c802310aa16d42ef83f907820cd41c64023949a18341f085d107f20f041e188170672008c05b802503be036c1ca8471125a2c7c2398311026100961f080370781008e1f088a313c6036c03c401987c2175400a83cd14fe172c2e781b907820f0c4148ada80272c8c0d8821e800f004c1e08101123100164ea84ce80030cc4254800703ee001400086050266127c03d400181ce0cc42548007000a0064000402186361184267401983ee127c008899b06662624106400988be244a000c4a9066200140038011001201c420f81c701ce008400c82810836127c0fb81cf0c1e0d3c000825511922254450852501660fe42ba89d50c160f1419e8988803312a41988005000e004424f80e703ee15ec592833b067a0e32008c49f03ee267c53d80730a7a0754207839c8003000453940078662071400480070022106c00284a90c220cc401783ef0b95005e01183051522004c1e0810101b1004600b81c70012001c1d481d106e60084254801100be01c42444017800e033425440078012005c003819d0662038c02b40078012073c1a783a909d2189c38386d503a2119412a8017068a048c25480071286269c0ee841b0236181c04482ad00be076c13a83830b56062c0dd88c8800f00240e7834f075213a431386ff0d221c1436581d108ca095400b8345080e001401083310952149400c805f092a292c39085ab0a52236409c82c9046e2324110827f13de0e1c0034019839e)) (q (ReplayFast.packedGroup 5 0x67420f83ad0466024c4cc82810e2208ec2bf84c710d20ae4196806112ae096401f86ab062e0d2c38640098002003c1de4007800200b4001800f034d000603b8003000e0024097800700010026003807b0045001e00180070a8a003424c802701c60c44004808509ae01aa006c003000e151422d804500c6006a003c007002e0b5401788ec800f003c003819d046600341d6841f094600441fa80150026106a00ac005005a11144a84011805a0014018890b04ee29a405c80bb00560082003c00f0466107c016800f075a003400383f514d209dc1fc80b307860dac18d802f00ad0036002802d001e1364274802703390016001800f0751000e001849300fe00d4001800500320d12002c00f005a001420d83f50006124c03f849708a608cc1d6800d04f61c4455b84d9004e021a006c0050006019c249807f008e005422983e3072a0b54017803c800b000c249801500ce007c024805c800700140018029081a01a400d839b07d22442001c02d001e00140068071077a0d14001819d00fa1c14365800b806e006a002c0050006008a002c49f000a00cc243802e800b003c01680030082106c1fa8251000a1c444348197109e020a002c00f0466016401c800a80070734007802d075a013c20d80110466000c0128005079e0fec32a871110d22adc47f806509b2092429982fb008500160078003075a08cc00880250d76043c025801d015a013429e815d11c1000e007802d009e107c11983ad0836127c02a8003000a01c403986cd0a4a023a028c02d14de0d42025c02d002201ec046801d015a1c1404e830a8063003c203402d801e014a00ac0150062146c016400580a20012000c04b000101a6521800080330064000405f81fe000202bc2250001014608c8000809f02fc000404d91360002024c16f0001010e50b800080830314000403381ae0002018c20b000100be3728000805b13f40004027896a0002012c1410001007e1308000803720340004017921a000200ac09b0001004604c8000801f00444048001043a00444048001038a0044028800f052613cc27480150132035c00b8ab307220e4c37281e90335003e007800d002f00040e2801100a2020400a84b301322acc1c8839303360f2c1638249009a1c143658b110e420a3a00ac01100a2003c1a2807d004a1c12008c07700220104007881900020044007817b002e0a5c1a2801b079e0e942ce86f110d2019403680788023000404c800f1486203404483410dca09844c382bd142e045c017893f02ea0a2c153400f802220240008099043a0044575800f052600540138a43101a0714559809107d20b1c0cd82f90942) (q (ReplayFast.packedGroup 3 0x1420d840d0736014417882c705960b2402f838d023e2a5c0cc823704ee0eb2002c001001a00b4002800f092a06741e7801300b5002e0008003001e0014016800d092a067400d803b058e106c1e7805a8013003c004800700221c14365800b0339004e163801a8023003c002802d001a06744a8841b1032000a006c345000701dc001800f0002001c0168009000a12540ce800d083e0eb4119809313320a0411d857f075e131a006c003000200b4007800900620014003823301260eb414089990e2221a44ac825913a61c54370841f0afe003424b81d113220bac386400d800200b40188007000a003c0048003092a) (ReplayFast.packedGroup 0 0x3b800f00120fd40058001001a00c4003802d001e000c0e88495033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476733 : (runProg 6 (evenMask 217) (s2476733,get4 s2476733 0) p2476733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h91 h106 h107 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u107 (R u106 (R u76 Z2253 76) 106) 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2476733 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1225 57),Z2392,Z3297⟩,⟨(R u65 Z411 65),(R u29 Z1547 29),(R u115 Z2623 115),Z3550⟩,⟨(R u71 Z727 71),Z1826,Z2784,Z3874⟩,⟨(R Z1002 u92 92),Z2060,(R u57 Z2921 57),Z4046⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u28 Z1329 28),(R u107 Z2427 107),Z3315⟩,⟨(R u76 Z501 76),Z1627,(R u115 Z2681 115),Z3645⟩,⟨(R u1 Z798 1),Z1892,Z2804,Z3908⟩,⟨(R u6 Z1073 6),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4069 u91 91)⟩⟩,⟨⟨(R u70 Z277 70),(R u29 Z1450 29),(R Z2483 u108 108),Z3373⟩,⟨Z610,(R u65 Z1676 65),Z2707,Z3760⟩,⟨Z866,(R u70 Z1949 70),Z2840,Z3961⟩,⟨(R u7 Z1118 7),(R (R Z2323 u105 105) u125 125),(R (R Z3180 u58 58) u64 64),Z4104⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1518,(R u121 Z2531 121),Z3441⟩,⟨(R u70 Z673 70),Z1746,Z2759,Z3829⟩,⟨Z925,(R u71 Z2002 71),Z2887,Z3991⟩,⟨Z1176,(R u106 Z2361 106),(R Z3235 u64 64),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1252 121),(R u107 Z2409 107),Z3302⟩,⟨(R u76 Z448 76),Z1553,(R (R u115 Z2641 115) u123 123),Z3568⟩,⟨Z735,Z1848,Z2788,Z3878⟩,⟨(R u29 Z1019 29),(R (R Z2086 u42 42) u43 43),(R u57 Z2926 57),Z4051⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 Z1379 28),Z2437,Z3319⟩,⟨(R (R u76 Z574 76) u92 92),(R Z1635 u92 92),Z2685,Z3658⟩,⟨(R u65 Z824 65),(R Z1904 u69 69),Z2809,Z3925⟩,⟨(R u70 Z1089 70),(R (R (R Z2247 u12 12) u42 42) u43 43),(R u57 Z3106 57),(R Z4074 u91 91)⟩⟩,⟨⟨(R u7 Z292 7),Z1481,(R Z2487 u108 108),Z3380⟩,⟨Z633,Z1696,Z2722,Z3776⟩,⟨Z875,Z1958,(R u115 Z2845 115),Z3971⟩,⟨(R u71 Z1142 71),(R (R Z2328 u105 105) u125 125),Z3200,Z4110⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1523,(R (R Z2562 u52 52) u58 58),Z3471⟩,⟨(R u70 Z679 70),(R u115 Z1775 115),Z2764,Z3837⟩,⟨(R Z945 u91 91),Z2016,Z2897,Z4009⟩,⟨Z1191,(R u106 Z2366 106),Z3257,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1280 28),Z2416,Z3306⟩,⟨(R u106 Z454 106),(R (R Z1582 u91 91) u93 93),(R (R u115 Z2646 115) u123 123),Z3589⟩,⟨(R u76 Z771 76),Z1852,Z2793,Z3882⟩,⟨Z1037,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u121 Z2943 121),Z4058⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u28 Z1386 28),(R Z2458 u64 64),Z3333⟩,⟨(R (R (R u76 Z579 76) u92 92) u108 108),Z1640,Z2689,Z3732⟩,⟨(R u65 Z832 65),(R u6 Z1925 6),Z2821,Z3945⟩,⟨(R u70 Z1097 70),Z2283,(R u57 Z3116 57),Z4093⟩⟩,⟨⟨(R u71 Z302 71),(R u29 Z1485 29),(R u57 Z2506 57),Z3386⟩,⟨(R u6 Z644 6),Z1722,(R Z2748 u125 125),Z3801⟩,⟨Z884,(R u7 Z1978 7),(R u115 Z2850 115),Z3977⟩,⟨(R u71 Z1150 71),Z2333,(R (R Z3209 u122 122) u125 125),Z4133⟩⟩,⟨⟨Z368,(R Z1531 u93 93),Z2573,Z3495⟩,⟨(R u7 Z695 7),(R u115 (R u107 Z1786 107) 115),Z2768,Z3859⟩,⟨Z978,Z2025,Z2906,Z4035⟩,⟨Z1200,Z2371,(R Z3262 u123 123),Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1318 u92 92) u122 122),(R u107 Z2421 107),Z3310⟩,⟨(R u106 (R u76 Z463 76) 106),Z1616,(R u115 Z2677 115),Z3613⟩,⟨Z781,Z1883,Z2800,Z3886⟩,⟨Z1057,(R u107 Z2214 107),(R u57 Z3012 57),Z4062⟩⟩,⟨⟨(R u76 Z187 76),(R u28 (R Z1400 u12 12) 28),Z2463,Z3351⟩,⟨(R u29 Z596 29),(R u1 Z1658 1),Z2699,Z3756⟩,⟨Z854,(R u70 Z1941 70),Z2836,(R Z3949 u91 91)⟩,⟨(R u70 Z1103 70),Z2299,(R u57 (R u29 Z3123 29) 57),Z4098⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1491 29),(R u121 Z2523 121),Z3412⟩,⟨(R u70 Z661 70),Z1731,Z2753,Z3823⟩,⟨Z894,(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64),Z3984⟩,⟨(R u71 Z1156 71),Z2345,Z3231,Z4138⟩⟩,⟨⟨Z391,(R u29 Z1538 29),(R Z2588 u122 122),Z3521⟩,⟨(R u71 Z717 71),(R Z1820 u52 52),Z2780,Z3863⟩,⟨Z993,Z2049,Z2910,Z4041⟩,⟨Z1210,Z2382,Z3293,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4167,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 (R u29 Z1229 29) 57),Z2396,Z3298⟩,⟨(R Z417 u105 105),(R u29 Z1549 29),(R u115 Z2626 115),Z3551⟩,⟨(R u71 Z729 71),Z1828,Z2785,Z3875⟩,⟨(R Z1003 u92 92),Z2061,(R u57 Z2922 57),Z4047⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1348,Z2432,Z3316⟩,⟨(R u107 (R u76 Z504 76) 107),Z1628,(R u115 Z2682 115),Z3653⟩,⟨(R u1 Z802 1),Z1895,Z2805,(R Z3909 u91 91)⟩,⟨(R u6 Z1074 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4070 u91 91)⟩⟩,⟨⟨(R u70 Z278 70),(R u29 Z1451 29),(R Z2484 u108 108),Z3375⟩,⟨Z613,(R u65 Z1679 65),Z2710,Z3762⟩,⟨Z868,(R u70 Z1950 70),Z2841,Z3963⟩,⟨(R u7 Z1120 7),(R (R Z2325 u105 105) u125 125),(R (R Z3181 u58 58) u64 64),Z4106⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1519,(R u121 Z2532 121),Z3443⟩,⟨(R u70 Z674 70),Z1747,Z2760,Z3830⟩,⟨(R u115 Z928 115),(R u71 Z2003 71),Z2888,Z3999⟩,⟨Z1181,(R u106 Z2362 106),(R Z3236 u64 64),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1263 u91 91) u93 93),(R u107 Z2413 107),Z3303⟩,⟨(R u76 Z450 76),Z1569,(R (R u115 Z2642 115) u123 123),Z3574⟩,⟨Z739,(R Z1849 u108 108),Z2790,Z3879⟩,⟨(R u29 Z1022 29),(R u106 Z2161 106),(R u57 Z2927 57),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 Z1380 28),Z2439,Z3320⟩,⟨(R (R (R u76 Z576 76) u92 92) u108 108),(R Z1636 u92 92),Z2686,Z3670⟩,⟨(R u65 Z826 65),Z1905,Z2814,Z3929⟩,⟨(R u70 Z1091 70),Z2276,(R u57 Z3110 57),(R Z4075 u91 91)⟩⟩,⟨⟨(R u7 Z295 7),(R u29 Z1482 29),(R u57 Z2493 57),Z3382⟩,⟨(R u6 Z635 6),Z1705,Z2726,Z3778⟩,⟨Z878,(R u7 Z1962 7),Z2846,Z3973⟩,⟨(R u71 Z1144 71),Z2329,(R (R Z3205 u122 122) u125 125),Z4111⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1525,(R (R Z2563 u52 52) u58 58),Z3472⟩,⟨Z682,(R u107 Z1777 107),Z2765,Z3839⟩,⟨Z951,Z2019,Z2899,Z4010⟩,⟨Z1194,(R u106 Z2367 106),(R (R Z3258 u123 123) u125 125),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1283 28),Z2418,Z3307⟩,⟨(R u106 Z457 106),(R (R Z1583 u91 91) u93 93),(R u115 Z2674 115),Z3591⟩,⟨(R u76 Z772 76),Z1860,Z2794,Z3883⟩,⟨Z1043,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4059⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z1388 28),(R Z2459 u64 64),Z3335⟩,⟨Z580,(R u1 Z1644 1),Z2690,Z3735⟩,⟨(R u65 Z835 65),(R u70 Z1935 70),(R u115 Z2833 115),Z3946⟩,⟨(R u70 Z1099 70),Z2289,(R u57 Z3117 57),Z4094⟩⟩,⟨⟨(R u71 Z303 71),(R u29 Z1486 29),(R u121 (R u115 Z2516 115) 121),Z3388⟩,⟨(R u6 Z647 6),(R u106 Z1724 106),(R Z2750 u125 125),Z3803⟩,⟨Z886,(R u71 Z1988 71),Z2856,Z3981⟩,⟨(R u71 Z1152 71),Z2337,(R Z3210 u122 122),Z4135⟩⟩,⟨⟨(R u1 Z373 1),(R Z1532 u93 93),Z2579,Z3501⟩,⟨(R u7 Z700 7),(R u115 (R u107 Z1789 107) 115),Z2770,Z3860⟩,⟨Z980,Z2028,Z2907,Z4036⟩,⟨Z1202,(R u106 Z2372 106),(R (R Z3263 u123 123) u125 125),Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1319 u92 92) u122 122),Z2422,Z3311⟩,⟨(R u106 Z466 106),Z1617,(R u115 Z2678 115),Z3620⟩,⟨(R u76 Z784 76),Z1886,Z2801,Z3905⟩,⟨(R u6 Z1063 6),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3052,(R Z4064 u91 91)⟩⟩,⟨⟨Z190,(R u29 Z1433 29),Z2464,Z3352⟩,⟨(R u29 Z599 29),Z1661,Z2700,Z3757⟩,⟨Z856,(R u70 Z1944 70),(R u115 Z2837 115),(R Z3950 u91 91)⟩,⟨Z1105,Z2300,(R u57 (R u29 Z3124 29) 57),Z4099⟩⟩,⟨⟨(R u71 Z312 71),Z1494,(R u121 (R u115 Z2525 115) 121),Z3415⟩,⟨(R u70 Z664 70),(R u106 Z1733 106),Z2754,Z3826⟩,⟨Z896,(R u71 Z1997 71),(R Z2883 u64 64),(R Z3985 u91 91)⟩,⟨Z1158,(R Z2351 u42 42),(R Z3232 u64 64),Z4139⟩⟩,⟨⟨(R u65 Z399 65),Z1541,(R Z2589 u122 122),Z3524⟩,⟨(R u71 Z720 71),(R Z1823 u52 52),Z2781,Z3866⟩,⟨(R Z998 u92 92),Z2051,Z2911,Z4043⟩,⟨Z1212,Z2385,Z3294,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1231 57),Z2398,Z3299⟩,⟨Z421,(R u29 Z1550 29),(R u115 Z2636 115),Z3564⟩,⟨(R u71 Z730 71),Z1841,Z2786,Z3876⟩,⟨Z1004,(R u57 Z2081 57),(R u57 Z2923 57),(R Z4048 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1376 28),Z2435,Z3317⟩,⟨(R u107 (R u76 Z507 76) 107),Z1629,(R u115 Z2683 115),Z3654⟩,⟨(R u1 Z811 1),(R Z1900 u69 69),Z2806,(R Z3910 u91 91)⟩,⟨(R u6 Z1076 6),Z2240,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R Z4072 u91 91)⟩⟩,⟨⟨(R u70 Z279 70),(R u29 Z1453 29),Z2485,Z3376⟩,⟨(R (R Z627 u69 69) u93 93),(R Z1687 u105 105),Z2713,Z3763⟩,⟨Z872,(R u70 Z1951 70),(R u115 Z2843 115),Z3965⟩,⟨(R u7 Z1124 7),(R Z2326 u125 125),(R Z3183 u58 58),Z4108⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1520,Z2541,Z3445⟩,⟨(R u70 Z676 70),(R (R Z1772 u43 43) u51 51),Z2761,Z3833⟩,⟨(R u115 Z931 115),(R u71 Z2004 71),Z2893,Z4001⟩,⟨Z1184,Z2363,Z3237,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1269,(R u107 Z2414 107),Z3304⟩,⟨(R u106 (R u76 Z451 76) 106),Z1570,(R (R u115 Z2644 115) u123 123),Z3575⟩,⟨(R Z760 u12 12),(R Z1850 u108 108),Z2791,Z3880⟩,⟨(R Z1027 u5 5),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u57 Z2928 57),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u28 Z1382 28),Z2448,Z3321⟩,⟨(R (R (R u76 Z577 76) u92 92) u108 108),(R Z1638 u92 92),Z2687,Z3701⟩,⟨(R u65 Z828 65),(R u6 Z1914 6),Z2815,Z3933⟩,⟨(R u70 Z1093 70),Z2280,(R u57 Z3111 57),(R Z4076 u91 91)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u29 Z1483 29),(R u57 Z2496 57),Z3384⟩,⟨(R u6 Z638 6),(R Z1718 u42 42),Z2729,Z3780⟩,⟨Z880,(R u7 Z1967 7),Z2847,Z3974⟩,⟨(R u71 Z1146 71),Z2331,(R (R Z3206 u122 122) u125 125),Z4112⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1526,(R (R Z2567 u52 52) u58 58),Z3488⟩,⟨Z686,(R u115 Z1778 115),Z2766,Z3854⟩,⟨(R u28 Z956 28),Z2022,Z2900,Z4032⟩,⟨Z1196,(R u106 Z2368 106),(R (R Z3259 u123 123) u125 125),Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1294 u58 58),(R u107 Z2419 107),Z3308⟩,⟨(R u76 Z459 76),(R (R Z1586 u91 91) u93 93),(R u115 Z2675 115),Z3595⟩,⟨Z775,Z1869,Z2796,Z3884⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z3000 57),Z4060⟩⟩,⟨⟨Z141,(R u28 Z1390 28),(R Z2460 u64 64),Z3337⟩,⟨Z587,(R u1 Z1649 1),Z2691,Z3739⟩,⟨Z845,(R u70 Z1938 70),Z2834,Z3947⟩,⟨(R u70 Z1100 70),Z2294,(R u57 (R u29 Z3118 29) 57),Z4095⟩⟩,⟨⟨(R u71 Z308 71),(R u29 Z1488 29),(R u121 Z2519 121),Z3390⟩,⟨(R u6 Z648 6),(R u106 Z1727 106),(R Z2751 u125 125),Z3806⟩,⟨Z889,(R u71 Z1991 71),Z2859,Z3982⟩,⟨(R u71 Z1153 71),Z2339,Z3211,Z4136⟩⟩,⟨⟨(R u1 Z377 1),Z1534,Z2583,Z3517⟩,⟨(R u7 Z701 7),Z1799,Z2771,Z3861⟩,⟨Z989,Z2043,Z2908,Z4039⟩,⟨Z1204,(R u106 Z2374 106),Z3291,Z4160⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1320 u122 122),Z2424,Z3313⟩,⟨Z474,Z1622,(R u115 Z2679 115),Z3625⟩,⟨Z789,Z1889,Z2802,Z3906⟩,⟨(R u6 Z1067 6),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R Z3073 u52 52) u58 58) u64 64),(R Z4065 u91 91)⟩⟩,⟨⟨(R u6 Z261 6),(R u29 Z1436 29),Z2477,Z3353⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),Z2703,Z3758⟩,⟨Z860,(R u70 Z1946 70),(R u115 Z2838 115),Z3953⟩,⟨Z1110,Z2302,Z3158,Z4100⟩⟩,⟨⟨(R u71 Z313 71),Z1499,(R u121 (R u115 Z2528 115) 121),Z3417⟩,⟨(R u70 Z667 70),(R u106 Z1736 106),Z2755,Z3827⟩,⟨Z898,(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64),(R Z3986 u91 91)⟩,⟨Z1163,(R u106 Z2356 106),(R Z3233 u64 64),Z4140⟩⟩,⟨⟨(R u65 Z405 65),(R u29 Z1545 29),(R Z2591 u122 122),Z3545⟩,⟨(R u71 Z723 71),(R Z1824 u52 52),Z2782,Z3868⟩,⟨(R Z999 u92 92),Z2054,(R u57 Z2919 57),Z4044⟩,⟨(R u57 Z1220 57),Z2386,Z3295,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1251 121),(R Z2404 u43 43),Z3300⟩,⟨(R (R Z443 u12 12) u42 42),Z1552,(R u115 Z2639 115),Z3566⟩,⟨(R u71 Z732 71),(R Z1847 u108 108),Z2787,Z3877⟩,⟨(R u29 Z1013 29),(R u57 Z2083 57),(R u57 Z2924 57),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 Z1377 28),Z2436,Z3318⟩,⟨(R u76 Z554 76),(R Z1634 u92 92),Z2684,Z3656⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),Z2808,Z3921⟩,⟨(R u6 Z1077 6),(R (R (R Z2246 u12 12) u42 42) u43 43),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z4073 u91 91)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1454 29),(R Z2486 u108 108),Z3378⟩,⟨(R (R Z630 u69 69) u93 93),Z1693,Z2721,Z3775⟩,⟨Z873,Z1952,(R u115 Z2844 115),Z3969⟩,⟨(R u7 Z1130 7),(R (R Z2327 u105 105) u125 125),Z3198,Z4109⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1522,Z2548,Z3446⟩,⟨(R u70 Z677 70),(R u107 Z1774 107),Z2762,Z3835⟩,⟨(R u115 Z937 115),Z2011,Z2896,Z4005⟩,⟨Z1189,Z2365,Z3247,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1271 28),(R u107 Z2415 107),Z3305⟩,⟨Z453,(R (R Z1581 u91 91) u93 93),(R (R u115 Z2645 115) u123 123),Z3585⟩,⟨Z768,(R Z1851 u108 108),Z2792,Z3881⟩,⟨Z1034,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R u57 Z2929 57) u58 58),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 Z1384 28),(R Z2456 u64 64),Z3328⟩,⟨(R (R (R u76 Z578 76) u92 92) u108 108),(R Z1639 u92 92),Z2688,Z3725⟩,⟨(R u65 Z830 65),(R u6 Z1920 6),Z2820,Z3934⟩,⟨(R u70 Z1095 70),Z2281,(R u57 (R u29 Z3112 29) 57),Z4090⟩⟩,⟨⟨(R u71 Z301 71),(R u29 Z1484 29),(R u57 Z2497 57),Z3385⟩,⟨(R u6 Z642 6),(R u106 Z1721 106),(R Z2747 u125 125),Z3782⟩,⟨Z882,(R u7 Z1968 7),(R u115 Z2849 115),Z3975⟩,⟨(R u71 Z1148 71),Z2332,(R (R Z3207 u122 122) u125 125),Z4132⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1528 u93 93),Z2570,Z3491⟩,⟨(R u7 Z694 7),(R u115 (R u107 Z1780 107) 115),Z2767,Z3858⟩,⟨(R u28 Z962 28),Z2023,Z2903,(R Z4033 u91 91)⟩,⟨Z1198,Z2369,(R (R Z3260 u123 123) u125 125),Z4152⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1317 u92 92) u122 122),(R u107 Z2420 107),Z3309⟩,⟨(R u106 (R u76 Z460 76) 106),Z1587,(R u115 Z2676 115),Z3596⟩,⟨(R u76 Z777 76),(R Z1874 u5 5),Z2797,Z3885⟩,⟨(R (R Z1056 u69 69) u93 93),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3003 57),Z4061⟩⟩,⟨⟨(R Z162 u12 12),(R u28 Z1393 28),(R Z2461 u64 64),Z3341⟩,⟨(R u29 Z590 29),(R u1 Z1650 1),Z2692,Z3746⟩,⟨Z847,(R u70 Z1940 70),Z2835,Z3948⟩,⟨(R u70 Z1102 70),Z2297,(R u57 Z3122 57),Z4097⟩⟩,⟨⟨(R u71 Z310 71),(R u29 Z1490 29),(R u121 Z2522 121),Z3408⟩,⟨(R u6 Z651 6),(R u106 Z1730 106),(R Z2752 u125 125),Z3817⟩,⟨Z892,(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64),Z3983⟩,⟨(R u71 Z1155 71),Z2343,Z3227,Z4137⟩⟩,⟨⟨(R u1 Z386 1),(R u29 Z1535 29),Z2586,Z3519⟩,⟨(R u71 Z714 71),Z1810,Z2776,Z3862⟩,⟨Z990,Z2045,Z2909,Z4040⟩,⟨Z1207,Z2379,Z3292,Z4161⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1321 u92 92) u122 122),(R u107 Z2425 107),Z3314⟩,⟨(R (R Z499 u12 12) u43 43),Z1623,(R u115 Z2680 115),Z3635⟩,⟨Z792,Z1890,Z2803,Z3907⟩,⟨(R u6 Z1071 6),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4068 u91 91)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u29 Z1445 29),(R Z2482 u108 108),Z3372⟩,⟨Z607,(R u65 Z1673 65),Z2704,Z3759⟩,⟨Z863,(R u70 Z1947 70),(R u115 Z2839 115),Z3955⟩,⟨(R u7 Z1113 7),Z2304,(R (R Z3179 u58 58) u64 64),Z4101⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1500,(R u121 (R u115 Z2529 115) 121),Z3425⟩,⟨(R u70 Z668 70),Z1742,Z2758,Z3828⟩,⟨(R Z921 u51 51),(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64),Z3989⟩,⟨Z1170,(R u106 Z2360 106),(R Z3234 u64 64),Z4142⟩⟩,⟨⟨(R u65 Z408 65),(R u29 Z1546 29),(R Z2592 u122 122),Z3546⟩,⟨(R u71 Z726 71),(R Z1825 u52 52),Z2783,Z3873⟩,⟨(R Z1001 u92 92),Z2059,(R u57 Z2920 57),Z4045⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2390,Z3296,Z4165⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476733 ok2476733)
