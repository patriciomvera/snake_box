import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477710 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 855785096552530086) (lf 52233044189259) (lf 141304358904001)) (node (lf 46731190542357) (lf 106115557187757) (lf 17248805025) (lf 3391835)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 8389533805) (lf 1187975)) (node (lf 828759099802173604) (lf 16040714439) (lf 8121147495) (lf 11274879016))) (node (node (node (lf 684626317392527492) (lf 139653412798566) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737953542185) (lf 51133398294557) (lf 3449251)) (node (lf 7822230220957885309060) (lf 9298023808194401632412) (lf 15504023779) (lf 3482023)) (node (lf 14832607389) (lf 125908377182403) (lf 1135039063399170220) (lf 10200743953)) (node (lf 16040452263) (lf 14698569923) (lf 1040507) (lf 126455917625396))) (node (node (lf 253969) (lf 101717107875993) (lf 16980353229) (lf 3408153)) (node (lf 48930482233365) (lf 140200686117023) (lf 131407143526599) (lf 3391869)) (node (lf 8191210140627843104918) (lf 6107553867) (lf 140203773452495) (lf 14630469649)) (node (lf 12282405043) (lf 8117540287063797563540) (lf 141304224768237) (lf 12886425664))) (node (node (lf 401425) (lf 9150418326558640242840) (lf 17114587295) (lf 3424567)) (node (lf 7969714099905612644488) (lf 11806208975238779568176) (lf 6912811049) (lf 10201636888)) (node (lf 125906229502117) (lf 14832738501) (lf 1085498367919390896) (lf 100065759117336)) (node (lf 103915996881045) (lf 66526426865737) (lf 14093884494345342271550) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 131956025983066) (lf 1597587) (lf 1597587)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 141304224751809)) (node (lf 99516071190675) (lf 103916399665309) (lf 17248788689) (lf 3162463)) (node (lf 6241394717) (lf 13624713411) (lf 68727060930637) (lf 12214919222)) (node (lf 828759099802157192) (lf 16174948559) (lf 7986798647) (lf 126455112319016))) (node (node (node (lf 630813) (lf 138555109113976) (lf 630813) (lf 630813)) (lf 66524279119913) (lf 68725718556701) (lf 3227913)) (node (lf 87421443301523) (lf 35738356211743) (lf 1876069) (lf 3473779)) (node (lf 4228112411) (lf 1026937276495052932) (lf 7584211047) (lf 12080021521)) (node (lf 106114751783085) (lf 51132995624981) (lf 16980599003) (lf 139650057355316))) (node (node (lf 1433745) (lf 106115288703129) (lf 9298154428528259072156) (lf 3211553)) (node (lf 84628054252200188107194376) (lf 140200551866543) (lf 130857387704486) (lf 3506557)) (node (lf 10625612834976808796176) (lf 113263389532354) (lf 1144045712428351662) (lf 15435874321)) (node (lf 12282388627) (lf 990910679573102740) (lf 141304224653501) (lf 15302344804))) (node (node (lf 1450129) (lf 855787295844221082) (lf 140202699612367) (lf 3408193)) (node (lf 7969822190145161560200) (lf 106115691421873) (lf 8121000009) (lf 1523845)) (node (lf 100617059377319) (lf 1695823) (lf 1007735) (lf 116558433779736)) (node (lf 846776247694688404) (lf 1549287205720621080) (lf 1153061709118554334) (lf 14630469704)))) (node (node (node (node (lf 1351813) (lf 126459138850916) (lf 1351813) (lf 1351813)) (lf 31339772813337) (lf 8191345281055680184474) (lf 17249018097)) (node (lf 117110136283283) (lf 106115557138605) (lf 14564335777) (lf 3408231)) (node (lf 10537361557) (lf 15235342531) (lf 132507057823917) (lf 14228185172)) (node (lf 12684992677) (lf 6107603027) (lf 17181909176) (lf 139649252048936))) (node (node (lf 1679505) (lf 66524279021593) (lf 16980353243) (lf 3260685)) (node (lf 10671562903) (lf 106115691405495) (lf 130307497435301) (lf 3408249)) (node (lf 12819112095) (lf 127007486173379) (lf 7449927759) (lf 1523729)) (node (lf 132504104607919) (lf 12544182333624451366932) (lf 16846119099) (lf 116560447045686))) (node (node (lf 1695879) (lf 136901614280857) (lf 1576312102422429726) (lf 3375413)) (node (lf 119307280507017) (lf 7084410014100092207262) (lf 7584145509) (lf 3408255)) (node (lf 12953329823) (lf 7315497029) (lf 141303419363565) (lf 16643981329)) (node (lf 169328817668149) (lf 14161600663) (lf 1153060609606779068) (lf 16912957564))) (node (node (lf 12013707411) (lf 1126003273486450842) (lf 14967087321) (lf 3457353)) (node (lf 102814874558611) (lf 106115691323553) (lf 8121098281) (lf 14630821978)) (node (lf 819750800968704134) (lf 7449862223) (lf 2056419) (lf 131951596797976)) (node (lf 11437512784544570728470) (lf 2040025) (lf 1148555359906676926) (lf 16643981384)))) (node (node (node (node (lf 1368199) (lf 139653278580836) (lf 1368199) (lf 1368199)) (lf 66524816023607) (lf 9224371956382669815962) (lf 9482770506747171700928)) (node (lf 117110136348821) (lf 139101174472861) (lf 1153043565163249824) (lf 3391851)) (node (lf 12684894365) (lf 55531042054213) (lf 139104127590573) (lf 16107233392)) (node (lf 11879702695) (lf 14295916691) (lf 2056315) (lf 12080185396))) (node (node (lf 1417373) (lf 136901614297269) (lf 139103053766813) (lf 3260687)) (node (lf 12282224791) (lf 106115691372719) (lf 1062975421309026468) (lf 3506553)) (node (lf 14966579355) (lf 4899512329) (lf 132507192058063) (lf 589841)) (node (lf 132504104607913) (lf 121510599237781) (lf 1711436586065690684) (lf 131953610063926))) (node (node (lf 927837191354318982) (lf 136901614182553) (lf 1827023) (lf 3506485)) (node (lf 119307817394325) (lf 9371810785588483047582) (lf 7584145481) (lf 3539327)) (node (lf 7084274890716363292816) (lf 15906480331) (lf 141303419347121) (lf 17046683665)) (node (lf 99517816152213) (lf 118761350283414) (lf 14093884496544902529118) (lf 119859653066816))) (node (node (lf 14161240211) (lf 68723839311901) (lf 14967054545) (lf 3490133)) (node (lf 120407194820755) (lf 106115557171361) (lf 909421) (lf 16644087928)) (node (lf 97318121824421) (lf 13893198023) (lf 1859763) (lf 98967321215016)) (node (lf 105015777091735) (lf 14564368537) (lf 141304359002305) (lf 125358553464916))))) (node (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 855785096552530070) (lf 51133398278219) (lf 17249067201)) (node (lf 46732801155093) (lf 106115557187741) (lf 14832836817) (lf 3440987)) (node (lf 981886983952629915) (lf 9445602264933327044768) (lf 8389501029) (lf 10201653272)) (node (lf 792726454291169416) (lf 16040845519) (lf 8121147447) (lf 116559507521576))) (node (node (node (lf 756683911430455428) (lf 136355548954736) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737953542169) (lf 68725718605901) (lf 3514795)) (node (lf 1237015) (lf 9298010295745849426076) (lf 15369789635) (lf 3359091)) (node (lf 1302559) (lf 125908377247941) (lf 1135037413527748780) (lf 10201735192)) (node (lf 16040583343) (lf 14698569875) (lf 8523833435) (lf 131953475846196))) (node (node (lf 647185) (lf 136901614297257) (lf 16980353181) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 105015911309487) (lf 127008828350631) (lf 3416479)) (node (lf 1318945) (lf 120410416455883) (lf 140203773452463) (lf 14630920282)) (node (lf 12550840499) (lf 990910679573217428) (lf 141304224768189) (lf 1523784))) (node (node (lf 663569) (lf 9150449853405433495704) (lf 14967070927) (lf 3522871)) (node (lf 7969822190145161576596) (lf 11806208975238779568160) (lf 8121098341) (lf 11275378728)) (node (lf 810742502202318980) (lf 15906480325) (lf 9445818464107209818288) (lf 12483493912)) (node (lf 846777897163571364) (lf 48933972287513) (lf 115457101795695841518534718) (lf 138551351017536)))) (node (node (node (node (lf 106662426886276) (lf 136354072559706) (lf 106662426886276) (lf 106662426886276)) (lf 1515577) (lf 104576584816600607743361050) (lf 17249050865)) (node (lf 117108257235091) (lf 139100906021045) (lf 14832771233) (lf 3342687)) (node (lf 4093878293) (lf 14161584323) (lf 68726792429645) (lf 1523847)) (node (lf 11879686309) (lf 16174948557) (lf 2039929) (lf 131952670539816))) (node (node (node (lf 147339658625040) (lf 139654620758136) (lf 147339658625040) (lf 147339658625040)) (lf 66524279119897) (lf 12839352759550854397980) (lf 3178765)) (node (lf 100615582834835) (lf 69823350956087) (lf 195720318328900) (lf 3506547)) (node (lf 6375596055) (lf 1026937276964839556) (lf 8523751535) (lf 12080783412)) (node (lf 132503030849709) (lf 51133264076821) (lf 16980598971) (lf 12483739702))) (node (node (lf 1695889) (lf 136902151184565) (lf 1826911) (lf 3277089)) (node (lf 88520954929301) (lf 140200551866527) (lf 127008761233574) (lf 3539325)) (node (lf 10805829789) (lf 119860593524939) (lf 1974385) (lf 15436226662)) (node (lf 12550824083) (lf 14967054535) (lf 139104127525053) (lf 15436562534))) (node (node (lf 1712273) (lf 1126004373065261234) (lf 140202699612319) (lf 3440961)) (node (lf 1269787) (lf 141300197744829) (lf 8120999977) (lf 12885991488)) (node (lf 127005338443943) (lf 6375989323) (lf 974931) (lf 119856968712216)) (node (lf 846777897163456660) (lf 1777877) (lf 1153061709118554302) (lf 15301640264)))) (node (node (node (node (lf 1613957) (lf 131956697071716) (lf 1613957) (lf 1613957)) (lf 66524279136309) (lf 9224371956933029675162) (lf 141303956250817)) (node (lf 99516339658901) (lf 106115557138589) (lf 17248755873) (lf 3424615)) (node (lf 12684861595) (lf 8338874188302428700867) (lf 139104396091597) (lf 14630838362)) (node (lf 15906218149) (lf 1745107) (lf 140754200232120) (lf 100067638165556))) (node (node (lf 1286277) (lf 106115288719541) (lf 14832853149) (lf 3162383)) (node (lf 12282175639) (lf 106115691405487) (lf 129757741859012) (lf 3424633)) (node (lf 14966595743) (lf 15503777987) (lf 8523735119) (lf 1523857)) (node (lf 106114751766697) (lf 12544200348022960848916) (lf 1144052860663316666) (lf 119858981978166))) (node (node (lf 1433759) (lf 106115288604825) (lf 1827035) (lf 3391797)) (node (lf 119309428007063) (lf 9371810785588751548590) (lf 8121016421) (lf 3441023)) (node (lf 106113677893785) (lf 7315628109) (lf 132507192107217) (lf 16644186232)) (node (lf 1387141674337476628) (lf 14966907031) (lf 1139548160517701820) (lf 17047175294))) (node (node (lf 10403111059) (lf 1126004372998078618) (lf 14967087313) (lf 3375445)) (node (lf 120407060603027) (lf 141300197744817) (lf 7583899689) (lf 15301910628)) (node (lf 1035923583082487942) (lf 14027448519) (lf 2056403) (lf 136349643374616)) (node (lf 1396180759429439510) (lf 1777817) (lf 141304359002361) (lf 16912449608)))) (node (node (node (node (lf 1630343) (lf 131956831289446) (lf 1630343) (lf 1630343)) (lf 31339772715033) (lf 1810525) (lf 3219847)) (node (lf 6641530511650192507012) (lf 139100905971885) (lf 1153043565163184288) (lf 3441003)) (node (lf 14832378013) (lf 55531042086981) (lf 1135039063399366860) (lf 16644104312)) (node (lf 12819243183) (lf 1794259) (lf 8523849851) (lf 116560312827956))) (node (node (lf 1679517) (lf 106115288719529) (lf 14832804045) (lf 3326223)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 129757741613220) (lf 3539321)) (node (lf 12819095703) (lf 99135164195684672269221896) (lf 132507192058031) (lf 1187912)) (node (lf 7084346957107568115856) (lf 119311307415701) (lf 1711436586065559612) (lf 136351656640566))) (node (node (lf 1187857) (lf 7084382990303170461848) (lf 2089183) (lf 3522869)) (node (lf 119307280490633) (lf 9371806279240076607646) (lf 7584145449) (lf 1106053)) (node (lf 99517413531813) (lf 14027432133) (lf 132507057660081) (lf 17046839422)) (node (lf 103916265447589) (lf 122060287819926) (lf 14093884496544902529086) (lf 125357211287616))) (node (node (lf 7748434236364146507923) (lf 68723570810909) (lf 17248805081) (lf 3539285)) (node (lf 120409073901723) (lf 7121298999747529801888) (lf 1630370142700273738) (lf 16912523388)) (node (lf 101716168335525) (lf 14966972619) (lf 1728691) (lf 100066832859176)) (node (lf 101717107859607) (lf 136903762026649) (lf 141304358969585) (lf 126458065109076))))) (node (node (node (node (node (lf 1204359) (lf 125358956118106) (lf 1204359) (lf 1204359)) (lf 828762948696850582) (lf 52232909905995) (lf 141304224751857)) (node (lf 46732801187861) (lf 139101174472891) (lf 17248788697) (lf 3490139)) (node (lf 1286173) (lf 9445602263833815416992) (lf 8389501005) (lf 11275395112)) (node (lf 828755251310133384) (lf 8781650092566125297862) (lf 8523800679) (lf 119858042454056))) (node (node (node (lf 237585) (lf 138554572243056) (lf 237585) (lf 237585)) (lf 66524816023605) (lf 68725718605853) (lf 3547567)) (node (lf 30238650343447) (lf 9298023808193998979228) (lf 15504007363) (lf 3391859)) (node (lf 4228128799) (lf 954875284410613892) (lf 9298240007367613317292) (lf 11274616849)) (node (lf 1071961176731410598) (lf 1744981) (lf 1007707) (lf 136351522422836))) (node (node (lf 148439304486928) (lf 136901614297241) (lf 139103053717709) (lf 3522841)) (node (lf 84628054252196339615170568) (lf 105015911309471) (lf 131407143297191) (lf 3441021)) (node (lf 35736342732825) (lf 120410282221763) (lf 1080995317645164718) (lf 15301640209)) (node (lf 12148170899) (lf 972894631594852500) (lf 139105067180253) (lf 14228602964))) (node (node (lf 1187977) (lf 9150449853405299277976) (lf 17114587355) (lf 3277117)) (node (lf 7969822186296669536392) (lf 11806208975238511067168) (lf 7584129097) (lf 12080685108)) (node (lf 1026915284316102788) (lf 15906611405) (lf 1153054011731607728) (lf 105563317338136)) (node (lf 846777897163571348) (lf 66526426865689) (lf 141304358985967) (lf 139650862661696)))) (node (node (node (node (lf 1122437) (lf 138553095848026) (lf 1122437) (lf 1122437)) (lf 35737953558581) (lf 121510733439131) (lf 141304224686273)) (node (lf 99516339626131) (lf 139100906021037) (lf 17248788641) (lf 3514795)) (node (lf 6241624093) (lf 15235326147) (lf 139104396091621) (lf 12886007872)) (node (lf 12685025453) (lf 1080978823360118928) (lf 1693419988264353848) (lf 136350717116456))) (node (node (node (lf 1286289) (lf 139654889193596) (lf 1286289) (lf 1286289)) (lf 66524816023593) (lf 14832853205) (lf 3195149)) (node (lf 10268893331) (lf 69823350956063) (lf 130307497681093) (lf 3252619)) (node (lf 6375858207) (lf 1630279) (lf 69826572574823) (lf 12214255633)) (node (lf 106114751783081) (lf 12544200349672429731908) (lf 17114816731) (lf 105565330604086))) (node (node (lf 1302663) (lf 101716973658265) (lf 69825364451407) (lf 3178801)) (node (lf 101715094462613) (lf 140200551833775) (lf 130857387475110) (lf 3359103)) (node (lf 106113677910169) (lf 119860593516738) (lf 7584211053) (lf 16107044881)) (node (lf 837769598330101906) (lf 14967054487) (lf 1153060609606910172) (lf 16107651184))) (node (node (lf 10134659219) (lf 9224227824150620029082) (lf 17114587343) (lf 3522881)) (node (lf 102815008792731) (lf 106115691389105) (lf 6778593321) (lf 1089608)) (node (lf 127005875314855) (lf 7449731147) (lf 1007699) (lf 125354526933016)) (node (lf 1499191) (lf 16711885013) (lf 1153061709118423230) (lf 15435874376)))) (node (node (node (node (lf 1122439) (lf 136354743648356) (lf 1122439) (lf 1122439)) (lf 35737953558569) (lf 9224371956933029609626) (lf 17249018049)) (node (lf 117108525703317) (lf 139101174472885) (lf 1153043565163249872) (lf 3457383)) (node (lf 14832345243) (lf 1613893) (lf 139104396091565) (lf 15301927012)) (node (lf 15906349229) (lf 14698586323) (lf 16711876792) (lf 12483723316))) (node (node (lf 1417349) (lf 101717107974313) (lf 121510733455517) (lf 3211535)) (node (lf 10671546515) (lf 106115691405471) (lf 129757741858980) (lf 3449251)) (node (lf 10671579287) (lf 15503843527) (lf 69826438291535) (lf 12885426193)) (node (lf 132503030833321) (lf 12544200349672429617172) (lf 2072701) (lf 125356540198966))) (node (node (lf 1695903) (lf 136902151184553) (lf 17114587355) (lf 3424565)) (node (lf 88520954912905) (lf 9371810785588751548574) (lf 6913040457) (lf 3473791)) (node (lf 12953329821) (lf 13758980293) (lf 132507192107185) (lf 16912449553)) (node (lf 169328549208084) (lf 122060287918278) (lf 1153060608667254972) (lf 12885491776))) (node (node (lf 12013723795) (lf 1548349) (lf 17248805085) (lf 3391829)) (node (lf 120409073885339) (lf 141300197744801) (lf 8120770601) (lf 15436128358)) (node (lf 1035927981531652230) (lf 14966989007) (lf 2056371) (lf 138548666662936)) (node (lf 11437512784544570728470) (lf 16711884953) (lf 141304359002353) (lf 17046683720)))) (node (node (node (node (lf 40134926082057) (lf 136354877866086) (lf 40134926082057) (lf 40134926082057)) (lf 66524279136297) (lf 51133398294605) (lf 3350935)) (node (lf 7822122132367603810436) (lf 139100905971869) (lf 1153043564894748832) (lf 3457387)) (node (lf 12684861589) (lf 117111747289283) (lf 1135039063399366828) (lf 16912539772)) (node (lf 16040468655) (lf 1728707) (lf 1024123) (lf 119858847760436))) (node (node (lf 1679533) (lf 106115288719513) (lf 16980353237) (lf 3227927)) (node (lf 1253401) (lf 140200686117047) (lf 1892455) (lf 3187075)) (node (lf 14966579351) (lf 1663051) (lf 140203907735759) (lf 14227767313)) (node (lf 8855234388183685070992) (lf 121510330671253) (lf 14020088513050138345532) (lf 138550679928886))) (node (node (lf 139273) (lf 9150449853405433594024) (lf 1826975) (lf 3359031)) (node (lf 119309428007061) (lf 1581121) (lf 8121016393) (lf 1089553)) (node (lf 125905692598437) (lf 14832771277) (lf 1153054011731837136) (lf 92369177608216)) (node (lf 103916265447573) (lf 122059885166742) (lf 14093884496544902398014) (lf 126456722931776))) (node (node (lf 1220629) (lf 1423172670715232284) (lf 17248805073) (lf 3178841)) (node (lf 120409073868947) (lf 9445602264933595545776) (lf 1941613) (lf 17046741118)) (node (lf 92919941079177) (lf 16040714443) (lf 137454121795762) (lf 12483625000)) (node (lf 105015642841255) (lf 16711884953) (lf 17249067257) (lf 131955623329876))))) (node (node (node (node (node (lf 1597575) (lf 126458467762266) (lf 1597575) (lf 1597575)) (lf 855785096552431766) (lf 104576584825608357357961290) (lf 17249050873)) (node (lf 86321931657363) (lf 103916399665325) (lf 14832836769) (lf 3277149)) (node (lf 2214830101) (lf 13356277955) (lf 68727060930661) (lf 12080701492)) (node (lf 828759099802173576) (lf 14027448525) (lf 8523800631) (lf 125355600674856))) (node (node (node (lf 630801) (lf 139654083887216) (lf 630801) (lf 630801)) (lf 31339638497305) (lf 68725718556749) (lf 3383707)) (node (lf 152834129723415) (lf 1564735) (lf 126459139875010) (lf 3424627)) (node (lf 6375612447) (lf 1026932878448541828) (lf 1957999) (lf 11275477032)) (node (lf 1369155862660448272) (lf 48933972369429) (lf 17114833147) (lf 138550545711156))) (node (node (lf 1302673) (lf 106115288703145) (lf 139103053717661) (lf 3178785)) (node (lf 84628054252200188107210760) (lf 140200551866551) (lf 130857387704518) (lf 3473789)) (node (lf 10625473221738958618640) (lf 120410416439491) (lf 1144046262788145326) (lf 15302008932)) (node (lf 12550856883) (lf 990909030104334484) (lf 141304224653533) (lf 14631256154))) (node (node (lf 1319057) (lf 103916399648923) (lf 14967070879) (lf 3375425)) (node (lf 7969822190145161576584) (lf 11806208974138999439392) (lf 7584129065) (lf 12214902838)) (node (lf 1026919682631049348) (lf 8707854109071898132676) (lf 1153054011597390000) (lf 10201137176)) (node (lf 828761849185206420) (lf 66526426767385) (lf 141304358887615) (lf 14227767368)))) (node (node (node (node (lf 1220741) (lf 139652607492186) (lf 1220741) (lf 1220741)) (lf 31339772813353) (lf 9224371956933029675210) (lf 17249050817)) (node (lf 117108525670547) (lf 139100906021021) (lf 17248755921) (lf 3424613)) (node (lf 10805813403) (lf 13624729795) (lf 132507057823949) (lf 1105992)) (node (lf 15906250925) (lf 1728595) (lf 17181909208) (lf 138549740404776))) (node (node (lf 1417361) (lf 66524816023577) (lf 14832853197) (lf 3244301)) (node (lf 100615985504407) (lf 69823216672799) (lf 125909316706469) (lf 3375481)) (node (lf 10805829783) (lf 13893165251) (lf 8523735143) (lf 12215001142)) (node (lf 132503030849705) (lf 12544200349672429731860) (lf 17114816699) (lf 12214403126))) (node (node (lf 1433735) (lf 136901614280873) (lf 69825364451359) (lf 3211569)) (node (lf 101715631349911) (lf 140200551833759) (lf 1071983720075411622) (lf 3383707)) (node (lf 10805829785) (lf 1679437) (lf 7584194609) (lf 16107315312)) (node (lf 1482805) (lf 14564253847) (lf 1153060609606910140) (lf 16644522104))) (node (node (lf 10403094675) (lf 1126004373065261210) (lf 17114587295) (lf 3547567)) (node (lf 120407194837147) (lf 106115691389089) (lf 8121098313) (lf 14228168788)) (node (lf 127005875364007) (lf 6375989319) (lf 203417839386706) (lf 126454038577176)) (node (lf 1396180759832100919) (lf 14564368537) (lf 1153061708313116862) (lf 16107044936)))) (node (node (node (node (lf 1237127) (lf 138553766936676) (lf 1237127) (lf 1237127)) (lf 35737953558553) (lf 9224362949183415074970) (lf 17248952513)) (node (lf 117110136316053) (lf 139101174472877) (lf 999920078052524192) (lf 3359083)) (node (lf 10805813397) (lf 46734412161093) (lf 139104127590605) (lf 15436144742)) (node (lf 1062952877965025444) (lf 14295916739) (lf 140754200232120) (lf 105565196386356))) (node (node (lf 1679493) (lf 101717107974297) (lf 139103053766861) (lf 3244303)) (node (lf 12282159251) (lf 140200686117051) (lf 125909249589412) (lf 3473785)) (node (lf 12819095707) (lf 1035941177349128326) (lf 140203907735783) (lf 12886089792)) (node (lf 132504104607917) (lf 119311307530437) (lf 1711436586065690716) (lf 126456051843126))) (node (node (lf 1695919) (lf 136902151184537) (lf 14967070879) (lf 3473717)) (node (lf 101715631349909) (lf 9371810785588751483038) (lf 8121098343) (lf 3506559)) (node (lf 12953329817) (lf 14832738507) (lf 132507191877809) (lf 16912621692)) (node (lf 1387141674337476628) (lf 122060287918230) (lf 2089087) (lf 116561118134336))) (node (node (lf 12013756563) (lf 68723839311925) (lf 14967087265) (lf 3424597)) (node (lf 102815008776339) (lf 106115557171377) (lf 7449976907) (lf 16107217008)) (node (lf 1384489) (lf 16040730831) (lf 1859795) (lf 139648178307096)) (node (lf 105015777091763) (lf 16711885013) (lf 17249067261) (lf 119860995244116)))) (node (node (node (node (lf 1188989886728896521) (lf 138553901154406) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 66524279136281) (lf 68725718605909) (lf 3416479)) (node (lf 7822230220957683957892) (lf 7084401006900703232156) (lf 1153042465383121056) (lf 3285391)) (node (lf 14832345237) (lf 125907840311491) (lf 1080994217999302828) (lf 17046757502)) (node (lf 12819226791) (lf 1728659) (lf 8389615707) (lf 125356405981236))) (node (node (lf 918828892453732484) (lf 136902151184567) (lf 14832803997) (lf 3277079)) (node (lf 18143619768341) (lf 140200686117039) (lf 1612353545167495238) (lf 3375485)) (node (lf 14966841503) (lf 6107537483) (lf 140203907735727) (lf 14228267092)) (node (lf 8855301943827497320592) (lf 990910679573217476) (lf 1711436585126035516) (lf 139650191573046))) (node (node (lf 270353) (lf 9150449853405433594008) (lf 17114587343) (lf 3408183)) (node (lf 6789122479188201341064) (lf 35738356260921) (lf 8121016361) (lf 1187973)) (node (lf 125906229469349) (lf 15906513101) (lf 1153054011731837104) (lf 98966247473176)) (node (lf 101716973625493) (lf 1777753) (lf 14093884496544365527102) (lf 131954281152576))) (node (node (lf 29139004497941) (lf 106115557187765) (lf 14966988961) (lf 3359067)) (node (lf 837756402579759250) (lf 9445602264933595545760) (lf 7584194661) (lf 1105937)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 8523817079) (lf 105564391079976)) (node (lf 105015642742935) (lf 1794139) (lf 17249067249) (lf 136353669906516))))))
set_option maxRecDepth 524288 in
private def p2477710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3742bf875307da266623a858e932f019c03280b3048a039a4cac43d01b9264e199800a93230a9c0f7498f838609aa4c6c06700ca082c10c822f0e5e1c8c05983ef01cd097612e809704c5037622d80dc91eb0fd447a45c780d601a42b285c70ac125364a6874693171abc31386cd12d716844b540dd88e211d406e858f0ea5262615588ef130f07bc4c0c6d312771ad433048778d6a1a4a06ec75b08a61d0c2d1873f072215fc49e873f0eb6114c3a1839110ee1cac23880dd0e6e2604397821312fa24ea4c2c6a30ce526062bf841b0cfe260439183e5010619d633a83ae9303019c032897b816608f4073467f80ce0194105822b130103762bf84530e86168c39f839108ea0374225841b00d601a411289850c4e19fc366840911de17642ee80eb0e5e149c15387330b56071c13685cb0ac6253a43bc4530e861cfc23a847101ba106c4b1875b0b46112c4bd872f10ee15fc225806900ce261431386cd11de177439b82a7052a0c0243bc06900ce082c10c88770e6d261635789838b1a25f61f0873a92f715fc1c8806700ca21f439b897b0c4e1abc4be897f13031c8c05980e692ff0f94117858c92fb082c11b858d07ca1c8a4bdc57f0b4619fc36684090bba03ac153897a90fb01a4033887c92f7070445f873281bb00c401684530891034e06e80d300f525e60338065041608bc073872292ef09d42dd4975855607d233ac6750c3e1ac42c6497380f204024b8c5270ac125be13a81d092db01a40328243125125ae29585d892d30fc43a949678b5210c42e84965869210624b1c5ab0e6525862d385f50b9d19b62d385cc8b7b16742de46258c4a19b24afc5af0bd5257611c81c103c5256e2ce85030b71256601686df03c607ac0e2809c92af082c0f9462d8c5a01124aac5a10a5e0aac431487980d601a42fa88788c5718ac0154953810607524a8c75b129f14ac3a7494d89d21cea4a5c6c51293188432a81d2908b2114359494784ee074a4a2c22b0b19250e153826a92830fac39f493f84ea0c0249ec6af0d47189c351856e927715fc2c6493987e61c8a49bc2bd060524d613b85ba9267020c0e94931872a104a456c60d125e225428988ac925f17442e7844711b523761c588dc925b01d405d492b847624a60b68186912b0a6444a492786be0d6c259492587360e4c22449238476080248fc91f1243110428b85cc923f22cc2e685cf0886225247ec33511f924761b0832492370e741998919098e0f7429d85390172016248cc333098e132c29d8170922f10e448b878109ce1faa48bc4f309ca1e1a48ac53b0ac9244e033806b07e21272488c4ed103110e621c8812921f004400986ed09c213b4486c6f50de6242e25084b69213242428a8513086e00fc14c85d0921317342e78297086d241e113801d019110e63f784ed0f1510de21c84368d2f16f435f86270d2e1a8c27d84050add241615f853f0bdd240e14a81e491470fbc451490188b21252432c53b10c9231e08d8365118d23fe0d981888ce31a8433848fd8a72131a47dc4fd096523e644586b091ef064401f48f584a2164a479c5b711e3221c35f48ef8b0e0aac2ee48ed82be12d2475c2471181226e123889a8d131af434448e9835a0bea345c1c304fe078a31dc24703720bea30ec68b008a187431d48e781fa1062464c39b1191239618383368a6b161429a85d891c708e42ca48e181fa09ca46fc50f007d210e14a85d083af075c42185ba91bb143c2b348db8a26231a46cc2bd113d210e421865491af210c33b48bd856222f246ac16d0991234e23688d18a8217a2467c19f00b12336125859291971b0c32948c988a60f5a463c515007d190e34686428d9f14bc25f465d8cba1b3c33348c58c421aca461c5830b190dc62ee83710bb523060dc8302917f0a2c13648bd838e080a45dc3bf0ae6173245cc323007d22de0e08239040522d62b786510d9e1a8a459c519007d22c612a8590915f0ccc1ee48ad888a1732455c6c30d8122a61f888a78c2a163a452c3ed0b29228e1c983d89143112c1eb489f838208cc101489d87260fac22d83d6913706e41824899872a10b4209465b8c4a196a44bc1b9030d225614b803e91271ac4361865303a922460e082350409188e3118678911f0754446c6790d1a1962445c6c30ce922261278594910f1b3c366488588ca0f72441c23f0b212206119820490ff184c2c8487d846621da43dc391076121e629b856490ab21543294877852a0c1243ac6110b1d21ce2fe887187fa164a437c5a5072215ba42cc35710b121b61c983ed07ad02fe36686d30c4e188432886670cc2074c17180bf03e121ae25b84b506c6144401f4869896e12d41b1832490bb0e0442e48678a860e0402c48658a720162431c57f0bb5218628184fa90bf1b3c34b485d8346016242dc5fb0bd121661ac85cc84cf15ec133841290af14f42fa85e890ab1b0c35846958d421a5231ac2cb08de17c221bc437007d18b631a861b8056186c31648538c3e194c0e848518d5e213e367865c909b15e441f484b8a0e212613b85b8908f18d402248458b6e210e31086c4908302cc1ec483f82da132a41ec15f096d20ee11287ac90731eb441bc22d0ef520d63fd84d70ff920ce41887ad044a1e4a418c21304321e5a417c82f102a20742688822905f20bc40884d7102520be26984e31035) (ReplayFast.packedGroup 6 0xe2c24d48c78b9e231c2e84a3f88be17ba51ec6170ff928ee13d85ba80ff01fc13d81d294731b1451bc5010b7112462488566946b157c1af8564946728843cd4a3187e2164a30fc61f12d528be2958802945b14ac3fe4a2b82aa0c02514c59b0b71289e03e81d2813f01bc088809e8c5f18bc01546c18d861b042dc4a258ae60f5a4b9c8c912e60f5a511c275142128860af868a943f11942f84a1d8b36141c2dc4a198476071c1008a190ffe05b43fd87e709b221fc3fe4a1b88b20f5250cc23b038e08040b68a178ff6285626e87e691bf14bc3fd451d8a22237a28dc51b007a1472509c22504261f5c15887b0942316742dc4a0f82da080216ac03b0072147a169c2d500a60b4a506c2c510b9282e2238445007d28262208443007d281e01d803d053d281609f82d69407079c0f1811d0139280615d80af040527fe2d685b10fa527f640785af0f8d21a643488cf802612da437c45b0bd91aae00c88ce8cf319e4437868d0d5527ee29f82c90bd5215e2d3846d10ad27e60078013078927de1f8858e93eb063414f49f387260fb41e149f182760f7238bc7170dea002a4f7c309069127b6007811d11b51af60078013078d18ce35e8633008927ae163820893c717cc4e646938b3a1a4a4e5c59b0b6d25a628383190b6e235c1d646778d6a19da380c1c70af91a3e35a868e8b8f0c3c1a442df8b8e10c416f466383e2198c33786d913bd0b7e38082df12d126fe1558912933f16c4399494f85c619740f8470181ba0b7c3a987010e5e1d5c03580670836127430885fd0c2a1d3c3ad87370b36161c155894f0bb6187e30f86d0922724d410689e88e030b7c3a985c701ba106c21683f112261cfc4cb85fd0c2a1c8c3ad87370eae1c044c9c8e30e551c062cd82770106088c4a589348cff0c1c4ec42df937626fc16f89e30eb615fc2e380dd00d601a40338065085a1cfc33f849d07e61cec39184dd09ea25fc3a5872712561cda33fc5c7085a1cfc4f1875b0afe267c3a7839b01ba121430b83d70e6e02cc4bf872285bf1c0410589bf13c61d6c3ab859b133e1d3c035806900ce106c35886b30d861ad436086d30b6e16ec27e82750cfe0c142b187370a4e0b7c4314701939626fc33fc5c70736037436f8701090a0f5c1ea80b7132619fa4e5c9e30eb61d5c2cd857f133e1d3c06e841b13d6163435886c30d82272c2db49eb80d6019c1ef849c937f27ac4df872f01ba01ac033821f0e460fcc24e49cb80d601a44e549eb937e1cbc4f1875b0eae166c4cf874f01ba01ac0348067083612741ef88c30d621b0c36085b7139713f42b349bf8e5e278c3ad857f133e1d3c2e3839b01ba27ac4e5873f090a185c1eb873701460aac39d83e1137d27ae4cf874f0432185c39b49e98d8a279e49d81f093cb19bc33149e38b8e16b44cf874f01ba17fc2f485370cfd278639180b30e5d277e29589dd8b42176a03bc047005a01dc07f49db81060ed24ecc6df0e02002a4ebc4a113a52756004833301760f724e9c1c10af9272e21685c6938b094c17d41f3814607ca4ddc4310b8d2596004807312c926a62fa85371399255e29785d88cc3028c43645c781ba01ac2e38067093a19844d489570ea526a63a386110e9e25d6272873a92af19844a646938a0616da330c5c701ba01ac033849d1396171c4e2802d006211243a187570b3e26ec06e841b0d261d4c330867f8e96137439d46618ea60e4c3ab83d70e7619844ab872a8cc30e4c39d83d7014601ac033849d13a61b1435a86610d6619fc4cf858d0e9e0f9c30b87230e6e02cc4ba872e8cff26a433f872e93a724d439b8617133a1d3a4abc0a309421d5c3a9895709ea1c9a4abc06900ca057c25a818909fa08d42db872f0d8a24ec4ab4693872601ac033849d0c221854436873707aa0cb43a7899d01461a4c4e989d184161652349c5d70e5e27443a586c50d6a1a4c36749d18092012c4e849d38d8a1ad4330897493770e4c06e806b00ce1274024804b07ae26ec3ad857f0b0a161c3a9874b0e5e18444e8c4a10b2a07ec2a384c8937703740358067137612724e5c9bb0eb527162e380dd00d6019c4e589c50e9d272e39d89cb09de1d4a4e7c06b00ce12724e5c5c701ba01ac03389ca939b169c2f449cb8c0e12724e4c6070b1d23e647c83ac938b182c24e487987260f522e3c0dd005a00c4242891307d61d4c224873b09d21d1c2e388791389271e250883c938b0124025854700d601a428685668b8f1d4c39d84ef0b8e1d3a31bc63700891a9636186a510dd21f6117821f04561cdc397887d0e55270e2938562938326040f8487989ba13bc3a588790e9d26fe0f888510b1926f60238701012e024405d49bb8bfa17fc4d8c9b10ea5187e30f86c1133926d64da874a933b16744ce49b9801203f44b249b7814607c24dac4a10e8d26ce0e382c7133716bc13546218c4219540e849778b3e25da4cac59d0b6d1b362ce85ba8c4f187c352856e81bb11d44cd845b132a1d5c3ad80dd0896106c4d787530b3601ac03489b30c4e1b342ec85270aca25ac3a749b38b3601ac03486bf0b6e13f42b389b1933e1d3a4d7c3ed0b1d196e365865b03a126b6280874e9357070c13649a980ce01941058213043e1cac39183ef134f025c07449a591e216ea4d1c8f10bb126862788726933f13bc39d499d8a0216da4cdc45b0eb6)) (q (ReplayFast.packedGroup 6 0x145c45949cf822e127a06ec0dd139d2b2600780130dde10f41e440dd80ce01ac06e849e958f10f4562c393078525ee0ab83f312f5107620e83ac8db31b642ee4221845208843f0462f877e0c241aa83268c5318a43174ac387220eb2560c3ef07852afe47283c4957321b44f9806d15712af61fa8594957707243814ab987da0e544f983bf1562026c183841100762ade1bc8348956b128428684b4956705bc2674ab1822201bc04d4aaf86a6186a556c72b000a001c356468787260f12215c42b00561a1a555c52f10392aa611f8592954f01f44f94aa581660392551c321077d2a8642a858c953f1284538833310d12a7632f86d103e2177405188a095370fd45354a9983921b0a54bc335151518de0f88637014d2a5639789970e452a4e29687dc952314ac3ef4a8f86320ed2438c25710e12a3609983009517001c00280189513128425a4a8786f627ba330c44b0cc10db61b6862c950b1d243164a8389ea1faa540c39307de29fe05983d694fb0fbc1df4a7b8452163253cc4b70966064c0b14a778166080a36cc6250db129d62978a738c4e1b442ec4a718942131a537c39706420c4a536c3fb14d709142c9463d87f618f23a1c743000e0014342463d84ae164a31bc63d0c6d29a631386d094cf299c11682250ef1299e3bf82290f2d2996532821d04521e4a532c77904261dea531c46d08de001a530ca5506220f6252fc0990526079252eca5d0ef608c43b04a5d843e08743ae4a5b8a061ed252cc1390201295e40c84eb0f21295600d801707b129362818818949314a427d4a438f8223bc3d54a338a02140c40948cf8022233a4eac011001e079a4dcc59b0fa5247e25284c6923705940f5402380ca008a48cc001039924261e2811f077d22fe0e283990af91c7e05b82028e3b073400b8019040d1c6e00d8019099d1c660f381e50322059238ac22103a11c4e3068a548e23129448d470f8c1e247a386c4a512311c2e1ce89d48e1316c44dc47078b522422367c5850d9d002e37b800a8e0b1bbc38447038dd61c1a37fc6e70e091bee37d87028de31be437f46c38dfa1b0a35ac6ed0d691ab637286ac8d531b8435446a78de61a9a34fc6e30d3d1a36374868c8d0b1bc434246db8b5622fa02cc6df00b11a0636e8680802b003400a4023801a008a010c00d0041007e02e801e80b31b6c02c4007800e0162002c00500b1002e38c800a8e131c4400547078e1a002a382c70900151c0e38e800a8dff1c6c00546c38e3e002a35ac70f00151ab6383800a8d531c0c00546a78e2a002a34fc70500151a36385800a8d0b1c4c00546818dfe002a027c04f00150136026800a8037006c00540198032002a00ac01500150146028800a802f005c00540458d3e0112015c69f005518f6356863c8c531ab4314456f8d6a15ba337c6c30d01191633786448c731a34342456f8d4e15ba318c6a90add011631c8044805718c40154a2f8b1207ba34bc59d0d2d02fe10880be9313161c4c4491b800e246a48cc0071231231e03388c692cb0e8c4b249d5800e27524dcc3a3137124263068908944316ac2e84a0d80362832500c23d140122fe0e188be920b180448248c38432230a433c01b10cd069e03081a68293017c0a4414780be051a133c57504cd284e2cd884893ff166c43148618b3a21824fec2471441265e1fa899691cb006c472491d80262472496c01712590cde00d83368653004c1944023802a008a31ac5af0c690e36035838c8137003c04d409d801e02720dec069037906ee03481ba82b3019c0ac4021802a008242ec01b10b902ee00b80ba82e300640b8432580260c92050c00f014106fe03481be82eb00640ba4173803205ca193c013064d0cae009832a82cf00440b34165802205920b1c01102c5027e007809e93df0d544f7498b93fe27f2432c1c7141d20d601e82a48d67262c2c646538ca61c4439f82b3056a016452486b3106a06e443283890ac9237e29588de906b293441a87fc91bf0a9c4ee48358ffe194c15887b1056e200c1538a2f09c61fe451989808d6720d43fd8a490ca60ac43d882b71006161c388873f05660ad402c82a7071222c43ff8a1314ae0bbc46f8a430d6616341ef84590939295e388873f0ca60acc15a80590372295c39f86ef09a6293c28e87f89427194c15887b11426087c3cd876904fe055c44d4a57850605541824a558b560a14463830494a7054c1824a5187060dd42b24a4f8abe0ddc2b34835949a20d43ff4a4d949222c2525c4a111f9292630b86530c2a1ffc15b880305621ec415387fd149228cc29589818b0e07bc4c089dc94931ff430a87ff09c61fe2517c653056e28ba521c6b50da6277251ec39b07a9286622580a307b9194e3f3865303721ff427787ff12df095443fc6150b211a8602a85468ca71f9c35087fb148628643d887110e7e28f443f87ff0b0613bc27487fd0ff221945198a4904a6091c3b4879b07ce163435886c30ca625bc0a883009493290c3f386a10ff621fc3ff84ef0ffa1cfc3888865147a0544181487f947a22c2350c4d909ba1ff43ff825510fd1a76350869c948f167428086c18d821632522c15d0311290e39f86ef147a1f9c45887ff09de13a43fe87f90372157c28e8283145528f630a87ff0fce13bc51e4a338416084c51946558d6a195234cc6c30d311b0636086b09483) (ReplayFast.packedGroup 6 0x74c32a86c50b1e17f459b86fc951f0f8c5474b5d8b9e16ac3464b5b81062baa5acc013001e0fdc3434b5796961be430a8003000222c45aac90f0d3d252e4a585b896a714cc3194b5189d61bcc58fc0130022137c58f4b4f8b0e0abc0f8812b0bb92d3605281f09697000c0008b4996861ad25a3c52109752d0e00980030002004427486f31216137438b4b3d8006000459e4b3b8d62232c4a9490d921a002a564c00100061c141fc8ac893f30e4c4fc4b338c4e2cc632f81ee964b109c2db43ab87be000c000841b07560f2438246658b5e17c213ec02b0cca09f2590c2c115fd2436009801109c6135c4864b1f92161bd258ec053163d2c5e26d869e9623004c00884ba954b09fc13548cf87d60f5242ac22b10a91ba62fb89cc8d7b183c2e743b582d606b40d241fd8a8601620fbc1690572081a0e6c00300022c9435e86af109e073430b86eb076a07f437e81f715491af60e686170dd60ed40fb86e8876b000c00083b50de2089410c8b2083fb17fc0e641f7839a000c00083b50de215fc2ff86fc839b000c00083b50de215d40fe86bd039a15fc2c186fd0dfe07dc2f54851909e07ba0e6c1fd0d7a15d40e686fd0bd607dc37382a7041607bc42888ce839b07f410581cd0dd6233c357884f154b2c5c3738919855607ba467c1fd04161ba235ec1fd0416000c00083b50de21af437e857f119e1ba659886e8919f0734375800300020ed437886bd0dfa15fc29386af110e1a340e386e70556277235ec003000214dc38b83b50de215e446784d30de512a61e286ef07c21bb20e6c5790026004459a80030002073459d869e839b12a437e81fd0aea0004123823b123207342f585ed13f62c72254cb3103fa082c0018001076a1bc42bd8579002600442bf8aa50d7a1bbc588858d0d62232c25484b916862ccc3714b438de6000c0008b3b876a13ac37844a98af2004c00884a9166b12dc37944a9806a00dc25485229667091c1298b430d592c46552800300020ed437881fd0aea17342e8850d16221bcc11d84eb0d3d2a962d08aa51663000c00083b50de215ec009800f07be0f1459a86ee954b07f420d820b000600041da86f10afe1ba435888ab154a2cf43794aa58af2004c0018001002212e427e850d0b6e1bea374c00300020ed42c686f083fb000c00086e90d5a07f43828aa50dfa2ccc59887029667000c00083b50de215fc009800f0af60f1c20d89f907be08942c686b111562cdc59986fa966f166c49a4aa58dd215d459b8aa5167615d45a2c53d08da17a248cc2b7057a24620fecb3103f92d0e4a986a8967f07bc3734b2f801a00445974b31800600041da86f10af2003400888cf0de613ac59841fd8006000437486ad0aea1bac0fe827504ee1bec2e7850d167e1bca5a0cb350b192cfe0018001076a1bc459ec4e90d692cee02c89fb059a246259cc00f001a053c09d80de966f15d42f585ed0a7e2c7629e846100b12a9616582cf123107f600080030dd21ab43758b1d0dfa0ed437882250aea15e455286a910aa160c2c086ff0dea14dc2f581fd09912a9600080030dd21ab43758b1d0dfa0ed4378822507e61bac0018001076a1bc42ba886f154a0a9c3738583129d2cd61f086b4963b000c00083b50de208942bf88550dc22c740018001076a1bc42bf800f001a0aac4a783df0b1a1abc35d884f0c4a07c417180a30286037a4a7c00f001a03a407281430146253a599c57b0026003c21e83c696631b8c597c1b903112c6e29f853d00b10ed61da8b1a919b0fc430a88cc876b000c00083b50df62cb630389f6965700d40068011164f06140c48199037d2c960058579119e1bcc27286b496470fd4587c2590b252a96007800d15490ed60018001076a082c2ca83f516461aa21dac579119e1bcc58786ef0dda0c6459286590c462c9c48786e3076a2ca61f88594876b2c3c37785750af6000c000825904861aa41f183b50836107c342845308260fc457e83d6964f1bb42bc88cf0de62c3c37780030002020c37083f50b2a0964276869e964b2c3c37781d501061b841fa859504ae07443754b2384222c72590c6ff03821b9258fc0550a892c7658b86fe96371ba43724b198d461afa374c1c30dd12c5e0e386e8962b0dec20b4b1383861a32588c001052a0a140e64b0f8af60fb44fc4b0d853617442ea85750326078a585c3eb15892c2604b81e4960f00ec01c8522960b0a6c14e803e91ef173c2e684b5024223da0e8c27703a127a615589e914252b6621e85cd0ba2065456c803f06be125424f82f9026704cc0ac4ad98232047456c412d8c3604b2581c3eb077d2c0623685410be12bfe301886e95fb04d405d412d86de04b44234afb82da090c0c24af984ee088c3104af78c26220a45cc3c3078a048445c4af5800e005a29ac44d0a692bce19284ba8793003c00983c892030e244804af187b20dfc4724aef864612ca576c44d0bb12bae351865103a92ba61c5849e95cf0e442044ae580da026a571c1b70ac52b860e983ab0b1921561f28083128a21540e9463d8c2a18f256fc61515512b764c283b095b7055c24c4933844624ca56cc607087a0f2424f849906ea0d6c1c64ad7822e026a56ac307064d2b4e1ca842d0785187630e845095a3110c2e84acf8932127c1ba838c911b22341d84acd88ba11645454acb80ce01ac16f849a9167))) (q (q (ReplayFast.packedGroup 6 0x183414a871305fa0c1444188c711b615d408b81e4910725842e78575040a0b6a2e2cb13000227642e288b311b6172e35384e3001517162e285cb022a09c4346487f83ca07a4127816490e715ec52a466d8bee19b22dfc2770b7d216e11d82b110c9214e11d82068dc702e4101400f857a2bfa006c5f50bd5000e2a9849a8003243c371800300020034007824316921bc237ecaf90d891be61c886268ddb02e4104400f96961be443f86ed000600040078b430de11bde229840e8deb0e242ae46f38a061b02007c0010006003c3798a310c22002c59584e70d3d1bbe156862c8dd7169c2fa85ec8dcf13440054127857a283a092c125024e177236ec1ff07b91a1e0cd81be8c13020c2a741fd847a073605988bc80b302cc1f988c880271674424401182b21272007c0130022003c02c86f70a1a12ea02cc003000207f437c86870e2e003c2a580590b2218245958b1680b3000c00081fd0df21a1c38b800d04862c5a01bc607146100d62d085850bb500ce0cf8172801f00dc02c86fd0002000c37d81fd0df2003c356800d039a00d4019801300222bdc25d86eb054a13f425b890b142615c438b86bf0b0a14bc4438b6313b9016600681fd0df200d400980110dce1bdc2fd88830b2212dc48582430ae21b7416682cf0376016458d8a5110b51b9e2a58036801f00340e6800f002208e40f34037806a004c01b8011168d1b962dc86e1915619a20fec003000207f458f869e8dbb15c400681cd0bd617b458d853f027a05cc10444a98c0212a20fec003000207f4381890d001a08ec59744a9857a17aa0fec00100061b7435686870e2e160411281fd07be004c0078011096e15dc25446dd801a07340078011046a079a0fec00300020734007801103fa09d40f486ad04ee1bec486850d162107f6009801103fa13f425d41fd800600040fe890c8d0f004c008890a83fb000c0008b110a1a1bbc37d400d8dce000c00086e10de2160c0fe83df0d0e1634357884f03de073400682750002000c3738b570dd61a3415586fd0b5e250a006c00d0dee000c0008b570dd61b9c34682ab0dfa16bc2ff8a58801b000c00086e10de21b9c0fe83df001a1b9434686dd0df6160c3438a468ddf167436046e187e207f60fe86e70b061be42c38b650df91b760e6800f00221a1614581e883fb2d5c37586e70d0a0aac37e800100061b842fb85ff0df6002c280800300021b7437881fd0d6222ac00686e5039a003c0088a2303d11b8600180010d0a1b9c5ab86eb0d1a0aac37e85af054e21ba36fc59d0c4d1b7600080030dce2d5c375868d05561bf42d785fd14b11a163428687801a1b940e6820b13a91a1600686e5039a003c001800100222cfc4f286bb03fa1be40f3824f16a907f60e6800f0022003437281e716ae1bac001800116a21b8c12686a912fe07f231bc41f0b3e16ea2a7c391083e0eba1e4c2c904d50eae07d827285c30fbc34341fd93f21c12067c20d0cb5003601a8033039e2d5c56482a50c6e1bf422d88930dc200341e483f30dce00dc1d582e10b06162437c86f516b217f40fe85e90b5a21cc22480cf093107f62a081fc879307340018001054e266c34643ab91261b840008003001a18dc37e845b006a00cc0e78b5715920a9437d83f30dd61b9c10681cd119228944b986850b3e1b741538b3c801b0fcc007800d029e02c407042e18002000c31b86fd08b62d5c3758ac90df609dc44986e107e61b9c10686df129e0f242cc859f0d0a0e6c46483d5014602c406781f10cbe24ec4f288ab119619ac35d81d305c20eac2df854f0bd22174437454f800600042ff854f00150eae5ab86eb0dce106c1d58499118617f437c43c98dce2d5c375820d0002000c56486fb04ee224c37083f3129e18dc37e845b0dba028c06781f11226197c4f2841b11961aec1e484990dde17f457086f08dbb09dc1f9800f001a000c00080e1113a23240a186ef0d0a0b8c20f8669115624d231bcb570dd600040018ac90df609dc44986e107e61b9c10686dd001e00342c382ab0b36214c0f880a301c2050c1718667110e0dc45a7863690a709dc4294ac996721bf40008003166a114c34285a311261b84564839116ae1bac37382ab0b0e2d061068b32966b00040018b350c0e182c48686f0966b2d5c37586e716721bf4155858711261b84564800100060fcc1068b35014607c44f286bb0b1e2d043784b6187c2163259ac8930dc20fcc1eb857716692cf6136868c966b000400188930dc20fcc00980110b1e1bc459e8b349673224c370800100060fcc22d85f70b4e27342f681a316ce1bc459c8b69019e02c45b0849c96d30fcc36f800f001a03841ed814f10b92ce60d188930dc200040018b3900b22c6c2a0800b09ae1c5a52cc1cd0066000c00082a70bda29643464b6787fa2d962fe858e90a7214c32f4b63854e09ac34643c187260f025afc5dd06e21872449c00100062d5c37586e7041a2d7c378858316c61bbc041889312fd2d8e1f589f896c30ddc02c41d1841a074252cc46514b209ca5afc3f113f21bbc5af841b01061b9c5ab86eb041a000c0008b6116c6074c465858f0c0e17f437d86fd0b0e0aac2cd8a9c96c7000c000827504ee1bec346860714412d861f889f90dde2d7c001800107361a1420f89c90df52d7e5ab86eb0002000c59686fb04ee0fc4373820d0106) (ReplayFast.packedGroup 6 0xc5e1d68315096502061f286b30eae016c02480470096112c22d84530eb61d0c2bf808082530f9416f86b30eae01ac033805b0092011c025849b1596112c229875b0e761d0c2bf859b0103107c1c8858d0cea1ac43578081111619bc44383ad15ce101c2ec85dd062e04a41b6426780620b7c359875700d601a40338049008e012c13a826709362b2c22584530eb61cec3a1857f0b3618dc35f888709de17644b8874e84cf09d4018872307ca1acc3ab83a512ea0124023802f005a012c4b18267108a24e42c686b1115618dc3a1839b10aa1cac280874f0c2e0a840e1895892731acc3ab857f0eb617fc4d6484584ea1acc3ab8975005e00b4360857f0eb617fc301874f054a13c45a3426785be1acc3ab89750092011c025826680631c8c1f282df0d661d5c1d289750092011c02584fd108a09d449c89630062099e2cc859f0e861ccc229839b04ce15f2018c4fd0d661d5c01780310d8215fc3ad85ff0a41258e391820b045608c4117821f0e561c9c39b872f02be0bac0e0871f121d24e61f286b30eae01a40328acb0eb615fc2cd86c1041608ac11889e0908b13f439183e505be1acc3ab83a500d6019c0248047009621f449c849b1596114c3ad87430afe166c20f88450b1924e61d2887d09fa1c8c1f286b30eae25d40248047009624e43a786170bfe1cdc3ad859d0afe1b042c682770d621ccc39588ab0386272c20f8743073625662d8857c927300bc01886b30a96148243ec723041608ac118872b0e4e057c4ac46b38d66181c30589b08d67037458f87530d6621f449c46b3963e1d4c4a68b1f0ea62b2c3ad857f12c601ac03389bb0936112c06e83df0a1a1acc3a749639376258c2e64b4791da1c9a5a1c06b00ce2cfe229849693c31c9c395815f031125e610c8979045e278259ec1e700da243a59cc311066d2cd62fb85d0936b16842ec4985930a153a4bac9750ea61cec26e84e913692cbe20384f70bb1276620f899c92eb0fc416f8577006225d439f83bf061a0c9c2bb82df12ea1cfc1df830d0786012c250833713b201b41ec46e18dc20b8a4bac0dd166a2cbc4ba8746965f03745978b358c221d3a597c4a313b200c4025834909421d2c06e82df0aee15c403580670092011c59787570a02125c2fe844b0eb616144b586d11156272c20f87430e6603f420b4b2f8c0e0372595c30d064d2c7e1f880dc9597116c565499193220c0258dc06700ca0124023804b01ce0384126807d155a2c5e13b894a962b025c1e14b1385622c440888268962308cc0f24b0d8372157a2c8c2430b21263e145898e806708140198202960b047c48e8af980120272570c1e703c604745704af78386078c57ac287051200fa570c195007d2b660e586fe8daf18e436b46a183461a8416d4acd87262b261f683be952f0d94090803e870b14e422c8384951729842d584431226236c14685ce94c316ac2e885cd051e236a52cc16b0991295616085ec948f17e42d38a318a86288e15f85ea94171cbc00280070dfd282630681b90acd280e1b88125108d24c61ca8b1512611aa63918007000a1aa24fcc20d03dd00060008b0493cb000456649d580022bd2459c001116523de00088f69173000445c499b80022b624b0c001152d253e0008a8a809f0004027404d8002013200bc001002d1c76000871c80a300040284019800200624a1c00114a9006e000801a8e37000438d492f80022982463c001118d246e0008a0a8a3b000428e491380022822487c00114052436000892e91b7000446d48ad800222b2387c0010e1d22560008894886f000421b486b800221aa01fc001007d2206090811504dd1b6e00086db0032006c2bc84cb0e2e1a9c26a86b48e0f0d8c19346db8e0e10f45858001087a1b6c44089d9116615d408e847b0ba1220600080170af6006c1ee46db887a15d42e686070de21b6c2e2800a90e706340df45c5800215e400c801b09ae1712383c00110e51b6e2ba843d0c1617322e5c4f109c61a7c0af86a68b8b132c38b424b8c1e00043838295009e092c2e28247037a063c5ae45c58002092c3838295009e27642e285cb0aea173c0c78365037a00fc28f811f02be07aa2e5c00113b2078c0c58a088b8b00041258707052a013c2e88b0d0aea06f40f188b102be172c378424b80020a540268019002e013c36d824b0ba215d444088928497000400c8017049617140e082048b8b000414a824b060a276448686db0e0e013402788930b9e22cc1b2851f0326078c0f5857b0b8a036452a45c5887a0272125c001052a1b6c026804f049608cc37888930b89243600086db052a013402782ef060a092c11986f11126210c2e2c5c50b9d224e2d3889285df0a54177811b022e1744389c57503c91b6e14a82fd0602092c3788713021e1b6c346471380021c1c14a89d90e2622cc2e547138002005c00d85d50b9e11dc2b983dc8e0f000414a804d009e183438987070466243c28a85d5121a0c042458566921f00043898233048e1c1c3068295009a013c4ec890f0baa174446d850d0aea169c2d5816505b607a408b8300921f00044ec8a08921b25842e788938b560b6a383c0010e262764383860d009a0bb434685ab0db6210c441c11502011c4e00089d90c1a0a540268019002e013c38981b9036e2d7400088db0a1a059448d81e3023e15d42e847138002)) (q (ReplayFast.packedGroup 6 0x71c3e54b898b5e1f2a5c3c4ef0fd92e161be8b8387361064214840f022a27ea5c0c06d01752dfe2d783c896fb06840b84b7b807a059a5bcc02d087610fc01f4b77855617825bacb75105a167c4074b758b36168c4064b73904a166c4134b71805a0014003868c8c270954309859696df02dc10446ad83961ab25b6c5430be127ee09a89fa870b0cd41c4838496d7045c0ac45c788260d5c2e34b698a021e8a5b3c41f13952d8e0cd856096c3087c3c94b5d8b3629a6534803496b3185c5864b578b4a189a5aac15709392d46277879896971de45a4c4f50f312d1e2ce86f8968714f42f44b3f85820afc5564b1f836e0c1258dc0b5009902a6054804c95fb03e402649a38b36272c2c389a295df166c4e588f111dd2b2e26887a2958f05a44914a9587e20f5253ac16f0991178e31386d10bc529be272879894b31e8c29587a8945f2c642db4a218832103c08a80fe93f701cc07f49e9805a17b44cf85e893c300b400289d493a30d5c1a449bd81620f5a4ddc169040126c60d18544935b213c51749a1805a001c00286fa819f033c49a499f827621724cbc1a1129d264e05c83d6929f00b44a7498d8b0a26324c7c57f16c1260e2c389828e3f072438f498d8b4229d24c1c20d13d125f62bf85d892f3143c577492f8aee24ba01ac52f006925d629d8a588a6b168c29a49718b5e27ea4b6c5ab131d07de11d81f692d30fac5634963894629ba025c379009525460398afc929b0b1c3e54941805a001400387168e0700b400280070e0524660168005000e1c6a47dc78d02da2072355c02d0d552216322867a90fb0a14510484584660af4100430b86160e4c192475b872615f23abc3f50ea709442ca474f838e0b1c100474b838202cc11b82048e7f02cc11e89388e77070459e80328e6f020c10881d28e67025c397c24d03cd1c9e1fd872384b21652359c5af0af91536293854c8cff0a2c2e9454d82e21322214c39b11090b7e0d382e681bb169c2fc884280ef16b42f4406b8012026a034c9a50bb5019e33b854e80cb16ac380405b87361c02025c30f066d012649d89f8808f161c48c402d8e7600b4399403182120b8a016c02d01ba1d6a016c02d0e7e01dc3a983f713a2019c16f806b005a1cfc03b875307ee125c22586b30eae166c02d80650092011c02589f300fa10a42ec86d30da21954455803100d20b7c016873f13e60e4c56683f7012226f433f83d8806300b439f80310c221d3c1fb86b30eae14045098992885301dc3a980310c221d3c2c385850e5e1d2c4b684f30e4d01de35987570b36016c03282df005a1cfc03580670092011c025857f07d6263424b844b0bb21b4c32a88c50b1a0f9c3918b0b00fa025c034c9471559016e0188049008e012c29384290b3216bc2d8875b0e8614ac299874f0c221d4c034857f0d661d5c03282df005a1cfc035806700b60fac4c68b0b092e112c2a6872307ce163436086b10d5e09e445588870b6e1774211861b00ed153603e802d0e7e0124023804b012e1534556406980d601a427e85608a9b1acc3ab806504ee00b439f898d129510a601884290ea617f4308895088531acc3ab859d0a4e019416e803105be00b439f897500d601a4033858b0852125c225887d131a1d6c30c852f0afe1d2c2a6858d09ea0f9c39387230ac2131c27e83d316351536016873f07261acc3ab859d12ea1abc44388ef0e021cba214c02d12810376016873f07d621f2032c0310e6e185430b88450ea500c6016873f07d60372016c02d006201ac0338049008e012c1c882df0e860fcc59f402d80620fcc214802d0e6e23ec3ad80310d661d5c035806700ca0124023804b01ba185430b87530e9e0b7c24b8b4308961d0c20f854d075e01f40748253134115362bf859b0ce619dc44386c50bb215344e54429805a1cdc1ef80dd0c2a25f43a9402d80620fcc016409f84f200be21485ba805b23ec3ad89630ea615fc359875705ba166c01883a500d6019c0328049008e00bc016804b05be2d0c24b87430896107c1c88969129a23bc2ee872f054e02cc11b873301c20a940e3809f04d125364b187530da623144a6496992f215fc033806501d201f44be867492c723ec3ad803112c60aac4cb872e92c723ec3ad8031017a258c2c38a9492c7019c01883fd0d661d5c47d875b05be01ac24b844b0b36177436888ab00620ff406e86110e9e019c16f806b092e1acc3ab8049008e012c22989d90e8525661228594929b23ec3ad857f00620fcc4bc898291f723ec018493982e6081a47dc3f310fb01ac03382df0e8f116c24b472b857a17b21b6c23b141d04a61d180fd0b62104a03bc05b055a211a018c7230d661d5c03580670092011c02582df00621d4c1f88b1f092e17f430a844b08a61d6c39b8743083e0e4403b874702520f8c39d41298722107c094872b0b3625d42ca82390e5e23bc133c6d30da219dc45583ad0b6e0c5447d4129883e020c59b808191ae153a03bc6b30eae2c7c2fe875b0b3618443a7873b07c625a2018c94d0d661d5c2ce8723074a099c43e81290e7600c430b884480631c8c1d2826710fa011c024804b006204a4040836d0e860e6c49c82df0d661d5c39b89590e56267c4ba84130afa070c03b495984ee21521b6c6b30eae0db449cc57f0eb617fc422c4ef0e9d0db61c8841f07ca25d42c686b11116) (ReplayFast.packedGroup 6 0x15fc06983d70b0220841ec8333153220fc104813f066a1b0c00282c30fa520fe2bf85811042034c5fd83d681a700442bf8a570b0220842c5883f06660f3c54c8c17182a05bc4b086c317e6080c1328bd101a530561998a99079e305260bc57f0b02208441f833315320f3c0b68c1584122fce3e98a1f866a283416182c5175120fe2bf858110422fcc05b8bcf143e20fc3c84bf38afe1fd42bf8bf309d22062609c99709952fce2bf858110422fcc1ee4bfd894220fa5f9c4a117f6132a52bc57f0b0220845fe8c1317e605bc52b88fd129e02e4605c9e507b9295e2bf858110422fcc0b684a114ad2fce5fe8c130afe16044108bf30af2133c29c853b17f202e422e83dc97e7304c2bf85811042305460b8bf9057214ec6058bf30411305e2bf85811042304c29c84cc982b02e415d8208982715fc2c0882106662a64602836d0f22287e2bf8a1e981f13bc3fa4c0d979e132a5fec57f104e303c606857f17f930362bf8581104230345e784f10f2205b411d899f06d930362bf8581181a2082607c57f0b02303c4104c118666133a607c0b70392303660484f10f21302e0e4816f05722dba604c23b1791301e158826c980b0aec15c8be6980702dc1eb4c01816e2f3a5ffca8b0fa52ff60e387d297df0ccc3614bed8336158a5e8c0f70fa500462c0857f002220845f78bed17fa04fc5f382c317a12ff61e981c104122fee0b789e497db00442bf858110422fb45f7813f17f611643554bfb8afe00445f78bfb0b0213344104bfb827e0e0c0d18bf9800a001c3614bef8afe00442c0882117de1fd419986c3016e2f7c27a879097df2fbc2bf8581002220845fb86c3094a0e741ee81ff09952fde05b839f07b92fd615d86ab038208cc15c89e104092fce5e784ce97e30e7c1ce86c297df15fc008858110422fb65d68beb8f22287e27a87f48023070400882cf0172080c11a820908de014c50f8beb0be22fa40b94beb8b5e1f34278877c97d311bc05c8053098a05f41ee839f0099287e00882cf08de17fc5cf85ef0a6e287a5f2c5370c0217ba5d6c1c1046a283a008cbad059a0b1c008845b17ca2f9c0be83dd073e1a325f3c333066a001400d4be58b021f2a5f1c17d07ba0e7c38b4bdf838208d45e44a3f82de253c2a08a3e975b07040088203046a08245ef816f129e117c5d689cc97bf16043c48a1f173e13c440d4a1f8b022e224eac46d129d27360b7896107b9243e29e899680ef16b450f4011816e01dc0e0845b121e17fc5ef86650bde0b3415e81f913aa0e2400889cd17c607940c882a10232048424d4be396d6127424d83eb17c3047c04e4011967a079c1f5809900212f7e29f853d13a92f7633287ca921f16044878b87970e206a0dfc187030a062c0df4bdb865e0142487c0b701ca243c5eccbcf099e2f5e199801697ab00fc19183be97a700ec08b838d092d2f3e2528016921f039405b816f12c2247c00b4165921e027401c816494c70fe45bc83c280ef02cc03b449382de0b3410040e58a82150c4f0407781ca01dc5e9823703820814101816f059e0064355833102fb298c1ce83dc81cb01dc3a580e5073a0062072c58117a608dc0e08a77059e0b344a0846d01661d2c03b83dd065e006203bcbd3179e08dc0e080ab0112081410182cf0d560394019839f08da01ec1ee838100ee05f40f340e597a602ac0e08237040a080c16682cf17aa1aaa03bc0e501be043c081849300ed2f561cf896108da0f725e9cbcf17a315fc3e94bcf846e07042c0857f179e208453b874b016605bc162896117a61b0c1ce8bd097a71d2c11b81c114ee0b140b7896101660e7c5e8c3f307b12f3e11b81c1058e29da332c2c70cc913062bb84c107b12f360cc81bc979708f445e4bc982da0812557c3e10fd5102e20f840a94070a4c148803e821309dc2cd866b0d8a1b4c1718a13126a280c0848aae978f0fb443c4b35887a169c59a4bc58b4e17dc4374bc3848616525e0c5810b061eda5dfc23503822b825decbbd0eca08643b04bbd845e087c3d64133893e04cc24a4bbb8b4a1f1a5dcc2cd02de2db42ba8200976f17442e6851300012ed621e866c9767150c2f54bb185060a0401f4baf851e0a3401f433f867e18b212ec1e304ba07a2545c60b15152eb62b98b0097570ac41004a97952e1e1c26f8810952f134c2758788805b00b454b4ae1805a2b8257bc02d15ed2a2e0168a8a94c300b45304001805a00024f2c02d13c9275601689d4916700b445948f7805a23da45cc02d1171266e016899a92c300b44b04005805a0012003c02d000d298e0168a62923700b448d451d805a1472506c02d1419244e016891293db00b44f64711805a1c42486c02d1219236e01688da915b00b4456470f805a1c3a44ac02d112910de016843690cf00b4433486b805a21aa010c02d00412176016885c807f00b401f488384e209ac09b8882975300b44a78005000e006c2664ba787de0f125d2c19102cd2e8e016802102fd2e861208a76973f17fc4374b9d805a00042e78b9b832607a2378c02d000e1bc25ccc02d173211bc2368004973300b453186f0972f00b448d8520972b00b40af88ed096e0d8c5704b93904e0aac3ef4b91893212741ae838c95eb00b457a4b8f832204841504551832a064c0f540038aa2000a5c6c02d000e1a7a4cfc02d040a132c4cf84c89717)))) (q (q (q (ReplayFast.packedGroup 6 0x8943f24a9395261f7a653c1c1046a078a652ca6304c5328e116877c994309dc3e04c9f842608ac3b046e7800a1b9c4a04c9d8392013264dc073002d32660ad81e2992f114c43c4c9580da005a649c7b509a21ee2648c4d10fbd323e3e082ab0f5532361ec806d1285322e00b8202991305bc1044c8787d62322642c52b0a5e206a641c5010fbd32063da82130f3d31fe2be81cb128531f64a883da98f7119451e885d0bd128f62328a3c98bf070c62f4c798276278263bc5010f7131d6219803e98df31bc4014c73933a1e8a638c6ab099d31be01a87fa98db047c09081e898c701546314c4d846a3132635c0b7002d31a65018ad098cf068c2f44c29838230a2632c13b026e01340e4807a97db068c5f64c6380ae0b6a630c361064d30fe0db8c3e98bf2bd40f44c5d8f6a087c3b6405b8b62016a62dc00f186620aa48cc547123131661aa83090649315e4fd841098ab070459e820498a714043e64c51806a1f72627c05705a131360e081e698970fac62240ff872a03fc2084c498a5e1e82623c7bf04261ea2379c00f0de531161eb887913c202dc5ed40ff81fe0f0a621c7c90f9e138c3e6483b849a0792418c8310f7608343f04831906220ea620c3a10746014261fc60d0ac530f62d087d29877003c40e8585105503fe03780fe987316743e842a1807600f41504c378fb609dc3cf4c3598561efc2c48820986328cc61888169867003c2c387ba986313fc4124c2d8b3a30b2617c9b9185b16844164c2b8b0a161c3db44158c2e158a208c4110ae6105207fc11101fd2ae655c8bc69853280c11981e2961309245844c2786b60c92612c2a71847003c4ee46e78dce1a9a5aac61716a930860e5827295a3057c12381ea8e1f183c568870e983f15dc2508c1d87b20f5c1bf8b389837117422c8bf895d3185c5744c1985720c0a60bc29b0a2a173a342c1c30d0924c61ca893113de105a550c00f078e0efc03e83df1542074a60ac8e507a92fee0e186b297af15f40e2801a8b0702d45eb40e58af2079a007c00f0b0603943dc8be389de1eba5ecc315138d2f461c983ef14ae025c1e18361123600045e0c15b03d52ea61ea83d7066a02c44f04ba787260fbc58a4b9f815a0f7256bc4a10991295e1c98097174d27560cf81708aff11bc4ea43398f6a05f627487ae81cb003c2c187af001e160c07284e90f690396007857f0b061efc22d800f1782128447e857f0b061efc29b84c901ca1aac2f885af0f5503962c1800f178215fc3df85370c6a1eaa069c5ef01ca08245f489cc801f034c19c800f02fa16bc4a6c77d124713d43e1471588de11b42c0816f0e2a15e45f784ce8e2b05bc52b4581839200140b78b6e82fb116c38a817d0b011c565fb8715059a0b3c5f3471597ee07242f884c516dd05f638a85f116da03945f783dd02fa1c5e2bd801904111c5616682cf0bce2f9c5d48051094a30340ff84ce8b03234c2f68011858e0b341678b70801f034c00885810e2e253460a881f001e206c38a841b0b5a201c20f87fb0bfe2a0444e83eb161602dc56b84988e2b1604007881b01a62e7c2c08922801f16040698715001e1f7251cc07d16151c562c080110f42305440f856904ee28e400885810f42305440f827706721c543c4494d8b02034c5e8881f129a2f125e8c0110b021e8419c878901a615a400787dd171709dc49a86c50e2b195438a4b8981660fcc51283db10de17a4167885c801f2e240074b178f1213d43f6471788b6034a006c5a70a7e003219cc0d30b022f4419c8b1708de11b44a08bfb0e2d2c5e19c858117a2034c58b805500a602e419b8be2962f16045e88339162e0cdc5fb8716962f16045e880d300ae0ce43e5866507022f6438b4923929a034a19ccbd10b02034c19c87fb1246116c1f58878957705a410449238b022f4406983390ff60c441c98923171215f254cc2cd059e001a491c58117a22e2a04dc3c51212026a38ec169040d11ee23d8475077d196622f86e88c47169c2be433980220ce42c08bd10f410ce606980110672082c112822b0c4605b432c87650166081454c8333157519660b6874f057a248c38f8a9906661c72311c3390456089406985810fba1dbc15e8ba10aea003a19cc58101a62f4458b80b30ede0f940518c15103e2e24041856b001e1f7413b81d30cb2188c32183b1018a0ce43f64c158b021f2c0698bdd858e2f1258bc58117a2034c58b800917f62f745fb846f17b12f7619b846d07022f7258bc58117a21fb40698569162e014c167846f0e2e2f8c1838c15182e080c5d0817b04761dbc3ee8083178a207c13b894b09fa12ec408c4e91021305e2c08b8a982b2e2c3614b178b022f4438b858117a2034c22d839d181a0f5c166816903ee0fcc5e282090fba1dbc40f857501062e7c58b881a981b001c197817c97f70724166816916dd2c5e2b48501162d2fce057820697e314dc2644bd181a62f440e48a9917df0ccc00d4a998af615e40b684cf1532039605c80e497a305b406986c314ae0b345f38bd917a2132a5eccbf708da00125e8c57702da1b0c52b82cd17ce2f3c54cc45b07b9295e361820916de03945ec4a1b87ca0f843b346c3859e1bb2069c57f17e215fc2c0882101a61b0c05c8a5702de258450d894e94af1b0c2bf8581104202dc5f7857f0b02208436180b7181920fe13b82e28d87) (ReplayFast.packedGroup 6 0x36d610681f09b67057425d4da39b46255c6684db182ba12d26d7c951083136b61cd83d50096103a6d5c19d030d0cae1b1832a9b531aac1024987930e176a6d3c8cb1a8536962938b0c88d716c42354da3990a178269ecd3d0ff5368601d80390a41367e01c816110d536760888d0c9b37093c5ca4af783862bd457b81e502c2024c01f49eb929e001c4f08a0b15b227aa4a4c2231291366613b893288d711ac16585ec808f083402344378b62173421b85ce9af3166c6bc4c9199221f6a6cbc15f1b2b06240c2819902e935de26d877e8e3b057c59e461384821c72248c2550922184a683c7e512661dda46bc8d70b6d1ad600280070d69021604283ae99fb09dc6bb499b8c0e266a60bc39d19f91c56166871497a316c46834bb7849a2f42205c39108152e0e2d68b8296df07245b742f585120bd2490c60b182e244c5db470f8c1e1c3c49088949a8708444a946ef8b361bba54ec58715392bae0078aea8923185c2484cdd8bae33725aec58516b9315e1cd8c5693370fdc4cd4bf584662fd267ec33319f928de2ce8a36988b0e4c6224c4b8726312a38ac5430e292f4e08f8bd2973b00f45ce46c1801e1b0233ac00f0ce928f62d68a3c98f716b463d440b8b3e102a5c1c46517052dde2c38b7690ab003c42a4d01801e350a4abc58512ad05fe0d9817e968716b45a14c978aee340261fc515187d2e5e1f58c969713116c5c44b1386ca2e5a17ac1c116250bbe17a82ee92c305bc4b04a7b801e29ea4bfc00f12fd251600789448b1b003c2c64d8585ba36126c0c4531b01337e15c8cde9063073c4184c1b88b6306a33fc5ab0cfd2c161de8b0492f312844bc46ad83861ab2016c19500590b9e02f806105cd364e00c8017040936461ac851e9b1f096455e4d8d965a0fc42c785950c2236341278d8e9b1b0fc42ca858f0c2236341218d8f8f9a1f2c26d877c9b1b0e6c1f883d70146163c30888a91b021f443e987c10f2a1f343d585011305362e6c584e109b21e2a6c5c7ef09b61e026c4c15f031206140d681749b0f0d842594949810625224acc3fd12b135e6155820d1af136166bd82170ebd360e62785f09b030e6c1f883d7152a16b42fe89e89aff18544384d7d8c2227da248c1b903122e940b38305032612426bdc20d04221d9269ecd3d0ff135e62b781089aef088c0418d75929204226b9c191007d04460378111013935c63ea876501062a3a6b7c4d109aa1fba6b6c19f02e914b6412852d10592b261ca842d1591353e0e08032991700146a74bf583822fd46454d6b801202ea624cc490f5114be29787f49ad3062c0c88300936316b42f489b10bd9083e10787a493632e144d84d67857e0b043784d6582c212e26b1c7d70f2e254c3b24c4d82be3132627c055189d3586089803e9abf0e041be831300a135761f980ba92cb01cc4b2841906ae104a5c2c5ad07022e126adc99d0f993566098813b01cd355e0d982fa9aab0afc2f742d182620b426a9c357083135461608b709a9f001c3534d4d859a17aa6a5c1550935352605680169a8f1e5411587629a8b194c3e2497d8b4225f26a1c21303e13506112875e9a7f045c08c81e49a7b13443fe49ed93da173269dc60d0baa0c140a988da951b04fc5464d39852e175269bcbb105660c020bfc24702b605fa69aca8b0f91255e2d089569a6706e4123861714060bf2698c051069134be30b889a9a5b094c0ab83049a570acc15a86f09a530b1416186f083fb07f43ca4d2780be01841724b8d800a2e32018c6bb0c4a1ac44558279006216ea017c27b005d1bbe04f86ee9a4b0a142ea4a1b8c1617523b4ca1b0ed20f9c3f34d2397ea080a690c7c307c21f125dfcbbf0542329a68fc22d045e1d7268ec0ab002d346e04981ea9a33103c20c843313f5345e3cc82130f5d34563cd82130f61344e11482310ebd34462168ba69a1f1df410e87aa9a1b070c1384c07838e301a66dccdb10552d0e2348b429a1714f42b14d098a7a17ba21bc28d086d23ce47985da9a0f0e84209840f01ea0d1401f4d0588360cf420746f1800a1bc256cc1c715b131d62178c7496ab0fcc5aa4ceb856633aa681c16118bd34065fb8d0091c3072c4704347868e001a680ccff07b90a960c882a491cf012c473801a99ff128c00b4cfd87aa0fcc3854cfb8fc209dc3d242079402081a67cc00f103a16243dd4a3d90de121451e4cf789160c020e8c65503a133d627786b499e7006c00b83da99e32ec41374cef8fda0f843fd4ced8706151a552c1c3154933ae0d8830099d3070c2be4ce78fd61fe41f1876c99cb06e411d82fa99c7140c3e44ce186a616e266fc575158d33762ee896b19a5336e3dd82ab0fc133663ed88ef0f6920e641c8cd7843208743bf4cd5990a176248cc04f00a2013448c4cd397261ee2668c7dd05561eda667c7ed0faa25543d74ccd8b3a1f7440d8a3784ee28da584c1c304fe2c22665c2ab1993140c3ed4cc78646317a233c0fb08cd33163e687c909ce1df2661c3c30122250a373c04f00a201343734cc189a21f2265fc16f0401315e62b83d6997b1f4c3ca8b370f8132866508794997702bc4f04cb9865a0f7237bc39b0ded081e4a789e1040d32de29787ca996b0dfc19b4cb396d61262655c23b0e3e32aa658c13d026a1042233c467082132be23f8300995b02545314cab802e00644294ca98f52)) (q (ReplayFast.packedGroup 6 0x11540e88bd798ce21ba3a7c50108aa16b44558699133a341452441d183a21d3c3e74b7f873611542d6841306f212141ea474f83a217fc41184550b5a37bc1e4c81d09b21fc20e8c5ff08aa16b40e882cd16da2f440e882cd0b5a11546fe81a116de2db402c839b00e617fc4d9827507921ff43b8882f1bce274c42a87a2879317fc2fb81d108aa16b41668b6d1bfa06843a7820b038e391c02c80730b3a14043b483c883a317dc30185ff03a22dfc5e8c7cd09ae1f2a5bfc7d10736014c02b84550b5a305c68c88c908520f7c1f98e130d621f3461c85011c0e1e5471788e189422f5a0e8c5ff08aa16b46f781d11c2e206a0e8c4d70bfe180c2fb84550b5a37bc16488e11c8e1edc0e881c316fe0a1c5e841d18fba1e840e88ccc9c8f391c40f4d5d873611542148d5d07a90f26360827507912fa629f8d4c83a3074436246c397d21b0a4e8c0fb13a12e0e2888560868f01541cd8335068e0d0c5c14077970a313c03b4e4d9672392e47284b29c930e6c2d6813b026e0de421440f9885203e45f74017800a005a723c4d7104939163dc82130f4533d60038cf49b2702246264a99859e2a640028d929c87057c25d4e4182be09340f14d518bda234415b8d5088cb07042324e3f82da2b5a232c0af08c938f610c87aa874315dc1d04e3b89de13c43c04e399c22208c71bc81309d21fba708ce111c1b38343f84e358fe20c6440a4e338ff6134c3fc4e1189c63842718c7d509ca1f6a717c7c309ca1f22716c86b1c57057401f4837843220da448caad11222e3267ac00519e938a64f58b709c4f0bf41818bb11406065408c82a29c4b089464389349c471f2c26e87c29c43385440887ec9c3f13ac3be46f38ffe1fe4400859d0de538763e48e1b89d21f0a5c3ce17170d3866063872081af0c0406b82fc86f30de420c4c9f8b3a075a4a5c59d12952e6e0168b9a972f20c441987a495770b3455d4b61993e2d843af45c782ba06021bcc3790b8d2c7658e81370be10f262d683c88d6712843594465846e080a039c46500e60e542d6842d081e012c5cb4adb87f22b6a70bc4d709ba1fba522c1b3148906d60da815b0311385626984dd0fd534c6459803f0ba6064425a4c878d8a2fde462858c913309345ca434788ca16b402b83351a622fdc1a3407388ca16b46438899172e01cc5f74ddd894231cc4f784b31b423772709cbbd0b19384627787ea9c1f1ac42c64e0d89ca2052705cd171c1313a46404e0791561f4442487c09c0b0a040d482fa9c0712841908e030af937b62528dec9c07072c6dd49c5829a2712700c8150a0620a26ffc4e909d61e026c1c16b15ad346668c834913a200ec4fd4d318a82360a510c16d037d0d1e51083471a6137f616685f09b5709dc2334d8b841a09dc32d8a36907f0014003800a8ea7362c4cb8daa8cbb0fec3a941f183e2197441f4dfb89fa2fb2234c5ad08d223426fcc32114f137de4348a7902c600f41924c0387e2300a6fac7c30f9a37ce279877c9be331cc1878d6e82cb059438c4019803600640278547099937be1648b6c9bdb150419884c69bd724ec6da4c219842013223fc47f1a6d26962cd89a50bb137a63f182ab0f7931061bf8383098d26662dd8507186d04a62298128833b06740cc84c888e311c44cc412980b631042bb8de9025236b26f4c05b1aa70cd454a4c4180b616c46f48c4118e6106407e8d529bd3016c1d081291aa72fbc54a47098a561fba094c5b101fa1c240944835807620d2384cd530e110e861d083a31b75375e6b786ab10ba13226e9c1a30a8d36ee00c801b0995005e00380169b5b129400b49118fea24443c84d8d8996131c0d08546982705ac265471b98261c6a6b7c4cb132e131a639c37d06f2131a4b3c4c90702132a02dcd8100b5239e1b9849c8a5f14bc3f64311848626ea02dc45307e236342d8805b0c2a21c456f8dba80b7114c6c685b107362a546be805b038615f418884531b1a16c41cd88e7152910de41087f509b2209a02dc4531b1a10dc1cd8a951ba616c41f88dad0836259c025841901fa016c3c44967985a259c6e58c73104235bc40c4c73986a375c639405b838e016c12183111b25372e6e587f29ba70e6c2d88453152a0fc41eb8dad009631d420c80fd19e633fc1838dd29907205c41284e70f1d31ce6ea86d11156272c63989351905379e251804e999b33343d04b2394561472248c61109222c8c0104de58b3617744788a289997332c52d40698b3601a25e8c04f18ea2f426f1c1a91a6d37861fe858e9bbf00840c44ddd9ba612cc1ac803e9bb7166c4794dd98ede1dc4268876c9baf334466982ab1bad324664887dc9baf13443ed4dd5990a176a171c12505c5374e25b81930965259e64987b688cf08340eb44378b62181c2188967086e21f41478baf06be216424d849508ce0ff40ac4acb8f422b2c3cf4dd18e8a18b26e7c3650a41005e00d801707b937363d387bd1a861dd26d4c0b3048a36a453b4187835e05a40c34dcb903e135440b4dc98ace15740ce81ba9b8f02e44f04dc5835e061a6e1c8ab153935c66b887da9b83140c3cf4dbf8d8a24d26dec95719a217726ddc39b07aa0f5c0258dae9b73147425943a7874e074a6cbc24f1b2d362e4a781be8f13362c40d878909e61fb24e8c41913a2104a6dbcdb7103126ee0e382c3137536de41384e70f21) (ReplayFast.packedGroup 6 0x2fe4039874302be1a140f489771341102e00b8bf900e61d0c2d2801717f20054381800b0de201cc3a180770722003c5a043af802e0eba03bc01717f201cc3a180150e06002c37885cb000e001434082a70d5226842cf80770d62222c455866f0dfe1c141c8841f0c6e027c712868d0b6e0eb413a8aad13d616bc1a889ab0c560aa4075863315ce0dac20546ff802e2fe44f0889c8d53005c5fc82a71789171649e858c88f3003c1128108802f1aa4357888708f200d400b894088f300543818007000a27844a782a705561a3437f8ad90411005e35486af110e002c378800f000e001400d894f099a149c4ee40158d6a002c378801509ba250200ac717107e185c0dc8007000a006c00a89e1129e225c2e2871b0306091c2bb84a102ce005c0c984790acd1c5e0058cf50de11b9e25084ca8d53002c37885cb00ed0ebe7148bf880170fc4005401993d61a32005c007000a006c4f083db08b6001c002894307361d0c00d89e107b6112c1c78ccd0e0a35f400585cb17f214ac00c87030c2a21c44668aa90d522ab450580830b0e168c2ec868d0da619dc2a783af0df6106c43e4019800e00144a1839b0e862fe42d18d7d001614ac00d89e107b6112c37386ff0e2e0a9c00c85de8dcf00140038d7d00162fe4295801b13c20f6c2258b770033001c002894307361d0c5fc85a313c20e3c4978ccd0e0a35f42e5801913922684373841f04cd172e002800707be32f42e54989855608345a145cb800e001438285cb131235f441f49899cb2001c1ef80050b96250c1cd8743071e33cc2258c1b0a56168c4c48703047e282c2c38a729313001c1ef80050b96250c1cd874319e6306c2d18bf50af6112c35a83e30d5236a44c48a0a9cb3001c1ef80050b9633cc00a89e10b26120407386a907c61ad25fac00707be00142e589430af633cc4f0894f0416164c1028a0b0416172c1ef8007000a00544f0861509021c0c07382170d51228e59a843d032a19b234fc43d0785172e3788007000a006c4f086b507c20f9c38288a30d51171649784ca80ef16342e280770e0517161058007000a00544a785c51282135c26f883f112e1a7a2e2c20b000e001400a89e1129e2fd434f8897030a002c2e585c5155a084c5e486fe97eb001c0028a7b043a2ab45fa86fe80ef001c002858d118608b411280770dfd06360c681829caf0f141b089f284df0d6c1b0849a84d309bc2ba82689cab236c04c89689b5b07045ca4b9f8a6e2e7c19a83331a9214dc1eb8a250aee0e7c2f8804d1bad2e7e2638577173e36b2729c3d3027a35ba728cc411ade04f41ec4e4f84ea18da683c1c1125a2fbc6834e49894229c45becb7d0995391e5fe833302da12845b78dba8a630d0429884fa9c6b0e5c19083c7005a12e2717c59f0f7e01cc3d941658e3201b40b24c8f991e1f4a52dca5b0f792936526882c9c2f2014281880c8763153c1d88e078fe60c6440b4dfd8f660aac3ec4de78fc6107c3eb4daf833a24526c0c28904d135d622e8d5d87e20f5a442c54f110a03221dbc3b70776319268cc45b0929341e09e83d4928f1f943d48947105902ee1c983d907aa04f405d4c7b98f62e02682cc8f0bb533361f68cbd8726250a65accd30fbe1e8c6da87b89933326401f4af187da0e4c578886c98f7015409e88e5178d02ee5c080bb07860024222832697ff0e4c1e2809b00da00245edc86d196a0f62248c819092213a4415491188ce203a248cbff039e2f6c3f2849112212ffe41384e510312f6e5ed880305ba2ffc6c7891097ff19546834bf781060f8c1d84bdb84ee2ffc4164b8587ee27225bfc161007d2dc62d585cf0b9a0a344894b4384ee35d2592c32507762c2a521cc73069126c625088d517fa0aec42e48918af215ec189424b8112092a065c2530126032c37b417f82fe00fa37bca031aae00fa2d6ca03178200fa25fc37707061272235c441000111a61eb80b1002d115622a846782521f4a22ac24f0f52200c12187bf04b21ddc04182550fca203c4e4882d16ea09dc20f84668793290c4788cbc875712842be437d865a12fa1a3cbf70da5074671a87fe80e7360403940f9842e1dca03bc9e1129e2242039c07703a201cc07c8b43104503e60e8807708d2015422a85ad0a960e6c43785e9136231ec1be838101f20d1a03bc1d100e601dc37b87ce80ef2dfc03985ff1046180c0e8805508aa01dc07e8b250791074603981d10de20eac23587ce8757074403986f116fe03ec3e7407388aa16b403983ab16e22e142f44b7180e6074422a85ad073621bc72480168e9f1d8c39b879488532c845b843ab80e6074422a85ad08d603e41cd886f0bd2005c42e8c7b06fa0d1e21483f31b5d03e616385ec80e7180c1d581d117b61f045bf839b0c0617fc22a85ad01f22c7400b807700b21f3403987c50b3a1d8c3e5897f0e9e1ac207ccb7f0736180c22a8347002e04d407c4bdb88aa07441cd8b7f01f6005c07e86f717b6357237bc4550b5a1bda592c5ad066a2c041638d5c947b1dfc11887648a13142459243ab83a211542d683ab073621bc2f48e49002e21741be8c7b170a10a420c83f3058e25421d5c5ff0bee0eac72346f7858e19941be8381147a1bda1d5c5f70fa217dc0e883ab16fe03ec07e89a1066a35721d5c5f708aa16b41638665038e15041d589a098cf003c4fc41d18b5a))) (q (q (ReplayFast.packedGroup 6 0x244a046c08d00990f6e22f846e85a3169c5e283f108b6002c4bb88d305a207e62d385fd10de0fc422d82cf0b261ba40fc885d07b5072e0e5804c94e70dfc09e8004941f05b45078bc91802267a52fc24117e528c63038a9a943b0e7c1d54a0b826204bc10449f18bb601a4368841f1156202450e88048817015420549eb873e0f5a4f0c13f0009273e11d88bc937b0cd46208bc685af015402b82d6909b21345e449ab8fde1fac26887ec9343008451042d984e209ac09b82d885ab0b542e7497791a6242c4a7c2cb05920012485c8d30bda2ecc237c46f0009026e1fb86a107862a8c047c08f009901b61e2806d013502060408b669207128448584b506c62b8245fc6171a9522462528333108739441ea476987b2394c1ea40d982f20f7c25080d912f2367c01f83af073205e237bc0910aa11a865bc8bd481230244026468b88ba28942e0c12f092d16b61bd834a81b312840bc83df0732092c2ba83af0a4a154404880d908b62fbc1ea455187862e6c5894525896a12cc0b08323007d0ebe04c843f078503660bc804d09420c8406c424b89420eac45f824a87330e641cb804c873f0e741cf804c865731046b7424b9a0e25da0bcc7690ee61ffc1f187f0823f253c40240dd856a09aa065c2b50009027601d80390526024c568852480a302740288295048e06e430688db1136046c69d4051848e0a5402780dd0bf2032c2a88ad103ca364419581c500a22fbc44840d997de131c6af8d8c8197013c04e809311660cac044804d01ba17042fc824704960a5408f8bef073a0c4c1ac86f7019603641ec411f8112013408f824702f21a2c0f186a118c615ec0eccbef099e2464355417983b20eba08fc0b317bd0376123809d049603740bc81c102da267c5d640dd852a03741b285ad023e2b4416a45ad807e06cc696424b8af21294125890282f302742d6819302be147c1b281790ae2210a2d6c295048e07ac0f180930aea210c1b2803f0366062406a830482f30a54123819302be05e428f836510f9027614a82470c1e02740e2890303c60234036819311b600fc604836501ba210c43e857102f316b44d082fd035a05e44d2c4c912ce151a4d0c13118c6375a2d6c30505fe05e435084c8813b183c14a8247013a2b44389884306ca16b408d889b05a90276307804f17c20a5412388430ae215d43898b95013a0b5469f889a92ef15ec5f783d8929f138c4044919827e27c247fc4a1172901462bc81c51231013e02886db06c60d641b2804f11fe01324a1c52b1045013e0488399078d0136026804e91ff12941cb894e915b384471b46db848e297c5018c9880a3091c2bc81c51b76014436d832106c62c1c2d6809703b2250a36dc0510af6091c4e3851b03721b6c1b283c7012e07646ef46db80a2271c28d8b07048e16b401f8097004206d2028c1c50af236ec2ba8247115a01444e382d50db6147c2d68193012e23fa36dc3590db523fe47f851e80a3091c190836305aa147c2d68193012e250a027c051009e001236dc1c50af615e436d894f97de0c4a4a1c363007e23fe01088fe92832ec415a8300925f1ffc20f880a910714ec29c80048dff183c44a82fe8de320a44d2882a81a3034401046a98c0628c2353c57313791a3611b8a768b071f542c184ef0fbd160e37f85830d191a4e5ab86d08b07160c2cc800f0d4e2c6434946a78faa16d420d8de70d4e1aa427487da8d5315c447e888307d615cc5518b0b192a0f5a349c5990d261b342db87db0d521f542b886a711fa1bc41ef83e707c21d943eb888311ef15cc43c88c187ae225e0568bee8de315c427e86f10d4e12cc18a85050b06166400787350b1a1ac444583ad0fae25e444b844d089e211c30d810504f600fc6cf8796912f1abc44386b10cde2cba2c1c7c10b621f641c887d707d61f54353857111fa15cc2c183d7110713d43bf887f92ea21c622e80048b071f042d887d90faa1a9c1c887d70ae223f4729887909ea1dfc4ba8583000920fe6208e52906717fc3a1c45b0bdd1bfe37f87d88d531aa43f2471b8ae60cdc472800901351c5e4e781328e0b143447647038e66056c53146ff8b621f02346c68d0fc51bee1c88a2e8de31eb466b8833177a15d42b888990d6b1f6c356c4e90fa91aa62d787c08d4f13743ee468d8b561f02340ce3f1c8e05b45fe885d027608141998c9c8bc3094c46042d185a22e42147c5ab16e222cc221828f0ba1177e1b088f68b970b3c0024569989e17ac1c185ec88d70d8c1df440b80ae0b6200dc60700350ebe1ce857c80370ebc094801a875f0a2c2d585cf0ba20d9400a81c3075e00fc686806f17390ebe01c811f10fd006e14585ab0ba2070c44140198bc215a42ef4015851616ac2e785d111660454686400b88b62f5a003c5a70e1d001600586f1002a2e342758c8b003225042508007000a006c38d4077884e14144e5401980161bc400a84df1719005e2fb866d08d6173a00ac01717f227840038005002a22743824015802e2fe4003800500e61d0c00c841f0df6169c2fb841b002a2ab42e8828b0d19005600586f10b96005438183af04321634357884f00ee319a00cc01717f2001c0028019000e0014346800708160054381800b0de2086400b8bf900e61d0c1c885cb000a19d42c6807d0d62222c45583ad0d021a9c18c86b48d03001c3568aad002e) (ReplayFast.packedGroup 6 0x25fa167c2cf0d5523d60e0815f02d22cf454c8202816f015c2bf81c111ea02dc59e804d02be37b40b94935883e1f1247ac05700aa07041cf8203181a23644e682c7006607040af81e30a320a845df8af28aff07041cf868d01661d2c16782cd181a15fc4e681731b260132471c43f1616045c56748b791962a72446cdcd1001217606687708cbb020c1f1854e8c7b37a441645f388ce1e4a2cbc74d104a209c06687a30ee21ee45c987df19fa1ff223dc0b91271095e21f809a848b1c7c02640f381e6013208dc36505fe0bf408d818f007d07ce250805111d9076602788ec819b0fd40f98a3103e6181c122882708f603343fe81d900b620241c885970416095c59987de88f707cc0ec881b0b120b4c3dc85f314d507ce0f9824583b21fbc40d85fd161e13843c541f39afe0764066805b10121ff4412839103e6209c5ae881a83e707cc3d182a719a602cc45b41f38fbe209c16981d9019a016c40487fd104a0e443a68d790f7209140f982a716fa1f320f9c74d104a1f7c41380cd0ffa076402d880907220b4c20f8b371af21ee435f8887111a1774225839f14fd033632e87a308f61ee431e87df041a21740ec8af1157a26bc066860713e62094446841b1b7e206c2c48af1127607ca42ec3fb07260efc1e2807d083621745c2882490bb16d442e888d904a167c5b980731011217632e87a308f61ee431e8dab0fbd12360118393091a23d223dc85d14da0fec23d485d83b202cc578447b872611ec53f4621841a18820ecc1d90bfa07643e685af12ed02b60568bce891b09441fa8b15091a269a0ecc75707ea076412b859483b307643dc87a30fbe08345c9882705a60fd43a6862113922092310c10904ee18822b5c9351312106c553432986663922169c00f1046209c2c2858710361ee416981d9873e09141fa8a7f10820cd4194813f03b215e46d443298e3e2fba0ecc3f510820cd453f813f1b5221740e481d885a7209c2c387b90b0a206c194856b073e0b4c2508581058a1f322c0cdd712ce31040ff89cc8ad7209c2c387b9001e208c21cc3f111c50ca6007882307e20ca441385870f72161440d800f1046238c1cf82d307aa0f64250883e8653209c2c387b9001e208c2b588e30ee20ca4413858105a7003c41188270b0e1ee42c2881b05a610e22c0c5870f72161440d84a11c8e29e22b5c00f07e2208a194c8270b0a206c19985810b0e1ee40078823062a0ca42508e470ad60f3c45b8df68ad716043fe87ef07c6209c2c387b9001e208c2b5859511c6082c3d18083111a254a2c0c8270726003c41183ed0b0e1ee42c2881b13a202dc43683d906fe16042618b6f027e001416187cc8b03209c1c985851036003c41183ed0b0e1ee44e880b707b221b41bf8ab908ba160255cc13f1bad27464138393001e208c1f6858510362fe44de8bef0ed101be037804c933710b41fb84531b1e222455c496591061332479c99b0ec21e4c11187ac88cf1e5c15587a8874716c44e840b59b1e35f405a42d384860084169434184860b4e57d89290316059a05ac96f06820e8c0048b2d1862306402d8073025213441f884531192119c6a98c03004202d44b282d3000a15c40b5819d034a060c2938167007a00e41a48c57083623cc609c817104a13943f948f3991e23cc2c384cb8f721ed427287ae868301cc02d804d17f22fbc5fb8c13099605b41a04c1987e22222604c579038930063038de08b97161c2e587b497f312940264bf78666247a0f0c11d0322078414f44d189a201cc0948c3c8a8f16843d444d197762fdc5e6854709a12f561658004979b16745e644d197762fdc2d286050be6201c5ea85a50b3a2034268828f10092fde2d085a5101d2fd6303828e9463181451887b897e72f843f94be980aa054422e8b9097c31e3c5ebc4ed102d2f562d28808979b16944064a6f8f4629bc3cf499b9b0a35ec3cb46299b1e00846cb401f8c52007a2a3c5ab0be625da1a0c3410a8e015438543418afe33b20e2c1c1038a2fbc5ab433f86820cfa2c9c60507ee266c2c944878eba0c645fb4297890e0a5a220c44111292cce2d182ab166527b640283910ff124363c283910f0502ee1ea83d9017604f45c083c490af243421e89ed0d3d172e3bd84ed0f5d003642b800d17d2172a375c4a51be101ee03d804c8c0b18144fb400d801a0f6c375474f8f561d3c3e24bcb85820c022efc5df0b992f160d081990abd2ece0ab86170609064e1b281930a3a148a5cec1c1057a08045ce83db17ca05ca5cec45b12092cbe5f48b2e971b06c415f83028cdf167c455866f0b76102413a80eb04d12c7e281878694031de4115875d14ce29941058b1f16fa1df2055c1c705f62e3401c826904d616c45008bcb015604025c6c1c7179a080214bc29712252df60e38a76963f0ac43be4297852e2c7a5bbc1b118312cbe3958b21165d286e21e8a1a96af2df42634b43849a346a5a0c39f00c90b5630785d4853b0a7416a4b2f88be0012593c1c70f292c4e4a88ddd18ea1042570c4a1049e057c4768189031e2b82573c3f116c92b860af8b2695b30ccc47046d78dae101a556c31f007d1726250815f11da22cc2e48d1a9553062c0dd4a9b894212ca437c1c500991466437829b053a22cc28c486f8b4e17dc23746e98c16244c6e485d50716000228cc9130cd911be2e785d10a32)) (q (ReplayFast.packedGroup 6 0x4bc05c888317ee31aa1d0c61708b211741e8412f96ca28cc27e83a10e1a0e7c097470d8c2e04f422c83d0825f28cc27e8617025e0e8e29c86f4825f16d452d8bcb146613f41e8812f12320e8c38681b911d60c046e0827510a90f4644180050362157a1d0c5b514b62d9451984fd066a0ccc1e883d307421f6c1d18883000a06c430b855e8747087c5e583e105d7163435883a305d521fe1998c6a87432d941f3822f0b1a1ac44a887c905d616c41bc42eb801e16744f68626834b2d940568335066613041d082eb03491306120884c87432d942da83a11b1e38021d0cb65015a2eec199833509fa13041d0887f07c22f2c22e8883000a06bc045855f08ea2b1243fc44b0b3a16d42c686af110e336422d8a4c8743003c5b28bbb0b6a0f5c5cf8393074229345e58e1701fe263a260c00f16ca16d460080ad112e2eec26083d707260e845e58e1707c20f22260ca33015a0cd443f8a33015a225c27e84c116b102b61cf83d907aa02c4056832a98030fcc5b243a387461f22175c39f16ca225c19985b5041621346c78e01190221bc044807b01ee1f220d2c5b514b6082c51984fd110600140b58975035e363c2bc855f1c02086464087db0112079417581a497f302c44418bf71a912136059884d17920ccc0804bef8a0637425e7c02312f52f2e28187f89777140c3f54bb985720aec0024b938382348a5bec2bd03912dce7008d7d18612dbe2d9857c96cb140c3b64b3d8c2e280c17f82fd02aa06dc01f4b3b87b617ba599c6010a6e0adc4af4b1d95ae2f140b84b1584fe0bd411982b1117a09a457dcc9b026a002249bc603126d2b3e1f5833507a92af60a88bca954f04940a44a3987e621024dfc213169d26a6155847891a3113c15685dc8bc3055c30b85e08f97020c1c88aea8cc3003c1e4c58d01ff2d1c35840cf819e1f2c3d540cf91522cb406787d115ce2ca43e9858703da323c3b187c307921f143e08d7d0f9a1cc467e8795049e37ca067c0cf0eae1e52067c0cf18021f42067cd7f0b6a30e40e780ff0f82328406743c98792139e1fb8874879337d459684e70f2a1f4461c85fd0f8203fc1fb8b6517861f4c3d58587079219844df45fd87ee229a2b4c4b50a4a058412b44e78f8635f43e683f7135103fe2b488d10f8a0fdc07f8bc30efa21d43e6841b09ce1f241c98acd094203c419189bd108604041b98c6b07561a2c6eb824b92c2082207fc8d10f8a106c39887ab154e181c2fe86150fa21f4c3e080ff0f2a28e44a940ff954e17f4303856911a21f141fb887508360e4c58a8abd0496377407f85b2957b23443e283f7111221d46624aa791a226bc3e249e386b60dca468c7c311a235f43e683f1135322246f948d18f2a15a439883f115ce2cb41cb87d30fa2107c3e388c9014622a43e08c6b0f56323c2c3820d1bd604223e5cd7d0f9a1f0c1f88bc31be515a63e587c307e221d426c87cc8a8b0fb45e144299b5a31341bac4a30121019e041806685a30e4456e41f9871a01541ba8cb28017055c11e8302800f169c00385f70015001e2d381f90e1e001c3e685f705a233043e540078c0a001c3e742d187b6234421441f983f21f3c3e182d109de1f32168c45b135213743e541f983f2116c4f141f985a207e43d542d18b4e17dc30281ed0ad20b44005854495470e7c3a5898902d2279254cc8dd0a1a225454485d502ba244a003c0071c3900362d3800c8a6714cc2ec4a6d96762512535c9b106d928c65dd8073187927c61ed85ec81ff0fac4648453085a32c407f49d182a2126a497c69f087a24ba4e4c3f9134b0f0c497c0f1011500663e7801910461fc471c84d909e6207425e85af0ae21e3447d8e47058626921b9c38d06e6116443c401990461fc426c881d003238e22d6ca49080216da00cc7cf0b5e20ac6198019104614ac2cc89c90bb61b4445588230b5620a428085af105616c42b983eb0b5a24bc3f08a130f4a0ebc350803d02c2024462f492f8b6216b41f5857313a20f5419a892e93a316c42d68459125f34ac49745ad87d616b24e4c7cf0b5e00642d882a719b60fac49785ad866603c44b18879087616b2497c57307d6261c22c845d000a11dc1df83c3064601bc497447788762de423a84771bc5261e1f5857307ae326c64a83c3087624be5d8826880331f3c2d8880b0b5620a441185990ffe24bc4ce83910d8a261c2b787cf0b62202c2d7882b0b5620a43ff85010ae6316c00c844b13121fc43b9817909e602043c6807d010631343d240198f9e16c42d7882b0a5616ac414892f133a316c61d86bf110e00641538e470f1a13cc3f8498987e629fa460c8c107a9261e706882292ef166c4f843c993720f224b3c5891af1165e169859685a3181416849538b0e262249ecc2b1b4524e66158dbc921b161c4c348f5873e302a04dc399013522b62c588ac91230b4c65a471f82722c7212bc39904ad1a3607b8c208bf70e7c6464397873a2242167c1c31b0107260e0868c81e30e5c551404d81e2013207bc0f70099021e043804c8117022c02640898112013207ec0fd009901c6038804c80f301e4026407580ea0132080c1c9009900260048100816f116c2bf81c1073e01cc05b88f5059e080c38f80b919fe00144cb89d3177219942f785990f1218042fd87cf121a1d8a491c78f09ea1fca486c00f12461e0c486877f127a) (ReplayFast.packedGroup 6 0xfc422a89af07261a1c2508a710992164c4368c9515a601b403a85510ad1164e23a845d18362c2c4b0816b0122096a22ac593031a0fc422a83f58f2213cc3fa425984a209640c68ae707ea36da2c9c593031b14ac0668b2d104903360c68a2d0a5621742eb80cd14b2020c16984d1019e04a44ad83910e120f8c4c240cd831a28b42eb852b05a621740668c850a4e134421c8b65094213244668cd3019e04a40e1895b1b360e4420f8b29153e1c240ed817107c60e7c0cf826704d217744a8844b1ab906360c685fd1521063664285d70a4e063452c83ed17ee0e4c437868709421bde37b8568831b0fb429582dd0bae0b4c3a68595031a090c3dc8cd30c41063616e852b0b2a033c0948277039e033412d806d0319256e29588089223022c070468f8d0e200a294c68f190a14a457388208d1f32142c9cae7104d14b620f8910895714b440f439d87e20e7454a83d908ba35aa238c08d00f5102e468863316a62bb20c6c40b031a2092205c0cd0c0e164c2d580ce831b204c268885d07ee2b7c3ef822315ce0de44ad86c50d1e19542558315031a289c1e2418d85a60e3c2b7406d87da0e4c0c6806d01e232541e1418d87da0e4c1eb83d906fe0634190832315e2008460f8ab908e20f0c0478071007e35d40028c89081506361c983ed07ae11c41df406d872601b42da832108362b9c5bc843f08e206345e348b983ce058445c83c503ca111e190886e83cf079c22381ea9237072c35944478af238d4437429b92360a6c223891b116605844f381e90af221bc5bdc3210971279e48d8161088e22cc1de837509710fd61fa88750b1d24c61ed89308cc7198c5a587a48cc71de46be84db8f4613cc3cc4437894631aa0c6c021163631ac479840b086e2bec0518b750cc6028c0c6440b894216545f3819d04b605ac152c15d0305063661a88e500ae102c0ba89e7191e334c26d8269054a06324f3cc851baa376c36989e718ed198e412863d0f7a161c331468787262d8c1f88b65135e1a1c23a843b087e21b45e38ae515aa0f12343cb65135e181c30a839316c600845668b0b15622eec1838327007a2dec41a8c9515e235d45f3891702d6060c3438b9097772d8c5b28b0b159a0e4c1f88a9507b22dbc22c845d00762e0459585950ed2090c3c44b9184d2033a5b7c06b0bf52d961f8877b9112245a26dcb650ef6136c3db4b6596ca33441558d7696cb32142808dda96c71d5c58f405b95ce016c5ba4b1f8b1e363c48b47238b360aac6e188488b1f0e7c1f887230b1e1e241cb8b1f16c611d46a483d696c70fc41cb808b13e52c7e1f887230f1212841cb8df691cf116c1ea88e71721100e34c84031491296e01f8b79092a0d6c1df4a4d8012072a4afc1a318f10b262d7895f0bd20b241ed4a3b8bd235341ed4a3382a200120dec15105fe0c0c14881bc93db1dac04187f693270fc456f493197aa17b2487c5b11261069e09281a691d711744c942e3855a0b8a370c6e10b75204601d838b06c204ca1bcc5b510220de245ec425147520465dd812f102122d65bc8ada90ff14fc2af46f587121c322c4c24703720af45978cdf038224dc59d820102a2243a2abc589116a1cda281c083130904be2da812f06f31bd4700412f8b6a28cc0978a4d0a6e338c0d2c5ff0b5e25c41ed85e8825f04bc66485b506f2296c10c859b1996140c01881a48a07140c36988c5034b2eec0978cc90b6a0de452d88c307be28cc27483e709ea2d9458f80ad112e06920d3c1a705c9140e281812f06f2332c66485b514b6166c477800f06e208642828bef089e04940958e1703e237045dd83e107ce2f2c6888b648a0716d41bc8a5b025e332446186af109e166c0078ccb06e208642828b4f17dd11860a886170aae0e2c4a0412f8a0604ba1e5c46111d50de65f2833302020de41e580b9041205b458f839f117a2eea1e5c37917ca0ccc080896110fe08221bccbe5066a0f2c0028bbb06f205b458f839f017222f62da8d7518010de65f285b5066a0f2c0028137027e02e4199810116c628cc10284c9041615c42bb837907ae319470b83df00fa35f41f589ed1c010f2e5f28b63146613f4029816f03360f2c19a84c910fe22f42af8577091e0f5a1e5cbe50b6a0b34526859d02de0a9c1998101177628cc22583d3079608141058d7d1c02003c2ee86d3118a163427a8b6e83ff31ac0ff84a5099d21c622c887097cb28cc5b18be5163e2eec2da8d7d180313d47004be582da13325b1cbe5066604045b14be59466220c22e80b9173f0e7c1ee4b638b6a28cc29b8a4d16c6380444180b90a4e2eec26282050412082c15389ff0da623142c684f507be2dbe1f384e9034a1e1a5b1ca33110602e41cf8d7493db2f2c1c8841f0ce922f64418b6300091bb62ba86ec90233854408470d8c02342a2a4c55f149e152237acd7d1465130e09480ce87a306dc5bc42eb8c2e220c37a83d0847f08fc45e412f9466185c2da84fd07421c3419a83d1073e0bac1e7812f0b1e3802097ca3309fa185c386833507a205441d08bbb073e0bac1e7849d071621fc24c80b1025e2de40db89410f910bae2da8a3311d60544199833507ae35d41ef83f307d638045b282eb180a04041048141098603dc57e8b6e91d70b045f242eb8b6a296c10f82ea8e1b0e7c2da84fd14660e844548e0107ba0f545dd83f307d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc042b28151181501665fa892b178e1c9402e873d00c61cd402c84fd0a1a143c28e87550b3a1b9413b87310e52057c04c8c5e80b325c40318735178e1c9402c872d00860104013802508ee27c4394866708aa221c4aa8a8480c72f1c392806300b2185c17387590cd62c345e2853702e919ae173875900ba1cf42888b7915210b9e02e873d178e1c9430b81b911ba0b9c3aa80590e5a24ac007859b0cd613f428e81550e7219c42c686c10d5e09d442789908ce3017439e83e717762b7c3904347801e149c2a98003093e112c1ef83470bb119ae30b8bc70e4a06e40318b0d149e159c4cb84610e610b9e286889514350176495805d05ce163223bc0590e5a003c4f882ab00930124335405d978e1c94495805d00be1ae432184770e6a06e430b88dd0e6227f45d887291a5a1c8404183e5019111de35d862513e225c219dc44b130d018e39c80430082009c012806309d23742031cc0300c61c841f98bc70e4a02b419a833b0e92094c39c84a109de1d342f081b90c2e2ae42e388b48677018c3908c030e720164396892b001e1cf41f084e90b1a1d143578ad70942221c29384ef0e9a2fc436c89dd0eb1018e601873912562f1c392805d00be018c1f3833b0e7a1b9c2c6433b8e720f9c3a48c031256017402f806307260fac4a286b70d7219c432180c9018e01f405183d907ae0cb419a845d06760014398831508ee0f024a2c3e7178e1c944a2872909d2013c22a87448e931ce439a89b70e420f9c5d4839307d62f544a2872909de0ebc3a4874c97ab24ac02e805f0d721aec3218625018e27c4051889d0eb12ea639c8735136e1c841f38c0300b224ac5e3872500ba017c031873d1c261b9e27486b70d721d1433886430dce0324196808306762f6439449b798061ce402c872d125626dc39e83e10b1a1aec3128d270db213bc3a649b787e601643968393136e0aac3ac873108b616bc6f78ba8936f0fcc02c872d1256003c030805f05ca19ac333893b110e26dc44e83d717aa1d62601c7390086010401380251805302e1c4800497df10ec57446d9854e2f1c39285e10db21cd25eac44b08a617742d1874093e30164396892b00c2017c15582e4925f0fe449749718eb21cc4498c5af11e317fc0d2c1a512e214f449846d9854e0aac39887590b5e17fc4b889f08c270dd41e3446f86ea12da173c3e10e7109062fb8b7080b324ac030805f18161cd402c858d0d721aec321862505ca0a9c39881c705ce2f1c392805d00be0804104824118410b9e17386130e990b9e0208043004a009c5e3872502da2a146058735181a1ca449580590b1a1aec31282e70e622f543aa85ab04ea182c23784d31ba1184e0208043004a009c5e3872502da135c542405997de302c39a892b001e2f1c39280b300b21d041cf88f11312112c22d84590eb200142d18613054e1b646934c2181463862605c041008600940138c21178e1c9411d8c0a9843009c0208043004a30066008dd098370de43604c0d978e1c946008745046a010c0208027004a302e39c8681180713745424c0189d21ce25f7c72107ce1ce2381c3990e0524a601089288e932f1c39284e909ba1d143a4851d08a924ae105800f178e1c94495872d0426087c10c87290e421cd40ab8bf50372185c2f08b91054e09d4501829504fe0e2c3aa870d0eb2270c24d844b027e37946fd82da9387106c1b289c300d11c361c58617171a0b041ed800509360d94386492b97de1c84117873517ea2f1c39281b90e72008426e892b0e912fbe5f78bf58e9a13bc39c4bef97de1ca41128735178e1c942f082b10e612fbe5e38aa30e491c0e04b87029757071c5d54b9d84662e72422c1c110892f965738758920f020c1f1890697ab09dc173439d86660e725e3c739178e13cc3a64bc7978e35f43a84bcb9ad2058a372c6e505cd2f1e27a873897770f841c9873c962307045884b9184922eca5b2c1b3007d2bb61f280830ce9095e25984b50646057412b803e95bf14742888cac81bf008c06f4a5182ae29445d94ad38042061a528c389149e1594528802d0005002e30b800a953f360c59d4a918bfe2a441f585531a312a561c48dd6952317fc22d85e910660fac44e83930ae234641ea83bf02760e246eb88e48d4f0fcc35345eb8bd617a415f83da8e5715c42f64207847a0af4482872b0bde15d429e8206945b310455c4a2784aa16524f3c1b10c2e055c5d98303005a2fb24dcc1cb04e11e463df821d0f21266e2518088930b02cc104816f11e200124adccbf1976080a478c3f3073e23aa45cc08b0789229e0c8811d007d1a3e5ba8129185d075e13b81d68cbb23c45b344d189a226e22a5c097117114b61c5852c80db01b46be882680db152c0364593864202422a8c151128114b621d81328a5309ac16282c3000913460948b748923161c1558a3711e227721fac2ab121901b65968827105a0fd424887f50d0e2c7c4548529133601b2248c82d07ea134436287f50986203c40187a90cee12442c7865d0eed0fd64138c1907e9134629684d10d1d14b629684d110060fdc413882d0aa21ea451b88a70fc9154641384d110060fdc3fa88890a5313cc3c844d189a214a2296cbf50fa51346413850109a214b42db4529965a20b222ac4a111d906364548b2915ce063212ccc610789063659682590a52149c5fb818d105a) (ReplayFast.packedGroup 6 0xf6a20ac79901061d9a1fec6770d8a1cc21d4cb190e610dfe15583ba86b7130c02141f98e2e0d6c0fc42d1890e1e020dfcb2d00b503461c8856e80b70ea416887d1038e016c12181bf06fe2f0c5e480d1068106fe16887d10622016c26187f3102e2c540df84d5103d06fe16882431afa05b41fe8021037d0ff616883fd17850b461f8805b0fe6205c16884150f1e2c3c27286111049105602d8bd70fe50dfe02d8dca85a3016c16887a71afa222464142d18fe6016c40b84ed0f1e02d402d87f306fe20043de877501062b9c1f1882d0b0e381c34782d100850ea63f9805b17c10dfe273805b0d0d08e61bf8205027e1aaa0aecb790781016e6be805b104a1fcc5b183f1115205742ca820b15ce1a3c4168bc311121ef431e888d073e22da02dc8250fe60fb402d8a2702bb13cc3c7405b904a2d8c1d489af114a00841f6805b08ea116422e89f301e2026c0028071012217ec0478337033a1d6c516881104b60574423818280b720941d488a510da016c12182391bf231aa02dc86d014620941d488a504161f8c1f68ae7105a1ef431e858700b60e5c64a8075161618ec4ef86d3127636d43d38b9b0ad1016e573882d0b0e12ac02d89c10bb50ea63f984a109b2207a184cd7d01b507d61988a708257128c18484b2824b143c6c3410f8a02167c34d86c50b59014614a80510ba501662bb805881c30384087807a818710542da8b75101e010c405822d0b1a1abc4278887001e0ab42ee812b03ea010c405822d0b1a203c15686b10b6a2dd400786af110e134409285dd0256112c35c86430f66189c1c783a91312030c3b544d18086202c116858d055a1ac445586af110e218c27c89ca882b1874021880b045a163435888ab0b6a2dd440786af110e003c2ee8077101e010c405858d0d6222ac3724217882a0e241c585510009010e021821683d713b43f440438fd207ac2c5804300be139440241eb92de07ac60c879c83d71f640f58ae71afa01b440687f700be09dc26883fd17861ecc6fe818d0b0e25da268cd7d1012017c402880d03d62b9c268884b0d8a19543fb8d990ed507ae05281ea849f2b3445a89f2814b017c4028ae707ee01b44d786110c0e1854404880d16ea1f64283888917861e743d98dfd04ee161c4c180bf014a1c920f5cd8f0ed50616268873080bf27dc02f86150fb1036e127815f1112061401080db0e5e03940f5886f11da12dc0ca831f0a41017e02f8ae700d90eee2c3862080bf017c10bc78513ee184440484f30fd1017e16e89f700be1e746c780210c2206160af824f030a06240cc8ae110e625746ca405f9b1e085c596880d13da1c8c02f87b2842f15143938021165a20342eb8b75042e1e741dd8d96842f1dac3d982170b0e0b746fe839f07da370c2b545cf8b4e17e42e78a4711a62e646b385ec8b9f17e42d385d10b9e186415b87ce8c330d9422180070b4e01cc678826b0e3e2932054c14f015203820acc13302b21d1c30c42d5912a0b52495ce55143523a628985d4916b31ec5784847937a05ac4f28005163621b2408c57516de2b9412583368067040463580328a970fec128854a8ce30fac338475987262b023aac24d1781152e1cc854a8ea30ccc4b141e7812e09340af81e68e6b0c8c39a474d87ae2f4c57244db89b61de2152c73d1219063e0c782a483f704040fd807a831700e45c1818b10d50eee0af8889049e271c1dd81e6885308d4214474996fe30a23a2c09906ea359401f41e183c212e23a0c8fd110629d4002473d831a250a39cc05704762ee447447358a1e12ea086c10d08551cc61bc85b68e5b180415e85ee8e531414315420f94ca1e3410787ba8dab0ccc0488335066615c46eb85750ae62c6c09b807a804f1a4434a88ab0daa027c4688026804b00944d44725804a2d7a205c02508150cfe012833e8c430094310456b804a15aa23cc02508f11c8e01289528e43009467e46ef804a35e2373c02512cd1876012861c8dcb00943774109804a042236cc02516a509f6012827c825b0094096442b804a10aa340c025108d18ce0128632808b0094022402b804a00aa30dc0250c3518ae012862a8ce303c4048466b9bfe2a0c3c3412f825e16dc36288c50b1a37fc55787f88ccf14fc419462d8c5a0efa31dcb79161518b6408832688ef18045c6414d829a02c407142e58c022d14172446d9012107c3fe42e78b3638ba172c90500090a4e11d868084ab06e454c41f188da34220c0c459131105d625b84bb0af2128c28e808d03d103560af8247037206240c0806315a2329c6b6802101aa18ea031c24702be06e40c4829310d6128c07280890041018625189d280bf0fc45e14059894622e2024c05300aa14a416c40439012181440540419332272a01bc4b7060e21a200fc025003d009e3168025804e00dc3aa8bc70e4a00943a883f117862224396872900821cf439384e70bfa0e4c479874d0e6a14043914041804e00943a88bc70e4a0fc45e1872d0b0e222439480370eaa175c02f8041083e1d044648129014622a46478735041a07c2020c0250ea22f1c39283f111121ca45e1872d004e00dc3aa859b1152363c39a8721010636aa01bc0250ea200dc0138bc70e4a00943a8806100be082c127825504861ca439a872d0556161c02482e4804f00945f28750804b009c0208043004a0164600405d8c2e)) (q (ReplayFast.packedGroup 6 0x15ec53182910ea915660ab83f917de269c5018d2f004508b6021880b045a086411787850f661dac0e0870289871c3450140ab8f8e0734021880b0156087440289fd0fb2086411784c30f6508c62698806843b010c2ac880a8157010c4058785046208b410e876b0fb202ac3d9456d8f0a15ae021850b1015156627487e88aa3106c1b341cd8f3a010c405822b0ed6084c3d982250fb2082c0e687c68a8b06e45d9450b89ea1fa2283c80f131623c2154c2a90d01100e1f387e886df137c40340a786de1b3a022c3a50c661a04022862b080618fc4e5835113b6029a27cc043101613e436288c512fe1634461876b045a1ecc3c284c1100e13743f444f98086202c21384f90f3a089471285bf0b1a15b41a888f889f3010c40587c7069e070c283820b045a086411787850f661dac57b8ba1100a0b1c27c45078086202c2c686b11116109c283856d0a0a16da283c427075a0d444ca44f98086202c28584270b6a203c5ba89cb0d8a2314269897f09d6201c3b5878509f21ecc0b6804310161d2c3ce87e907c2389227cc0431016272c36288c50432263c3f444cb8086202c1f087e889872a8c3b544b7856e2bfa237c88315ad0fee15c830080a3091c028425180760fac471424f827a17020e2c399198504c60dc82fd11362c3409888828137026c25b81c50f6e139c649409b896e094404d88a5049e0b9e2fe825a849f12dc0e2825103be093c582832305ce058462f87aa85cf2de425b41df914a0e4c1f68bff078a077c23741c5915235f404d8251037e01043d883f7073a0e4c34384a10b2a096c0e286f6813706fc02087b107ee139c2fe88890f5a1e4c04d81bf04a21d843dc82e70f6a1bf4425409b87f606fc02087b104a212840108257073a211c0c78b7901350fee25b81bf07ee289c444805f0f25094625b83fb04a2165225bc7b1095701040df425184a22c7c30287bd00821ec41fd88748923143455a81610dd111b635287fe887314dc58e442584162ef46d684059a3e28f2201c4030846186a201c7f7084e186a0bfc3890716185c6998a03113604c40aa86ab02fd0ff622d86648157055c11b827f05620bfc30b80aa80a3057c4768dad172a12dc1b1857510de31a41908af900422c146c4818900a206e46d040e5933603921f1c37910910ea62c48b9c86fb15d42f5435b836e25021a0c25314a50ca6119838b07122ee459e4319987e244a169c1b91a59061617d855905fd043e30b81b916462c3202fc3190fba043c0c283f700be2f0c6bb87de821f139c0c2405f830a139c18c87ad15ce01b40c283f71922033c169805f15261f7c3ee810f0a0216142cd8cd5131a268c20186d0821f16142258329021d0c660528185019b0fdc43a8686814b2b9c036818507ee139c18c8bc3019a029440d84910f6d0296573818507ee0c645e18c350e4e139c13b806d0b3602943b887b919a60d02052cae700da166c0c284e706321c9c1fb8bc3186a03342808a3709221b1c35f8761019e1a7444382d3149224f40528405080228ba1a0c0bf1ba9075e13b859b0d8a1b4c59b85b903ae1094394432990ee0df443c4319830a139c3c442d387ee10b4564890f01e203f211fc6110b21075e2c288d10a6a18ca0c2c0410ff606146be87fc830b010426c87e6816b12940448718808301041f881d6808302d42508041119a061205ac041119a0fc405a81d79afa1dec02040b59afa010457385b501b6075c0c280b519a635f402087570ee21fbc1f18ae705a60e94724803702c216d4347806d047e010c236839104ce06342ed40b58082075c0c283a50b6a35f406d8e49006e05843ab8ae70d1e0fc459481c506520e7c05a81df03b615f411f80430722107c1cf85b50b660b44512807b089603ac20486390d922672168c9511636375c134423f87e223242298b1283af10e40204185808216d46be80db0f1105ee2bb8c1c829f053c05780e6825300141c4845916a902d622c8d5280832b9c03683a50b6a05ec0208129016a18442c884c300860e4420f81d7030a1fac3b68ce70f0e007404182270762033c33d86770c8a1b140628b37014608fc3ed418583ae130c021841f072202d402086110b2204a40bd81850d8a19dc32a82d109da1d9c6cc89931ae10616021841f0309075e2618043083e0e44094817b0b6a2b9c347879f0f321d7c18c83e307fa0eb205ac17b122e04a4010804102f62b9c03680b50682010c6ec89ab1596020c1f18379010104a64ac804180821854458817b0b6a2b9c347806d0b96033c09480430722107c1d441858b6a2b9c0c2404182f60fc443a8041083e0d6a020ca6f0b6a2b9c1d2859700da1a3c02088ab073e0fc4718820d099505ee2da83a515ce1a3c03684c30086107c25583f110ea2d8c27c896f0b2e23cc0bd8c35133a1afc4438dd519a217cc0eb84d90ecd05ee2da83f110ea2b9c25583a509f225bc2cb859516c6130c021868f00da05ec29388f3083e0e944ce85070f26075c3b045078d7e221c362865511e6161c2ed82ab1ac513e61f8887516c612ac454825b0b29136e1f884d190ea1e22255c4c300860fc46be8bc309b635f44c985b515ce2ca410583f117862564347806d03ae1d743b384f310b9075e20f808303ae1f543ef850107c602020bdc4a115ae29c40bd8036841b0aac1068a9c834b16bc0d244878e2a) (ReplayFast.packedGroup 6 0x842738687073a1284423825706ca063c29041bf970a036e25581bf1afa029404d823f0f36036c3eb8d8b0ff908fe11f87830b6a036c6be83090ffa1fe427287e6847f35f411f40db9afa1f9c32980db0f050d961b2846a86e30fb472b424395f6044c4d940a5814a090c2738687014a0fdc1cc84a1038e23ac1cb88430b0225841b7cc6b0411090e05283f717861342052c0a5165a016c020878307e221d4121431180be1e6a121c041047f1f9c06dc4f30ff90296596823f014a016c02086530622090c69e8a2112b20082052c31100b60104329859100b601043eb8611014a036c3cd40a58b22090c4ac8611134202921a9c0cf0f9d0d3e036882a868f071c38084a50d1a31ac179c9cd04110b961ba84af198d0a6e2bb829b0646184a156c09710750aae2518b7a84bb12843a0422d948e0f6a10ec5a70bf2291c6a841ed92a209a20e6c601039a0f6c29f8a22839b180452a82e4834f0cd44b2419b84660704100412f8db21762061c6c3000900562c4801480870ab430e4015843a201400a87b30086202c28588070fd213d43c28e4717fa287c3e34031873e262200ac809033600543ec80431016003c0188219101204bc2c686b111561abc44386bb0c4a0734155859d013e0dc447785d7018613e4315861b0d12193c0d38450825f132c018c031025d073628387c680631f1c3fb81cd0062141a0e6c0150fb2010c4058225045900c62d0804310161fa42778030821b0e4c1f586a080631fdc01887b305e60434540876a821b00543ec88090fee087440280310f6615ac3c284290f3a010c40587c71516203413b87e907ce163471286c10d620d4c465807f085500c63f48043101613bc404819b101200543ec82ab0086202c10c87e90fee0bcc2ce81ed16f21f1c12e86b1118a22ac23c879d006204344e584fd09d213740e688051512201a14bc1e903ca057c1cc8ca4821b1fdc5bc810d069e00fc04c8b0a839b010c40584e90ad620140af878480631f1c021880b002a1f6415582190fd200c40e6425d8086202c2c684e909ba0f7c1f38805100e03c41c9876b039623dc1d541ed84ba07b43e3425d852e106c2ce8043101600543ec82ab04321fa43fb84e9100a00c42c683df07ce2c2c078808b0ed500c635880311156338421541ed8086202c00a87d903da1fa412e87f6852f1674021880b002a1f640f687e90fee1f1c0e6825d84ea09dc3ce8297038600e401e851d02c2097462f837511d90736021880b055608642dd86c509d215ac26e88c5100a1e1440381cd0b1908b6116879c8633044434242f3825e21c43f48043101613a426e84f5100a201c3c284a112e90bb62af847d0ac108c649085710e09073602184a107761e7406c81c3113102ae11e81c712b5005609780150c2e07342a982f1101a0bb420d80ab0462126a055c0150156203c29f83da815700540e682f1101a0bb420d859d0156185c021880b04620d1a178c5530aaa185c28988db112a110c0aa83010936068c09f838300090bb62ce80ab002a07342a9855509fa185c021880b0b6e1b14462858d07be08c424f84bf093a00b4546830103460012118c1cd002a010c405815502a214744418230839b07343f4429789d220120f5c61714820b520e6c617002a010c40584f509ba1e1440381b91106159c23087c683371614406410f8372237200ac0150b1220240cd81cd021e15b20e6c21d1009066e2c4880903360e2c5d887c683371624404819b039a201428e82830f8d07362c488090c2e07ac3c281b90ac9066e2c488090c2e157208fc6170632175445f88da808b183c44a86ff05fa05545b24015802a073408f819b008a04ba0cdc617025f16244044045808a159208fc11f0f8e032e15980ca823f010c4058389025d0116021880b008a047c097c4e31011047e0cd838906de0012022c04310160a5c08f8045101a1c3c2d587c6808b04bc14b88090b6a0bc40cd82f3054e00543ce880f16ea0bb40d9804506df0ad43e340458086202c26b88071c7e1ecc0028369008a1b4c49d88c51a02163405183df10e227aa022c0431016003c2ee844b093a126c1ef8b790b1a1fdc35886af111622ac427802f1a022d3c02242ed8086202c40484f10f090a5e14b819b10e10a5e0dc878505e20bb41798043101600543ce849d09360f7c14b841b101a04bc4078a7b0d6222ac4e584fd0ab90056021880b0b3e1e1400a836e825f0adc3e340158b3e162440486170806203c1d480150b3a02ac021880b0a6e0f2c2c582bf0b2e06c41ed8b3b05da0ba41788713093a126c0b883b908362b5c09745978b122024201880f0a6e165a15fc61707120e2c0028a03120a0afc0d88cae8b3f100c40785891012185c0dc850b100e14dc1e5858b146a15c42b28a951a65142e3f4804309ba202a201c589101202ac021880b0a161b4c462858d09961fdc2b58785048e1564201876a846308c4402450b8b12202430b80150b3a010c405850b0a4e218c15387c704fe15b42cdc1b9048e0bf2285c5891012010c40585970372142c3c245978b12202430b80431016159451a8a030fd22e4427a802102fe1e122c5c6030d522c842c585ea86fb180c2ba837d0d522c842c5c54100091626021880b09c713bc3f44015901a005440280431016138c404858595161f1a00ac60f002a1f1a148c0970e06))) (q (q (ReplayFast.packedGroup 6 0xd4a1abc357069514c65ab8d6f017214c231ac41908260d5c5214309839616b418446298b3e1c4422b87408c430e6c2074139826a04e41ee461989420c444d8816d0e8202e4429461584b20ee4221890c899b128429d816b035e13342b0849d096515e62d685670a92157c0d1826904d603d42bc89271c5910362d681c7081a09c2309c4e1047d184625183210965181e2508db08c0b0e4c53e45f9872a1c022f8c6e500690b960af88ed05ca12ea2f3c39b07551796155809080c3275c0308032867b0cf4207440d81fa1034251857c89ab135411f44ff8c1a3492230c22703e10c2607e827281a7087410583090442118415640c38b96070406185730b4e07fc06985e503fe20cc0ff8bad09fe17cc2cb44879c76121a27fc5970a02121e3c584f50fdd07fe0088541090e0cd40ff8b9e8187030c2f880110a821962166c25709fe06fa07cc5f71215030e2e581c101f2030c469801081f317c42f385f9059a004419a80f9099d17e625085f88bfb07fc1ee45f986f201cc3e84041894a070411b8d1d179201022f8c5cb0382030e2438b010be22db406145f58d6222ac49a8d5a8be7140412b45cb8b961e8c2f5c9310f29173e0b986ec8b83180c10e85c10b9e17ac3bc879909d213743cf87a10a6e2a7a2f5cb49043917765b085e1041d173e3d185cb96a208722e0c21d0b8217265a887a28b832cfc301821d0a7a0e242b281b91695085641b8259042a0ab2071c253060a0474071446f8d5611ba11cc5750ae602cc420823914fd010625080408b7f16a449041a782da069a0cfc74b033e0722236c46d0fba16ce26e87d48a7f21c401840bb872602ea1d8c391076112ae255894683eb15040fa40dd894a0372224c4590a7d0ffe1ff85b2882f0ffc224400987fe00221a5c3ff06950d361ff834c82070ffc0814015882e0052207c40f0029104e20980148b632bf400a40fd81fa0052079c0f3002910d621a801481df03bc00a40f581ea005207dc0fb002910362068014868b0d1400a445788ae0052229c453002910ce2198014886310c400a442f885e0052216c42d0029118e231801486870d0c00a439b873600521cac395002916a62d480148b5b16c400a459f894a0ccc5ab435d86ba270a098c247026107e658281f8837b014c0de440b8b42102a1b8c37119b9026e0c7809a8b3b185c528452d807614b22cbc923048516561f788f68b23182c42b458f860e2c922c4c3711a09161e719822c8b0b161c3774577999e08fa069c48701a503762bb88b88093037402445838b4623422c0c24d0b9115b64388c4a8ad70ae456340ab977202aa2acc2490ab1076625081d8840f18041034569894a30421d4c5ff075114a60e385288a97180c55e453f87262b3a298c2331725046e016811a8a2708d46d6450b8c022cba283c5a50a6113e61598e0489cf14dc56b44e588ba1a9a006c5f50019064e46d819289c7351c1a944db9a2e08fa26bcd15045913466878352899734841a944bf988e0d3a255cca9069d12761838c26891b160c130447d94020ab2236c20b0886299c3cb822b109a1d92235c88308c1104620880148833106400a44678f2e08bc3af8a670886082c1cf898910e226ec3ca446191aa15e4507436f8af205bc252836e8037006c555429780360a5a228c01b08d9110e00d8b96841f006c107442b8036173a0acc01b02b1006600d80188853006c3784403803638e20bcc01b02f1036600d80d883a3006c0e843fd803638421fbc01b0de50fc600d8d2887db006c6b343bb803633e21dcc01b19b50e7600d8cfa86e3006c61943118036316a184c01b10610b9e00d8c3a85a3006c62142c7803623ea110c01b0441098e00d826284cb006c13242ad80361e32130c01b0fc1097e00d825e84b7006c130425980361eea12bc01b1045090e00d8828847f006c3f8422d80361ffa10ec01b0f4907c600d877283bf006c40e41bf803620520c6c01b105d044e1cc809104b2071207cc3db073e1b742f840a5814a2e9a03cc01b177a1eec07c87e080e726cc49881c7058e16bc1398113037e082403981df157605b438f818d001200141c1838100f20f720efc931037e071c16385af04e608240f881df00ae2c040b941f1838e16bc38f86c30c69077e0e382c70412265c1fe41bf858e071c2d7827300e6090a0c7cbcd00e630b20c6c3db0be1036e1178776819f20cc0f8853f0009033622d823b03720af449b890503e228ca05ac53711aa15c451d40a594ae0d841568733176e2bd45c7409b8f821e543e88e2506a5017e116821c8037006c067405b80e60052020c5790169006e06688a90036136c02f801b014a2cb4314805b00820c42036cd49183d017e02f84a3064201b42a5872714f101b602f83210036077a02fc3ed0726036c64a83c3087e0e4c06d8c9506e200fc68180db192a3524052805f05ce229202fc39307da0f0c20d801b014a026c5c28a2700b6017c5738d7d1892119c0368c3516d2376a06dc3ed07262f6c00dc0a501b6139c1fb801b031e033445485950b1e096a00dc0db0036016c0c684fd06f212842b4418d814a026c573806d01b6006c273818d00b606fc4d1841b019a036c1fb80f10389033606680da837f112c05280db09ce0fdc0c7848d07260e744368acf075e1a1c35084a1050e0b420c7c1bf01b60fb41c98727014a) (ReplayFast.packedGroup 6 0x142c15e80cf120a03342e7427b8c2e0874194819b024605ca136c64516e5085e1c4861709fa14e42ae419782422a240928d728287011c27e861702862ee422e80050362002c2b38473018f031c1a9414387120e0c2ae40c7808e13f40e382b1018e16b413585ad0562071c30b8bb1071609cc07d84530736041c207812306860012087c617021d031e27e84ff008e2dcc0638073038e185c0a18a6b037215ac2a4414397620e2c27f80f5043a090c30b81f1055a089c083812310e2126c24a814307be0fac11f822d003a020c4424123836206842b1410797620e2c15881c70c2e2eac10482f915d20f3424d40c7808e0ac40e3826b008e13f407a821d03e2041c158861705fa08ec105830102a205540a180c70abe015c0e38997041209a40048c9a818f0ab427f82430562071c30b8217000a14e41bb838302e6125410483df047e028c00e80c707d61904116888b0c11041e2b8804709fa13fc5b980f5037206dc0b184b481eb0ac40e38617046609fc17a82ff03ca054455282690b5a01be004806e808f13f41a981070b5a03d4091870f048617cc023827f032e052621784330291065e13c82eb13fa12e2023c0f506a6041c2d681230e1e090c2f984fd008e10bc2198bb1029300fc0db8617149e159c0658cf6808f096410e810700b60d3c07a83530b5a048c38782430be61684023822d09fa0524153819704da07c439b86570d2a09e417581df0aae0e3c229841312a232e436742798b5a03ec22b839b082509b630b8157048209b400284570436126c1c58bb084db055c30b81b11a6e0fcc57442418712118c24d421b8b5a086a0cbc10700b60d3c12c8149055e0a9c10e80f506a616b4091870f048617cc30b804709fa09d413d87290c660da40cb815719d6001410dc0fb08ae09b42bd8412832f185c0cb80050ab2054412d82fe832f016c0d882fd04b613342bc414989fa0d4c07a8123020e16b438782430be604ac12c805b069e09e44c0412b843a185c12c820f042206e40f88a4f01961782091c0f5020e0d4c27e8b73059a10c427f40f584b203d4221810700b60ee41a785a106a6048c1218a8b0549048e10e837f04c103d6083835301ea10bc2198af5029200fa07ac4fd06a6041c0918b730b5a03d41c784530826103c09580fc81eb03d427e8353020e048c1218b7300b60ee41a78af5032e2a6c5ae81de832f0d5418f80fd0b5a0e6c00a40f589fa0d4c0838123048617cc5b981c30b5a052413880f501fa00fc1a2838b063e0d9a0a4c4fd06a6041c09182430be6016c5b981c30b5a05240b08196824710c433f410786a6011c11684fd020e090c091821b04ae09041a783110772277c1c8869284370d4c0838a8b048505260d582d882470d4c08382430b5613f414286bc820f13f42f9854b055a041c091815105d61612091c047045a0e4418783110b4a189c1ad810705ba141430d86490be6096402383530a960ab427e84b905d6048c0a482b50b6a190411f859f0742175c0f881790436007406380a30c2703dc0a045d7856a185c5aa83f309ca0e2c24c8881082d161630981de86b7152c1ad84b983be113e30982ac86b704142f981070c2e0d4c27e82eb02a2113c1ad803e889f041c2f9837909fa0bac0a8861715360e8413742798be6185c27e852700360bac2af855d024606dc1c586d9007e041439441078a960c3c188834f008e08b420f83790722169427e82610772085425c801b09ee2a6c18a844f0e52027c13c86c50dc219dc08383b2889f169436c840b089e1b5a25cc3b906220d3c1c884b88a970c3c1a785f306f2011c116839106a6096427e854b0036128422a84cd11fa087400285850ab209822a5c5f306f20c3c188834f008e08b420f835309fa152c2508455099a23f4002855907720e7403445598c2e06e40a888dd1281152e2f98379061e011c116839106a613f42a58617037223742a48bb119d61a1c0aa8e2a8a970c441a783b909731a4c4ee430f82ba17ca170ca0307162d520e2c0ef082102f610881f081530c3c55b404789fa19640548047017a071425089790c22367c4378091052e2bd41a941c5817a13f432c835303be08fc17283bc817b02a4023864f0486098410e80bd069e05764988352817b0dfc12c40478cb217cc121843d07d603c40e284fd015217cc1218bb5069e095c18883b913be1b4c12c82611276011c10e40a98cb213f405485f3048610f438782d50ae60c8c58140a98cb213f430b80a907d602f401d803d071610ec350849506ce03c41ca837b069902f61f584fd0cb202a405e84bb0322229c0ae40bd9536077c30b8259017a07c402c855905a612e410e820f02ae18141708b7900fa35a40ea82a7135a194205ec0bd07260f14484874515ca307c25940a987d602a2257c0cb06a502a632c83230c2e13f434280a9069e12bc37a854b10fe0012257c617036e06c45bc803f07b6055424c40a98152077c11f85d7095e0ef4343c61705a606e458680210a9206840c144af8bae0c8c30b84af0d0e06e45868e2d0a92068c515468783be0ef627082ac81530c8c190861709420bac0a88687087e2de41de8e2d0a4a06dc01183050152096a343c2eb02a2185c1d084988d0b1964191867b97620d4a332c52d000119665b982cd0c9f2a2c1a94645850a0d4a31fc1e503d2057c1314639838e)) (q (ReplayFast.packedGroup 6 0x33a092c257066a03d60ef804389b208fa013c00b04ae0b3402384fd004e010c11f8e4d1c8e03ae27982ac813f32fc04f40cf96820d4a021c00b008e0b3412b823f00860ab400584f304ad027e6e38202808708fc5fe84d903bd009e0a180468023057c11a8c548017011c27e800b004e010c1cf80f503760344116809f0bfe04e42b880eb0022033c05c8e4b07b903ae2ff838901d503464c483eb161623ac07883d516d60cdc1c48496813f010c1a7801b09fa011c0058027073e03d432782e7048606ec4c481f1031e077c13080d1013e195443b86cf065a325c11f84e1055a23b46cc821c813f141436286d3024a027c2ed85d906d20d4c09685ad082614a436782750d2203f446584a3126633a410e40d1869e090c282818f04c203443698535024906ee0ef844b08b6114c1a782e712ae1b4422881ab88b20fac58583bf01e223942fd41998b5a03f420941398bda28ec29e8010826f116430585d507d622ec47280ef92d204741f5860b07b228e43328ae480870e7c005804316e606ac07784a1007a13f402381af004e04dc54d858f11d504de27e80470016010c5b981ab094206bc0cc813706a504d62d880f707fd03be1cf84fd008e002c0218b73094206ac0d78055033206ec29b8a9b13de009c09a8bfd02c6275c09b83ff08ae10440778aad0b6104de162813904d104d602a89ef098a0c1c080857d026e0b1409a8268826f0ffc22b841101de27ec09b820883af02e422e830b07ba163c24c41bb894206bc02988d50376157c2b0838b091e2a6c18588ea835f220c46a8a75000a0e245548560826b04d410441ab808613f45448b728333010c5b984fd1512010c5b98047004e002c27e81ab0332128447e825d08ba2a6c05c81af064a0c2c45741af85420c7c1f8868c835712842b98575153623f412e80b908ba23ac1ee858f054220d41f881db040506664bc8a890322229c31d410787d60efc4758005110609740b78ab30ad218b456a819f140d010e01384fd0c161754021828d06a5010e27e80270c161754021838b175e0d4a021c4fd0c16159c27e800b0c16009c2ea83a3008e010c0d7800502da21c405c849b17be052c50581c7053d010e27e800b0c163722013c64f004e0e24005804709fa2dcc02180570a72128471f8561031606ea021c02700ae0154023856d0016009c08381df05ce0d3c12185050b420da4130822d024a0344005802706d2041c1a7841b05ce006c1a98b73008e04840cc8243069e09841ce8429008601a20ccc2870819065e11b8af6824b1b1436985f0820f009c1c484fd0bfe03ae29e855c804f13f4013847508e603ac5bc88710356159a075c02708e611d4225841b008e13f4116845308b621c422e8391069e041c48981ab0ac6220c17380ea820f13f45f6834f008e2dcc121825d03be255c1a9866f0da103ae2d2856f0d06102420380eb09ee178c1538353038e16ac1394027804e03d63278b72818f1294199839f0625009e327802680cf0a3c1a94027808e03d4116841b0016098427e818f0486041c0908125000a097406381df069e0b9c1a981c707e2065c05981f1033208041cf8027065a0f541ef823f00ce087411a83bc80cf019c0eb40278a0a1b3c1c88691004e11343374199834206645e284890ac1065e10481a103320e7c1eb84850906158a092c4fd008e002c07a81070242106c02980b9024a065c20b8361042e17fc008872b0965085e0ef8243069e0d4c0e383f10412080c10b86cd0d8a21dc367832d173d085e1ce823502e5049602380b901ea002c0928197829604540a0814387e20d4a092c4a1020e04840928416820f106c01e8039124a105c4c481f1007a090c116826106a6071c1f885ad04d609d457a86cd043a252436240f5808e13f421e843f08762de45b98a81124a0fac1eb811f11d610dc3a0833711ca0aac1e2816100d5031e00886668017011c27e814301ea08b4063843d16f22dcc0db81070016065c21f843b0e9210f449283eb07ae047c4758ae505d62afa0cbc0f5045a031c5bc81430c2e13f41c48ae30702047e21d843f087a24944674107832e011a063c0f5045a050c30b8adb018d03d60a18617008e041c07a811f09360e245dc82ff047a031a08fc0f502ae031a07ac1070286185c02380f5001a10c448985a5072206dc10b815102ae122c0f8811f11060b9c0cb82fd041608cc5ad821c842f03d448981b7008e041c30b8197060103d608383a50286185c02384fd16e603d410b82eb1772054467282ff0466054430b8711123a2f2c25d40f596e6041c0a18617008e13f415280f50ace152424583fa81eb0b9c1d281b9036e008c090897b03e205e4136821d046603d41ff839f00c109b61c88243031e140a0cbc2b106a504862178433007d041e0a1804709fa041c2208b73032e048413682a50c2e0abc13d81cf05b200fc1b0816309750b6622081210c2e00f40db8191124a159c52784bb09063052136c0310476043c0108a45007d065e2208b7309fa12840cb4107808e0e940a1861709fa09b408384a10e820aec0a880b91c8e126c44f871107162f2c57941078286185c02384fd054a0abc0838031047606e401081870a910abe15c82e90a91041e023861709fa041c2ae855f071206c417b847b0009041e02382af0342041c1a942af808e1cfc06342a58c2e) (ReplayFast.packedGroup 6 0x4545843d0eb21e545458a310002182c022807d012a236c50d827513ea074c328855f110e149c2c44133887a02ec1c983f9134a100a05fc453072a18bc20740bb817e182c21e8001072625a41f5852d0b2202ec28685d5023a229c0998b6f156a0e2438d40bb87260fac21e83bf0c1602ec31640bf862200040fc83b9069e25a40f08ab10b46100c114821d03e2096413080bf04f508a613a822906a507e6000843d08060e4c4b483eb077e0c8c0fc8287023a170c5728c1f1a610a1e21e840307260fac1df800112d2008412f82870ba6278c3458b6b1702125c1ec887108b21c6c24387531b050a1e21e840307d603c44b4808f116509ee1f583931baa0dc4224844b0e9908a621e83eb01e216ac4dc41e1872a16a421e896908a62ac4209400184f600042228ba704f60004114827b0516000422281e105a109ee21e827a818f031c1a5805506f61c2a13dc92b04f6100a05dc30701750786000828b0732145c191829b03c20f1a140c3d713d20f5213dc67112d1040e1cc803b0382040a136c763045e1f02114c60b07d614b2081c3c3078e0c741228c6b076e040c03d421b9c7a1f0210ac2151072098210bc15707f22fba00bc5a7002d084e6e98c70841f0d4c48985150c162dc2095c18107e22612092c5a90b9a17440ca840f082621646b0411b8b26271a071c41f11ae0ec205ec41f0df5015e0dc81570a8a185c2f08b590b3a220c4af845d01c5011602b835300ae02f42218045025502f602b8045017a083c22181250c8a046a108c5af096d049609282110b5e12dc221421180ae0d4a092c057048608fc12b8045017a083c108841b0032136420181df0426135c20f804500ae0d4c229812484270fe41cc83c30c0e02543504125894204941cd840f18b212ca108c057048612fc05e8311047e095c26c81df0332187a101c3f310e206120ccc44b07e606161cf88c08273220c1da800480af015c13a820f017a110c10585450405046e3078d2d0baa06cc4894057841e04e410985cb0886011402b852716b22962034c87108d1015e02b81390426003c02280bd041e110c1058e0b07f2055c308811b0732022c3d38069078500562098a87002904961ca8611033101a62e587a916f206cc20d8b7900d21e54153828105f5046e307843d07f222ec19182d480af080c10780bd0886082c0dc8bb309ae04e4109820f0b961ea402280bd0886177430b8157054e04940c787a700ae18dc2dd841b0482061202bc6bf110e36944ff40458886083c05e8057041601141f981b9176600b430b827b02ae033c574852281bb0fbc06e88fd1bad033e0dc88db0c1a09b205ec13916c202f410e40578886083c02283f302ae146c307827b0a3e0d7c0674045888604e402b80450426172c08d8a59030a1774221418581961e5208dc11b09b6011409c82130416110c5b082a70f2a084428e815305060612108c04509de391208dc20f0272011410985cb0a8e2d84221820b0406172c3d484fd037214343d389ff0da222ac2dc827517650116022821d00ae110c10781390422147410581f1095e054c0dc82fb05060d4a022c0450486046c0c78257062212fc09c821d042207c402b84fd041e110c1058157042e00140d682290da2086c46f82fa84370d4c08d8045097e13f4121802d0416110c10e818f027208440f8815700ae085c002820f035a08a436882570622086c5d84229915616e41a9827505660bea10bc11b008a12fc27e8243042e09d451486bf110e06540168139043a08440f8844302ae095c1888521043725ac1af8228842f110c107813900ae087410881f1023612fc1888257008a090c257815709fa082c6ab8217007e373c1af8363050e1b44455835304362d9c302822c850f25ac114c44b0519085e6d0804580ae01142578442808b110c28b820f0416011208dc4430236143410b411b8886015c1f6820f0416046c0dc850f0c02389a08dc44300ae0fb409c821d042207c4107820b0235050e2a18d828237055c3018303023606b41ed849b06be0e3202bc139041e110c11480570b96084c10881f1042e117c0ab860304f60a1c0a185ee850f117c1bb8dcf093509ee0d981951a59085e45982990855015e02b82290407080c7224057845209ec02b804383be010c12b4057897e08a439e88b30486110c09c821d042207c40ab82570622015c02a84fd041e082c150803d0366065410b82fb1bb60b6c20d828705570fe4152c39913490a1e20d8139043a08440f88311097e135c143841f073606ec0cc42a19166090c11484430272087410881f102ae095c18884bf007e373c1c383630c0a135c143828d87e6125a143c44b08c6107c30f427b888608a4107820b007600e413d8520850b0cd4056427b80ae01543878893008909b614c8340845304e41078443041606e4114821d042216740f84229841e110c0dc820b0b3a2d8210bc2a70cf60bea0a1c2b706a504e612c820f0286085c3dc844303722d841058bb3021e04e210bc259040713bc26d41eb8d42025431d41db85020a0c35041bb87e60e5a0a1c4db1c12096209ccbb10f55049630b889505320a1446d84410716318c5f689e103d5038e0dc8b5507e60e2c1eb849901c6225449240cf8c1e244c24f4047839e08a423e40279c7e374c723400b808e002c16685f30486009c0928459192e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c274879883470a0c109418f88f21f0209bc001000e1f6c1f1881680cf185c0dc823b00be11aa032c0010f4e1ea4040879a800f063c000c00100ce183c14780650c9e019c000860f051e001c4a6406780ce001c48b406780ce193a092c0cb000a054417f4067800e19aa032c06506a5009e276823e802f168c00b400780ce001c09b8027000218342868b0d04aa049209bc0010c1a0a54123859b11360bbc46388db0aea04dc2ea4027804e019c710864e824b00040dc860d05e2152450481a30716225467b82d480bf054415d830280af0e4427481f2804f019c000860d00ae10f41f58393004e28241c582d480af00046a280671a6a00040eb805f00ae033e27487f480af075c0338057000206e40f7860d041e049202bc001019e094c02b421381960c02107c0450b460e44274879903e7105457541ef8476130449441d78002019c107860d14c20d4a033c0650002183c033840282a7077c26a81be812709240a9809301d104ae6a18802820f2ee404f40a98b1a1ac44658d430ff9012e1cd840f0826012c63e406580ca0f7c20180a90002183c14784ca8153000438785730c1e10f405440f99a2611f2077c7fd07c21fba032c00108060194307828f17a1019600084030e1e15d40328a6b090d019600084030e1e16a42cc860f051e019400780f9039e01142c680ef0d6103e620180010c1e0a3c3ca8403090e07cc00040a984a21a844598d3880cb10f4000860f07260fac1df80650646094445982d4810b11241f583930e99019621e80010c1e21f416840079516001a00bc3910b89000605485f700020a3c0034001815203e409580a90bee169c00083df03ad0006054805b01f2169400580170b9609640228001045a0e440df826100ca077c1dd84510d4618c432f86730d3a021408385070c360aa40f7406581f202a4032835283af116c1cf828081f33884054800700cb169c2fb806501f104ae5ee8352816f08d40af80b70e963152037c1c1046a23fa00bc0a90a3202a42d389210bee0a7400380170bee169c02d828b038617444898b9b12da3434165806e815302a410a4119838e04aa05dc8cb074e189a054c0bb043202a408c8a8b1c4504662868ab5094206bc08c860b0a1a128454d85df0ae60f7c47541198c1614342508a9b0bbe16a40008a8b04262ad42ba81e10f8a0e4418a81af0b1a1ac444583ad083617541438191053e04640eb4225839208dc11c408587221084042421981762a2c70e41e1841607845338bc9015e11aa054c0a9042b08a41a940a984521f4c05d80a9051a08a45188c8f0622000410a87b10f6e0e4453442158176086410a80a9051a08a45188c8f000208943e2898f0a5e2432112cc8f062209ea10cc0a904321ed426987b6843302a4114800104320114112421981762484118821909190a36305812588620e6c2298124846302a41148001044b08942c3898f0f8508965188224815308a464783110176182c00080a90a1a08542508a9b1496177c2b982310b1a1abc42887aa84630f7c0bc884300d212746d740a9815200041188339051a28c437c824a851b0114598424b8ff213a43f342318152000449085710ae612343d5821904621ac451880ef8df21f12054c60b0b5216fc218839b08a603bc20982870152092c1ea4287940e23a213dc5a30d621abc44386f918dd092e1ee83f312a108c62c683df11fa05e4335897500d108a654580ba842b01141188214844b1abc4438cb70b11084e11884908403168449c41f981f6115c20941e384320ce2018c4530061074e3fd87a110aa1dba0c1c1c717420b0c29f418199461f020b3c349082104de09b81e282b70e6c22983d4826f056c489410787220c6c20e40bb81761f341a9810189de1f0a05dc5ab017608fc1a782570e7a1684201810109b2077c50e81c70c29040611f85ab0386136450e81de81df114c2188620817703bc6078403017603bc2d585a10a562e1c27784a10f321f541cf870102660fd43d740bb800202ec20140ef8b56000441387ef0ffa16841f080ef0f4604cc2c686af110e213c2018b87073e28740e981cb11220dc41998a1881df000471b80bb851e0a2c2d58487170e16040af83191a19022e1cd870080cb253c2a082c8804f236c21e869f077e045c383849f060e154c48f400d8e020d1c25282c3058a31ac5f383dc8003000421e80bb004e003459a8bdd114619b4503803f0a3e04741cc83c7064212b40808622804f02ec21e80270c160e4c4b483eb11d6022c0328b6b0a1a097409b849880cb02ec0138a8b011601941a9408b87d60e4c2c88571087a0efc4b48a8b0c1621040c08095060e0cdc46d810714350196000843d07d60e4c1df8027017623ac4b4860b0c5a2dac010830700d6127c2b680ef0072286c0b3855b0cd605a40c14027817610f41c9896907d60efc0138841060e022a013c969087a0fac1c983bf017623ac0008b6b00ca03c44f18101092e21c422c8027066e17ea013c4a102de009c132820504020f4c1094065800202ec4b483eb072623ac5b5806505a10786236822f1a8101964b4843d07d60e4c1df88eb038e01944f1830d1656125c01d887115ca2dbc161824b094d074e25087008267089423640bb8176169c2fb839307d6116c14040bb82662a2c1a980bb0726074c3fa84e9125e20620e9c1330176) (ReplayFast.packedGroup 6 0x1e0d1804b08a60e6c00381d70fba1fec13b87ed131e231401287b71312074a003c007014f13740c740078736114c0d1804b142a029c26e858d0faa05e413b89890aee001c36840a78736114c35886b70d5e231405388ab0d2a221c4c4802f02f216cc14d8479084e02fc4ab40cf81fa1062053c6bb0c4a1abc44386b70d2a0804067827704aa029c30e40cf8d5e221c10086b1115600bc35b8695019e31420d1c2df004e052458b82df004e01ac0a4c10f03462ec4219851d02910b7e711835284830dac30e406b89be13743c0404b80d610b4013839508a6034421683eb01e2114c585839513923254512804a834706e40878617176215e428e81550482068a16cc5ad06a50b5615b86d90c6611344da428b8e5218ac2118994841b2d1c40141458106137c3ae412d8ff6046626f8782819f01dc05fc12d0d9d01b60368e2c80b30e4c1f78059121236e2013c13902ba02fc09c800d06220b9c01380cf06a5009e05f831105ce04e40df8067004d02fe09c815d017d03362ff80cc817f046409c821d001a02fc0a28243069e098412c83b90212002c1458013071e22ac1f5820c828b04e405f8353019e003205fc139037e185c01380bf06a5046609c8152819f071c1c983eb0892046447583f1013e00141b7897504c902fe006844901960fac1c98067028a0e5c06780bf07ae10ec21f832715ca0f12067c1b910e224541c5847e817f126424a815502a20e2c5d880ce817702fc15880bb065e32aa168c26915622c2a09ac39d04c20874005865b002502ee0e389cf0ad6371a003c007017502f600380bc8003000409a42cd800e22f2165c00107fd0b2600084168137000404d420d800e0832161c0070e6105660008158856f001c4df42af800e1c92154c00111190a8e000863c813b000404e42a1800212aa14fc0011c4d0a7600385088537001c71242998002377214ac0011b4100be003802e851f00045df4267800e099a146c001160d0a2e003856e850f00043de42438002090a140c0010fc50866000877483f3000440041f3800220920ebc001103d0756000882c831f00043f9416780020a8a0adc00709f5051e000878e819f08641348951144901ae216861707d6033c2298499092a2b6c0aa838911ca0cdc03583c0828b185c0a240bf87d6071c2b580be828b0b4c10b8bb0827300a471040cf87d6056a014c0cf005204e41fe8812827324c43e440cf880600a427489310f8500a61fe8028817f21c443c405d819e2062014c02900ba02fc0008007102e30dc3f58c1b07be0f9c05a876c817f00a405f41378b1a23140c740bf801a386c21685ad07d602fa097c5ad03f1037607e8014818300042cb405d8cd600a4201800d085a0e54033861708a611241f58397041e230424a89510716059a014c1d70cd600a440c805d0002001c40b8c370fb600341c983eb0fd60de409b86c111560f9c106876d09821ed202ec66b0052204c40c81d70002019c3da8817001a0de41c983eb072e1fac02e858d07ce1db410b85e111820c9c09f80dc80bb00040038817001e1ac435788ab110e213c45e85b7137e108c6e8844d0a6500a6067805d0502163427481f30cd605dc0eb800d074a1f541bc8007001e212435f88870b0609dc36286550d96189413d86470c9a051416f8029028e03040ea405d850207cc33581d70b1a13a4201800707be00340dc861706f2112402e86bf0b721f0c13a80cb0602054409c405d800e00341c980670f5e221c42f884f137e04bc36288ab0caa2a7415385e10f861d9c03f833f0c2e06e44308527146a0ed45d8805c825f213c443812e850307cc0eb86b1050222ac1bc8a130d590a060f981d70cd61ac445586af109e221c2748403025f001c45e800f00ce0de42db84230f5e186c31589bf0d02113409741458c9a19f431582df028a0fa213dc00f081509e60008bf284d705540d1400d801a100a12ac00705c5049e1058045024e011a128c007154d08ee0008c12847300043e8885b0f79015e30b8056843309ac678892d12e5003610c81bf001a13540ef41f7816607dc29f422984ea049210cc00d1c41015e0ab8b770a7d003602b815d000e000402b822d043a090c00683f304520c44056889700160862118c1bf004f009c15642298002001c1f98243098202cc1568023041e25ec20f8b8b04c1015e1258001000e003c006805707be0f843f98379015a225c10cc0bd041d015e0eb8057001e00341f981ef0b1a1ac45a380b483df00040f78816841f114c1cd83d6816b114c1cd88c080af04cc0228067008d0036006893106a6003449887c5000e016c2ff89310b96083c05a80450432015c3b64219800e1f2a107ce1f0f91038e00087d0801b05e4107822d043a07c4041800b001a011418881bf047e0744071838f0722114c1a982190836223c54742198b5a0856207841304f21bac07e40e3800e2b72006c20f03e208b40bc821d0106001c000824301c60d4c229839b0019083e107804503ae08540bc800110021fe4275878307ee09dc3e286530fad08560eb820f008a08543b687b507ca16346d386b0842b075c1078179008a29b4109420f82f2075c12580070002083c40b876d06f208ac04186c101c630dc3e4845307360ac42d68346841f083c109c4e90ecd083e1158a6c83e700040f7c4e90fe500362d6800c83af)) (q (ReplayFast.packedGroup 6 0x1c013815c8057242c51685e8804f001c2ff81a508b6021c02d802700ee14dc25084e711fa20cc2f486ab0276139444e802a80ef001c2ff8076810f001c30081a506a6021c0038027079602fa043c0070c0201de0d28e2280e3073422d890502f213940944059840e08f40ab847707b5001e0138007001e0c441738243043a097402c839d00da01c411680d1083e07c40418c9e80db01dc1a94059800e0b9c013831104ba1174007861902a20aec38880f106a5012616a828a8077107c576402580ce185c0ab823d16ee009402a82bb015e017c17f80df036e04740558166804b220c0028a7107120cc42ae8d1d0a3a021c06f4007804e0164003806d00e2023c22e80d101ae00ec3888265039601943318025077201241214025804e0164003806d00e2023c068803b01ae099422e871103960194331817900a612842c686b10d5e231444380a10a9a0092050c20d03a9009661182a3168e0092032c2c50dc500ee06b802700b2001c0368071011e034407f803b0772090c10e8049869e09840f88721045900ee0138059000e01b4038808f01a2117401080d701fe097c0bc858d0d621abc46288ab1196221c01d84fd0a3a143c0a580490a4e155405081890962031a024c0ed0b1a1abc42786b1119623141cf8bf703962c6c03d814100fa047415382a100ca012424689f902120a1a01dc0ff073e00ec29380a1066624641ee895104d20aa413a86370f36009440140a1873e072c58d80f700f601f40508117054230940a040ff858a391a01dcbf7039603dc1cf8b1b00f6028401d83251535035e0138059000e01b4038808f01a200ac1a9408f804e292c2508883000a35bc5fb8975033a009c250808f0a1e0c9453c408f804e01d62b0849d153501c61c983eb072e01c422e8b1b07ad01c61f583971496128444180051bae01c450e82cb00ea035c28e8511011e18ea06bc4a1033a25d42648bc5151215840b1819109120b4203aca4b00e228742508005033a220c1c98adf05da1652038c88307d60e5c1c984a100e201d431d8b0b07ae11cc0c5406d804e016452580070c2e01b405f805302a2117406880d7045a07c40bc8243043a107c04183530a9e032c2ac86770e221b14078800b04b608a42de40d7800e016401380bf08ba0544029806d0c2e292c06b80cb0ab20454388834d01e2096c092827505062ec41c5826f01fe14742a840ff82f203fc08fc18f09ea051a07fcc870d9903c605c861281af009c03680e30996163407f87c481a3014c10140bf80da185c52584a1000a35bc6d78975093a29e2036c617149612844bc839300da220c002825d1bae13240d88975178a2b7c12d829e80db0fac1c986170942054422e849907ae2de4068813b1ad101660038059048608741a7806d04c20e74009c1df0486002c00d80130d8e1afc34e888702b6255c2008696813719744da406d80b2077c10e82df000e009c036822d013607c40bc8083014f090c33c854e813708fc09783bc80db009c16f8617023e0fac1c981db028a185c5858901000a032c0d880d705a1016605f804b00b22c5c035805981e2001c013806d03ae1f743f68059025a1dbc04d83e719a21634462810880b3075c01380590ff633bc330406d81e20b7c00380a700da05ec0bc858d0d622d1c50a417b804e026c2d984dd02ab0dfc3d7414989ba1d9a04dc3eb013610ec21f8e2d086e05ea036c0270306016450a83910cc20f843ea86e70f5d01661f983931392016421d843f064201b2096c1d70ff61f743b7841f07ca0a6a012c7d7004a1ec2078c04b05be001c07882b5028a045408c8179004e15642c686b1168e04b208ac45d02a2185c1f980b116aa12640a0838b022a0b220a2c45d02a2185c1f58bef09320f444a040f181e2046605381d681e30b7c003802701e205540bc858d0d62222c08c876f0c121fea08cc179004e05242c686b1111604640a2854e82ab185c0ab81290362237469b41498ca604bc0bc83c881e3185c013811f07260fac0ed8617120203c4562800501960cdc0d880d704d62dba08cc6530231047e5bc81b7087e14743088567149e11cc19b811e81a310fc435409b872606ac068402b81c61f143b1841f07ca026a003c027000e01dc1a98027000e01dc015413782d63712097c617021e2ec416940778b5a1284229839b11fa01dc314812f01f618d2097c46f061101de03b84a111fa0e6c22985ad12ea001407d812f083210cc0908c590a3a36ca03bc39b0b5a10b41f58e03077d00ae3e9879501c6001c01384a100ee114c0158149191e04dc1ef8179072e083c4bc842d12a2290c2084149894201dc1cd825d11d60f7c1f5858d0f8a1ac446587c11b321d8a03bc39b07e601da015c0e3004e12840a481550056383a0aac39b07be05e403bc843112e083a015c02708a605243e284a107360b7445588cb00ee00bc26587c30056163432586af0d72221c427864304a2074c3d582b7055e0a9c0aa84f50ef9055630b810f037238b42f08155127e1d3a0e9c06713121df44838762829310b41f58b0b072e32541074007800e090c0a4839d04c20d3c10e82df0b5a114c1cd800b0036004c0d186c70cd21b4434e8255136a09040ad4149800e077c16f80270292113a0d1c8ab0d3226540ad841b0679001e00380bf904213743fa4007800e012e3d084dd0f31) (ReplayFast.packedGroup 6 0xe6c0e082330652126c0a8888300fe027c59e8343070901fe60285fc80ef001c0e4874b0d560224632406b926a2652034c0070942367a02fc58d0d62222c1d687c48093048422b81c4808f001c0e08537095208cc46c872d0ae2124c09e8a730655011600384a1149614c201ec00707d622741c983af0d4200f41b98d5b0836093c0ac404387220c5a01dcb95000d00e62bf80068067001c0dc824702ae178426185448063002413e402d80d62c5a014c00701aa07041198d4f073e10dc165857c804f001c06a8453046600c41948d4f0e7600cc0b08121117e1d244fd83450821007e4e98006803b185c1c983eb11d600745dc82b908b2311200ec007065208cc1c983eb075e066c59e803d06ca296c0918870801b001c11a83eb072623ac0e0856b0db621c4002843b020621e419780908013073c003c009001a001c10e8261003a01141108046803b001c12180090269001e00e80070b91007600e801e804b12841cd85ad0af9007600e8009026604e40068007004e009427784870fea1f9c0a1805b0076080c3b34027803a002409980070ffa00b4413803900b5007600481330272007413b800d0726009c0148043009200946074049804e00a40128393001204cc09c801d04ee003400388270087246c0fa83210ea20d5c5504025804a007401684ef02a900b6012801d000e0dfc3dc4029801204cc09c800d000e00a2013c101004d00960048133027200340038025090e13bc71f8bfd1c8e28343e14025801204cc09c800d000e121c71f8bfd1c8e28343e6401d8012001c3ef84ef0fa9003601280428013017c00e80450012003403b829300590036004801d008a017c105800d08922ee431c809e805b00b4156402f857a0db200ec01d001208441a9401d801208741218007069e00bc18882e700d20a4c03b82ad03e2012403f822d010617cc39e894b04ea00740bc8080803b0ac40e381f104860e6c22985ad047e05e40d18c07003a190407d80c501460bca03fc2b1038e01dc1f583930892021447581db000a05bc10482d108760d2c1348751193501a601782e70622001c004835310b6245a017c009005e0ab4003825709e608fa017c00900fe001c12185f3005e012e05e822c805f00241a7800700be01a403f8049048617cc017844b0e7a216c1f583930892012c0ed83d7019607b2017c00700121cf412b82430c3e026c20d822d05560fac1c9844903b600ba03fc05f00d20024003804904ae08fc03f80ea8117068c3684085885a0fac152808480ff114c1cd85ad0942216c03f805518e6305c067407f873616b42508d8d066603f431a4069800e100a02fc0090087001c021404b817609641c983eb03b6012c1538980809300241a94029873216b414c83ab0ea2072a004c025001217041be8127004a00242c585af01c600a400480250b1616bc2b986030b82016c003804902ae0fcc47340498f8a00ec3b14029804a0024003858b0ae6180c22d83eb08920f545f4800510ce3552013c0070f990026004801f800e07cc277818e801300241058045004e009414981f702da00341f58449072623ac5dc8005048a06b41998ba310f22e9439c848105f900260048b5100be0024024801f181e009401484a1000e2f8c277876700761f9c1f5844907260e5c3e181db019631fc384850100d2106c19d89a280d30094224802f81960b4200fc00916a20094024808502f2163435888cb00be002400f877702561efa00fc007090e05e42c686b111561ae432186af110e232c00782dd02ee13bc3b387e7082a01fc017829d0c92007c12880c8809301240048c0f000e00940148069090e0fcc0dd81010ca6276435f88870406360c293839f1a9222844be406987e60094014800708920e4c0f58069090e06a4129816b0b8d01261f980b50049002602f80070f461ee4413808b00121dc43f783e70b1a1ac435788ab110e213c166800f00910026003805f0f72022c0128029011e1f340048094807303bc330400987e6055c224839303d6076c01180cb00d200e402982690012326c488408f87e6001c3dc808b004a00a41298285011e025607786610ff9023e1f98157072607ac03484f90f99022e00387a3004a1fbc0438771010a0f9c054408788a60e6c1f988c0810b114c003842d010a2c2a03bc293179d017e01280290526001c24340598b5a12842fc404b87d60e4c0ab82531aae07aa01dc391007500be14e802f0c3500960038b86802716b40454007800e011400984bd004a012c10e826101a608841118883055a0b1c0f88a5f058a0d4a025c007004a01140098133164e0782012c013000e0114033847d004a00b668984610439009600380450026019c30b820b004a055c0068b7707f2085c01180e9029e02544418005007e0e240db8ae3093e00b45d9404784460ab426081f0804f011c0fe80f88027001c02280130bd601cc013813306a5009e00985eb000e0114066805908fa011c230401385ce001c0228027048608741a7804b04c20e741118013006207c2025c21d000e0114105861700ae07c411382ad0372017c025810f010e00840bc822d030e29140418871000a00fc0538389024222fa025c21d000e082c022805703e2089c03b82ac804f012c003820b004e011402b822b02921dba043cad30ad901de00680bb09c5009e0998466800f))) (q (q (ReplayFast.packedGroup 6 0x27e5d68006813b2bd4003409985ea001a04bcd0d000d024e4768006811f27f4003408993ae001a03fc9c7000d01de44d800680cf08cc003405f8132001a02ec1c1000d014e0ee8006808f07a4003404183ca001a01dc1c3000d00e61448006806709fc003402f82be001a013c247000d00461248006801b001c00481c3002200bc011800d005a009c01980070942070c01788fd07e6167c101839f17f21da4044853b033a038428e80748067001c01384a11b3e070c04b897915ea0a5a013c0070942070c11b81971206143c01381ae805f001c126815f01ca00ea008c0110cd5009e1628464802307bc017805d000e00240e18703001a003c35a8e210022092c033841f07920f7c1f087af06f2009c577402f810e3882015c02f0b190046003824d0012070c710886502da01044cf400d800e00240e1827f002239040068486802322b4006c0070012092413f81570c2e33ac17f82b502510026003800900220034015840500f238740af8c4d051e02dc2f28006805700240068033002200ac01c883880670034049402b915a0024006802b107200442ff8b88805700240478067001b001c0088009001a00ac52e82bd108a180c1d4804702e606843a1402b8012003401584d0805f1ac445582c2801b0034029800700660044017805f0012082c0af80e5000e057c5c3883d096a00dc434809d06c607d4501803f1ade06cc16089c480bf100c019c033002100be03b800d800e0044004820b03822364015800d0e3a001c00881c1005e0ea40c6400d8022003402d402b800e2df4008c01100fe017a008c00700fe0044004809f00f200ac0378b868057001c004807f013e01e4008802b192208bc6ec409f80fe024e049808f9546001a03fc94d013e014c00380a1011e0fcc05184a100fd028e00884028143027c03bc07700a5027e003808f002201bc456408f80222f4203bc291000d019e0f186b4804f112c0c240118012009c008821a80af11c400340118012009c26880070022002410580510372015c30b802102fe04dc0c485650ace21c4441828d0326274202bc0270012082c0314027800e009c0e080110012082c02a840514ee067c16b8a05073e02cc457807680ab001c015cbad17be00ac16b895e804f0044004820b003b001c0e08057003a019c013805508b209741cf8165011d009e00381c1020d004601380110127086c0044011804e004402fc18100110046003805f0382009c004820b1546024c01d8011094610dc0b4824511ea0b5c59c4093800e00240138aa300d6134c3b6822f0fb5024606d87e480d71dbc11787dc80bf009c00381c1001209b4014c0a5000d009e07180070c2e0024105800f00be009c52e879107e6055c01180e7016204a40d88305060609d450182a706ba2ba2013c05f004e00a454b4027803a009c54b4063800e0fcc0ab85e10a8a018c09f82db14060e2c4f38ae880c7001c170854480bf001c06a8e2080a700243b1821f0f55002600480e28093001c12388fe808f0df40178052807b001c22a804f014100ae003816d17be15a463540099c3a388c024805b001200ac2fa80908057001c0048e1d1c46027c01580090092011c70e89950836001c5d3803c8057314c004c0071c46012402d8e1d094214dc2738a710012017c01b85ff0056057c03586c5118a16341ef8179044a2754419405f800e388c70e806912f200fc04c863a8013002400384fd018611542ff84388093018c0498e1d1c46012416580a30b1a1ac4455806b000e388c70e809300920b2c05184fd08aa2a6c18a893500be0e3c60483aa8147001c25083df073e2b6442140499c3a024c71180491299007e54d8c59003d01260038069094211544e3815f0a3a3164434804911062fda00fc06902422a2454d839b0942007c0d784570092104401f831f0001024e0238e1d1c46024c24380a1800e01bc22a89c703ce0a541b18321007e21bc08d81950c7d024e0038093008e3874711806912f200fc16580990142028c36288c50b1a03641c98a628147001c5088b7904ea0e644eb83c7088e0a5a050c0071c46387404982cb09fa028204fc6c5118a163424381e701b1024e0318007072a388c70e84a100d225e401f8099086a0f1c190800710de03cc03d8a43107e1042048c0070942163424383df02f201fe056815f006d011e023806382021f32029c0070c060242023ce1d1c4601440118053008e2fac031807f09fa1474049858d0d6222ac5b380838fce13d43c1407f9c4638740238063059601fa031c0690242018a021c4fd0085014e0038e231c3a01a42508979013e00fc04c8399008e0b2c5bc83c7064221bc2be4047800e0144250860109ce011c029407f85d60154003805109420e7c56c853080c701fc02884a108a6167c0418063082203cc28e4063894212cc034861705d6115c0a8804904de00fa028c00709421154028815f00c62d0c28e405382e2014c15f8dae814318444378a1c8127001c1ef809301b1027e003897900d200fc04c839903b2128421a83c707860c8443780f300f623f41e78530813714dc0ff8832812b001c2c5857107960ea429b845b10662414002833513aa133a048c233057a21140de8a3e811f001c11981c1040a227c1ee82bb12c1021613d828a8107185c2cf8a4307160d6424d815105d501fe00384530c2e) (ReplayFast.packedGroup 6 0x2bba003c009002601b40014001800a004c001839f00220174003800104ba02e4044845d05961c4400f85b100ae1472008c01300060144525801d012a031c2cf8a1d00220b2c01980cb04d2013407b804880230024009800300a2031c16c85e6800700340048011000a08b4001841f00362654362867703a22b0a008c00902ba00340048011002a0d3c002801302f2098412c822d0006107c00d819915dd00460068009037e0044002822d0006107c0e88ac3003608fc33b86c50b7a09d400b86170026009c0dc854500ee00840a880db11061592008c009001a006c00a8005045a000c20f839107be05e4008861700e2055c0e8802500fa0ecc33b86c50b7a09d45d982ff0a8a06c40118d59025100960ab801101d2053401181290bc20acc0314015801206fc00a823f0026026c012401b80121962001c009001a000c00d802900f2016c1dc831104b2004c0f8834f06a602ac20d82c30d8a1afc49d8887169a0aba014c009047e016c00181bf004b005c00480130146027c02a80b9034e0fc200dc0870025000e00481bf047e000c00bc4ed0559000e00980170042114c30b80270372036c05685670aca048444181510005005e22986170022055c1f98b5509320e2c09080a1036e2eca00ac01d002500160028061002500161cc8005002a004c1f580df0666005c22e8878800b004c224839307d623ac441800502de15a406f4017866635ac1ec4015801208c400a8029001d005600480a706a5004e004815d001200340098025045a0b9c00580bc8027002400a834f0036003c01280130772005a012c009002a003c0ef80d7089d006e004801501a212e200bc009001a077c229839b0b5a002c00d808b006900560048152801f00241a9400d84860026004800d005a009400781f3047613c405a84a1028e024c047802f00fe01ac1b180d9014a0c540fc809d00fa163435880ed111621ec2d6400f801224c400680250432003c140822f005a075400a80b50942005c2c686af110e014c1518c230a4e019200bc0250012035c08f4015804a07ba007c00f004a0024047811e801f00540128009005a2ccc0ea800d0432003c13c8239008e087c0fc8179002d00560168015004a09e4023806e804b00b4006802b009e02d42508041004a10142c686b1111622ac01f841f00862652012c00d0056013c0168025008a297416e8041016a1634358888b115600fc20f86370062153a020c0250056020a01fc04f002a00b2012c04f005600b400680090076121c4bc805f013a010401f802504c500fe0068009007600b4027802b090e25e404e805f0082082c05a83990d662fac2c686b111561abc02c8067007d013e335802b809e00b400680090056128401780b700fe0d8c052806b10d20a5457c406b801200bc01680b700fe0d8c07180a480632654561810b0061013e015802d094200bc4358009016e143c052811701ae0034088803b015200e401b8269145a000c263402b801a013c0bc807300f61ad4125806b083e08bc015407b80e60034016804f02f2002435a806b045e00ac20d80aa80e70034016804f02f20024329885b00de107c015806b001a317410f817c80df009c00485ad001200cc006803b01da0102035c00d04261db2027c06f0059011e027802d823200b45c3804700b601ec20f83911c420024047800d00e601e406b8179007601ac33a86c500fa023203dc0091c42035c50b4047808e0462035c00d0cee23142a78e1300fa02c2023cb87005a021403d8e21001a002401d804702f2285c1c8841f00d601e470986750d6201f4455808d9c9e0382035c04700f6285c20f83911c4200340bc8085001200ec00780c3016215c403e81110dbe09cc33a86d1054e024401a806a808f3884017807b001a00241cd8047085e02740528b05019d011e017800d001200ec04680470222025a046c0090b5a00bc04e80390a1e21ac07284a301b902167108009011e00b203dcb871c42002406b802c80bf017c066851d017501a61cf80c880cb2fdc434802f0181014e0048001800e00ec12e82c50172019422e8a1d04121c441cf800103f6014c134406180d202fa01fc06912f200fc082800901ae221c042877f09ea1f52024c51d05d501160048033001a0ac4069811104d10096004806912f200fc04c803b00922874022859f01aa01340594015801200ec0124013807616b41cd8013094610dc07e807b011a147400a806100a609c200ac5ad01ca247400a40bf87260fac05f810c81af00bc07387350a3a017c052403186a200c204bc5ad012d02ae2d6839b08a60852037c3eb072e037a00ec0670039013e0048033009e185c06b400d801a002401d806f01de1284055848681df00345c3406f801a100a014c03b0051003600489310019001e037800681db367400340e785ca001a072ce43000d0186030800681c7046c00340e18c7e001a06fc113000d036e0bf800681b3109400340d78262001a06ac6d5000d034e588800681a3035400340cf82ea001a066c375000d03265fd8006818f3024003408d811a001a062c86f000d030e2898006817f0ebc00340bb8a4a001a027c04f000d02de22a8006816b036400340b3859e001a058cc4d000d02be4708006815b06d400340ab9132001a054cc6d000d029e5848006814b317c00340a397be001a050ca03000d)) (q (ReplayFast.packedGroup 2 0x400680090be5000e000800904ad0006004815d00120034008834f0026000c2508005045a0e7c00083110772001c1c8841f002a02d413389dd0a4e2b5c5388bf7006e02bc062802f02e2067400582cb010201d403e851d0072038200ac00d0012001411680110002001c20f825900260d3c13081990016) (q (ReplayFast.packedGroup 1 0x12c00380010012000c005823f007a03aa009c007001e16b4005803b0bcd00460008009000e017400580191439002e1fe8002800f002407a8002800b) (ReplayFast.packedGroup 0 0xe0004005800f094201a2000c009000a003400980110622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477710 : (runProg 6 (evenMask 217) (s2477710,get4 s2477710 0) p2477710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h17 h21 h52 h53 h58 h64 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477710 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4121,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1370 u123 123),Z2278,Z3299⟩,⟨Z434,Z1509,(R u112 Z2471 112),Z3735⟩,⟨(R Z628 u69 69),Z1637,(R u53 Z2755 53),Z3942⟩,⟨(R Z999 u116 116),(R u71 Z2003 71),(R u57 Z3001 57),(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4157,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1386,Z2336,Z3333⟩,⟨Z473,Z1531,(R u121 Z2516 121),Z3830⟩,⟨(R u70 Z679 70),Z1727,(R Z2803 u117 117),Z3979⟩,⟨(R u71 Z1155 71),(R u121 Z2107 121),(R u57 (R u53 Z3116 53) 57),Z4057⟩⟩,⟨⟨(R u7 Z285 7),Z1409,(R u112 Z2369 112),Z3433⟩,⟨Z540,Z1570,Z2632,Z3874⟩,⟨Z735,(R u53 Z1866 53),Z2849,Z3997⟩,⟨(R u121 Z1246 121),Z2165,Z3186,(R Z4077 u29 29)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1425,(R u112 Z2418 112),Z3575⟩,⟨Z575,(R Z1609 u64 64),(R u52 Z2657 52),Z3904⟩,⟨Z889,(R u70 Z1949 70),(R Z2908 u116 116),Z4017⟩,⟨Z1312,Z2237,(R Z3236 u64 64),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1374 u123 123),Z2299,Z3303⟩,⟨Z450,Z1513,(R u112 Z2475 112),Z3750⟩,⟨(R u6 Z648 6),(R u65 Z1673 65),Z2767,Z3950⟩,⟨(R Z1003 u116 116),(R u112 Z2045 112),(R u57 Z3014 57),Z4042⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4165,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1390,Z2348,Z3353⟩,⟨Z501,Z1540,Z2541,Z3839⟩,⟨(R u7 Z700 7),(R Z1743 u100 100),(R u53 Z2807 53),Z3983⟩,⟨Z1191,Z2124,(R u121 Z3137 121),Z4062⟩⟩,⟨⟨(R u71 Z302 71),Z1413,Z2380,Z3470⟩,⟨Z553,Z1575,(R (R Z2642 u116 116) u123 123),Z3878⟩,⟨(R Z763 u48 48),(R (R Z1901 u69 69) u117 117),(R Z2858 u117 117),Z4003⟩,⟨(R u121 Z1258 121),(R Z2169 u122 122),Z3199,(R Z4083 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1475 u85 85),Z2422,Z3615⟩,⟨Z579,Z1615,(R u52 Z2661 52),(R Z3912 u29 29)⟩,⟨Z929,Z1958,(R u57 Z2919 57),Z4021⟩,⟨(R Z1320 u122 122),(R (R Z2245 u43 43) u48 48),(R Z3258 u123 123),(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4147,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1378,Z2324,(R u112 Z3307 112)⟩,⟨Z457,Z1518,(R u112 Z2479 112),Z3786⟩,⟨(R u70 Z664 70),(R u65 Z1682 65),Z2792,Z3958⟩,⟨(R u70 Z1100 70),(R u57 Z2070 57),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4047⟩⟩,⟨⟨(R u70 Z273 70),Z1395,(R u112 Z2358 112),Z3376⟩,⟨(R u107 Z507 107),Z1561,Z2586,Z3859⟩,⟨(R u71 Z720 71),Z1784,(R u53 Z2818 53),(R Z3987 u29 29)⟩,⟨Z1198,(R Z2141 u58 58),(R u121 Z3150 121),Z4066⟩⟩,⟨⟨(R u71 Z310 71),Z1417,(R (R Z2404 u43 43) u48 48),Z3563⟩,⟨Z562,Z1581,(R u52 Z2648 52),Z3882⟩,⟨(R u112 Z775 112),(R u6 Z1924 6),Z2887,Z4009⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u107 Z2211 107),(R Z3207 u122 122),(R Z4088 u29 29)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1479 u85 85),(R u112 Z2462 112),Z3656⟩,⟨Z612,Z1621,(R u52 Z2665 52),Z3922⟩,⟨(R Z945 u81 81),(R u7 Z1978 7),(R u121 Z2939 121),Z4028⟩,⟨(R Z1345 u25 25),(R u112 (R u107 Z2255 107) 112),(R Z3263 u123 123),(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1382,Z2328,Z3312⟩,⟨Z466,Z1523,(R u112 Z2484 112),Z3803⟩,⟨(R u70 Z673 70),Z1707,Z2797,Z3972⟩,⟨(R u71 Z1142 71),(R u121 Z2100 121),Z3105,(R Z4051 u100 100)⟩⟩,⟨⟨(R u70 Z277 70),Z1405,Z2365,Z3386⟩,⟨(R u107 Z519 107),Z1565,(R Z2592 u122 122),Z3863⟩,⟨(R u71 Z727 71),(R u52 Z1815 52),Z2838,(R Z3991 u100 100)⟩,⟨Z1207,Z2156,(R (R Z3180 u58 58) u64 64),Z4073⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1421,(R u112 (R u107 Z2413 107) 112),Z3569⟩,⟨Z566,Z1585,(R u52 Z2653 52),Z3886⟩,⟨Z786,(R u70 Z1941 70),Z2900,Z4013⟩,⟨Z1303,(R (R u107 Z2220 107) u123 123),(R Z3232 u64 64),Z4093⟩⟩,⟨⟨(R u65 Z412 65),Z1497,(R u112 Z2466 112),Z3713⟩,⟨Z619,Z1625,(R u53 (R u21 Z2704 21) 53),Z3934⟩,⟨Z978,(R u71 Z1997 71),(R u121 Z2943 121),Z4032⟩,⟨Z1354,(R u112 Z2262 112),Z3294,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1371 u123 123),Z2281,(R u112 Z3300 112)⟩,⟨Z437,Z1510,(R u112 Z2472 112),Z3737⟩,⟨(R Z630 u69 69),Z1638,(R u53 Z2758 53),Z3944⟩,⟨(R Z1000 u116 116),(R u71 Z2004 71),(R u57 Z3003 57),Z4037⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4162,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1387,Z2337,Z3337⟩,⟨Z474,Z1532,(R u121 Z2522 121),Z3833⟩,⟨Z686,Z1736,(R Z2804 u117 117),Z3980⟩,⟨(R u71 Z1156 71),(R u121 Z2109 121),(R u57 Z3117 57),Z4059⟩⟩,⟨⟨(R u7 Z287 7),Z1410,(R u112 Z2371 112),Z3437⟩,⟨Z550,Z1571,Z2636,Z3875⟩,⟨Z739,Z1880,Z2850,Z3998⟩,⟨(R u121 Z1249 121),(R Z2166 u122 122),Z3188,(R (R Z4078 u29 29) u100 100)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1426,(R u107 Z2419 107),Z3579⟩,⟨Z576,(R Z1610 u64 64),(R u52 Z2658 52),Z3906⟩,⟨(R Z892 u81 81),(R u70 Z1950 70),Z2909,(R Z4018 u29 29)⟩,⟨(R Z1317 u122 122),Z2238,Z3237,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4137,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1375,Z2301,(R u112 Z3304 112)⟩,⟨Z451,Z1514,(R u112 Z2476 112),Z3757⟩,⟨(R u6 Z650 6),(R u65 Z1675 65),Z2770,(R Z3952 u29 29)⟩,⟨(R u70 Z1095 70),(R u112 Z2051 112),Z3052,Z4044⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4166,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1391,(R Z2351 u48 48),Z3372⟩,⟨Z503,Z1541,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3840⟩,⟨(R u7 Z704 7),(R Z1745 u100 100),(R u53 Z2808 53),Z3984⟩,⟨Z1193,Z2130,(R u121 Z3138 121),(R Z4063 u29 29)⟩⟩,⟨⟨(R u71 Z303 71),Z1414,Z2382,Z3472⟩,⟨Z554,Z1576,(R (R Z2644 u116 116) u123 123),Z3879⟩,⟨(R u112 Z769 112),(R (R Z1902 u69 69) u117 117),Z2859,Z4004⟩,⟨(R u121 Z1261 121),(R u107 Z2201 107),Z3204,(R Z4084 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1476 u85 85),Z2424,Z3616⟩,⟨Z580,Z1617,(R u52 Z2662 52),Z3914⟩,⟨Z931,(R u7 Z1973 7),(R u57 Z2921 57),Z4023⟩,⟨(R Z1321 u122 122),(R u112 (R u107 Z2250 107) 112),(R Z3259 u123 123),(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4149,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1379,Z2325,Z3308⟩,⟨Z459,Z1519,(R u112 Z2480 112),Z3787⟩,⟨(R u70 Z667 70),Z1687,Z2793,Z3962⟩,⟨(R u70 Z1102 70),(R u121 (R u107 Z2093 107) 121),(R (R Z3101 u122 122) u123 123),Z4048⟩⟩,⟨⟨(R u70 Z274 70),Z1402,(R u112 Z2359 112),Z3382⟩,⟨(R u107 Z510 107),Z1562,(R (R Z2588 u116 116) u122 122),Z3860⟩,⟨(R u71 Z721 71),(R u107 Z1786 107),(R u53 Z2820 53),(R Z3988 u29 29)⟩,⟨Z1200,(R Z2142 u58 58),(R Z3155 u117 117),Z4068⟩⟩,⟨⟨(R u71 Z311 71),Z1418,(R u112 (R u107 Z2409 107) 112),Z3564⟩,⟨Z563,Z1582,(R u52 Z2649 52),Z3883⟩,⟨Z777,(R u6 Z1925 6),Z2888,Z4010⟩,⟨(R (R Z1292 u25 25) u58 58),(R u107 Z2214 107),(R Z3209 u122 122),(R Z4089 u29 29)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1480 u85 85),(R u112 Z2463 112),Z3707⟩,⟨Z613,Z1622,(R u52 Z2666 52),Z3926⟩,⟨(R Z947 u81 81),(R u71 Z1991 71),(R u121 Z2940 121),Z4029⟩,⟨(R (R Z1346 u19 19) u25 25),(R u112 (R u107 Z2256 107) 112),Z3291,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4154,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1383,Z2329,Z3320⟩,⟨Z468,Z1525,(R u112 Z2485 112),Z3805⟩,⟨(R u70 Z674 70),Z1710,(R Z2800 u117 117),Z3974⟩,⟨(R u71 Z1144 71),(R u121 (R u107 Z2102 107) 121),(R u57 Z3106 57),Z4052⟩⟩,⟨⟨(R u70 Z278 70),Z1406,(R u112 Z2366 112),Z3390⟩,⟨Z521,Z1566,(R (R Z2593 u116 116) u122 122),Z3864⟩,⟨(R u71 Z729 71),Z1821,Z2839,(R Z3992 u100 100)⟩,⟨Z1210,Z2158,(R (R Z3181 u58 58) u64 64),Z4074⟩⟩,⟨⟨Z315,Z1422,(R u112 (R u107 Z2414 107) 112),Z3570⟩,⟨Z568,Z1586,(R u52 Z2654 52),Z3898⟩,⟨Z882,(R u70 Z1944 70),Z2901,Z4014⟩,⟨Z1306,(R (R u107 Z2221 107) u123 123),(R Z3233 u64 64),Z4095⟩⟩,⟨⟨Z417,Z1500,(R u112 Z2467 112),Z3715⟩,⟨Z622,Z1634,(R u53 (R Z2721 u49 49) 53),Z3936⟩,⟨Z979,(R u71 Z1999 71),(R u121 Z2944 121),Z4033⟩,⟨Z1356,Z2265,Z3295,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1372 u123 123),Z2287,Z3301⟩,⟨Z440,Z1511,(R u112 Z2473 112),Z3739⟩,⟨Z633,Z1639,(R u53 Z2761 53),Z3946⟩,⟨(R Z1001 u116 116),Z2005,(R u57 Z3010 57),Z4039⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4163,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1388,Z2339,Z3339⟩,⟨Z480,Z1533,(R u121 Z2528 121),Z3835⟩,⟨(R u7 Z694 7),(R Z1741 u100 100),Z2805,Z3981⟩,⟨(R Z1158 u85 85),Z2117,(R u57 (R u53 Z3122 53) 57),Z4060⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z1411,Z2372,Z3439⟩,⟨Z551,Z1572,Z2639,Z3876⟩,⟨Z751,Z1883,(R Z2855 u117 117),Z4001⟩,⟨(R u121 Z1252 121),(R Z2167 u122 122),Z3192,(R Z4079 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1427,(R u107 Z2420 107),Z3602⟩,⟨Z577,(R Z1612 u64 64),(R u52 Z2659 52),Z3908⟩,⟨(R Z894 u81 81),(R u70 Z1951 70),(R Z2910 u116 116),Z4019⟩,⟨(R Z1318 u122 122),Z2239,Z3239,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4138,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1376,Z2309,Z3305⟩,⟨Z453,Z1516,(R u112 Z2477 112),Z3763⟩,⟨(R u6 Z653 6),(R u65 Z1676 65),Z2790,Z3954⟩,⟨(R u70 Z1097 70),(R Z2060 u100 100),(R (R Z3075 u58 58) u64 64),Z4045⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4167,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1393,(R u112 Z2356 112),Z3373⟩,⟨(R u107 Z504 107),Z1544,Z2573,Z3854⟩,⟨(R u7 Z706 7),Z1746,Z2811,Z3985⟩,⟨Z1194,(R Z2138 u58 58),(R u121 Z3143 121),Z4064⟩⟩,⟨⟨(R u71 Z308 71),Z1415,Z2396,Z3545⟩,⟨Z556,Z1578,(R (R Z2645 u116 116) u123 123),Z3880⟩,⟨Z771,(R (R Z1904 u69 69) u117 117),(R u52 Z2860 52),Z4007⟩,⟨(R Z1263 u81 81),(R u107 Z2203 107),(R Z3205 u122 122),(R Z4086 u29 29)⟩⟩,⟨⟨(R u65 Z396 65),Z1477,(R u107 Z2425 107),Z3619⟩,⟨Z609,Z1618,(R u52 Z2663 52),(R Z3916 u100 100)⟩,⟨Z933,(R u7 Z1974 7),(R u57 Z2924 57),Z4025⟩,⟨Z1322,(R u107 Z2252 107),(R Z3260 u123 123),(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4150,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1380,Z2326,(R u112 Z3309 112)⟩,⟨Z460,Z1520,(R u112 Z2482 112),Z3789⟩,⟨(R u70 Z668 70),Z1693,Z2794,Z3966⟩,⟨(R u70 Z1103 70),(R u121 Z2096 121),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4049 u29 29)⟩⟩,⟨⟨(R u70 Z275 70),Z1403,Z2362,Z3384⟩,⟨(R u107 Z513 107),Z1563,(R (R Z2589 u116 116) u122 122),Z3861⟩,⟨(R u71 Z723 71),(R u107 Z1789 107),Z2823,Z3989⟩,⟨Z1202,(R Z2143 u58 58),Z3158,Z4070⟩⟩,⟨⟨(R u71 Z312 71),Z1419,(R u112 Z2411 112),Z3566⟩,⟨Z564,Z1583,(R u52 Z2650 52),Z3884⟩,⟨(R u112 Z781 112),(R u70 Z1938 70),Z2889,Z4011⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R u107 Z2217 107) u123 123),(R Z3210 u122 122),(R Z4090 u100 100)⟩⟩,⟨⟨(R u65 Z408 65),Z1481,(R u112 Z2464 112),Z3708⟩,⟨Z616,Z1623,(R u52 Z2667 52),Z3928⟩,⟨(R Z950 u81 81),(R u71 Z1993 71),(R u121 Z2941 121),Z4030⟩,⟨(R Z1347 u19 19),(R u107 Z2259 107),Z3292,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4155,Z161,Z161⟩,Z1384,Z2334,Z3328⟩,⟨Z469,Z1526,(R u112 Z2486 112),Z3806⟩,⟨(R u70 Z676 70),Z1724,(R Z2801 u117 117),Z3976⟩,⟨(R u71 Z1146 71),(R u121 (R u107 Z2104 107) 121),(R u57 (R u53 Z3110 53) 57),Z4054⟩⟩,⟨⟨(R u70 Z279 70),Z1407,(R u112 Z2367 112),Z3425⟩,⟨Z527,Z1567,Z2594,Z3866⟩,⟨(R u71 Z730 71),Z1852,Z2840,Z3993⟩,⟨Z1212,Z2161,(R Z3183 u58 58),Z4075⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1423,(R u112 (R u107 Z2415 107) 112),Z3572⟩,⟨Z569,Z1587,(R u52 Z2655 52),Z3901⟩,⟨Z884,(R u70 Z1946 70),(R Z2906 u116 116),Z4015⟩,⟨Z1307,(R (R u107 Z2222 107) u123 123),(R Z3234 u64 64),Z4096⟩⟩,⟨⟨Z421,(R (R Z1502 u22 22) u29 29),(R u112 Z2469 112),Z3725⟩,⟨Z625,Z1635,Z2753,Z3938⟩,⟨Z980,(R u71 Z2000 71),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4034 u29 29)⟩,⟨Z1359,(R u112 Z2268 112),(R u112 Z3296 112),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1373 u123 123),Z2297,(R u112 Z3302 112)⟩,⟨Z448,Z1512,(R u112 Z2474 112),Z3746⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),Z2764,Z3948⟩,⟨(R Z1002 u116 116),(R u112 Z2039 112),(R u57 Z3012 57),Z4041⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4164,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1389,Z2346,Z3341⟩,⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1534,(R (R Z2537 u81 81) u117 117),Z3837⟩,⟨(R u7 Z695 7),(R Z1742 u100 100),Z2806,Z3982⟩,⟨(R (R Z1186 u22 22) u23 23),Z2121,(R u121 Z3132 121),Z4061⟩⟩,⟨⟨(R u71 Z301 71),Z1412,Z2374,Z3469⟩,⟨Z552,Z1573,(R (R Z2641 u116 116) u123 123),Z3877⟩,⟨(R Z761 u48 48),Z1889,(R Z2856 u117 117),Z4002⟩,⟨(R u121 Z1255 121),(R Z2168 u122 122),Z3198,(R Z4081 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1460,(R u107 Z2421 107),Z3614⟩,⟨Z578,(R Z1613 u64 64),(R u52 Z2660 52),Z3910⟩,⟨(R Z896 u81 81),Z1952,(R Z2911 u116 116),(R Z4020 u100 100)⟩,⟨(R Z1319 u122 122),Z2243,Z3246,(R Z4102 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4139,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1377,Z2323,(R u112 Z3306 112)⟩,⟨Z454,Z1517,(R u112 Z2478 112),Z3778⟩,⟨(R u70 Z661 70),(R u65 Z1679 65),Z2791,(R Z3956 u100 100)⟩,⟨(R u70 Z1099 70),Z2064,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4046⟩⟩,⟨⟨(R u70 Z272 70),Z1394,(R u112 Z2357 112),Z3375⟩,⟨Z506,Z1553,Z2577,Z3858⟩,⟨(R u71 Z717 71),(R u107 Z1783 107),(R u53 Z2817 53),Z3986⟩,⟨Z1196,(R Z2140 u58 58),(R u121 Z3144 121),(R Z4065 u100 100)⟩⟩,⟨⟨(R u71 Z309 71),Z1416,Z2398,Z3546⟩,⟨Z559,Z1579,(R Z2646 u123 123),Z3881⟩,⟨(R u112 Z772 112),Z1905,(R u52 Z2872 52),Z4008⟩,⟨Z1269,(R u107 Z2205 107),(R Z3206 u122 122),(R Z4087 u29 29)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1478 u85 85),(R u107 Z2427 107),Z3620⟩,⟨Z610,Z1619,(R u52 Z2664 52),Z3918⟩,⟨Z942,(R u7 Z1976 7),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z4026⟩,⟨(R (R Z1344 u19 19) u25 25),(R u107 Z2253 107),(R Z3262 u123 123),(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4151,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1381,Z2327,(R u112 Z3310 112)⟩,⟨Z463,Z1522,(R u112 Z2483 112),Z3801⟩,⟨(R u70 Z670 70),Z1704,Z2796,Z3968⟩,⟨(R Z1105 u85 85),(R u121 Z2098 121),(R (R Z3104 u116 116) u122 122),Z4050⟩⟩,⟨⟨(R u70 Z276 70),Z1404,Z2363,Z3385⟩,⟨(R u107 Z516 107),Z1564,(R (R Z2591 u116 116) u122 122),Z3862⟩,⟨(R u71 Z726 71),(R Z1795 u100 100),Z2837,Z3990⟩,⟨Z1204,Z2145,(R (R Z3179 u58 58) u64 64),Z4071⟩⟩,⟨⟨(R u71 Z313 71),Z1420,(R u112 Z2412 112),Z3568⟩,⟨Z565,Z1584,(R u52 Z2652 52),Z3885⟩,⟨(R u112 Z784 112),(R u70 Z1940 70),Z2895,Z4012⟩,⟨(R (R Z1295 u18 18) u58 58),(R (R u107 Z2219 107) u123 123),Z3211,Z4091⟩⟩,⟨⟨(R u65 Z411 65),Z1494,(R u112 Z2465 112),Z3710⟩,⟨Z618,Z1624,(R u53 Z2703 53),Z3932⟩,⟨Z951,(R u71 Z1994 71),(R u121 Z2942 121),Z4031⟩,⟨Z1349,(R u112 Z2261 112),(R u112 Z3293 112),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4156,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1385,Z2335,Z3331⟩,⟨Z472,Z1528,(R u112 Z2487 112),Z3823⟩,⟨(R u70 Z677 70),Z1725,(R Z2802 u117 117),Z3978⟩,⟨(R u71 Z1153 71),(R u121 (R u107 Z2106 107) 121),(R u57 Z3111 57),Z4056⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1408,(R u112 Z2368 112),Z3427⟩,⟨Z528,Z1569,(R (R Z2620 u19 19) u49 49),Z3873⟩,⟨(R u71 Z732 71),(R u53 Z1860 53),Z2841,Z3994⟩,⟨Z1213,(R Z2164 u122 122),(R (R Z3184 u58 58) u64 64),Z4076⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1424,(R u112 Z2416 112),Z3574⟩,⟨Z574,Z1588,(R u52 Z2656 52),Z3902⟩,⟨Z886,(R u70 Z1947 70),(R Z2907 u116 116),Z4016⟩,⟨Z1309,Z2223,(R Z3235 u64 64),Z4098⟩⟩,⟨⟨Z433,Z1508,(R u112 Z2470 112),Z3733⟩,⟨(R Z627 u69 69),Z1636,(R u53 Z2754 53),Z3941⟩,⟨Z998,(R u71 Z2002 71),(R u57 Z3000 57),Z4035⟩,⟨Z1365,Z2276,(R u112 Z3298 112),Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477710 ok2477710)
