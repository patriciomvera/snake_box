import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358969537) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 13422362641) (lf 6912548903) (lf 6912548903)) (lf 106115288670369) (lf 139103322218701)) (node (node (lf 1302663) (lf 3244321) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 99135164195684672269221896) (lf 141302345441441)) (node (node (lf 84626873552489231146975240) (lf 3490135) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 16107913328) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 1785989) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 48934106505241) (lf 141303419347153))) (node (node (node (lf 172037) (lf 9482770506747171569856) (lf 172037) (lf 172037)) (node (lf 2751782921) (lf 16107044881) (lf 2751782921) (lf 2751782921)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 972891882211803272) (lf 129757741613220)) (node (node (lf 101715631349897) (lf 3342701) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 87045020344130017658339344) (lf 17046741118) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401697948) (lf 123709622509721) (lf 139654621610198))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 123155503644696) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 86321931657363) (lf 3375425) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 14631370824) (lf 106114751783085) (lf 106114751783085)) (lf 1053955576194228418) (lf 7584145481)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120764072) (lf 12544200349672429617172) (lf 110620845065368920025317422)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 9150593986187843240088) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 125355600674856) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 141302345490653)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674337476628) (lf 136353669906516) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 14832345243) (lf 1089553) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 12617996333166656798742) (lf 9372026984762366017742)) (node (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779568160) (lf 68725987057741) (lf 17249067231)))) (node (node (node (node (lf 1204357) (lf 141304224751857) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 14362001425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545776) (lf 9298167940976811344076)) (node (node (lf 1695903) (lf 3457315) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 84628054252200188107194376) (lf 3318163) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 125359358771296) (lf 8120639541) (lf 8120639541)) (lf 16040714439) (lf 132507057873069)) (node (node (lf 14966579355) (lf 15301910628) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 53332287332377) (lf 1153054011731837136))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 16912449553) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (lf 1486246156383649867) (lf 61029808136231)) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279021593) (lf 138553901154406) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 106113677910169) (lf 10200743943) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 123709622493385) (lf 17249018041))) (node (node (node (lf 110512261243017) (lf 3260681) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664867) (lf 131951596797976) (lf 96218878664867) (lf 96218878664867)) (lf 8412634141899923931268) (lf 9371954918371161129118)) (node (node (lf 117108525670547) (lf 3522881) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 128656283091016) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 6912811049)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 11208532131) (lf 1785863) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 121510733373595) (lf 139104127525053))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 123710025179297)) (node (node (lf 84023517438318590189256710) (lf 3211601) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 131407411765419)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 14564384919) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421857) (lf 123709890978005) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 15033171985) (lf 127005338427555) (lf 127005338427555)) (lf 9445602263833815416992) (lf 9298154428528259072156)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 117660227125306) (lf 4228259887) (lf 4228259887)) (lf 114912455598217) (lf 1876069)) (node (node (lf 101715094462601) (lf 3440993) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 136354475212896) (lf 3825541145) (lf 3825541145)) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 15704563818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 66526963769369) (lf 1153054011731607728))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (lf 97926681079912863791333380) (lf 140202833862871)) (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 1270031589472165906) (lf 3408249) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 123705863938201) (lf 12080021511) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 119311307448473) (lf 1040509))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 98967321215016) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3490115) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 139651399532616) (lf 132504104607913) (lf 132504104607913)) (lf 7315497029) (lf 8121000009)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 1144019871287689390) (lf 122060556427418) (lf 139104060407996))) (node (node (node (lf 385041) (lf 3408153) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 711652314142883974) (lf 3424597) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103366241058964) (lf 131955757547606) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 129758144315562)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 53332287348821) (lf 7583965233)) (node (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 121510733455565) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 141303956119745) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 15435874321) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 15839568068)) (node (node (lf 119307817394325) (lf 3457381) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542169) (lf 128658162139236) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 35736342732825) (lf 16644087928) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 136903762043093) (lf 2040023))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 828759099802173604) (lf 109961363914776) (lf 828759099802173604) (lf 828759099802173604)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 129206509461699) (lf 8121016421)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184553) (lf 139654083887216) (lf 136902151184553) (lf 136902151184553)) (lf 1531274456747122756) (lf 69826572574767)) (node (node (lf 8264866511433774596240) (lf 12885426183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956079) (lf 136904298930329) (lf 1040443))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 47834057990211) (lf 12986944728738332016672)) (node (node (lf 7822230218758660702340) (lf 3227975) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827363070096) (lf 125358553464916) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480331) (lf 8121098281)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 104466222637210) (lf 52232641372183) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 15704342535) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 1810525) (lf 8523735103))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 14631206964) (lf 12684992683) (lf 12684992683)) (lf 8486466157489772093574) (lf 123709890896033)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (node (lf 170428463513622) (lf 15034171488) (lf 170428463513622) (lf 170428463513622)) (lf 14027448523) (lf 68726792478821)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 95509714830349899919622172) (lf 53332287348809) (lf 132507192107185)) (node (node (lf 8412526040113556504708) (lf 12482723857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197728441) (lf 139103053766813) (lf 141304359002337))))) (node (node (node (node (node (lf 548883) (lf 141304358904033) (lf 548883) (lf 548883)) (node (lf 3154436131) (lf 13422960712) (lf 3154436131) (lf 3154436131)) (lf 141300197695665) (lf 139103322218653)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 141302345375905)) (node (node (lf 84628054252200188107210772) (lf 3539287) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543157) (lf 16644784248) (lf 4362543157) (lf 4362543157)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 14966595743) (lf 15033171973) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 66526426882073) (lf 141303419347121))) (node (node (node (lf 303109) (lf 9482770506746634698944) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 16107315312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 1892455)) (node (node (lf 119309428072601) (lf 3211631) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953443865) (lf 128658296356966) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353743) (lf 9298240007368016167116)) (node (node (lf 87046200935750735069642768) (lf 1187847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808194401632412) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 9371954918371161194702)) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 123158724870216) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398212802) (lf 7584145449)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764056) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 9150593986187843141784) (lf 141304224653533))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 123710025212065)) (node (node (lf 5838675991) (lf 3195211) (lf 5838675991) (lf 5838675991)) (node (lf 1387139475112755220) (lf 138552693194836) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480325) (lf 131407546245323)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 35738222026805) (lf 1540282755446259734) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238511067168) (lf 68725718556749) (lf 17249067199)))) (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545760) (lf 8265136760400524181660)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 9445746397716005126304)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543145) (lf 126458870415456) (lf 4362543145) (lf 4362543145)) (lf 16040845519) (lf 139104127639781)) (node (node (lf 12819095703) (lf 15435874309) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 66526426865737) (lf 1153054011731837104))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 101716705222823) (lf 16912621692) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 14631305280) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 1612349146650951718)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353737) (lf 9298226494919463764140)) (node (node (lf 123705863954585) (lf 10201653272) (lf 123705863954585) (lf 123705863954585)) (lf 4362592315) (lf 136904298930389) (lf 16711884985))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 8412670170696942895236) (lf 9371954918370892693662)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 131954818023496) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 8121098341)) (node (node (lf 981886983952629915) (lf 3359103) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 120960776315076) (lf 140203907735783)) (node (node (lf 11476967587) (lf 1785991) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 122610245001371) (lf 140754468831452))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366442524836) (lf 125358687682646) (lf 103366442524836) (lf 103366442524836)) (lf 5436465223) (lf 130857723322570)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 14430036119) (lf 9372022478413690945710)) (node (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389105) (lf 123709890977997) (lf 17114718431)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 15033573472) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 14631256122) (lf 7449485359) (lf 7449485359)) (lf 119310502109321) (lf 7315693605)) (node (node (lf 119309428007063) (lf 3490145) (lf 119309428007063) (lf 119309428007063)) (node (lf 8120639529) (lf 138553498501216) (lf 8120639529) (lf 8120639529)) (lf 62128917192783) (lf 139104127639725)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 66526426767385) (lf 1153054011597390000))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 98966247473176) (lf 101716168319113) (lf 101716168319113)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 46732801122323) (lf 3424567) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 15503777959)) (node (node (lf 87421711769747) (lf 3424633) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614280873) (lf 139653681234026) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609906933904) (lf 69826572574827)) (node (node (lf 123708011454621) (lf 12080701492) (lf 123708011454621) (lf 123708011454621)) (lf 4362592303) (lf 136903762026649) (lf 1024107))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 117661971955796) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432139) (lf 8120999977)) (node (node (lf 6241394717) (lf 3473791) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689374) (lf 999920078253801626) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 109963242962996) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 141302345474265)) (node (node (lf 963853893275631750) (lf 3473749) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163456660) (lf 136353804124246) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 130857655943338)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 68723839311917) (lf 48934106603593) (lf 13577312605488510795824)) (node (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744817) (lf 139103053766869) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 141303419248833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 1450199766641705027) (lf 53332690001951)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 15839568036)) (node (node (lf 101715094446217) (lf 3359079) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023605) (lf 131956697071716) (lf 66524816023605) (lf 66524816023605)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 119311441764505) (lf 2089191))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 116558433779736) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 6913040457)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184537) (lf 138555109113976) (lf 136902151184537) (lf 136902151184537)) (lf 1531274456747122708) (lf 69826438324327)) (node (node (lf 8265006124671624773776) (lf 12886007872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956063) (lf 136903761928345) (lf 876603))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 12986944727638820388896)) (node (node (lf 7822230220957683957892) (lf 3260743) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 7583899689)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 1540282755513507910) (lf 140203773485263)) (node (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 53332555767885) (lf 8523604031))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 123157382692916) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 141302345474209)) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (node (lf 170428060712982) (lf 15302606948) (lf 170428060712982) (lf 170428060712982)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 95509714816837451367415836) (lf 66526963769431) (lf 141303419363537)) (node (node (lf 8412526040113757855876) (lf 12483436602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557105825) (lf 123709890928845) (lf 141304359002305))))) (node (node (node (node (node (lf 548899) (lf 141304358904001) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 14227767313) (lf 6912532515) (lf 6912532515)) (lf 141300197630113) (lf 139103053717709)) (node (node (lf 1695879) (lf 3293473) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 84628054252196339615170568) (lf 3277149) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 16913219708) (lf 3825639465) (lf 3825639465)) (lf 16040714443) (lf 139104396091627)) (node (node (lf 10671579287) (lf 15033475168) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 53332287332425) (lf 132507057660081))) (node (node (node (lf 565253) (lf 9482770504547611443392) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 16643981329) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 12913288357932668928030)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (lf 58829040083011) (lf 7449927719)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023593) (lf 131956831289446) (lf 66524816023593) (lf 66524816023593)) (lf 123709085556937) (lf 9298240007368016167084)) (node (node (lf 106113677910173) (lf 1105937) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 119311441666201) (lf 206716306915384))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58826892337187) (lf 126454038577176) (lf 58826892337187) (lf 58826892337187)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 125357748158536) (lf 106114751783081) (lf 106114751783081)) (lf 1679437) (lf 8121016393)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 2886000675) (lf 14362001415) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 122610379350219) (lf 141304224653501))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 128654135607336) (lf 3288703019) (lf 3288703019)) (lf 118210990497987) (lf 123710025179345)) (node (node (lf 5838659603) (lf 3342667) (lf 5838659603) (lf 5838659603)) (node (lf 11363464596172608667668) (lf 139652204838996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 131407546245291)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 35738222026797) (lf 122610110881991) (lf 8855513644349823500462)) (node (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 11806208974138999439392) (lf 12839492374438441746460) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 1785873) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 9298167940976811344028)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 109963645616186) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3375457) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543129) (lf 128657893703776) (lf 4362543129) (lf 4362543129)) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 14966579351) (lf 15436128358) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 66526426865689) (lf 1085498367919390896))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 17046683665) (lf 97318121824393) (lf 97318121824393)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 84672462880915) (lf 3522869) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 16040911047)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288703129) (lf 131957099724906) (lf 106115288703129) (lf 106115288703129)) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 123708011454623) (lf 11274616839) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 123709622493337) (lf 141303956054201))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 138548666662936) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 99516339658901) (lf 3391811) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 136352864600136) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 7584129097)) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 120960776315028) (lf 132507192058063)) (node (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 122060556427466) (lf 140754468831420))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 118207768879251) (lf 3375445) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366442524820) (lf 126458199326806) (lf 103366442524820) (lf 103366442524820)) (lf 6376005711) (lf 130857723322538)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 999917878962077846) (lf 1974385)) (node (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389089) (lf 139103322218715) (lf 17114718399)))) (node (node (node (node (lf 1335443) (lf 141303956250849) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 15301640209) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 1826911)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (lf 119311039013001) (lf 1603340847750348836)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 139653010145376) (lf 8120639513) (lf 8120639513)) (lf 53331750395977) (lf 139104396091621)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 123709622509781) (lf 2089209))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 102264782405656) (lf 101716705222793) (lf 101716705222793)) (lf 117111478853827) (lf 140202833862863)) (node (node (lf 29139004497941) (lf 3473719) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614280857) (lf 136355548954736) (lf 136901614280857) (lf 136901614280857)) (lf 1744981) (lf 69826572574823)) (node (node (lf 123708011454617) (lf 12482723847) (lf 123708011454617) (lf 123708011454617)) (lf 4362592287) (lf 136904298930377) (lf 1024059))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 105564391079976) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 12986944728738600517712)) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 14631469140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 6778593321)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 1761367) (lf 140203773485287)) (node (node (lf 29140078338083) (lf 15435874311) (lf 29140078338083) (lf 29140078338083)) (lf 1144019871287591070) (lf 120960977551514) (lf 2089087))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 123709890961569)) (node (node (lf 963857191877664902) (lf 3490133) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228177943) (lf 138552827412566) (lf 4228177943) (lf 4228177943)) (lf 7449731143) (lf 1941613)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 66526426882133) (lf 141303419363565)) (node (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744801) (lf 121510733455517) (lf 141304359002361)))) (node (node (node (node (lf 1089541) (lf 9482770506747171700960) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 15704342545) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 1450129) (lf 3211569) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 15369535652)) (node (node (lf 119307280490633) (lf 3457383) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638497305) (lf 136354743648356) (lf 31339638497305) (lf 31339638497305)) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 53330676293661) (lf 16912523388) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 123709622509769) (lf 2089175))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 828755251310133384) (lf 117657945423896) (lf 828755251310133384) (lf 828755251310133384)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 116561655005256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314768067) (lf 6913040425)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614182553) (lf 139654620758136) (lf 136901614182553) (lf 136901614182553)) (lf 1531272257522401300) (lf 69826438291535)) (node (node (lf 8265006124671624741008) (lf 13422362631) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8523341883) (lf 9150593986187843240136) (lf 1702429936700964922))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 14631108648) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 7822230220957885309060) (lf 3342663) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 128657088397396) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 8120770601)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 103366643761306) (lf 1540282755513507862) (lf 140203773485231)) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 35738221944865) (lf 68725987057749) (lf 1720444884026638398))) (node (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 141302345441489)) (node (node (lf 48930482233367) (lf 3424599) (lf 48930482233367) (lf 48930482233367)) (node (lf 1396149973103722518) (lf 15436824678) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 53332287348761) (lf 141303419363505)) (node (node (lf 1368103) (lf 12885426193) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 139103322218709) (lf 141304358969585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358772929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 14228267092) (lf 6912598055) (lf 6912598055)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 84628054252200188107210760) (lf 3277151) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 17047437438) (lf 3825639449) (lf 3825639449)) (lf 14966972615) (lf 132507057873101)) (node (node (lf 12819095707) (lf 15301640197) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 66526963769429) (lf 141303419117745))) (node (node (node (lf 1122437) (lf 9482761497348356702400) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 16644186232) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 6912794663)) (node (node (lf 7969714099905612644488) (lf 3342703) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023577) (lf 136354877866086) (lf 66524816023577) (lf 66524816023577)) (lf 132505178579145) (lf 8855504637150434525356)) (node (node (lf 123705863954589) (lf 1187975) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808193998979228) (lf 136903762043033) (lf 17249018073))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 9371954918371161194654)) (node (node (lf 99516339626131) (lf 3506497) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 126457259802696) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 8121016361)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120665752) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 1306066984232058915) (lf 14362402902) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117039) (lf 122610379350171) (lf 141304224522429))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 131952670539816) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 141302345490649)) (node (node (lf 5838725143) (lf 3178833) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 14631485526) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 68723839311931) (lf 14967054551) (lf 9372026984762365821102)) (node (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421873) (lf 12839492372788570325020) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 1786001) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933327044768) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3408225) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120705081) (lf 131956428636256) (lf 8120705081) (lf 8120705081)) (lf 1712209) (lf 130307900350637)) (node (node (lf 14966841503) (lf 15704342533) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 66526963769417) (lf 9445818464107209818288))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 17046839422) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 16040911015)) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184565) (lf 136355146301546) (lf 136902151184565) (lf 136902151184565)) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 106113677893785) (lf 11275395112) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 136903762026697) (lf 140754200232120))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 139648178307096) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172896167501956) (lf 1843297)) (node (node (lf 117108525703317) (lf 3457347) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 138551887888456) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205) (lf 7584129065)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 118761551593620) (lf 132507192058031)) (node (node (lf 93469629776035) (lf 15033491552) (lf 93469629776035) (lf 93469629776035)) (lf 864796144299262110) (lf 999920078253801626) (lf 140754468700348))) (node (node (node (lf 253969) (lf 3375385) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 101167217803412) (lf 128657222615126) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 1777753) (lf 62129856716849)) (node (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744825) (lf 123709890977949) (lf 17114587327)))) (node (node (node (node (lf 1597587) (lf 141303956250817) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 15302008932) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 972891882211819716) (lf 130307497435301)) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953542185) (lf 126459138850916) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 53330676293663) (lf 16643981317) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 119311441764553) (lf 2040039))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 105563317338136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 46731190542357) (lf 3506487) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (lf 120410416439491) (lf 7584145509)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288604825) (lf 138554572243056) (lf 106115288604825) (lf 106115288604825)) (lf 51132995510293) (lf 69826572574799)) (node (node (lf 7084274890716363292816) (lf 12483354682) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523358271) (lf 123709622395033) (lf 1040491))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 12986944728738600517664)) (node (node (lf 7822122132367603810436) (lf 3162439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 123159530176596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 8121098313)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (lf 104466222637226) (lf 48934106488855) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 15436144742) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 122060489179290) (lf 8523735135))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 8486466154191170060422) (lf 141302345474257)) (node (node (lf 963857191810515078) (lf 3539285) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 170428463513638) (lf 139652339056726) (lf 170428463513638) (lf 170428463513638)) (lf 7449862223) (lf 68727060930667)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 48934106603545) (lf 132507192107217)) (node (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171361) (lf 139103053766861) (lf 141304359002353)))) (node (node (node (node (lf 73733) (lf 9482770506747171700928) (lf 73733) (lf 73733)) (node (lf 3288670247) (lf 15704662122) (lf 3288670247) (lf 3288670247)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 1712273) (lf 3244337) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 972891882211819656) (lf 129757741613220)) (node (node (lf 119309428007061) (lf 3391851) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 53330676293657) (lf 17046683653) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 136904298930391) (lf 1892567))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 828759099802173576) (lf 14630977560) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 117661166649416) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 8121098343)) (node (node (lf 102815008776339) (lf 3195259) (lf 102815008776339) (lf 102815008776339)) (node (lf 864792845361676440) (lf 139654889193596) (lf 864792845361676440) (lf 864792845361676440)) (lf 1531274456545656852) (lf 69826438291503)) (node (node (lf 8265006124671490523280) (lf 13422878792) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8523341871) (lf 8265118743802991411352) (lf 2072701))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 123156577386536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 123710025212113)) (node (node (lf 1237015) (lf 3375433) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476644) (lf 131955623329876) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 15906513101) (lf 1925227)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 104466155389082) (lf 1540279456911376406) (lf 140203773452463)) (node (node (lf 88255274378863047984037892) (lf 16107233392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779568176) (lf 53332555767837) (lf 17249067247))) (node (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 48930482233365) (lf 3473751) (lf 48930482233365) (lf 48930482233365)) (node (lf 170428463366166) (lf 15705260138) (lf 170428463366166) (lf 170428463366166)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 10805829783) (lf 1785861) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 66526426882121) (lf 132507191877809)) (node (node (lf 3154452519) (lf 12886089792) (lf 3154452519) (lf 3154452519)) (lf 141300197728417) (lf 123709890928797) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300e3cc897a980318143e54bff928a250a5fecb7d11452f5617b8bd5115d2fee168841097f32fb416f4bf7897a175a5fac5e90ba122b641f88ac97e70ce45f8c2d1047d2fbe1718bed914a20dc49887a497d70e540364be9907a23d25f3c2e317cb23d45f1c91511552f864a288ee97bf0cac5eec1f104712f6e4a6894a97b307c41754bd7886e006a5eac84117a724bc3d24891925a22425e8c7fb0f952f3e011802105c52f3622184a097971c2c3e64bc991fa24d44a848d9925a23625e3c74b0f212ee65dc88a4978b0e4c208491b929a246a5e0c4d717910a361468246977b1a7434d84e30e3201b25dbc69d0d36138c2234b798a122de25c3c25b0de52de6157808c96e704f40a2814316e6006c127825500da12b40464b73827a050c25884b700da092c0464b5789b209ec03645d3970e2c343d98af916262ef42e98b7316f22ef42e88af88ba72de45de8af90ba22e1c58687b316262de42e987b7162a0d3c5ab87f297432c2c35f8b0e96f32e1c5868af9174204f43db8b1514262ef43d98b13130a2edc1c5806d17822de43e54b7196e22c3a5e0cb87161a1edc3f08b14976f2e1c5868af917422ef43d98b1316e72dcc3e84ba1970e2c343d98b130f6e2c544c28a1315f22ef44e78ba107961f841ac87cb071a0e2c03687e789b217522e9cb87161a1edc58a89cf14262be42e98ba10ebe2c2c3a98b0f0f662c4c5de87e50f9e0e344c2838b00da1f2c38f8bb68ba72ef45c38b0d0f6e2c543d98b1315f2284c4e78bc50fce2f0428285d3069e1f3a5e2cbbd15f22f1428285cc978b2ef45c38b0d0f6e2c543d98b1315f2284c4c28bc7178a0e3403687df0b9a2f2626c87ca978b2be450989cf06ae0d641548bc4978f2e1c58687b316262be450989cf07160d5c1ac824b178b050c0464bc384960d6a5e0c3cd079602325decb87161a1ecc5898af90bee284c4c285f900da0e2c3db8b15177a0d5c13d87cd16af1fd43fb8b0f16221e6c5ab4bbf8a7211442128422977b2e1c58687b316262be42fb8a13130a17e4036838b0f6e2c543ca879b0fc61f34390871d16892eee35b8b0e977325144984bb78d6e2c225dac0e701ca2ec248ec92b12392ec6102820716c72d8c0034b8b86a6175a5c3cb8b162a2e1c3ce8ad717622ba25d5c1d10d3d2e4629c8b89884a1a625c3cbab16262e1c5c48253142626145c884d70c0e01b25c8cbab16262e2c58a8b89170e1b9c12c825b04a6284c4e789850fa21f2c5c88351069a0e0c1c6801b00da12bc26a808d0aa21f8405380c5037e06425c5cbab16262e1c5c4825904b6094c50989cf130a2e2c57c84bd097612d400d808d00da05142fc8bae976314d42aa8bab16262e245c386e704b2096c1298a13139e26145d8836117220d441c1838d0712006c556806d14f6135c257808d0f2a1e6c3e58b1116822c2c3fb831b16b624c441b88a505c202bc05c80ad01d629025d8cbab16262e245c386e717621f425d9c0af05c52ec65c48b8717562ec45894bab970e2e2412c825b04a6284c4e789850f622c5457c84bd097612d400d808d00da2eac0a283cd02da0d625d8c2531426261426b806d0bf22be25d7c359175b063c2e84bab970e2e2412c825b1426273c4c287b1162a2be425e8ba100362ea60a285d0923320ec48c4ba781c60be25d2c20105ed2e762ae853b17332e7447c4b87971209641298a13139e26145cc8b87162a1ec45898af9028604f40468b6f00da1bac2fb850b0b992e1e5cc8b8904b2094c50989cf130a2be40a1813d17422e1c03685cd174713943754b999732175c57c4b99971209641298af91426273c4c285d517422c543d88b13173217e40364ba18c8218fc0464b9f906e22941704b9d908223b25bfc00703ba2dfa5ccc5f70ba92e562fb806c9713273c5098b95162a2e645c386f317122be425d808d17370f2c1af4b99972a2c545c483cd06bd2e5e1c68b6e972b2e2450989850f622c4c5ca835d17171ec4589838d17152e563788b6f071a0d725c4ca13139e26145c4815f15f2050c5c78b87162a1ec45c58b1316de1bc25c7c6ed0de60a1c26c806c97132e244c289cf14260d5c0c38b8f0dda1bcc26c8b9100362be409e84bb00da02341428b938556073a5c8c4bd15f12e3e0c38a13139e2614157808d0eb6141458a86f10f622c4c57c813d16dd2e360fe81d1039d2e2e50989850f622c4c57c838b096a01b25c4c14515f12e1e3ae875b0119215e42b884d80b220be417884c970b20a40034b83897a1bc25c0c00716ff0164414893d10952df64a688ae96eb2dd442a4b7b84f60d5a5bcc71f0e362c2458786cb0f2a2c425b9c7b7162a1f3c5b98b778fc217325bac93d11cd2dce3e787f516221fdc5878a13027a261426c806d0e422dc63658b0896df1c4c388806c96db12ec5b5c63f0b992da61be835896cf118c5b2c4b708452d8e03c882d1282215a5b0c85700f12d7e41c894696bb107c3754b5b8f4a1afc5acc30f15692d5e35f8b0a96ab03442a74b53861e1e925a8c1f10d392d3e53f86bf15052d3656d86bf15bd2d2e2b78b410a96110c5a4cb4915d2163c55f4b498af615fc5614b4786120c3c5384b45968a2c7459386b716692d165a28b170d7e2c6a5a2c6b90d962c925a1caeb0af62c225a0cb4116862b4c2bd8ad69687161c2ba8ae896832b8457985711621) (q (ReplayFast.packedGroup 6 0x70400d482b813a026c67a840f16a627fa414c2db01f215c44d1895f125e24c44998841106e20e447c88ef122215742ad85390a76028c20a8007105220ac43080bd02a2195a41ec83d144d2efe4978931108220dc47c88ef177e156a41ec9f7061215c430a85d9107a1e92695c45118c934964808915116d34664778837121e195a65dc457085a156c5cc8538907b15c404f8099125e24c4420883711f223bc2ad8cbb0a7119765038a0b0c2a176404d80990cba20f46958d19144e27fc2ba8d250f4a24bc4988841106e23e4477853b015e049c69acd1b13dd349604d809906020c9c09689ee9a33281c5058d2b144e20f430a85d91a3227bc6928a0b0aea34ce18a87a49a631ae450b4d258aea3492696ca07141634ac5138575107a18542ec8a131a5a27fc68c89ef1a5f0c543d28d259a4a24ba68cc575013e026c04c812d024e0cdc05789f30a7623b442088f90ab6114436e8d189a5b15d404d8099186a27bc0968127060202bc658ccb10f4930d6193819f0f4a195c61a89329a5701fc03d87951a5328bc325864d0bda349e3d88a2a98bb317429d4d25908223e468d4d2381c6067c2ae88f91082243432b4d21833e195a5cec795144d20f606f8a07141618542ec809b013234844fb883d144e15d42ae8b9d11f202bc05c884113de24bc67a812e907b281c2ec86151a4227dc06f8a0b107a27bc2bb80b9173920f606f8a071416027c04d809900f6269c07b80a7025e0c0419e89f31a4622dc41e89010aba158c2b984511a31348e17d820119f9348604d809900f6269c6908d23144e03d419a812e9a47037c505809f0136026403d89a70aea157447c884111da14e421280f5025e0cc44f986dd0942280a690c07b134e029c07b4d1f98a624ba68ec699142d346e071855c9a33127c5014d139a260b8268bc42d0a713456315868a9a27314c4514d118bb21952687c3610fa134360ca86589a171ae450d4d098bda1f3a683c4c10bad34163fb87cc9a071fdc3e54d0197da0b92464c09d01321b4c12089f2907f20fc4644cff8d6e33f63cb8a1a99f7027404d807d00f6103c3ca83d699f3027404c824099ef10341c189fa99eb0c043d24cf381c633c61d582f899df203c3e94ced8dea1f42675c10719d322bc4a6886e99cf027c04e88090f2533963db8a2e99c7038c3cf8a0a99c30c0417d447f8abe11fc082482d928220b266fc19d10af215c03c4cdd84de09a41f24cdb832e0ed41f14cd98666090266bc5f3141d335605a82e099a727bc668c0b90a79333e0cf8658999b0d8c1f04ccb8bda283a664c31b06c60b7a5e3c09f013a1fdc5e34cc78c76283a425c84b00b133163688a0299870f142064cc18ade16ec4f78cbf817214ea65ec3210f4932ee2288425093532e63158a0e970b20ac5c24cb78c4e283a65ac4570ab532c6658893899671b2c5114cb197d214ea657c83912661e92656c0b905c132ae24d8a028743107c26a844c873f0e84033839e980320446548beb0e363002654c7cf0f9a181c61d4c3d8a5230f25f5c39717d5329e26f84db0d31328e6518ca58c021c7c3e54ca3980a1f2c3e6860317d532865e084be993f139403686030e5532762708446993713842264c87990e326c52b86cf1589326e36d86cd14c1326657586b715d9325e3a58a1a990f321c58d4c8f99161c7c3908c8e992b00ac01689750daa324e34e89889923322c38e871b191f2e540368c8d872e1f3a645c7cb0f9a0e545ca4c8995ee16645724c8795961b545334c85990a2b1c36a8a62990b1aec35e8a56972b17e45ca4c838a0a13e43c84c818ea214843c84c7f866e06d40964c7d8b6e1a3263dc39305d930b60b384e5185931e6168840898ef0c6c3d24c75858a08fa639c79318e30a8c3c44c6f841608f2470c92b11c10a4e14983e298db2f844984c6b850601b2634c5f70fa1319e5f0854098cb210447c855a98c714ac3a187888ee71bd43b94c619792156a62fc93511f931765cc855a98a7253447c4c03866a1eba4c1c28305dd229607188a492f70e6c1cc8c52914b300c4cb831512f6260c6018997004a008c010879f0f3a262c4cf86b90f721ec43db898712de266c4bf898f0f4a1c2c4988837114a23bc171853d12d625dc1c48c5b8be61f4262cc02300422fba62bc1f118ab1c0c34d4bfb86562fea629c71b00d931461be82ea92170cac168840690bf242c41ac079106a217a601c0e318051dbe3b78658989f146432c4c0991de2514487498381c615bc07c895f003a25ec60189970b1a16443ce89771306267c60487b90f621edc4b7899b12fe263c2f98145027a153406a8b6f189b0e243e84c4b828a0d7a624c71700d9311e1c987ce988b1c0c3c64895926a2252621c61d0fb931062218698987f1c6c3c94c3d8e2e1e4a61dc71b18592d7e5af88a698732f6c4864c378556023261ac839122130ce61788c2986324e43d24c2f928a229248bc945122d30b638e806c98570424614c93910eb245443a4c2786c20d62612c73b0d55308e2fd8c21887e152a60fc8af129a230260ec8391265306e1b083e0983324cc49a88c4982f063c1ea4879928221e260ac2d1081d304e1c4835898230ba434f4c0f804a008429e4c0d83e21a6a44bc44500d920ee41d8896981718e425d85d698131ec44cd897f0bda189c2e84c078872152a602c72100d9) (ReplayFast.packedGroup 6 0x104c5078d990be6281c2f68a130ae21e5c50d8555013e02644d3807f0bb2365450184570f2a28bc694861919cd03ee3ca85d908261e5c6cc8a0f0bda284c2f98a0710723394511857100fa258c03f805f145e1da430c8cc10f8e1f0c4148951129632ac49a894d084a2d7422388f111fa24342a085bb0aba195c07d89ee90531e5c50d883914461cd45078d990bda284c2098619105217243754cc18f2e286c41c8a23145e1cd45078d990bda284c20986190bb217cc5038d2113fe35c467b8cc113ed34862098d99141e17cc50385d90bda284c41c8d2113ee368c660c951129624d44a688f1121a33046948a029b47104c3cb8a1b1b32283c2f68a13107228bc30c8a231b431cd46cf4d2188261e5c50d8d99141e17cc5038a2f107217b4509861914461cd42ec8d211b3f0edc3ee4d218ae2026c04c8951129624d44a688f111fa243429d855d0cae348405780fb01be04944f74ce5943e1e546724d9d81f614ea41cc7951b3220243cb88389b371e546a84d999a4e365e3ca8a2e9b2b128424f843708f536463cb88ef143532ae04f809912a2252c49a894d11fa24342ad851908a232aa622c09f013a1d0c6224d538b5e2f326a5c93511e134a65118a2f0c3232da209ca0b082634a2477c6c1144521ce49a88728827282c20988ee9a77284c2f48a06978b1b4450b49338752352a477c79d1aa522be6c58a1a8827282c3ce8a2f1a76288c507807d00f617b42f98a13140e161c3cf8a1b178a1e944988933125e251449a894d11de25444578d9113fe0f541db87b7143e1c1441c87c705f2283c2ec84130e5e1bac2e483591b271ee44fd44139346023c4b189a712be1f743dc861f0c3a14ec17b89fb01460d641ab8bb1028a096c209801a9b23204441c4bc5813a026c180830f061227fc4fb8811178922e646588b89b1f35745014d8d802e02ac6834d8b8d721b1450b8a030b2e35f26c4c1f1046d361e05c85409a9b16746a64d85866e101a69ec6d71a7a280a6c1c09f0132269c03f849f094210d423d4d81813e0274397873b0f1e1c1450f4839813e027403e807f1a8a20e43c945198af214626bec6c51af935fe36b8d7d979a280a69ec09f01321afc69e849e9af707c44fb4bcd813e02645e64929925624a26bcc12f13dd35de636853899cf35842ad4be38e2a339a47ac8f517c60b826bac6cd144535ce071830d1a360edc69282f89ae3027404d832f178935be5be88ec9adb1b5c2db8a029ad70be45da82f690b3216403c4d658f221b1464b4d5f8e2a341261ccc390cad2f1e36286d714362f1c5114d5d8d8a286a489c9151225209e3f188269ab31e945134d55802e051468348278f2a209a663c1d10d39209e413805f00b6289c66387f7100628ac3078d630e8a1e6c1ac8a1b0b921bac3818d309a97037c17c4d2d887a1a62413c7c700ba016c41383a7100a20046634827904e1ffc4018cc7944e250e51188378f3634e2413c7950f8e284c1be89ff14560d845138827061e176404f809d198e1e74505857b0f4a24c441b89430f821bd43c64cc78e8a358a308cd4b0c222e72420c6f50d3518463088cc7141635945118d5513fe34b46ae8d5f13de3564497884111f2185468d4d59862a35626afcd2d1aaa27fc6b28a230c22026c04c80d1065a04bc2d88d4c9abb026c04c856f0b0627bc068832d025d34b66638a0b1aba284c2bd89f71abe24bc42088f91aca288c36b8a03198e282c3088615013e026c04c855d0ab6346c06f845113de16c469681269ad303ec1704d5f998e282c6b28a230c220c246acc09f01321e94365856f0afe356450b4d559aaa250c41b8931198e282c6a58a0f0c56284c2bd8b529aab352c2ec8d5f14561ed44fd8d651446184430a809b013201744b18a0f0c56171c50986d7177e280c4f785b11aaa1f041b0837113ee0344097854f05e20d741988443039607da6aac5b1013e026437d8d549acb352c3f08d649acf1b145014d659a96357c04f809d0f221d145158d638f66287a6b0cc531219357e663861100fe01ec2f985fd0c8935763088d5b8bd2283a6accbcd1405355e3b486ea9aab12842218a16998f331c6a5cd4b1aa728ac6a8c7b1145d353e36c89f29a9b1b5c501490f97fe243a6a5c61100fe01ec2f985fd0c9134b62a48498986b032c1784bbf8b2230d232ec34101a20d1a308c05f00b6197430886310c76182a308c611140e185402f805b145e2efc509860b0b8e34b45118d4b1a8d33de04e809b0fba0ea43dc8cf69a971c1404f809d0132351439787430f26286c3e388091022289c4ff85871052252c420892f0f4a1ae436383010636285c4f989f71a9307c412048298fba1ee41d488289a8f339450f4d45813e02743c887c30f1934b6696865c9a871b2c50b4d41813e026424f4d3f8d6e285a69ec46d143534ee3cf8d398d7e286a696cd2d0f3e286a69bc09f013211b42d1849e9a430cd419789ef13fe16246904d2d8d7e34a63cc8a2699eb02e41714cb78b0a146628c8654977f32dc32e483d926a22ca41cc7050ed520ae2c683270f49184632e805f00b6184c31386108cbb01fc03d865d1a5120a61ac89fa8cbb281c50586150bb201fc03d89a712c6197450986451a5a15c42e285c70f2a1f843f78a270b7a170441e882b125e24c45df8841106e23e4477855d0a76037c0578829015a))) (q (ReplayFast.packedGroup 6 0x19ec572489d9b82281c44e4dcf940e25346e084c31386102420582c50f362b946e781ad011a1d5c33d4dcf929a370420584090f362b943cb8ae105a22b7c3658ad91bba281c4bc87cd0f9e323c38f81670c1537064a684c3140e25e46e0838307020dfc571806d1b9e377c56c84411bfa37bc3ba86989bfb37041c18ae3100e38a26f7cae3103a1d546e14ddf95c21b2c56f88051c51370671a8ddf100e204c7194bd78cd2370438786e50e1a1d5c5eb835a9bbf373c5708adf0d962b644e18a0712f2377c572881d0cd21c2c33d4ddf8fbe130a6e0c6691b821a726ebc13d0ba1373e3cb894c96e70124097494d940e25e456d8e4316e60e0c1c0837f15c601b46d78ae1169a1ae41688527129a2b626e1c7b315b92dce7218adb140e25e45b98ae1169a1ae41688ad9081a373c44ec409066e22725b9c33908120b445b948a783de0902334c6990d36229c22081ef00d9130e2618669157a370c56d879b15ca1e5c57086d70da22b7c56c82d10f161c546ee4dc3940e25e436086c50d762b7c5708ad905a21e2c19c872507021022334c66907062b8c6eb82d11b85375e334838315c60dfc5038979070201b42618e031b8738e41c18ae3169a2b846d7c7951c5119a626189c3140e25e433482d1058a0b2c56f8b7306b20d5c3cb8ae10d962b64715825f041a079435a869d08d611045ebc08d026a01b25b9ca07169a2b8419c8deb0f5e16d46f746698986281c4bc8409081a0ce419b8ae1113a371c0d98adf0d962b646e1806d0882329c34c869d09b213946d786691c15130e26182d115be2dcc5eb8abd0dae388a6e0c4410e512f5e6e08ae109860b4456f86cb15b22dcc4bc89c307fa386416582c5140e0d641ab8dd7102638bc12f8bd703ca110434e4dd795ca270c5038979103a38b433d4dc18f2e2dce26182d115be38645728b4d1c762b8247cc6e70ba9229e34c869b086e07946e0801a898738fc57084c3157a1b5c71b44c39c2e2b946ef84c28d0324d445344c39c2e2b947208e3f15c2130c19b8a3b0602390c56f86cb15b225e44e18e17140e0d641ab868110262dcc6e1879f15a6038c5eb85830f4a23e403484410c2a1a6456a84e516ae17325ebc06d0e5204e434c8bd70d35370e1ab827b1c352dce1ab835904b609641298e070d6a089c712869d00da10dc09c801a8d032b7c5728e210cf71edc56e44c39c7e2b8456f86cb15b2101c72189791386281c1ac835702b6375c409866f0d0219ec3418dc3098609ec3948441092e387423382551bfa006a261c35706b2386c036844109ce125c2808b7308ce130a70dc1ef0d35370e1ab825b04b2094c7038e1b1b8614326ebc357140e38846eb8e310092083c106824103de097a721ce1715ca38fc5708b4d1c8320446ee491f928a247a70bc8051c2d38fe4008e3d95ca38ee4068ddc9c57312412d82cb058a381c1ac8e2b0d6a1c34115806d02b6102a6ffc6191bfd38e63cd8e289c6f2b7c71ac805102238ce6ee8ae49c6308fc0248dd69c5f38ac386806d06b20d5c09c825b0dce006c7038437084538b63858e2b86ae1a6c12d82250d6a381e23584671c0d38a63d88ae49c4f11043504e258e1a1bac26a86989c471e5c5704e219c321db450389790f2e2b8440e86cb15b21c2c3e883570dd6135c129806d1c3f05841ac4e1d88d6386e046817d06b138663b68e1790022b843cd8b4c9c2b06241ac4c2d8f9a30b43e74e138e0e1c240364e1196de1f32707c25306ad215642a80789c1b09ec12f429b8d520bda14cc29b05320bda1bbc0b506ee0b82703ce070119382e2e68ad49c131e7c56d4e0786b204fc00d4e058cfe1e4a701c78b09be1e42700c183081d37fe071830705f634942b04dfd828a2b526fdc0df05f5376e0d9840c905b20b4003489d9bb61032417c059105e22726fcc291051e0bda6fbc25906ad37d61b083569be702bc1704df19b621f3a6f7cddb081537b61c187cc9bd716ec3d74de98152057406d4de7839607e26f2c0490249378e0e683569bc301242dd812c97932f2468d4ddf870637763d88ae29bb737341ac4b7596ea01e26ecc25b06ad375e1ac8dcd080d37561b08dd383a20b7a6e8c4370d31373e29581b3129937360be815b0371372e0d6814303212f5e0f28bd69b931b1455e4dc7903614ac3c8494d8e4a1e4a47cc92f129a23e42ae4dc586fa2f626e1c4af097201b400d83811b8304e41ac4dbf88821a62624c35f06ae057c5c747258e323122391c72300d61c9246bc93d11ad36f603480670e4d36ee2f987cf07a717442e6828702be2f0403643d187a6021c1e84db981c616042af4db788e613ec284878c9b6b0aa412f4db38c0e18140364db18c02180c0364daf846612826d6c6170cb213ac2ad4dab80d201ac1ce4da98ae214e26d3c2ef05d605a406b4bb7976e3696016869c9b47137c2964d99861636561d582f69a8b079434d4c85990a2c5c56286c914c130de01e8c369a7f0b1c3a987909a6300a4016854e9a53272c0464d2184fe0e7267bc9e30119339e3ca879d15e533960af85d490ab24f442a4cc1883e1302655c02902d230ea4bdc98912f629f24a5c029005a1542478ca1b11e223f63cd8a2e91e3349c414c0fb144e285c4148a1b0d96288c3cd8d45145e1d0c41cc7b7143d20a607d8d31144d03ee41c8a230f2e286c69f80fb1072) (q (ReplayFast.packedGroup 6 0x392e3da87b31535392628385030845391e0c680f49c8b141c23d4e438f662bfa720c189028d38fe03f807b0c9536960158da49c7b142c3b48e3b810e192a323c02b00520bba321c6470112190a71cc0850102192a71bc7b50f622a8a692cd2505f532ee21f849893cf32ec4f34e35831a03da718c6cf0db22c72027c099009d38be5848591148532ee65d8ae90b062902716c54f02d6152a4efc6110be2277a70ec7b51525379e13a86ec997715ec2c88a3c994725042bd89a493d7107c21c89e293b700544ed49e796222bcc2be8a4a93c71bac4e1872c937f072c4df49df8b8a17d44e1806c93b7032c4ebc2ef05da0a0c0fb49d3897a12d42e284490a95273e18b81db05bd272e1d5830b07bd271e25e842293871bac13d86f2937f09dc0fa49bb87560c2c10082f7136f307c1ef49b396ba111425f86ea935f204c65149a78ae632ea00dc995003526964be89a6933b25e44d2495992e625624a2c99d128925064c28940927f266449f493d934224f2496c991125924ae4ba892a924b25b4492491592ce2452484c98d121124064c4890091c725a447148db92e2236a468c98111a102364b1808c919f258c46748cd92c2233201cc027007100be4ad802e917f007445f49ab8056379a4aec29d1c39013e013804e8097009c025404d804e0132022c0910089011e0488046808b00c402240478062011a046c95d0119004e009808c80230044046400f801e023200dc9df0035269e4e3801a934b270c00d49599376006a4a2c9e7003525064e7801a927f278c00d493d93d6006a496c9db003524ae4df801a924b26cc00d49159356006a484c9d7003524064e9801a91c726bc00d48db936e006a468c9cb0035233e4d3801a919b269400d40838106006a040c081003500fe01f801a807b00f400d40398072006a017c02f003522fe4ac801a810b021400d403b8076006a02cc8bf00b1001e45f800680f3242403c488592122212428c92510a120ce49288329197249446d4849924a2122418c92d1061222e496888a90d724b44354865925a2192423c92d108d1ef64a087bc91772504471489b9282226a431c94110c5226649e889890bb251442e4853928a214a444c945117521de465887690b7245442d4887922a240220dc92b0835071e49581c68f7b24fc3de441b919e106a42ec8cd0835216e468841a838f22240e34853910e071a03cc85d00f1214642d807880b3214c02c484f909e0162419c85100b1001e4198006906320c40034bb580662ed25d8c035176136de01f8db6992320446484b4b8f462d2a4bdc71512f5378619e8dea98ef0cf46f04c5986123162230c57b18ed03a601980e8857b025415e41a1812606820d1c093034502fe01080be83bf008c0ef4209806a082222fc03708c110c601b845e804b00942184045803e011228dc0970a35011e00f8046817b008405e4de784ee379a6f6c80d1bd938ae1978c509c3b027470e4dc5865637126b8c80d1ae1368e04f8da2993b00b464e4c9b805a326a299c09f0a6511ee01f847a88e700fc2394477807e11da23cc03f08f111d601f8474889700b4225404f8072013a296c09f0a5914c604f85308a5f027c29740d58052035206cc02901b1035e01480d681b700a406d42d5813a0b52169c09d05a50b6604e82d8836f026c0db41bd813606f2025c039009506fe04d81be809b00e4026428d84ca0a320dcc09b03712de601f8b7881e300ec07840f5807603d2079c03b01e5085e01e8216842700f410940f7807603da223c02d088d037601480dc85af027416b41fb805607ea0ddc09b0375085601e8214843300f410c444d805a1132224c02d0891113e016844e83f300ac0fc41f7805607da0fac02b03e9373604d8dcc9bd300a46f44cc189aa33021d0c02d0741388e0f181ed04bd38862c18d1a9c3b09d416b4e178e1a1a6a6e7c19f06320f82616c16d0c26227603583a68987130c5038979113a30b41f78dcf1c2e2b8a616c89d05a2281c4bc8dcf15c620446164e19809204b244ec89d15c2130c1e28ae51386281c1e083c3011a373c5718e191699373e26183c51c5124d625d86f0913b130c1e28ae5140e25e419c889d05a2205c6168ddc913b130c1e28ae5113a2b5c40c8dce91670e0c684489d95be387426183c515ca0ea43cb8adb0e6a1e6456986190fba254449a88b306721adc56c8dc5113a1eba70ec4c3078a38f270cca0712f21edc56e8ad50eae12ec37586f316de0d4c2fc85d49b9f1ec46e78ae29c2f324456a4e0b8e0a1f32616c383185a1042703c4bb0dd537f60d784109be3142c27e87909bdf1e2c27f87929b9f0e0c6848ad49b831b2c56c4bd789761d5c375494d8092127a44eca75113a1b0455e489d8f3216ec5698a3b0cd30c1c5d344c38cd22af444e8adb09861e6c3cb8ae515c21b5c56f87430cf5227650389790d821b1435d8adf15c22b641688339102e10241c0837f00da1c9465387928cd319a41c18ae31c521e6c4a646699b82253426189c3140e25e43cb8ae11b9e227416882c5059608c456f86cb15b219a46f88bd68cd325e450389c3098625346e08dcf113a1e5c57082d115be1b2c56c823105960b143348bd706b21c7c3e78c8f02c2182a44eca07129a37043cb8ae1098625e42068def15be1b2c44e8ad903661e6c5728ca31bb937be3a587431bbf) (ReplayFast.packedGroup 6 0x15d42ae4fa38aea157468f87a49f4307444204f9f90ee240a7cec6d916053e6e0da8688995b0c646564f998bd215327cbc5ed13013e2e210850108e5223630187ce910b077c0d18885111939ee73d86031f153e56319862f1d8d3e4e3658a609f231094057853c980b1c7c6024f839f061c2c7c4c02b005a1a7a308c6111f113e3e014802d12f217f42a946118136027c308868e9f1b17f42a64f8b9cf638441ca8db09f13026c04f868c9f0f17f43e74f85806e00cc2af4f8397960e5c4d74f818dba2b2a7bfc5fd1e393df62d485e91e39367662f8d4b1b3a15727bdc4251b513de62ec8d0e86470c8c0cf83e29eef152c7bac41f1e2f13542244317862e3c3a765cf510aa10c5e78b83169d2307a434d4e098db62ce218bc7b91d962cfc7048a6d10122ce418b86cf16410c5e536880d1576202459c82bb06c63a44536880d15760c5c1b182df03a21eec77d8b329d2330bc46189ca9c131ee459e8e550f722cfc7488e089edb15040e88ee69c131ee458a8a6d167a38244988c2f1d963dac4088abb1992074474c4e918f7229b459e831f167e2c547658f6d0da62c8438a8f751262204455d8c2f199207447484f758f4a163c6208ad082af06740ab86569ee7110c7b74f71815e15427b7c5970a953db63dc8f6b967a3a3c5364f69814603a25d9c1d117653d9e2cd854c9ecb17cc2a64f638be63c72441c88303452d7e5af82e09cc3025c7304ef786323bda7b0c5af1e393d5e7ab85cc9ebf1c0c34c4f5d937e1bc27adc17305f1382675485871c11237632b865502e6068428b88dc9eb30d8c6e74f57831217527aac1a1110721444414f538cb2132c32b4f5182ba02a406a4f439e861e927a7c15d0aa13d3636c8b009e971b645784f498d8e2ca27a3cebb1cd53d1636c8b0e9e8724e44898e849e831c2c3e84f3f9d7a2d8266ac70b0d3d0da61b48cd49e7b1b6456f4f3b8dba26f279cc0c902dd3cde26688569e6b16c478e4f33988229ca798c4d30a593cbe1b3819f07c13cb64fb800f002600444924f2b8d8e29fa794c57b15ed3c9e3cc8e6a82f3177456a41319d762b9a052c179014a04c2792c01111c53c8e008893e9e43164465e4e099c122d02452c2cf0f2514462888658803f008400f88a502093c7e22186a09e3b110c2a54f1b887a152a6f9cdf30a993c660d08dac9d973b2c78bc3491c6d3c563cc89c49e2702cc29d4f1189ea156a785c8551e162d82765cecb1e1f1ee45444ec18be61f2c3e78ec107a53c363e787cd0e422e52785c84b084e20b2784c6190ab93b2e7658f078f722c52765cecb1e0b1ee459f4f039d7a3ada77fc85516c22164418884b1d7a109a77cc1cd04b93b2e7658e7d0f721eec5998a6d1df22cf44d08a2f0f2e2cac77f8f018d7a2c8277fcbcb0e161f2c34d828317293be63dc87bb166629b418f85870f4a24c46178ef91576273c6648b211dfb074477dc70b0d353be63dc8a2f1342323c72a4ef786c63b5277ac8f50a753bce36e8ad09de31b2c5334eef8d7a2c9a776c5870f4a24c45f0885510b22d844258ebd084e20c4775c0b31961109e213853890d70be414c886b01d13ba629c8ee7884a1a7a772c5870f493b8e2b8853a9dc31e645054edf96361ccc58c4edd8bf2323276dc02b005a324a76cc33b1bd53b5e3cb898c9dab02e46e78ed398660b82768c2510dd93b3e1b1819707c13b3605d82e09d9739f41a487b90f7628bc5368b3f15ca2ccc2f98ce50f962cf438586d316413b260c1840c9d8f004c007803c9d8b1c3c34f4e659cca2aba760c39717d62f0427185d51d821542740c681183a0b843d280af0ade153205fc0bf10ca21621e9c7cf07a61f2a6ddce7b0bee17e47404ce58be61f3c3e58287129636ec672870b0e3e01b40af81690baa1544761c503198133962f987cf0f960a1c4a58dbb19ca05a40368bc10baa3b060548e4099cb0a1c2f9894b0a9a15442d784e3089201b420f8ce49d7f375434f4ebd8bbe176c4264ebb8f3e2bf2704c6c71c113ae635b8b0097cf2f942a0431d863a02e45f38eb69d57176c7554eb78b1232fa75aca1913aa215a759c6dd15893ac63638afc9d5f1b745604ead86c60b82755c5150ca93aa618f87a49d4f1a7434c828503e93a9638a87889d47329c2964ea183b20b7a650c70b194236cc3e54ca18e421f3414182790d3e1bb4378843d0a0a3282632cc65125d3a7e29e82e3198f10946634e9d8e161f2c3e6869909c205b43054e9b8a22215a74cc7150d353a5e19d87ae9d2b1e5c57e4e9390c202fa748c69b0e2a3a3e36c8b389d1b15ec3d24e8b887a108a744c6d314b53a1e1d58aba9d0b025c04986589d0739ec30386051d032dbc5f587cc9a53283c69448d5857626ea003c025000e235273fca931cfb1ee45834e7b8f961f3c1cb8b6e90d721ac42c4e7983422376419888289df00dc2778431000e237273bc5db085e14e273ac6d314b939ce3698afa9ce339c4192831b14a139c652a831f14e139be189830914a1273e1b189ce9cdb1ee45494e6b960e2be430c8ae69cd3093437744fd89fa141c24f4e6787560d9c1ef4e6594aa1b3c55a4e6384b63122730c5170a26215a72fc48f0f1939763d9892c9cb7034c1c882ec9cb3038c2b04e57862a0c4c5184e5596421b4c5364e53830606e2728c2a9055a073a727c25b1c261bb2726ce130dd5)))) (q (q (ReplayFast.packedGroup 6 0x1b20e9c0b10f2e1ea451789a106723f3c5908c8f160d02c614a84250f2e2cac3cc8af70f560c0459f80b11642074c37a869b056e293c07184a30672155c5368ad10402110c17d8ae5116215dc05c84f197c214f2251ca4f084a0b6c1808a2f13422aec19f837103ca07bc0808ae5088a10f4036893d019215342fa8b06856f02c459081d30dea1a6c0e88b3f05b61e5c5958301067a0cec53689bf157608041b882df11462df417b83a907562a8c1af835705063a1a0e9c79716560adc59c81d3067a07663618a6c83a7074c45880b116422cfc14a84250f2e2cac3cc8af70f560c0452780e305f60804536833915760dc441d810115a2110c57241d381622c8459f8295084a1e6457b87ab06022f840e98a4f03b22aec2ab8ad108862b942bb8cd083b30dc4278810115c9074e6178bff056e2ce40588b21167e0a54212879716561e6457b87ab060228bc51689e91342267c19e833b14da2aec1b882bb09e20b7c17089bb0f822b940e881d903a602cc05d8aa30bb2178c3d9869b160e213c59984e310621c3c22d885d00da128c254c13d0ba90ade59f8295084a1e5c595879915ee1eac18082b715a2155c55d883b067a12a241dc37108ae293c071858102022b9427888fb0abd13c61b88bff185e13c46f945578f2e2cac19c84a98d9229b215bc0b116420a54212879716561e6457b830108862b9415b8abb06760ce45278a6d01c615dc05c820105f635bc29e42b78f322bdc14a80b11642110c572843708822cfc21282db0f2e2cac3d487ab060228bc4d083710202293c19e8a6d040212a405780bb10b607444df82df1152228c2ab883b16fa098c15b82fb05ee01b411180df07520eac0208aa3024e056c1af485b8d361c0c423c7b31665155e51689e9133e22a445188ab123a2df46298be905f60bdc07383b30aae14e42ec85e30bba213458a8b610a56117434286150ab5155e2ab8571162a1ecc29586ab16661cbc37dc7030f1112a61808af70202293c17088ab17d214f429f85710bb22c54295868f0d0a0484722849e820315dc05c88f50a7902c659f8295084a1e5c595879915ee1ea43d58301145a27a47e78339067a2aec527837101c6211c0ee80b105c2228c5be8c5305f6235459c86bb0d4e2b4408084a90082210c7e484e911ca066458a86938a56127a254c7971f9e086c23e80470201066620e847a82030c043cb879915ee0a547e7833915760cf452780e306e20b844518b7d05f20ed47dd8681128e22ac43a87a90f5628b44f4899f033204040c9819f162a12a437a86fb0dfa2ce4426889f09d22d82254c7971f9e0ce455d83710f521eac46a84f1167202d6295868e816307740eb8371015e02e405a80b115ca153425489490d2613c2254c0e3145a27a44cf8887095213c44a3883d05f63eec17c86a7076a216c4728b151f322c1a472c57d0c2e396242dc88701c6214448385630abe15f431244f18bb21f02254c8870df21bf402c884f11ca20c422d856310b613c4254484795ee038c59f8abb06e2086c5958425060228b44f4899f05be22a445188ab185e24645be8c5310ea230c34a82fb1f760be437a86fb0dfe1bf435d86a7040a0ed459c8ad1108e011c0cc884d10962d84274889f01622e1420d84f10ac5227e57b8301020204140cf8577162a2b9429584350f2611ec11a849e833302d40cc8100908f0dc44228847109a227c0cc82bd07c93f3e5958f018d7a29b214ac2db0f2e2cac1808295167e3f4c19e833b14da2aec1008fcf06e20b7c4518b7d05ee0ea41d58aa31e021a7475381e9137e0d5c1af8e8782be0e9a14ac79716561ea4180829514da3f3c7ec8aa31fba3a1c7808a2f13423c345834e87840228bc4d0836105be1af44518b2116fa301417b83971d0d3f765368fdd16553f6614a8a6d0f2e2cac7ec8fdd8d323c027ecc29514da1e5c5958a2f13423f641c686bd180a2c827ecc2950f2e1ea47ec87ce9fb71adc59c42958f2e2cac3cc8af70f521eac1808339067a0a5455d4fd985b62cac51789a114da3c0434e8c05137e3f460b0835c9f9f07440ed8fd8852b0b6c51789a1149e038c14a8fdb15463f7443888b105f20ea47e78ae50aee3f4408183db05c13f76527829505b628bc4d08be1185e0b841b087cd0f9e17647ee8ae51fbf15dc65f4fdd8a9e36cc7a8827b06b93f6e1d5836305f22e7e5cf88b09fb31a745904fd38f56293c14a879915ee038c16d879716560c0459f8fd311463f445be8ae505f60be42a78e2d04020ea47a88a6d06723f547ebcabb07562a8a7eac35906be09e41d34fd386020b8c17081d106e21a7455d8b210672076c5364fd18aee228c4558c5310ea157c082845108ae010424e8ad09f9f153c2a58f511b663f361ac827906bd23563cb83678d6e2caa14ac0af0172153c572424786ce23520e2c295038a091a7e5c35906ba0a9c7064fc985f23eec1da885493a73e642f48f510ba2274c2ea4fc7830606da7e2c7b51f87174c54a4fc194260044007894096ff075c5bf4fbd806e21347de4fbf865a31427dec4f302f62d827ddc2f9052e0bea44bc54d0a9e05b444b4fb9809212727dbc43f1edd3ed6008801300753ece014802d0aa53ec62c987a49f5f164c2c08af29f5b111434c49818bda283c4c08db09f57203c3e54fa9859e10327d3c58d017232f45dc82e09f4b) (q (ReplayFast.packedGroup 6 0x4044b384a712e60c0c4b0895b0052009c00e80090f4a24c4497893b185e2df4629883f1f4e00b409380df01ee17947dd82fb0aba157c0b8836109e60b8416f88590166070c4488295041100b62538973001a002c004819300ca00b446d406586060eac666402d8202259c0d58193094e25cc181806300c2002c0048fb306c20f841d483b713421fe4032814906be00b43f982a9011a1d6c12f402d805a009c006800b00121854336855b08a212643cd897508ae2422032c7f90bda18ac3e585cd0d0a1fcc27f80649f6704044b381ab0326129c4b98303004e00ac7d982f707c607f47dec2b304753ece253897300c200241d483b706b226840a487f91a113e9e2538973060608744bc85750f4a24ec41f892f16fa04044b382db00c601840148027001a002c0048945074e0dc42f2812703260f844a5c3b7200626822f2c555094e25cc181800d0016002406f80f7030a0be40c583ab08ff0d6446d4377906624142f2421d8202259c006800b001216b47f18fb282ff00a40138009025604bc0bf80f682030ddc004800d0016129c4b98303020224fc10e894508fe252a10ec009001a002c25389730606040449f821d130a0ddc2ec8fa706c21f3c40790089f4f003400580091f4e3faa1bbc0090016003425389730606040449f837712f23cde2c680b919612e0635f801a88ff0dc47d34377843a2614006800b001200b401488d10bd2154210ec00d00160024080893f05b6129c07c834312e60c0c013802b0b22067c65e892f127224ec5be8875107e0ddc4a2847f05ee0f8c0fe82b3046e238c10e901f021111fe004800b001a0ddc4a284a712e60edc4d08b8112f211fc3ce89a486ef00340058009020224fc2c884a712e632f449d883f1272244c4988c2f17fe067c327830306e20ddc16f8dcf19ba0ecc1da8fed033e16444b0895b003a2efc3e0865b09da3cda080c4a712e604047cbc3b71f1f1e544d04ed586e202e42ee85891de9144630b85108203129c4b98009001600347c7894506e204044c2819f06063b541f0899d118a3e5c41e8ba712f93e3e006800b00123e3c8064f978b3234c27c7c101130a00340058009201e11fe071857d094e25cc0cf830312c2007405c810310e221bc5f08c2f16fa314c65f82e105f23eec2ae855f0bb6177c1b68fbc8203129c4b98303001a002c004879912fa038c23f880b1f1e02e42bb8f971a2623d417081010c2a1764455892b10ea16d408181930d113e5e23f84a712e63e5c81441018aee040223fc79912fa038c2538973060600340058009128a0dc4813856f0b5616d44bc8975020302e408082e1114622ac629887508fd409e25389730012002c006894506e21e644be8303005240ac2ec88f5204e267247ac0b90aee23d465f502b894e25cc1b8879912fa038c181802d0052154c4bc80b90aee344c1708615114622ac5be887505f2040c1db819313421ffc3445029801a002c004836106e2251440587cea04f3e644685025820a408e67482fa894f129c76d501196fa24327f0c8170f5d129e25389991dae1adc4ca86bd12d20ce47f044a7894e00a4015901112da0df41785011801a002c00490112043238c3698edaa03f02e48074d1f8f4a347c2af4fed9fda2612808d01120161ec44d04c93805a00ac3688c92a0230c24253800d001600244a2838320222454802899510222e044bc858d01721f3c80ec5d91961406e4689019805a00a480bc5f30aa140561bc9013906622f2808c00d0016002419b8fe1201131e64088c789fbb00b40138fdd19292d8e2ba87a488a7114c5b1500f933a2e060168029001a002c0048b80a01b1e644d24f8f801a002c004899d0b563e3a253d00b13421ee44b84417882e129a805c00b001200343ca9003127d4026802801aa00f039c2ae494b933a17644a55005805a00ac3658c92a007003400580092005019600680650dc61302801c79b1b4940060a188d09d9f0ebc7674fff86423e9a621c73718853ff639b86210fb93fee2ba853a8997132426585389ff33fdc1f0815302a214ea7fbc15902aa14ea7fac23b12d13fce39787dc9fe307741b682de9fdf09643764fed801a002c00485d90bba3fae4a5899c9fd3064c06f8029004e15bc07e812712cd3f9e1db82f69fcb1b4c4714fe38bd223427f0c02700563f4a7eec52b09413f660c7818906b52e065c085509fa70b441204da59212369435c89889d0f24ec3d24475811211d272cc6cf11c5272e15d89ca9a2715dc05c8d131a3537ce2bb8d72996f32d46b08cb69adf1c143754d19833e346465f4c6b8d6e006a5c0c5f311a1243e0cf83710cb6243c3e04907817610bc2148b808227044c0918906973315c468d8b991d6d252628185d4920f00a4013800d0016002409381250b760cf464a88e291cb060c0dd46ff86521e921b9c6ff06e61f0244fc70f0e1a01b242ec33510b70344176483b80d2019c395455786c20bc214ac45b08ba2d8a0e9c399073601b2058c79716561ea451789a1052a02c40e98a4f067a29b47e78b210d922b4422083db0e2a1b0c59c43db8f9a1f2c34d816d18d5074e05882950f322bdc3d4830103a62aec07184250aae2b942bb80b9020214f447688f716fa21dc17c83db0205155e51789a1056e2c1a251c38b071a36cc03684e30f950ade67285f30f9e1f2c1c5838d09c6) (ReplayFast.packedGroup 6 0xedc080896700c200a4013800d0016002445b883d0f62221c462894511a240644bc85710aba037c0898126811b01144be802d130a402c4d08619094e25cc1db810112ce0c0c4b0895b0052009c00e856f011a10ac23089990b6616ec4bc897508a622c445b883d17c230bc4438913118a25447fc855d043a3aac13487dd01be039c426812516c2064c1494453805a04044b384a712e6023480589a100c60edc18180610052009c17c80df024a064c0dd817d08a6255c41f847e88a7129c0168061011a00a40808967004e01144be89730606402c4d083b705f2037c09281bb02fa064c07282f7183226142158461133216ec4ba856f00c618644b0895b001a002c00e80090f721f7446d829906b211fc1b088c50d02317c16f821d0ab6070c229442b80c6129c4b9900b13420edc016810112ce0c0c0308029004e24bc49d8b7d107e0be406f81250227064c22a81ba811b15bc022897d005a261480589a10c32129c4b983b7060600340058009011a222c080811312cd0236022897d005a261480589a1094e25cc1db830303fa0bdc45c893b08c21eac4cc4063894e25cc80589a1076e04044b383030052009c006800b001210ac043818b0302049c092856f00c607f410982f7067a22e4743893e80c710ac0c0810112ce009c014818b024e15bc0928087094e25cc016804512fa402c4d083b7130a18641818063001a002c004808d05a60cf4445c93f0f4a24bc5ed8b7d18a61f7417b855b0e5e1aa422886b51319023621581810202259c01380290316049c04681248857129c0168045201604044b380610052009c00481bb01ee0f54093812505420aac046c42b011a25d2215c4a70202259c16d8027005616ec215408d894e25cc80589a1076e0114016810112ce11f44458969067a02342de488b88fa325222fc02d0202259c253897306060184014802705f2037c22f812690930db4750449987960d5a134c36d05be09a41ef408d801a002c004808d127d117e0c981bb030211560be847e884f15ec1b7819d08a902362538973001a002c004808d06e2406c4a2408d808a25f42538973060600b44c2857b0f4a24bc5be82f7127620fc24c83de808b04044b384a712e60c0c006800b0012117c2b785a7127e1e9449d883f008a25c41d5836300ca064c7664045801a002c004808d2002129c4b983030202259c016808d01de109c4bc800d0016002422f85a7127e15bc4c287a5126230bc310893b107e24e4489892f16fa24dc4708be10b4a25d40b8855505b600a401388490752063c0c082f905ee04941a0821b11a217442ec8eeb1b4a0db40224849894e25cc1ac836110920edc3ce89a09093129c080896712e60c0c006800b0012117c2d3893f0ade1e9449d883f125e2df423f82f90326369223fc4a712e60c0c006800b00120f84032836108fd117e0808967011a03bc253802d004e00a4093817d0302064c2138979130a25cc181800d001600243ce8799134224fc1db85870f721e9446d893b06b220fc60d41df8b36153a046c10112ce00340058009011a109c4ce408d8f32023425389730f3a26841db802d130a01840dd85550202259c18182db0052009c006800b001224fc2c38eeb19621e9405d8931126e24bc49c893b17c223845be8913107e0be417b8da501be0db4093812503be16941a083dd12ea086c32b861f00890236004800d00161e744d084a712e60edc016898500c206ec0808967060600a4013845f0012002c00684a712e61e744d083b7005a261403081bb0202259c18182db12c2256c0148027003a15bc2d3893f0f4a24bc49d8bdb16fa20fc17c80df024a0d0404687dd0c3e194430e83e107c60db46fc8f3e811b129c4b983b7060624bc5be82f703fa24ec41f802d130a1554013802b111621240cb808c91171cf43cf898c9093129c4b98303125e2df414c8931185e0edc0168985020225844ad801d10d62d840598ebd06da0b8222fc12701be0be445c893b0f323b9449f442b84760d02213c59b1a61077e3d18555005a26140808967094e25cc18182db12c200a4013801d0b0e1e944988937125e24e449d8be1185e23845be8913107e0be417b83e301be065c09381250b4a0d044ba821b008a00040598eeb0a7a0b8c2ed842d109e222c0ef404592c2256c00e80e910d221b475e884d1092232c28a8eab0856109c022882d09020814279845e9d9b00b40808967094e25cc1818029004e003400580091d9a0be406f81270ade169c49f87a5127620fc6d24ecd930a00340058009117224ec3cc893f0f4a15bc2c38ccc9b4b129c4b9830307c20f7c08089670052009c006800b0012037c7f481270b4e24fc3d2892f16fa126417b4ccd9a622672016c009001a002c01689a50f321e7c6d2893e8bcb0abc1ea402d805a17947c74b9b84b22e6a2f2c00d001600242f287b11289324e64988e28bcb0034005800911a200b42538973076e003400580090202259c2aa85b902fe0cf447183030bca0bdc649c2011dad17962f69029116230bc16f81db1db500b60808967001a002c004893f005a16dc2f24c1986060ed407382f88c430dbc76645e5992625d224cc2b303fa009c015821f1fe911563d28c1907c1087631084550ab502367de83e2805b0b6c253810112ce15540bf8341001a002c004893f043608744bc85750aaa))) (q (q (ReplayFast.packedGroup 6 0x37c50986870bb214e45f089310f4a0c04096831513dd3fa62aa86a3013e026403f86c51fba280a7f2c0d10a993f8e106823a9fbb127c0cc84a09f7b1c3421d86eb0a12108a7dac2d10f153ece1cb8b6e9f570e241ab46258fb6189268bc58b1a2d3c5e5ae8f168e031ecc5ff8be10bba14e478980bb0e021f027d3c25b0de13e2617782eb02d23e227cbc2eb1f2b0e141c3806c9f1f0bbc175869b0d3a05a42718f89850e01b25c9c6e3050a2e4c6244f3f86b20d7c0b6827900d93c36199833500953c0e1c0813d02dd3b6e2df804b09353b5e272816d00d93b360ad81489d8f3aac3018c9518763b061c587cc9d571f3c3e5838d18753a865b7839b0f9d3a1e2a8869705e13a0e29585a90d0939ee40882d10f252486295881b0d1d1c06138842f09a2016449087009cc7032c0698148929325242e84c098ae202ec7278c090a7539664f780110026003c48a488b86060bda28bc5170bb6222a727c19d0bbe195a726c16901a926663fc89989c730ae442b429783ba0a5a15bc4150ab5002600482b68947002425141d38012074a709c0091f2938460048fb4980b0024602489f8012227a6ddc0091c2136ce0048e8287b700241ed48978012225a1e9c00907a536c60048f0c9b4f00246dd4c8b8012322a6d2c0091d8d36260048ec0994300246504d318012393a68ac0091cc5020e0048082999b002471c4ca9801239324efc00913bd020600480808077002401d40858012021201ec009007900fe004803e993f00246d9472580121c9264ac0091b6131260048c48992700247094c918012369a647c009195131460048c9e9877002461d4c018012300260dc009191d26be00489ae97d700245f54bbd801232425cac00917292d5e0048b56972f00245de406d801201b25c7c009171d2dbe0048b6e96ff00245cb428f8172067c14781091e06211402349a19a52266604f809b1a29265636b8a229323242448086bb125526362718448931316c406a49858b62049a4bec4d5097d25d613f82d692e732bc462496782be051a4b0c5fd1f55232e36c86cb11c607c4480417f801225cc3fd880d127e259c00d83930102020c4b083d702fe1f44465897492f709dc12e4975872625d4175417f92ea0e4c175800912ea25cc406893f12ce0e4c04188cf050a0bb40bf890103e2301416a8163080d2586004897512e6203449f896700360e4c4678c5105da232c3e8894b1f96057460289609197234400488cf172a07cc465497992c224fa4b9c3930f9e00241c98975119e25cc70889670f9a30142728727050a0baa4bac96700360cbc195893f0db2238a4b9cedd11a125c60b1840c92db059c0dc496982c205224b3c009119e32444684963865636224b0c8cb0035252e4a5893f0e0a006c38588ca92b70bb4178833303ed252e004803d119e2dbc1cd870500361c4c38580830072252c16b895b05d608fc0fb495b803624041998e5892970e6c465893f065e20343e788e182d60bb2465c6cb120111fe004847e918f188c1dd87dc9117186432a48498ff21f2a3d5c3710f8110be217842916fd155e004803d007e1ae42ab4647836e1a2a2abc90909e71d0c35a44a78abe13cc2ae447f902639ea22fc1d705c51156071810288a716d47f0442b8eb23fba14bc37517f10a4e3bb868a851f0db40ee82e4843b204c684417f8d96006a080c50f093502362f687ca80c7148c3c44045833e040a016c5b50f5d00ae3aa8b448053177429c40278b9a007628586ea80170a5c005400d83860b7a005c28f07bd00264b18029001a002c004802b003a25b40468995004e26241788f8912f61c0c4a287b31321009e006800b001205fc49f8063005a15bc022801d12da129c4b9802700561e94497893b16fa20fc14983df07c20acc10e892b08a625f422a842b048207f4198810088ab0034005800902fe3f9449f4453805a129c4b9800d001600242d2859d122a067c4c2442b804e00ac11d4293803a25b4014802b0aad0876004800b001a05fc368893e811b0034005800902fe0232031c00d0012002c031417f805a00744b6802900561eac177411387120bc2080c91501c60bf2046d005127d00b6006800b001200b4031c063127e129c4a5897280c7129c7cb8972805b011401640618aee346a022c01d12da0c04323402d803a25b42538973005200340058009005600b441e88b9118a24ec030899905de0bc4199833506c2238c48a83e107be0aec0cf89951fba2612016c00d0016002401688c5183a011449f8061803a25b4014800d0016002401582ef00c2259c198902080c3129c4b9800d001600244158ccc808b0bdc17c801d12da00a4006800b001200ac1778333066a238c48a820101c626343cf89a4805b0bdc022802d133101163d182f905ee07f406f801d12da129c4b98029004e00ac17782f106c20f841ef81930566049c11d8346805b00744b68029001a002c004802b05de0ccc649401d894e25cc80589a1076e0234030801d12ae20fc22f401d811a04044b38027005201144be84a712e60c0c80589a1076e018417c80df024e064c60c817f005a261430c896112b60034005801d00121f743d8829908be251446888c5118e40643408c5f183a244c4bc84610ae226646d68657067a2d8447188491d7901860468063008a25f401689852016268430c84a712e6) (ReplayFast.packedGroup 6 0x1ffe4148a1b0ffe409a47ec7fb188d1ffe3ff8d96919333fc2e8482991fa1ffe348809d013201f403d807f1972289c4148f2d196624c44978c2f16fa1b4c35c87ff13e6286c4f7831511920b7c1b08ce305f20bec1d483bd03fa27ec11d89ab06ad23263ff89ef1972289c35c8a1b0da627cc659892f16fa027404c81d1119208ec0fe8ce319c132ce03f807d00f620a47968cb9144e03845098f2113de1ffe4148cb9144e1ffc4ff869100ba1b4c4f983371a862322414cd271972289c3ff89ff0d2220a48158cb29ab7005c06a4cfb88220e0c67d4d4d84d60af26a1cd3903f1350618c8ed49a7b15c47844ccb81c20c5a65fc735144620246c047ff813e02743ff8a23197e1cbc6658a270f2220246934d39813a026412081c9047d342e120823f039207e2665ccbf0e5e1ffc51183d90faa1e8c3db8ccb143d33fe03d805b19fe005412d814699ff01f402e88cf028a0972665c0e1013e02743c8878d0e0a208265fc7ff14460384509809f013232e4513830f197e254460e87a50d721b442b7857b1436280c24f846d141532fe1db807d00f61a4403f87b10fba1edc3dc8a2b0c2a287c4fd8d2910521c142e685d1097a0514467825b0dda1d0c6854cb98ffe288c07d87b7143e1ec45158809115f1c143e547ff8d9633fc51342e5843208da070c2e5140e03843ff8a03115e289c40a8d53144633fc50b48af85ca281c3ff8a030b5232fc04d809f0d0e32e403f807b145e35a43268ccb08da22ba665c2e5140e1ffc50185a91a8132e604d8cbf013e0b9450387ff140616a465c8686905f20bc15e49998f6a27ea3ffc0e1133228bc40187ff198b406451149eb887a27aa070ccbf01c228ac04f809b0d1634f43158d50997f0b946ad8a0697a70c2479642e581c228ac1728d50978b1e6480049f78136026402d812f025a029c06d49a18aea2d4a308c30f05f916864d1808f12be167e15a8e3885cb167c17285a10ffe289c4018a230c223fd469c461185ca167c3ff8a27100635b451145a19416168404f809b1416104c31886868b3f0b9430885b90b6e289c501899505ca18442dc8a270b6e280c214c09f013a3592172c9ef05ca15dc214859f1a66289a2cfc999145e167c03e807b00fe2682214c59f013e026c4fb86150d1603ec17289ef0aee24bc6298b7d0c9e289c18a842893ef24bc62982e500c227ba4ccc0e11a4d217e3d482ec908b0c3405c8371173e221227bc4f71e2118963638a1a8853268c04784288b3f0b944f7857701c228ac32789a3011e1ec451788070ffe27fc5138327105624bc5be8c530853038c68d8fbb174e129c0bd885f0c490b9604f809b00fa01ec03f8a0b08260b94513859f203d0b962098a0b013e026c03e807b00fe34a431386870b3a280c3cf8d5c82ef1ec43ce8a2e81c303844058a270ff2203c51181771a85054e25e85cc81c318446a68d75144e038418a89ef0b6e280c36b8a230e2a2f12070c09f0136332c345807d00f601fc0a980e12059054e4cc8a2f1fd23532070cccb13321f3c51780e113ee0e246c940e19aea289c50b861102a6038450385a91989054e2b78bd281c335d451386110ade1e946ba8a27013e026c665868b0c2a18442b78c530aba1f3c1b086d1127221d44988c2f17c215bc4d1808f12be280c2db89ef01c202e465f853d05ca117c214842f03b620b40a98845008e04226bac7950c2216d45018d4d2062285c6a387051ae940c65018be31b212666665807d00f601fc4cc4d4d99961f2a69ec07d00f601fc69441778136332c04f8d4d0c2a1a1c40989ff144605dc50385ad0b2a27bc818892f16fa27bc1938a0b145e22161db8ba682ef35344098a2f144620e404d8ccb013e1854343856f13fe28bc3278f4106c20c3c1db8d3d126224bc49d8c2f16fa20fc1ef83e105720aec0bb830f06c21a4403e807b00fe1ee44fd83891fce3cb40068fff17f218844424d4d902627fc51783b71a9935a604f809b1ad21a1a6bfc0b913dd34f63d28d3d0ade27bc6bf882b140d35365178cb3142e288c6a68d3d13dd35a631388f1141534f669e8a0b1ada23c269ec5a11a79353604f809b00fa01ec03f8d691416104c6a6901fa03e1a1a6b4c81313fe0c9c03e807b00fe23c42c18673206224c4497893b185e314c41f87b7143e1ee47a0855d13f60d841c483e11ad23cb2818c82b140e1b5c2d48a02a05f2df45d3502da03e282a815c811188d09b613683dea0531fe43e750278d72289a69dc14506b9283e50784130af615d469d5021813a026403e821906260c3c18489f313fe258c4fb40dd823e037280fc6271a51406e1b882e091d323a428d50198dae289a807c36105c940360a285d4a017086411d4cc3813a026c6614999933234a24d0c0fb1341402620783c5074940166f18212a0071b6451150018136026403d8fea9feb23f4478c8f10aea15ec2bf8a071426280c3088bcd142e1b2c511880f1a4d3fb61df87390fb93fa6385883891e323c45018fe914361b4436b8a17144635e6622883891e33fa46bc88f11fea155404f8099093e11447f68c650f493fd604f809b0c2a18643438a129fdb026c04c807b06020c544f78feb825a04bc05380f69af3027c04d8099179a127c2508a0708a210947f588fb110e2f8449c853d0f4a02bc18083151af13fae04f809b0132156c2af86150c32)) (q (ReplayFast.packedGroup 6 0x28bc50d8839181a1b1c4f94839904e20e266fc3bd05ed32fe05782ec9967283c6598951183a35643cb8a1b141e20a44f98cb312a2352c3ff8a170d8632fc511842512861a6265fc7ff142e10a45018d53140e038450986c314462f8c0148a2a996732cc5138cbf1416283c3ff8a170f4a24bc5be879d145e1edc50f8827181a27cc65f8a0b0f3a1e7c5178a1b076e2e9265fccb3144e283c66f8cbf145533e62ee8da899bf32cc51380e11426283c3ff8a1719be281c3d2893112762f8441f8cc5084a36a429e85d9015e33e434d82f1104e0e2450f87bb13f533e63ff8a1703e21a5c4f987d106c20e244fd87b9139628bc6818a22998b1ffc6628a1699bf32cc51387ff142e10a45018443198b1a6434e894303e2353c5114cbf8f4a24c45f08b8982ee1bd42148a030ffe285c34c8b890886281a659c7991416038450987951b361e5c5178a2b143618641db8cbf0fb9283e2148a030ffe285c0708a13141e289c64bcd53140e15c47704a0f81c2284c2c88a0f13dd2f1e3ff8a170d3a3e441774b898ffe285c0708a1302ee177437a8b891b5126ce00a81eb192123be1b886f786060b7a214c429144e1bdc4a18cb30ffa28bc4778d26885323bc37b89430852038404f809d0f4626cc410879293671bdc4a1809f013a1b1464b878c91df1bdc3ff8a1717c6289c4778bc7145d265668782de91df1ffc50b86f717c6289c3628d79143523260cb8cde8def288c6c89018885310a467c8429013e027437b88170f251bde21480fb1446232450f86f719fe28aa37bc6f702ed23264778429132a331402f847d088e01fc03e8d1d0ed203ec3ff8a1701c201fc3cc86ed136638fc4644d1d8f2e10a267fc80d0f953316662842919f3250c6c84cc591de2654214807d00fe331440b880d144628ac0bb86f7143e2d743cb8768998b10a46c88cb3813e02743c949958f2a10a6513842919662654515809f013a330e40887929967250c4ca441381c2284c2ec841319ae1e94503893117c236a2214ca271aa21b5c5118805085132be18d837117f123be4778a1b0f2e1ffc50b8699128633125bbc9bf06ad23be3ff8a170d32250c47748278ffe285c37a870b104d266600a80d492871ffc50b86f50e2a209e0bb8a2a8c4b0384509893117c205dc5158da90c4a209c5174625884a1ffc50b87b7143e1c2c312482782ee28ac4988be101c2284c6d484250ffe285c3128715128518963ff8d1c8b0b161c6574177904e281c0708a130bba017c02d87bf0c2601f403d807f0b0a18940bb8a0b1b36289c4cc8a231986251c3e087b30f6a34a41b08a1f13f6354465983c506ae2ddc5b44cc381c2284c3ff8a171a9636a421286d916a227ca4ccc6250b0a1ec45178805196626625cec31313e520060708ee5142518964138a0701c2284c4008625128e30746cd8ee5144d189640080e1142616144138a070bba1ec43e08a2f173a0d840708a130bba1ffc50b8587196202bc17881f113e61e6c31248018b0a0c044ff87ff142e027404c8801144e0c9467c480193fe20a418589f28b0b01f403d807f1e5a1614400830313fd2006661807f00fa01ec79687bf060a27cc4008d5099b3037c69e4cc380fe01f403d8f2d0612289a2c2ccc319b104be4f780e11426026c04c856f0b0a15c4093812f1406282c06f833d1a6e0bec4f982011435330e4cc807f00fa01ec79680e11426209c50385dd00be016c3df861300fa01ec03f87b10f663b945178a1f1a5224c45ff87ab0f8227fc1b083c519860d641ab8b7799fe12f45bb4cf99a9227ca671c0b9060e0b822d3c05b01b6026c04c807b0b4d200641488010672338a2d3c9f70b4e0492413c82719b3366c5134c45847e34e410c48298ffe285c04e809919b1209e0708a1300fa01ec03f8d8f1e5a209c4f78591197a0c844988c2f188a1ec44148a2e988b364c50d80e1104e1ffc50b807f00fa01ec6c78f2d13de36042a884430f4615346c585c2904f35ec6c98c450ffe285c67c81e5119e031481088270ffe285c6bd8c4519f207944678d93018a286c04d80991b0604ba67ccd931436311404e809919f209043ff8a17023e35f267ccc4519f20c04413c33713fe01fc03e807b1b1e3cb41b880e11426209c4a38c1d1d021184209482780fe01f403d8d8f1e5a364c50d87ff142e209c2a884431acd33e667c8c449b1f31143ff8a1703e2363c71cc0d106620bba6c7c7ff142e364c50d8d7d01c21ffc50b87a31b1e110c0bb85c29b1f1ffc50b8b51188935ee6c98a1b1b161ffc50b843d188a2d443ff8a17087a35ec2a8854b002e364c50d805b01aa360e2d88d669af71ffc50b843d1b2631146c7869d1b0616c44f78d7b1b03038450988271b02251a413c5d90f621eac3da87c1145e27fc4fd8361104e330a6c7cd8f1b271e6c6a84d81983a3c8266cc1f119b135d60f88d6386560baa622c7ff142e27cc6ba8a1b1b02289c36c8a23188a358a6c0c9f319fa35d63ff8a170d8e1b245138d53140535b60578875021135a640b8e968b4f169c07b4d65839607da1bdd01306f535762d8854c9a87096c3764a0f81c2284c2b78587141e3f945034ce3813a026c02e805b20121042670c01501b532e619885b101a22dca659c37d19850a461f083e505220af2414c7b513f601fc03e807b1e5a02bc7a882e106c20dc41ac83c513fd) (ReplayFast.packedGroup 6 0x1e54058409b854a3be204cc1cb12f5023e02d8011001e004c484407f80b60044007801312b101f606280ac80f7016c61b405f8022369202ecae3167e34f457a405b80be28ac02e807f00fa01ec2098f2d0852280c3ff8a1701c2284c18180fb144e016c2b787a512622f84617809d140e026c2d28a0b011e10946d485d901321a6c4a188271446287c3db8837145d026603f807d00f6104c79687ff142e074434b8994811f01fc03e807b08263cb402e830301f6289c0708a1300b615bc3d2892f16fa10a4501809d140e026c2d28a0b183224c46178621127620fc62987ff142e268c04f8099011e257c34e86990936074437a894308a20b7c3128a230ab60db42ed8ebd0c2e19442d08b6107660f8a04ec05d00fe01f403d84131e5a0c0c07d8a2700b615bc3d28931185e017c515842914061ffc50b844319ae1a740e88f7105c5026e02e841301f627bc03f807d00f63cb41818a2700b615bc3d28931185e1ffc50b80b919ea074434e842509e1016e07d8a270852280c04f8099093e016c2368ff51415016e07d87ff142e10a45018bcd013e026425084250206017403f807d00f6104c7968303144e03845098a070b0e1e944988c2f093e0f6404e809b00b606645ce83430ad6049c05780db05c600540e8900a8207017403f807d00f6104c7968303144e03845098a070b0e1e9449883d9068213c44fb8d7e81f7017c51584130852280c3ff8a171aa62f8c51180fb13de16ec4fb833d13e61e5c3618a1a81f71ffc50b812f03a21a7421280fb00fe01f403d84131e5a10a45018d53140e017418180e1142602e40cf81770b46282c071853d020614fe43b88f682ef1ffc50b812f03a21a742148a0300fe027c04c849f0f321e5c0cc412f81f60384509805d0ffe285c02f8a2b00fe01f403d84131e5a10a45018d53140e0c0c09789ef0172067c67a88ab10ea040c0718ee0825f1ffc50b84291406354c20985bb13ee0cf44f98cfd0ffe285c5f186c3144503ee0708a130ffe285c2148c971405017e02e807f00fa01ec2098f2d0ffe285c0708a1302ee0dc437a88390d361a6450381d1084a177402f83030dee228c4558c2f16fa2fa44988ee5144e14fc29c80af025d017e02e807f00fa01ec2098f2d01c23504509405d80fe01f403d84131e5a017402f830713dd017e02e83010852280c02f8a270b762f1202ec07f00fa01ec2098f2d0ffe285c2148a0300be289c6a98a0713fe0384509805d067627bc2c480b901f628ac0bb85dd0dea1a6c34c81d1084a2f9c67a40fb80be289c4ff882901f620342d389fb0f2a104c66545a787061f3a02ec82900be289c4ff809d01360174515880d19f5017603f807d00f6104c79687ff142e10a450187991416354c503805d02ee2e2437a88f70d3622b40e881f519ea00542d389ee9053017c51389ff06721e5c5ce405f93fe01fc03e807b08263cb42148a030ffe285c02e805f1052281c2218bcd0b6220e434e856f13de250c41381d10642287c3948d3319ae24c461787b7145e15443fd80af201e1f3a414c07f00fa01ec2098f2d0612038450989ff0ffe285c41489f311fa28ac2c3807f00fa01ec2098f2d013a026447885d90f4a24c45f08c2f12660744120869d066e1094669493380fe01f403d84131e5a1ffc50b82df06c21f3c7a087fb1a8d23c60708a130ffe285c2c3807f00fa01ec2098f2d013a02643d28931125e2f845be88f103a2090434e8337084a361c4f748f1985e01fc03e807b08263cb42148a03013a026c47882e305be27bc0578361066e3794499840691fb038450985870852280c03f807d00f6104c796809d013602640bb85dd0dea23f4498892f17c230bc5be8a0f178e27bc19b8241047e07440fe82e3015e37ec6f24bc780fe01f403d84131e5a1ffc50b80b91eda33d25cec09d013201f46224a0f80fe01f403d841317a523f60708a130b0e01fc03e807b08263cb4467c3090f4920a641488cf145523c6617807f00fa01ec2098cf51e59233e0708a1302ee1bd441c8a070b0e01fc03e807b08263cb410d842914061ffc50b809f0136026402e805b0d361a640fa8425002a036c467893117c213c45c480b9141627bc2d2849f0ad6049a467c07f00fa01ec2098ea91e5920e62148a030ffe310450b482993fe400c04f809d1286330a400c4430aa1104e4008a2708262e7420983010ffe285c04e80991a9120060708a130f32282c41489ff1ae228ac5c488ed18a6200441c4829905227cc1858412907310a450187991416283c04f80990ab61144467441388261e5c3ff8a170852280c2098cb313fe1e645058d7114562e244768c53141e20e40bb86f50d32027c04c807f0332233e24f85bb1a6920e620987991416038450988018c32365a209ca27196627fc507842914061ffc50b80e11072282c2098a2f11e233142218437140e33642e088cf065a1e940f58c6d178d104e5138839196627fc3ff8a170852280c070809f013a026c04c805d00be104c25086991286209c39488fd0726335c3fd85c1065a1042209c839141632cc4ff8a0f0ffe285c2148a030886281c20988fd14562e24636880088271ffc50b84291406110c21280e100b6017c209861299b3289c5038a0b196627fc50780e11426026c04c88f10f4a1704497832d0186314c66c812490731ffc50b879d0f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x415e7a28a5ea0ab1b6400d4bd197a21f3c1cb8c04a0a7153c71680d4a0a3199c330854aa09f0b1411b504d897a1baa238c471007d412e1b883e0a08b4104822504991b2213a823c2a10f1d35b66b68938a08b063c28582af2087003c009893ca083142c0c782af002140fe3c8878905020b4a81ec74b100a1fca81dc4bd1a1d40e6007803ea06f05940db50358026003c00889a4a067210c023503189ca01b2816c16b01ad40ae11f823d04fa0b5a814c06d088a152a813c27d05a940862d685fb0a99407e234856c971318b45c450198e920b1c3c641dd9732038c67a84130bba177c2ed804503ba4052809c29f05a94026272880d201210340b38b7b00d9402627282811c3e01b2801c3390812102c165816700d9400606682ec9feb0e2462682ed019a30ea7f4c391071e01b27e3c5d10b9a04f425a806c98670f7c61982de9c1f0e2c7074fbd8bfa40a27d9c315061e28da7cbc68f1f8e1a127cac7bb15253e466478f2f1f1f1f343e5860503a5098613c82609f130e4c17587cd188e0a1427287269f07079434e4f71901a369a191c2bb06453d560f182ea9e7f1f3c3e58f2f8e36074a12bc25700213c9660287d09e470d740c381489e230e041bf806c9e1b1f44784c38d1df30e2c0364ee18f9e1f2c1c68c04971b2e3417b4edb8fee37ea32ec2eb0cba0bc2708c80f1c2109ce53f8adb14c6291465c8ac684db09cc1364ed7829201b40c3838b049e0d5a76ac0c51ab93b1e75a8a610d8e2c5a75ac6b90da6298a755cb1f0da629aa02dc05b1f652e4e02d8b929d53016c76b4ea180b63c32740c05b1e7d38fe02d8f889c2b016c7cb4e1380b63b6a708c05b1d8d37ee02d8eaa9b77016c7c7447f80b611fa004c05b0011128e02d84a283a7016c0e94db380b6384a602c05b1809227e02d889e9b63016c6dd4da780b636ca6d2c05b1f050f6e02d83da912f016c44b43d380b60f4a6cec05b1b61339602d8ce49b37016c6d34c8b80b6322a6c4c05b1b11328602d8ca09a63016c6984d1580b63452654c05b1951004602d8010801f016c007401380b6004a64fc05b193d1c9602d87249893016c6244c9380b6324a655c05b1955323e02d8c8e98a3016c6284c3b80b630ea600c05b1801306e02d8c1a935f016c4d74beb80b62faa5dec05b17792e5602d8b9496af016c5ab4b9780b62e5a025c05b0095013602d804c96f3016c5bc406d80b601b25c7c05b171d2dbe02d8b6e96ff016c5bf496986ba0d5c0c389689b2f1d3423586b49b27016c02f800f0026004401f86b49b231c143774d8f80b617d42f8806c9b170a0c0fc4d8780b6074c3e68d83850a0bc26c0c05b00263c8a67bc05b0c7e190467b4d7f80b6327c3944d7d80b607c4606869d09c63e226bdcb39076e2ad26bcc05b1f2935c6141816d074535ae066832d05d9359e02d8b6f0dd90a4e3ba82929ab3016c0098f249aa71ecc5914d5182c2250a6a7c56f0f4903c605380f09a93063c70a444d802e0054226806b03f117ee02d85fb0bfe01b26a3c579196934e62f885d49a6f18646b94d35960e349e3d88b049a3b2cdc67fc7b1167131b602d8c37188a33fc38587050f922dbc389816102d631b41ae825b12b6346657d8b031a271b2c5804c6d98da30dc6228a929a1f1bc437582a904b933fe02d8c6d0f9a0e2461b8c451cda2a8c0e984d70dd61d14580879b15321afc67ec795153d33ee35b8a9699a71b1c5294c9580b60044007801311b531b602d8c37188a31b40e987c909ae32546698b0299b31d5466bc6bf15f9334e3758e7d19971e6c57e8cc58e8a330e35f8b0099670eac64bc30f1ad5325661b8c450f2a39f2636cc37188a1f343828b0117962bec73e86cb0f2a2c0a622c05b0bee17e40e98dba986f016c75087ca97cf016c4068da697c7016c38a8dbf07b52f1e19c879515122f1c3d74bcd80b6110c78e86990d3a38b4272828500d92f1e4068bc58f622a1a5cfc3391fc12e762808421097d12e600c84b904bd2e2602d84b500da17bc09b85d0945f07947284943830a250a515c18f030e1742513c13d06b9288e35b8a7c943f012411b45c18092170250dc2cf0821285e0c7868a9427016c3c58789059e14a464a8beb0fa5283e0c580ac94173f7402d82350095281e19e8b72940713e479842ff877a0bfa4ffc0eb010127ee35b8a8293ef083411e49f385060d5a4f7c05b097a12d409e814500da2e4c04149a380b614ac2da8fe10d0a0cec19c804b0942127c20e8c9a932b135c260497b953a2a5c35b8a9883b72a5c0ed8a5292bf175c2e68161028d25660338612928702ac0a34933861a0eac79748fd8d761adc56548f1950629fc3608a7291bb016c0078e1082f305e457c488589ba184a41cc4f909a614c241bc3a10bae17340b0882989c2184a413c5891a31011605c831900891ffe0dd81bd02c60124095476382d20e9a3b0cb9f174d1c0602d80110026003c4a246ff88f6189624e849f09b61132306c04904811826024823e8b470ab402fc05b00bd16863678a6280430b740104511861a2212278c05b02ba01b2277c76101161d8a255c60900d21832010c0210e0110be74288dc8047008c2174295806e0a52214c5771b3910662558fbc88270c1c689417781263d52097c98b1d69040e2bc851081f71c5c7d640e18b061bfa058c41909dd027e2ca8f8c813b) (q (ReplayFast.packedGroup 6 0x29ec6688a40a3b7453c5798ae10aee292a8a7d14f15a6160c51d51d98f6a2a428ebc00f027647568d1806ca3a718ac40191c523a31d143f951cf868204924b8c16912e14736033813b010609728e5ce851421472657485dd15a5471e204840d066e37328e2ccc1232e18fc3f951c3840e47060728294814f029c01d51bf8bba2c2a8ccd19915b146f637582a90de146ee3dc8a96a37346d439a91b78f722a728dac7b9153131ae007808f002231aa8d9ca7d23630c2417051af801e023c00886b9120146b65718a8719a229328d5c1e1039d46a64c2812b066e06ea8d3c0870ed146963da8a9ca3471d7412686eca3430504040519f963e1ae4594519d83da0baa8cdc6b71569466656f86b715b5465e2828cc0a32b09e417851938c5a18a40085191876e2a2a12bc2570dd9463e0f390c0a31704dc0a0918b00d946362e691830ba9462e7688080a3134314178518795ea2ca465a8acea30b41bc7b29183831243128c0ca3d0afe28e28bfcb111496162457044499eea112427085cc993717cc64d517d85921e3a8bdc00f028d45e62f48c9aa2ef0eac5575175a2ea1cd43998b22a2eb2c9439d8b2ca2e70cbc176514b8c5214321a9c41f0de2433c5ae83530bae063c8a55171861229f28b7c2530de145b659c86d7167945ae5778619161945a61ea9141831e450223ad16908ea0f528b4c3d50316063c2b6516795ea2a1c3348a4ca2cb433c12986ed0de212ec3b45163810a1da28b0c18b11b9457e5ca838b1b3945762e286eb0a161da28adc7b5153d306e4068c1aa2b317bc03651578f6e2b928aac16b02da0bc28a2c0892289454e7f489ae87db0fb41f7868ca2a31ee4572514f8b1a15d451e514d8ff6306a8a5c50b002524d61288935002145263da8a96a28f3fa41765047855e411a8a2c08b07ad450e589857b15e9450604481871982175a87ec2cf21f944fe0b08187028d44f67a0838b071a0d3403684d50de144ee6bc82f086cf0d9c59c5139862a290a89bcba9221e173289ac00f0a064032899cad10d8a2caa898ca6d0d862caa897c7b91532294c3618a9ca25b447c572512b89aa107c22351298d7e2cda893ca9f224b1ee459e51239fd20bc2890cf051541447e568857315ed44765668b2722371b0459a4965818e02b200fc01f12c9446655e8adb0d822b7a88bcaa515621b0455a5115951a2a64889c6c11539444618b8aa2a21f330420f8084a21b076c537510b86122a22884cb310e762ca2883ca97153e1b2c54e510586620bb2881cc530ba61edc5648b231a8e2bba880c00f003543fe5a38303156d43f6408878ea1ef43dc87dc7b921f31edc54d50f795461eec59950f596721b2c59e50f3a1ba2cf2862c0a9218943c67258aa10f762cc2877d097167543b65908ad121d71aec59550e99592162c56e49cf95422a1c55c89cf14d5439e557837114f93f3e7e78b208acb159423950e5959e1b1459450e38556438612a81cea1bf0f2c1e68010a1bb2c8486dc6cb1671436656c8adb21af1af452c50d5908e4332869ce3721a31ee455050cf855e0a9c37650cda16e2cfa839d07315c9432e0c781870b9d432652986d3152d431e18b897aa18b05740a350c396922b3457985791621430610b81cea17f04ac096816301b542f65858a99156229fc7ac8a44a1772a7455a8a83161e3bdc5244f4996763d245354cb7996e2bda85ccbeb0fa142de3d887b7166142d6196885aa167200c34250b1927620fc3db85d315662a046e78a469eab0ccc7aa50a1959e428459b50af962e42b63608ac4a1570ccc17550a9963e2ca435e8a6aa14f2cfc57a86191625423e8478aea86cf0d9c59050a596722bc430c8b0ea1471edc59150a18d822ca265bcb1515a22b9459585dd196d427e5928457159542765688b390d822caa84dcb1515ca15c457b5099a1322bda423c7b1108d426658a8cf915c9425e3d98b2ea12b2bcc30c8b10a127299c58d86d316692d0e5a18b1c9e532c547948b3ca1231f443e583831049421659b90851675423e30c8b08a11b0bac178833101ad422e3658af0a11342248458a3b0afa2b5a845c5710aee2902844cae915a6162451e5087966e42163658b1ea1072a0c3658a7ca1030e340364925827a05a41ae491580ce059c0b58925001e004c48a87b511b52496009800f007223742b781271cb216342c8899d0bf6250248ac013001e05ac0b689250f4a24ec41f892f18a62df44988c2f17c205840b385d9029e01a401788cd117e00e446e8e8107521ec4821879b0f3a0f1404789a500fe23442fa85ef133a3f0417c82f7174e1b1c07280e7040a081c48a8d59052a04942ad83310c2e3cb41348f0aa0ff2ec417b492586020c24176892498d731ac480507d80da12d4654507b8dda1c1c64990799af2289a83bc2ab07a941d60c280ab01ed41ce2c38575162a189c57b49af83e20cac179488d902622344d750438022410a838c3990e3a1f32837c94919821752836c5510a9602bc2b7906b97da0b82834c5f31b3a1f2c3858c0502be05a4833c9490baa33042a84f179952324c78b50658866126c2698422a00301b47f49000a0c7078c4fb4c7d8a5631f2830c5a917992ede0f28bb683bf166c0ef80d10a9a138464f81d320bf07b417941df81a2077a82ec2ab0425416e1d0849a9f231fdc7c8505983120d7c6a4827904bd) (ReplayFast.packedGroup 6 0x2a32683d17b0026341a9accab3161a291c9abc19f08a94d561b1831b20d94d4e0d9868aa6a30cdc2074915802224529a7c3cb1a2a020a9a6c7b5151a24bc6298a99152a351c5484d59801e35643698900a69717448628550a6934d249a5522f897a48ba9a5cb951a054d2603387451ace09e4682527780ce49da9a3c0cd22094d161e486410fe547668ec8af4a6870f3486f8013001e26729a0d2dd159d03b6076803aa67f1ed454a533d819e3572217c42f0ab902ce129932f170624f2011c0b3004536262d38d88a6772dbc2fc933996fe1f3a99bc5910b1a2b5a99ac8250f954cce41c853109fe1baa998ca6f064228d2997c2531a754cb65ca87c305961022995c2a5039a0862994c14501094c9e2d8854aa64b0ee473053238bee1f2a990c6191b3d4c7e0678f98a63b2dbc3e842bf8e26257415f8d670de214143b448f9827a23e483c531b895a12c423d4c45988a30da98cc1ed00d94c5e4e192c0a62b2c2c2bd8aeca09f082c8275313935608da988c30905f14c3e12d81cea61b28d43da8a4ca61717ac2928684a6131adc5784cab99561f2a983c37120d94c1640887d3082206bc61d53038b623f92980c70725b14bfe0fb81cb25a54ba664992e8a5fb4ba4821893d04b234ea764c18f1d914bee1538358a5f3092c1ab50678be6323c45787cb187632ac0af9066a5ef1c741ca87d29f83004c7e04e6999261d2473452f59e220f042064c6798ce24c2979c36306360f7a978c0970126196a826cd15209a24fc3848c93097a363c25452ef9e224ac2976c2cd06560e3c40d8408a5931c2496452eb870a4672974d26925d2004281dc01920754ba63a48256a5cf07841288288a5cb0cdc0da8410a5c712f44e152e18f6a2a6296fc81b035a2fea96ec7b515194b6e8ac8fc6a5b312d47d352d7896a05ac03652d5933a17744a04a0fa4e6283c00752d3a0f212d437852d1897a49a49369256a59f01b46bc816b05e54b36470806ca59704f42eb5079a0f201b2964c385059a094c0f68288a58f074c3e752c59b02050c7e69286a09b3454826893ea5873e9c6ec8d0d896a3c4202cc059109a23ac5b0851b1a194b066c78fc6a57f16444f652bd9af24ac295dc707096a149c21f85f109cd4ae6049809507c54ade0078d58a1034ac47079080a56b074c3e852b3a39628142c38a10a5630d641ab813d25594abe70792aa9f871ee47e152ad84a601b2955cb951f8d4aa625a84e6a4cf16a49334d6584ee3592953c17d254b056c0db52a38bd23a0a950c465007d4a7e2588082a53b032c2a8529ba53607cc5ca8f40a5370a0c38581eb03a612d4687529983e64a5e5ca87d0a52b1ee454752938c5a17425aac5b116a94a462b78b4116aa279a947c0cd05e5334e6698a98a51b05842eb528b861229ca93bc0d324ed368668e87b11652368455c528986fe2dea943cd8f0ba14a1609e83a6a4bf497c5b55283907a222a940c01104bd4926141916524923d028afd15f0f9545ae1c58b94a207440c3db916aa4ff0d7c1588143002149f662681f3172949ee25e84230dd6142490452799f4e096c0e784bb0dda0ab43b452779b1e154293ac5d10b9a04f4258806ca4e705145d48fcd06b2175c6c7915902da135c30949898aa226242a54b6796ce0212938c37f1bc6486a800c32d200136060078d80a4df0044009800f206a15fc495526d8e923fba935d0cf1bed45662f5915893e727cc0fa526989761d1c37552678bd2152a932c54b0aa203442e152639f9a363a930c2831b1d497e25b8084a4bb12dc009495980d6256292dc35906ba0a9c12f525985060e9a92bc0130286175a92ac7530fe5494e1de8fd6a39f013c8e74fa99f5201b2928cd7923f9493e291914aa49b09fc1585233a27609dc919524b8e8a2d72924d16f0b923f32923c03f007615b2922c2cf1e220a22921c2790de14906788835a991720346454bc387162f0a91fc127068d48f6127835ea477142c3b352398c5218b4009520fa41e2c3291bcadf15e2104c524523586fa0cbc1ab829d0811462656486d514c945de4b391889df345dc54b44398fa210e477c50e9a1d22b22919cd7906ad47c61bf824b23e143a65918aef21d232d2918c30f06262952917cf57004e46f4009522d858a488a915c1b3124148a60b480aca44f17541a886f0a44b19040a28b9b2269488e10582b0a2fb1d4c402917ca44317342e884d5027a01b290fc3b7156508468708211002148761c587d0a437093c0e752199656485e53686c915a148561db8ab0a427096c1af50afa15e2c6a908c2f1023e0baa907c5dd15b948360a1862d0b9d43868708010a16718ac859520b9f4e0214904c6eb237a1da271dc08b1c75481e0418085010231aa123c247167d48168c6906f1982480e04490c49aaf46f40138d56848f2a8c5958b3914da091c55d520187562ac28ffd1bf15b547268e48af4a37f46fc59451fd85e20bac19a80d69b3308046cc5181a3023ebc2c18abea3f716b47f24d639fd2358a8fccaa1152a17745475095a12a2cf28fbc7b5167d47d6067854ca3e7033c81040278976009a8f8c2c10511007625d801ca3df2a5430c8a90a3db2a2418d8abaa3d732543dc9042a3d309fc1d251e79c7a17328f2c4bb0c521732014caa7157200a455651e38ba2175431f8cc0a3c32bb468d8a44a3bf1b0c51851dd95ae))) (q (ReplayFast.packedGroup 6 0x2f246cf482798be478215cd12f0f2a504ca2681110572209c15f88f4904f1c2c34c869b03a210945f387b921122a3c54a8a91151628d4537861901720c64668882711ee1764456900f1e8142ee1b186f685731e54a09944d02220ae415f90c6857344bc3ca9413289a2f9c08890bb27ce2a644c589d514322b6c5858ab115da29fc15c8a44a7cf4f9c85dd0bb153944be3ca944d0222504c5958b39225e50349dfc70b25361a6a897c79502222ce4a09944d17ce444489793bf057f0afc38582e58d321a6c22081ef172a4e8215fc33d0b7601246f08be722f217dc2fc8b950f8e1f0c15f92e726660b9425083a10de145e62dd85cd107245e2a2fca7b146651760718d3ca8b742245788a49214a346aa2cc4d90e4d515e0f9869aa8ab140424f54518d6e2aba897cae51fb62a8a85dcab5076242ea7edcaf7133e27a45168a4f15122aec58a82b9167137ce7ed8b2a91eb44bc88841118f2a504c404944d28921c1440487cd115e2e5413c8b830bda51443cc827f1bde11ec3c587490506326c47a8de10b76085c3d7849d0222046c37881cf0b9202b401c48f5901222bc38287cd172a4f6c2f694510f3209fc14183610bb22ef46f983170f2651541808f0f0f7223d2a2ac7af092a0902a29c809289151462fb85f9172a30ec3e6827f289d4f869f08b0aa89f1e4c6f7852ca89b1e5487b4df3951e2a545488a8b154628d430c8df2a8971adc5215449a6461c541ed5189a3122c62a23d4470d921b04533544795961b0c52b5445a88207c4120823d058a0862a21c6c1151951060f58dbaa87f1b0c52c53bfa77e2caaa1ec4e10d3150ee1f9823ea35b46b42678376a8730ce4016476181720c1c3b054378d8629aa503c5bb140d50d640b8b9f05a2123c3c94d698b7635a2a19c5b92861300e2dc8c02a54b1a2c95285ce9ebb1c0c34c869b22563d72a18c33d0f5d50562e885d722b244ac38c86989def50541868a32875f20542da852b0f5e1a343428a0b036245645cb872504fa1e4a15cc3630ae2067c05c83191dee32b477a83af075a228c4558c2f18a6244c4618dad07ca2d8415c8ebca85f0ccc6be542d8f722bdaa15d12b0d3150a63608ac8a84f1b045525425a256508e8de942181321bc2a0fc7951c6d50763618a52a837307c6794c7d902a16d43d78c7d1415506635e8a669d2f20642dc8e96883b19dc20e54178b9a17441d090750b6a012463b8683094133ce1868cf2a2f30e8424b84210a0211ea63ec8150a5631f43428121083b128424f841d22f1282e40a852b0d1a1a140b39159036e02240438a0b1c0b1e4c3c887090ed5362e168823f048207246c581f908220a14702467f85a208fc12081c904320ab415587910cfe103aa0ac303060e28daa05cb1f28162ca2511ca231505504e3ca93f8a7cf1adc9f34bbb96122eec58554118d9a2b1aa07d1b51655503635b8b20a8171adc59b5409a80a2c7aa03c0a902ba035aa02c6bb159d500e3da8a86a8032a3c3da8ae2a7ff2a643da8b28a7fb2a8c9fdc7b115414fe671b9120a7ef4fcc9fb8612a7e713949f953f782da059c20853f59926184c9f9c4dd0f254fc623d849a91c30e4447053ef96521ec459553eda14e461a85dd0bb15bd4fae00b93ad0bad4fa66ce932303a54f9e5578a9714fa2c8456c8b0914860ec477b53e58d9e29b2954d2a925694f8e9ed880d065e3e229f0cb0927bf1af452f53dd8f722c829edc80920e22e5479f4f2f9e5e1f3a4dbc9b711154f667878a6ea7af003c48053d58d762a329e9d1b716714f4659b8735167d4f3e58d873516410b964d5824d12ba0b928d3c089234d4e069c08a4ca79b139439648f595ca2bdc47a8a4ea79746ec59053c9a2ea1cc459953c78bd216ac2a55101802244029e2c0f501594f0e35d8acaa78309f413f82f0a77f1b045685363801e4d8a9deccfb15394eee0e4803ca1af435c56c53b984fa0a0c20653b78be60f4a991c71f26454e469c887f2a76b0c145424d518b9a35442eb40238176008a9d9cba313c54ec65ca87c303e61a7a9d7c7bb14c94eb628284c09823154493b8c0518221f429d5cc050fa21a7c141839ca7532c340cf8a46a74f2ad43658aaea74b0c3c55953a38112005c25b81470bad4e867a085d10506057c036539f8bda1fe41e9539d8ff6366a9cdc4b50dd54e661d5807ea72f1b6453253958a1214142118084a7272a643628a8ca72317a49b7538fa2b21742703c75b1c0d36368ac8b890b9902ae0558d8d0bae135c2e851d784ae475c041538d8bea363c44f8ec504ee1bb29c5c4bb13854e263da8c94a70f12ec4f143a3971e09e41d1412d8302062c09651478656451a5d1c4b517454e161e383c90e014e0e1658406a7032b8c57a8fdf150d4dfe3a983c70fe54dee38a937aa6fb0f349398080a6f71fdc8af53798e321c9409e9286a6ef1744345917b82fa056c8bd5375895a01b29b9c4d70bad4dc6796836b19294dbe2e88551030e43129b6d0cf0dda026434f5225972a1c74760504d99ee1d4c1e5904d24c64892946c4bb26d64a345b6531789764c5a9a4c70526914dae6499268a6d317642ea536795c615d457a53658f662bd29b1c011002624029b0cedb172a1c741c58d04a4c7171c931520fa41e2cc29afcaaf16122bac9ab8a42a6bb2ae45898af526ae29329acd35915dd4d6e54c8a91196a) (q (ReplayFast.packedGroup 6 0x51865be8c531832222c2ad942d840a0a52a07c111153e44943da8b3b168a1eec9a48b2ea79317b4405870b0f95454619c87aea227104c5274cfb8b6a519a656cb210e162cca639c573159d0fde2da88150f5e14ac63987930d36004413e823103e9044617281110c56503c17281110c5632b45518cfb103241142f68c1b1916087454b8beb0d76137c1fb8a8c99f72a8c16d90450bda202c3e587cf050e0e740b28cfb151a444ca2986bb152d33ee40580b5153a43dc3858cfa995b0b94088862b0c521854a3794611959326664c8af087ef16d434783f70f5d32b640585ed0f961f3c143836105b636ac1ce816528e24544a39852f0d1e16e4a1687b915a24f246565473901616d43dc9466867f0cfc3d75471901617b43e5870521ed02d62da80b4a8df0b94088946d8c563c12a35c5b50a562e7ca34c04b1fb9362e19c8d8b173d519e04e87ae995b2aec6568a4e98e720542958c72a8cb0b1c3c546db94c61b6c5634e01902e0ce41688df10c96063c70054638e163bec04c86ec9b471e446d1878a8223044487cca990f2a1ee4595411182221e54a318aa327fa2f9c87c54638f2a3c14a30cbe721ed507ea0f8aa0a8271e5478254039fbe293a782c7b51e09470668d8a4e9fb7003c009940282230b9430a81111fb62a4454e8a8f152a2a2c2b8879515461cd44fc896f076e0c0c6cf8951107a317c60c82f705f2156c103820523813f6e172811128260b6c3ca83171fb6060c3dc909c830716ec02484fd0c9606340c18c769fb70b6c3dc8fdaa84b003c00980111255504e3ca9150a80700444ce53e78e06433a9e4c8a318a615ca88dc4df0a613dee16581ef0c190b96172911b0bda0ae454f8f7b163a4f24597870b109244929e4c7bb153d3dee88d82b9153e1a447bd8b44a73f1104036536d8bde227a996c5b70a5625328b1c70310061d143f987890dd64db4295912aa2370ae4668ccd1153d0b9615c8a9f22360b9261fc527187d02ee05d85df0a75446e3da8b3b22361db4892912da29a2d1288dc7b516762ef459a42e585722a7c3da82b9164e2a7c16d82e5159a2cec88d82b9153e44949a4916283bb15c40ee4cb7a25a32da8d4c049235144f6385913c829b00540a64c11a762304282cc5f320b140260c790088f931f246f64d6b872235aa0efc33103bd47763b6939e994341a46504ca5901e41c44c08f3e911b204c4468ca517d541fe17c80e701ca41fa147c319051d10be2b8842e80b33a1402c41dd860e07728d7c013235d362e40d8d8a91f323e40364a0f828a283a8d4c5b1235126de18189b6a01f019c96d4ed7a11247720a6ced7029919ce2b8900e883b19cc20e51859d524cb282cd18521fd31ae0098c6aa013021c82c47c98f9240224f7c6e713dd268e40b89a29b0f01ac6c34b9384b62e4a604c5df1811145e2b88516a51b18fc94653b1a7624fa291ac3c1246949160359244a46701ac91952058a9248125dbc019176d01162c480449427206c5094d378afa34da213c31b084d3a766508e9ca63f16b498f533d8bea4cf2734c0671cd115ce2b98cb4a69f1d749a7539f8d464f228e6c13d239943f638e90fca26b44d45d44d7f89ca35fa929c34924a53bde1ec8ef6a5ef204497b537f900a4dfa8c0c62b273d43fe2f9854aa1a70b6c87f45658f464602263c5070ac912e604584b8882f131c20b4da590263692822c7d521a51fc63f890449d9b05f4766497d883e25f2754c2871d513dee3dd87b9165e4d2459e460d866e18326efc0bb0bbe3fea455c093012a0f92172c2e51bbe0ae45888a85156e458c7bd88aaa01f02ec2ef8ef49ef743fc5424be98c36065c32b48ab86c62b845798b450e161a6c34c81d1084a110416f88ab17d236a47bcc5d92741377e15c8ddf15322a7c783c6bf1539377e15c8cd10f6a1cfe8948b2885cb0ae48078ddf0e0a0b9454c8a9f151e2a545488a8b14de118418d893117c230bc35c8a970d361a640e8842505be3de46d443b987721cfc3ee42e58572403c6ef93490e0a449418b915105ca3dec78342e595620b948f0c6b9155d3dee7bd8a7f0d720b9453e4f7b86363b944988c2f1992074434d87b916561ae45904ddfa01e0ae46ef8a99153e2a3c54a8a9115162a6c537846112622f843db8aa30fee1ae454b87151b3a1f2c2ec8b951b520a0c7734ddfa01e377c7bd87bb16193dee7bd87bb15653dee7bd87bb15013dee8b182b916820c6c3d28931185e33243dc81d11ef62bb457b87f70d7251245754f7b8f4a24c45f087bb21ee2c8c35c8b190e2a340c35085d91ef545e63fb9448a2c70ae4897c7bb165d377e80782b915c22b6c6ef87f70d722f8c56c500f8eda0ae4897900f21e144be5a089f9153e2a3c55089b5152a47e45488a8b14de0c6c6588461126232be0108caea01f0ae45a0900f218f1ed455c50ad8e0649a2807d40319a20c6c3d287b512622ca46178cc903a21ae462a8b1e99a31ed459d42b9a82633443cc82b899a3202c5e4c5ed07a50ae6a09944d022244bc15c88f5236e33440889413289a44bc15c88f5179246da668cac70d9a2c5a5e4c8fd215923d63858699284a1a6a15cd44d02221e54a0982b9188a4efc47a833522f22e543e387c305da0bac061827703ce2e0c376808322c523d6a09944d225e2f9c0889089236e1ee454c8a9515222a2c51a87350c32) (ReplayFast.packedGroup 6 0x2b423b8d3210ae22b442dd8771167e514c42147718f7e33e421287708fff2cfc8538d9e808f4c84527402980b2008c3d182e51a96317c0238aad0ae21ffc52a86c3156a514c55c8029084a3d7c4bbc7b315651ffe55687ff0ae61864439c79515751ffe556857114e22a9443985bb067a1e5455d81830c3234f42ad87b701be1144559903318ee42b4a2993bd0ffd21ce5568a371fbe177455c8d9d28ba2aea023cc5f00b2008c4bb876d0f2a011c53d8a890ae2186469e8d470ab6037c53984510d862944819945e808f1e8c17285d312ee1b0c02c879518be20f46a58571181e011c53689f10c3251ca023c05912ee1b043b68795004621cc0235033867a01242dd8c771f72127c3ff8441011214c2439c5711a960c0c4398ad10b76210e77b84251b5214f42ec80af10853bde0248fb9094213ec6538530808f01644bb86c10d861e5462f85711f0a0c0c4398a2d008e293a439cc5f107a18647f386a70ab5210e19e8049030616ec2e890750255011e0cf857118be20f44398ef701c601842af84a7020e186c353804705fa210c1d98854978b40cc083497780461e544bb8a831512514c5e249778f2a0164011930912ee2c3ca298b1292ef317c41e8d4b0ae2303c4bb5309a6121ec458a53098f7e352c67c8425108e3d7c68e4977a612317c41e8976a64704f41af5309a8a6288459c90a528e525de5148b3f214e51ca3b8c5bb1bc2012441184a107771e0434c405980462b6c02c83bb0e6a1e5457243bb8046016455387951c662b6c3618a590d822af43b683bb15ca1dc484443bb95ae2b6c57286c314b24c844ab883f12aa244c3608abd0c321db453a89c112ee0eec51d8771857e19ea1ddc319033e19643b883e507c60db41b783bb264936be5ff87aa9b3b1fd44d2cd9d13274c8c784405995be514c6d78ae28047008ca0f80230f2a51bc02c8b21162e2abc584908f279e264c4a88d9e93272bac2b88a15130e51d458b4059804601648cd419b8bbe066c32b40598046016498443b9896a4b6480689a480b351bc0118795283a01641dc89930b413e7e0cb865893271b345858b2b0c322b1c3db8b23057e2914071804487731adc02c40458ae201147cf855c80b3008c592941900461e54a378b0f214a30242b88b25167251dc462891112a21edc59688fd00461e548528b2516720ee44ee8993161e507423e8d7b0fba1cf415f8a49033e373c7a9836d00b10afe0c182bea8ef15c4510899328eb20f462f94738ab6117422d946ca8df008c8cc546d876e0c0c83f542d8d8629828cdd19b15614c269848aeca2d71f2c8b587cca83f29f44fdc9fb14fd5076011879528271d8ca0553d7879a4f8a84dd3d727c64d8c5cdd09b028a2e6a9f1c14324264d3a9ebc3cb21be0f3400993d6a69f021c320922526f94d0e1e583cd00fd489625e9256a1371d7412c934f097a1bca6a0c3cb26851d8e3d883668ce725649e640238f460b940118809244a37ea011c79527c6008c3ca87a305ca19cc59f8b2915c62c7c85b84bb0ec617642ea813d26d51d8e8538a2913ca266c55c8b13167e2bd43b68d4080471e549f187a305ca1e5484d864b031206340c786150eda008c57a8b3f16262ca45718ab9133627945148b1f216e350490985d91eae12f46668d491f9a1d8c056509b8f2a426c9f1ca8723871ec4544509b8f2a1e8c172867315ea2cfc5898b2915c62ae458f90a7216e15c451489e513361db41db8d410bb22ea40a989450382426c4a887dd0e5e34c40338fc6a1370c0c41e8c5f1832222c17c91c30ab5350618183b70ae2269c6a0891112a219545f483b90fba1cf442a88e70a36132c4768b7d28c2000c83f4d419a9620f462f8f131832222c2ad8207285919ce3ca80238f621db45958abb16422b9458a8d41149e0dc42ee909b145a27a44cf8af706063bd433980231222251c5f487c106e64f8c37e884b0c2e215410383b3111622c4617802105bd4f8e05789a715a2195c0c98a071e01008e572909b162a177477a8a2d13d2352c340909900460b7a965c4bb25964daa9eac7b10e014ef604381430ba2175c26b8c2d12b2184c1ae816b141e3c3c260801904bd3c3e25e825b01010ae615c862b1e1e29bc55193bd27c641129dec2b90c522a6454b93bd26b64f529f1c80b27d14d6e40a85b50a561ebc897cea11fb93c3e78782b90c5644bc2f6880b186e43da897d46d057144968cd8aae9e1f0ae43158f0ea1f30cac6be42e5a1f22a7c17291249e5f07c4a20907085cb43e41728a8526b62cec8978f2ea7bb2e542e8512f953e4efc8975071848208f414f82189e5f43e41728a8526b62cec6818b4499d3067c1868cf319d21152681c7f720e22e547978d02a6b7456c87cc2e526b643e2692c6ed01321a6a188ca6d149e4704100831101c634929add3dd26b532de65b8b38a7bb1e549ee93fd0f2a4f743da9120a7bb306c5f393e2a6b729bc3ca8f0ea1f343e417293dd14de2a445478a950ae22a2c15c861528262a743ca8aa30e6a0edc3ee895118be346c9ad8a3503065072a09d3db283d4f7617287951e1e504c9ee93bf21ed374606180cd11c630146e853dd85ca51bc3ca93dd0d6e1ee459c5471866a37aaa37c7951e0a4f6c787540f8eba201416487030f150b960888a9f05ca44943da8cf71676503c3dd8b2f0e16468c5ca87e10f95)))) (q (q (ReplayFast.packedGroup 6 0x173448d8ccc83071e8c1728023106e15643ca81828ab3096c5d6907b0e8e00440a1835d260235e20c1c023106e4f6c19187a305ca2eb40c18559028a31dc51b808917ca311406387ff0f5229cc997835905a64fd451547ff975a31dc044814517ca311406380af2112385403584b520fa40342eb872f0bb218543ff90d88ab3060c3d182e5004620dc5d693db0646156425e8b5d1eae02242ec895924ae07dc16986151a9245546bc84e1138e11449fa87a913ae02bc86c8c5d0ae24f820c1c7a305ca008c41b8bad27b60ccc9648183028a31dc0448be51252422462290ab1c2a02bc0b48707096a41f491385d70e5e176430a8e330fff14ec4768bdb18a61ffc3d891c098ef05141ea800f226a0d647549268925305140448be5188a0ba469d8d49125131160a280ad1c8e283a5f2c0c301d602b20c1c7a305ca008c41b8bad27b6060c2ac4bad8e92096483d4183897a008c41b93db0f460b945ae80891eae495c2ec86151a9235e45d184e10e5e271c2288479030642242ad8c5f122225443ff8fc50cae1ec455d819f149d1ffe3ff8ab896bb004c1ea936b00d24af241bc795106d2ab65cd801121be4f8a552cd4907a929ce0a28d7905ce12d40568e470bad28de6b281f7050634ea456c389115a4cbc707808301020f5241bc3230f460b9401188372826262e12d801507123eac7aa835d027a2dbc8fe916525fd20de3d182e5004623cc4c58a3705d60bc419a940706ba0d64129825907aa20dc044808114561da40638a55974601b251bcd79070a12d441b9207028a254c2eb801d2411262e3d182e5131607dc6b28285050645941ab498b8f460b9419981ed106e481c0a2895325a624a400e864b2412352425a8d7892a71cb49e687e6925305147e392730bae0d3425a92cc906f12f441b872d279a138c0a98f57123739243254837897a355c93d91bd22ba20da479c389188a23cc47bc7a905d523ce47981f7050a459470748f383da22b65ca8c4d0e2223e2191c795064521ce38b8dbe908701a403387288ee7019c0f98b968ee335e4036813d24b51cee806893c88371c5c713432386461e8c172802308364352353d43f15bd0c8e3d182e50046106c19190ad1ebe1c0c936869b03d607cc35392bd1af201b41a983d51a9202040638a0e8d4f12d421d84e1201a15664a287b112790c8e01187a305ca50bc20d8731257a0ea439d87710602174c2ac8aa715be296451d8323205e23022acc5710ab21a9c5588b2b148a186469146a78d4e2aec3d88ab88d4f1a9c59c8a4f14da038c1008323183e0bf23b8cd79257a385417681f3280e41e4036825902d6031c1ea8f0f0ba91cee19a86528e631c3425a91bd2412355c8ae84190bae051490546a78ae2186469187b11499194e6bc8e1505da07cc066806c8ab315c441191bf0bba2ae49e890a70ffe254462f806127da51c452644a58e1a41e220dd3e90712367401483dd0f8617e45ca927d23fa051469d8c13049645a435043dd87123134602871f0e4204f483c8c131f9609541dccbad07a900a6385927d0d35008e3ca802915ee008c02cc7b115e9008e0148af700461e8c172945300b20bd63db8aee80b31c2c02c915f0f8e2e54129916f22ca0ad62e4835a80b31c2c7a0922f07723c22014c02300b200a453f879515621e8c1728b2b056a0afc397945322ea1c2c37586ed096a094c17a42b596562c2c15a82bf8f622ca215acb2b28a62c9430c8c090ae228644ea898b26420edc181895112a625544ab8d4b0d0220f462f8929122620fc60c888b05f2156c28b826901ca213c1ee8203056a20c415f84151b510f7650c898b109e156c4ea812f1cc211646d6865510620afc1ee800c857f17641ef83e306c2194c3b987d08053008c3d182e50052129415f841b0e5e1cd439d8b0f161a1c0c856869b24da1bac3768fc104ee050c787907d277a35240c69228857f1e8c172802300521294353879500b215c401185590f622a241b882bf128e352c3408cf9198e1bda2acc7a305ca008c01484a50e5e4f4459f90a7221238947af8703215a49b434d8b5d0dda1c0422389bf277a060c6b98a4c894b1cbca298d9d0ab22ce48ba870b094915666ce94530e5e1a44398873523ba32b4252c4a528561baa014c0230f460b9401485590d4f2ae43d888728ab3514c6ce8ab515761edc5599427094b1c2c6ce8efb0d32110492482f59e124a5a014c02905e9106e3ca8b1485eb1e8c2e982e4808b3f3412f40298f2a00a44a8841b00b200a44a88947004601143ff82bf8bba1eac37a82f4808b0114014895100460afc99081d8808b1e54022802912a2106e9908a88808b008c0148951128e0164022879508350bd61b8869b05ea1a6220dc6c1057e1ffc1b885dd0f621eac59c86f5108e3d7c34d82f5884a074467c8be50ded0afea298047967242946bd87dc808b1e54014895100b20afc023819f063202e42b880e308aa01144378b7d18a615642af42bf80b2008c0148951128e0c0c3b888f7115a0afc3ff83710bba1eac7d082de857f008c0148951060601643b888f7115a18845e7857111da314c7c28b7d1832246c4798911118a514c42186170c322b4451685bb057e2ccc77b84250ab21aac2af820705ea2ed45b082690836129442645598d4e156417d48439d0a156c2ae845108ba116c06f946d2066) (q (ReplayFast.packedGroup 6 0x17348f28fc7089e00445c9926b050649e27efc0231a12388c7ef90d4a06707cc9284fdf80463f7c1ea90cf0e1e4b6a7efc731004649cc95892bd1af62424909813d113e496434d4d7b897a054c8ac8ea922dd271e90a8d7b076e5142227d207097a054c2f5844f13c6271c9ca84789f4344945584f019d521a6a77bc6c116713b76709806c9d0b10a434d4e3386be389e37386989c47008c68481430ba217ac8ac8e8121aa385e8b282531d520d72709c69d050a1a62700c143252537ae6ce814324e6484c0404d9d810e02249124d739f9a45649494d09901617b4684916b0b4e0e3478484df17821a2c342920d0b7206da47ecb2911fa2c7a36ad425256e1b549b140dd828a003c0568c7702d2037242bc98f13b2287442b4987930e274450a8856925749742eb49099212006c360892a9a7b2a1c5268d23860e33d2663c219047d1f2640687c90b4d32de8fe8c8b827a31de97d835c85a71e4c3c482a305a5311635d8b20987317e461d48eb91d6146a5f2c1fd03a208ea5d6c49f093a136c2984b5da3721ee48c887dc93af0ccc79746dba88e1b6c59249958bae26542e8428f8b120a3a4a0c30305f124a648d87b7243d21de2fc8b95180a386a011c7990045209e14181fa88530a1c1d3435389c6113a19dc28324d50ad699d916a83bb355c41b85d480b30ad48b740238f2a076457b802303ba2ef402c41dd83b2077464c431188761a620eec1d915ee008c60d805883b31e54011833b177a4fbc0ee8023065e1e8c172837d05da0cec40b92351c5607645de831108520d74a038d6928120d4c35d88268853388c6b2431186fa38ac5de85590622502421481f70e121ec40594311865e0df41768e2b1ad2501c1ae83111ac907763ca802306762ef486a802306762ef40ee93ee86232ef440b82d1067238049fb92cb1f8e174403580670e120dfc0a1926d0f26104402f852d0c1206e20eec1d900461e8c17281dd0986435a0eec33b03b2008c3d182e503ba2c249ef8bbd102e0b4419c8e0127ee2ea40a989411f8e096c0f087092489077619d81d900462ef43d182e50692077421483530622186478043118bba269c2148571104e35a43d88310904f1ec45684429977a205c16883391c024fdc0a992cb1f8e1744384837f02861ec497e41dd950e2c7c4cd90a703ba35a4a0243538f622c8219dc7950675077651481dd14990cee1a990d503b2008c3d182e5101a322c1c185a71dba2e54140833b16122c3c9f086cd067246145618411078637840dc433b83b2466401187a305ca20342d38c8b172a0a041a981d906ce15c440685a70bb21864494833b0f920ea44eb8429104e2542214c33b067218642b889d710ee254462f842923be516a494c571101a169c2ec8383081210441d4819310ef186461c89d686a71e540ec802317ce1d8c0ec940a83bb018447d8903185e21dc0ee41d980461e8c1728c1b03b238ac1be832f03d607cc5ae88170f2a48d41a9925b0ee2051438b8ca70d321e2421d80850ed50d4e0f981eb215a3d7c3818353175a1ec449e892925f92eb64a289290e012d763ca802318361e8c17281d91c5607cc197837d05da2d7486a46a78d4e2ca25aec37d0e624ac403684f107860f040b5831d14e71c0451bc7b120850c7625d85d483b31e5401181d918361e8c172831d21a9289e58687b316250c7660d90ad1ebe1c0c936869b144e3d744df8d6910e610dc7888d3b14e62d7418e8fdb146e26725aecfc1146e250218ec7030d3607442ee87b1151229b418e8a4e94e71c044a28a3787864b0a513c81705a250d4751879283b31e540ec46a7a86e2cda0ecc023183643543ca87a305ca008c0ec8adb09861a9a0ecc023183607649f748f38e624bba41bc13d113d076641b802318361ec468e8a8903b2008c3d182e511e6096c0f292791c2e227c7888a2691e71e8c17280230f623f1460d87311e224ac41e183c12086086425d88f30c2a17344c5c5d7027a184a479c3390bba32dc5cc8a4f1bd60124a1d48378046306c589857127a22cdc3618a6b0046306c8538b3f0f460b9441b889f0e1a0e0409e92b106ba0ea437387dd0baa25442ec816b02ce352c62f9381140e4fb241bc69b03de1cc4788806d256249ac09e83c30e0212ec00e85d683072ab49a7903480471e540c18af705ea060c57b80230f460b9441b805886a710ec1a992bc906f4f6c01488f300524f6c4c54323811e4d8c35e92b68307008c19193db03061e5486a45a1946e20dc2d08b16906f20dc51bcb1b28322c9241bc6b728590c8e3ca8183064643523ffcb2127ca2ce2191c7ff06461e8c172802307123d545398a37106e37ca51bc0150bf22e540f391fc906f0c8c3ff80230f460b941c48f5527c218640c190d90ae229cc00c8015189a36f48fe81e7039641e4a2c8fab09c6137c1d490cb07aa275c045895108f6317c41b84970b76384a3ffc1830ffe43524ebc619123520de2ad909f0d6e50423ffc7a305ca008c1c481830ffe051469d925b1f9609dc47b87cc8fff1e8c17280230712060c19187ff21b220dc09e91fd1aca07dc7d58285075231343e685d927c215c43d489d7015e28dc30c9131214929ce58b942d163528de29d88ed17b63f3c48dd1750fb920de92d835d00d6019c6b292508fff1e8c1728389215607b45ca877124b6313427184d90286) (ReplayFast.packedGroup 6 0x28415c80431c560df419782ed01ba3a5c026940706ba191c6b240dd86fa38ac74b81eb03e6501c8ac925b0baa44ac7af40438572028401180dd07860f046c58023102a3a5c0268647008618a423b85050cbe37bc38c872522b206cc149404380863f6a23bc5230c521e4416783f122b21a2a021ce59206a50940478f2d256e038c2bb80b9060e010c100902481bb028401182b908ee03746c5435186a2175206ec2c90046205406e8c3d05523c441ab44778142008c23b82b90daa362e0788c848dab008c40a8e97009a191c7ae876b0c52141432f8c3d1bde3c446ed87248cbf0b3c8ac85cc88ef028415c802301ba03c470888151d2e362c939865f01e6372c36a85230f221e2416791590e5649d425684768cbf362c6f586d50a46197c3c44d8b8c5218b436a40f1902a362ca19804c81bb008c40a8e97009a191c06e85291e2203c433fcb770d3503c62948f110e321c943c29159036604f44b8816e81bb1e443c482cf0e2e1c948ac8f11036604f40b7868b0d1e102c94980d901e218a406e4647902a0ce433f8b9e85730ae43238c849b430d641ab813d028a35948fe4c9184b2312251cc13d08511996142925088ef11dc927465fa01e324a191c6290c5a0c8a323c0a10046384440a9433009a191c314862d14e60b1c32f83330f5e08fc33282ad0f21197e05080231c222054a1986470c2a18a43168a73058e013415c865f0752179483b82a728ca380c11d828500da04f41ae8361147223f232fce11102a0b1c32f94651c0632447ea835f04b220ea323c02301422054a19804d1c22191c04382c71b420ccc11f824120ee082c0f692730106375e8ac92749b43028432382c7010e008c40a9433009a0ae47088da10bca41dca328e0304760a148ac8fc70e553686050864700462054a19804d1c220b1c32f94651c062644648c13d00da10a497c49919d02174232fc08701160aa42d1835f06ae08ec09e92588c8f008c05088152866384415c864706661ebc32f83d524e632440f681e322b249d44c8465f8112050c2e891590ce20b3470246478046028440a94331c22197c1ea86630a46191c2f79159059a37bc13d8cb788520d5a32fc0a10046022432f876b0286384440a8e010bde4564166878b18e309ec214835c8cbf008c050865f0752050c0448815286638442e88d8d059a094c702835d0ce20d843d78a39013b02745444a398f62211657a8ae3150e1d84526465f82862054a198e11088f49cc0798191034e3f5215cc0230142205422386290c5a211432f82b9147231c42f282a1054e30f43c5871920f131c665b813d280e1c94919806d0a5231c461e4cb786b20d7c6bc829d187928e63168815067e199451c85e518e70a843c8465f908a008c223862d0c52028440a8c031eba0ae451c85e505421e4461e878b0cbe1c9409e85d52256130400c8ea69473384451c813d172e49645bb4a399faa0d7c2f782550baa44ac75348458046111c31686290142384440a9433009a275c33182c7187a211409e8c730142008c70884470c2a2054a19804d13ae18b43148663089e42dc47ecae515ee444c544444f8e0649b2223c0a10046205422784470116148c1ea88fd1472191c2f791590e4a37bc13a827f06ad23f629188152866191c2f791590e4a0b346f746478d164a9c2e844478046028422784471c2223f451c8da10572191c2f585ef22b235548194647902a2ea43238cb703d607cc6eb4e27975209541258dd7a4ea020a323cd79070e14a43234da19472384440a8663067e505409e8725172e1a6492c89bf22560d5c2e68671208d28e60278e11102a16e46019415027a41d46f48725172e049c34c9259137e44ac1ab85cd0bca0f5415086790f2123f60118815286601344eb8663058e30f442285ef1bad2116163872500da51940f785a30475198e03f8701206a3f6c8218e59108a3cb2223c8151ebe1c0c89592d1193a111c29486850b724a92227c0230286505215cd425011e1b2495b40a180461e8c050811182220ae2050c023089e18a431680a1103223f433185eb22b20b048448c6a85830b0497a48fd8046028440c85a711fa008c05088190b4e4354050844f0e623c440ee912b0b96389c1ae40a1804602842f68a3911f931ce1b08c769473008c05085ed22b2113c2f785c521aa104e129889f0de1028663990d5089e1854050802310161f3c1b08389082616e4a1886da882742bc88c88f1246e1b3455f8413147131ce050802311fa14be40582b48143008c4c990d50046264c227862d0c52185439881dd0a5e44ac2e58e3307520f54153828b219e31dc44f83611af224940b28c7316562b9457b899f145a447c55d8a8901421d8452740a18b721a3c3d481290d3a03dc0e880a128c2228c37b4c739b42254462f87b115ea2b8c6398b289327202c4c987ce889f008c684844f21a9427e1be82eca1131b6c19c82cb03de3a5c7efc04d04813b7670986991c471364036444f8046342422788fd91fa1ec48764e17948a512c524444f8046113c40c87311c2e054c2238837097614bc34581b31db920de0a98ba9241620dc2e74e178e6217bc8ac889f04a645948b785c92481113e0118d091c463f7c22790d497272c8c59686b71631113e22785eb22b2094c5c985e507aa459470b89ef13c52e4e9588e811d521724378444f9752))) (q (q (ReplayFast.packedGroup 6 0x3dd43794a0b86664baa4fdc2f9183e412a4e3cb0914862a5c6748aea8013002487f49b7a3c6154206ac97101a9268e3ac86f29327175c2e68161274525d60a183cd108923f63a58d9291e71374298489d9d521e32422c08700891f9e1db8ab8808b01141af47c98f2e04423b3ca7d0ec72bac3348a428e672bdc5448669149d1cc6572940315ed1b5612987090dd91a9e565873315911a0e76f8b208c8f05143238ba88cff1ac43c6466580d22272331c24f06b9191e9b98d5489df31dc507441d855e1d9a079c0f3037e06421fbc7b7159101662fb8f09172a17e45b7825300b10fb630c8c6126410ebe5758b21211e156a1a7c5d1027a301434c87d10647110478441118f2a044215cc33d0c110aa640a9432846b140424b421780920cf485f41118f32010a06ed27f06ae0d7c13f92848087008c3d180430221028640c82348087008c02185b50142085c7f08d690a560cbca35862913460fb406e42178046028440c8043042e08d6197802c842f008c0508819008616d411a83c30782085c63586290a3e0fb43d7421787820f0c40c85b522a2306c01682170c5229ca10bc3c107860fb428f80130022003c95b8217011d08d601180a11032010c11a82a90c5218b463582b9058320642da91511d2e51a215cc5250cda3c441608c8b00d90aa605080231032010c2da87c9046a0aa439184ef24e64c2c788899106ae050c09e89ab00da49c48f89207064631aa154c0230086028440c85b522a23a5c02592ef0bd614948f28fdc846b008c0508819008616d48a88e97009623cc06e86290c5a3f74292866d1e2210341ab829d04ea4a0206ec5b5103245449858f1113220d5c09e89bf00da4a2434d40a18046010c2da80a1102a14ac3d7823501ba4d6c6018629141508d6153862d03021a3206ec0dd0046010c2da80a1102a1ebc708852b069e31f4314862d1fba0ae46f082350cc61e443c982a9107632da1a7c815075e18a431683f70e321c948ac813d016a07760b2835881bb008c02180a1102a14ac06e81dd18fa18b4153c5e518e60f520eec3af0c5a077206ec023008616d405088150f5e384429580dd03ba31f43148fdd054e0ae619f8121016a17ac2e38e80854f378411a86630e921e420eed0ad0e060fda050c1dd0b42008c05082b9054e19fc86a42a7804614bc20e834f054e35e43968067265e1992153c5eb096a48342f283d5054e1bca20ec731069e1c3c8ac907904b21b9c90683d485730774050841d1b420e2415c441d8142008c33f841d21a9111e6bc8b7b0e51107639892bc86a3501c176434fa19e45941ea9159056318b47e341dd8142077402142938962139a0eec023285e1d8c2da942f06661ebc405940a8143010c01180a1083a077414982b9101617b43e787cb1e120d3c3f341dd883a02841d480430046193c0ee8351088e0ac4873919b06e227ea20ec0a10752008c33f841d0d4e1ec45958b3915762a245368371057608044db441d804619fc20e90d4888f2b9457b8abb1512293c1b88760883b008c32780a1075219fc021829306a21074867870f113e456409e85d10c2a31dc1b087b111f9107601180a107aa18b420e870f1b1910768b291591c010d4657a8ae313362cfc5148ab9150e293420e86690aee0dbc1b688b117c246b49c042938b6a012419e812d07aa022c14942d9802600440078e5c842f1b0c00d42158f6242a2050c0a10046010c10a81dd06ce42dc0508367042a085c12c80a11bea0ac664c91991c2e271c3b0941e842b085c043808b0142010c011821505720a4e2da804928660cf47ee86831fd5085610b808b0142008c02185b5101617b43e787cb056a37841c58f0909de516416c852509c60d441588215003211ec24b42178046010c10b81dd0526435220ecab9076e2112191c51f08c649748a542938046010c10b81dd014203746358629097649cc14992071bb2484c51c8fa68527008c31481531af617ac95842178142010c011821705260ae63b190a88527008c0249433067a107481594172326086210bc80b1a12378419141dd8b6a202c2f687cf071a3c242928f968143008c02185b50cfe02840ee804b067e085c0458fdd0cee19ac5d48292842f077405080230cfe010c3238217088e198c31492730571191e05080230cfe191a0eec0230cfe010c36a90d504b225d40ee8c4b0105077625e843724f64db40ee4975945e345236ac0430046028433f8647088e198c31492730cbe20dc0f288430daa1a746f18441243601b241bcd450cbd1b5642184288cbf2d9c21b8084888f19fc3168143088d191e06e86630c52191a06ec62d1bd50286011867f0086028406e865f01161b541498017028a31dc7e6835f074e01a48ac84c106a10a4e41b825506ae0d7c149813d1d091b56045825919220ab436a8c4b106d1b5636a8dd8906f3a9c21b80828dab0a4c870465f8cfe037410b8a730c5249cc32f82b88cff17b44c9465fa7921cc453992b10c5212ec8f28d7b1d5249cc9054647897620dc2f7841322b10ae6323867f0cbe10dc22086970572021232fcb770d39191e323869d0d32210c92c4647886e110404282930d360ae690d8728852726fc991925881bb050c6b940a1804616d40249433067a202c05080871fd619bc93980f7217d0286815821903ca378c4ba82408087008c3d181110046) (ReplayFast.packedGroup 6 0xa8c2d6835706fa0352478c119017e14543ca90ef023202fc28a88f10f3643943da939292132c8c35f8b2c91e3046405f879b121226dc4788ac6936f1e6c08c80bf12121b1436b8b2492132fd40a185e90b9a200c48485290a46130492e83cb24a924264018bf50bd242cc34585ad254d23c635f8aca914f07cc38c86a090831e54402937f078a1fcc3a892c4817f02fc3ca90ef017e04643cd8795276e1fdc88e40bf8f3a02fa2a1c2cb114d067616681ed048102fe0ce85f321e21e543cd8119033a363c2f880bf108217cc1e292730a8521061e28805059e1fcc3a8852d25121e4a2a1cb451c2610f448481e924e102fe0ce85f11b1e17d43ca8a270a86152405f8d79246635cc89d82ed079a41d40f681bb009e48fa05fc19d144e1e5486185f30be2363c08c879b017e21041d48b47136e1e949bc843d125e3a445be88f11cba34ee0a2864727d6175c27c878d04ea09fc69d48f195ea2ae454389450cd225040a28a4d01be01f2420c79b023249cc4db9379087a3a4472e8944817f06742f9879b0f2a14d442083a907960f3405f48418f3606742f991170f2a289c8618d8f0bb204649398b470f4a24c44db8bff087a428447889090f5607a44204a27833a17cc6c7879b1c2626de4db8d530f662b2435d8b18936f2b1459442d98f664d6205fd11721862d1c4db87a5006a24c4497893b185e2df441f8a27214223c495c8d5306e2412c4a082d9040e0b846e78151032e028c27480be833b1e740ce4e85900a403c2e887f30ea245ec9a585510a9604dc7a8811f2231209e80790f0833b227480790f1113a04642e885cd027a209c0ce4c858fe63b7474248279eea44dc91087251d21067608c85cd0ba204f476e8795113a403c93281190b9a06742e8814324ba04f45d4879b1d0a209c86c84ad09f201b464282cd0fc61e42562c6b9158943660088da09d0b1d448b44827823217342e88143027a2ea43cd85510a963d4408f811d215612b427c925f00da093c8a88357104e43024dbc7a5125e2df444588f0913b1e6c223c44722110a26602806d0fa20a0c34d419d823217340458cc1010e4d2c08c85cd011633042e8813d1dba04640ce937f219106763ce819d0f2a403c08c85cd0116330404385d124ca4d2c3a9808b079604f4713835708520e9c33282c31d0906763ce8795033a04642e6808b19821e6c93290e6833b022c08c85cd198217443cd8795202e05745a28c050d310466315863f136e17c42968d8f0bea04643ca879b0c8206746c08acd164e1d4c161878d0e4a45c20cec1190f3618ac31f8641235a04643cd87950c5618fc4db85f10a5a363c13185f50bb2403c31d90c30c2a43641458753058622743c68ea90e4a0a140ce87a506020a2483b8e7181a20bca44ec62b0c7e1d4c1e5889c936f26dc08c900f0f2a334408c879b0c56190431f8e71235b46148554e7182321e6c3ca89b7201e18ec31590c3233646b4902906f087a1114320863f215618ac31f852d0c7618548d987250d2e04ec0418e7102be0bc2738d0e5269a1e941808e7104160b1c11c51b38ea61f843c451ad8aa2152c8c685c3019e3b728cdc79b22d5466635c9362a2eb1ae458c516ba2d645d28c9c6b9164545d658b8ac58d8a2b128b5c6b90da22b1a4dbc79b0f2a45ac4db9175159946163a988050592368a8bacb2722e31aec58e516ba2d626de3f587e1023218ac31f8ea30f121c5c392813d22be26da8b5c1190c7e18ac3cd87e10fd6368c3208c85058e42aa8b4c753235d459635c808ea2bf18fc09e81690baa31dc63984c0a2bb1b145675151859a0904142878c9d17004412a90df06ad11e635c8b1e823304642f990f10232171c6c7863f08f2437c91e44798f3618ec31f8479219204642e28e8b0c8224247ae800e82331e543cd811921ae44c488e5135866235f2898d3930f6a428288fca7f06d62ca288cc40b23d2103a889c6bf1645442659286db8d8a2b2a223c6bf0dae2b1a08cd0c90c8218fc3cd879521ae447408c8ec3087a1114837900d027a01b448481e90022095486f92710d360d5c223842882331e5486b879b0c7618ac93287ef0fc215442a585c3023e0464873840f21b20b1436d50e7968e42844789307222d4366320863f215742ac04750d7a192432e3f09068a1931e6c85fc795168942be25187cea1571b14a1250a98d822c9a844c2750f1941e60a08994a0ef3ecc3d250338dae2b12144c7a525161b448b842278596101c11382889d372bd46798ab88a2b1fe49db419d9272244c9a08e4b2396266c4f28b1315ea2ae432b865517d2067428a8e9a939f30bc72589cf163d40ae3da90c8a01f1fdc8334f5d8796498a6c2c1a91b093b7e3668b1c9d0b14b43c646f9965e2c7437c8b3a9c672c7c87391b29beb1b443698a569b971ecc59d489d9b1e17c42e3824b058614b444e835a9b4339743804d5188ce125a4a1cd510982265403489429b17083c35a4d7b833a0f826b9d13b070a09dc1ae4d55802e05149be80f51752151405640f3879a050c0794b5f86e22d7a684cc1b1fd532de87f854b20a6498c9394c8b83322eb263ed429164531ce31f8641002531ae31f875b262d318600780130071306e0dd816302ce15325afcb5f0f552dee007801300352dde9cc8c9496cf03142a74a39a31a1532517c0e313f524cea0d8932941f)) (q (ReplayFast.packedGroup 6 0x95421483a711ca0374161820b0f1a0d042488fea9313190431f863b0c2a045405f8795138e33dc6398fc100223cb4651803f18c2127424d85b10a1e149c72c84c1197a24e448986550bb217547a78988938f045405f89c7188221cc70987251b1e154408a900f22be43c24e3c115201e271c878511da3520d0409449c79eba271a85fc6b9217d43266798a4aa1831ae46a950bf964642ce3d98b28938f045431d900f017e1e542a589890aa216c40578e4d02ba31dc3cd89c7100a0b241e38970938f334428ac5150a9615bc35c89c6822b1e6c08a80bf0f2a3df45a24ec583c60d1a74dc287050a30d23b1c76314f904563ca80bf23360452710c6410c7e42cc0084d839d362a826b1cea91b0531ae63593d7001d2d9e2d88b66822b04546c78e132191264e04484bb12bd06de1a18238822b06dc08a80bf0f2a2db40a985cd0ba212d441c8993260649dc94e854b1ede1544036856f015e388485f934b01021e6c0f3825108f63b1486081cf1ac6126c1178e3f256a271c13990e58d724ffa85fc1150f2a050c95e8d81078a1e6c88e4e21810e2e6c0a34993a30a06de08a8e21036e17144c990c8a1671d744ef49939b1e17d49c6889f1d8a1d74a10436ba1a62d1c54241b79c4204543cd81b724ee15448c684b500da422485f41b79c4206dc320863f017e1e542a585b1132633dc3808f2d1cb24dc41b549938c761e6c7108551231a439441c8115096a12f405f90c9216603244c9806ca167152c2d880831f0642ca865c309062a28ca710c1b70c8218fc08a879517362ab467b8c73001e006c3cd86bf011d2fd62a585b11c4239620dbc1150f2a17cc80b81b7231a12d43cd8bf524ee2dbc95a4bf591e22d149d581691e8109ce5888a9f156e2bcc6748a4a836f1f8415a4115817e09cc2f4862b0b522fd42e690cb1982022428f85010d0a1a1c24f880702b606dc08a8f98a19709cc93380be84e71e5405f919b219609cc86492771dba384c6c785cc938f271c557519b88861122865c0bf2196110c86450cb84e602fc86490cb1f3546562808421132946167cd80be9c330cdc70c4f9ba64e3e6a8b8c3cb25f1126671384989aab02fc2cb85b1002a35528b4c3cd02863f328aec6cb1631432e7098d8e88ab067c186845484e71e541398b2f2192432c6e551319702023a88fcbbf1571435e72380ac84e709cc8648d8f017e110c70950a18b622f32139c0bf2192110c2a8827324ee428476e918ca14343241398641017e3c742d8844324ee06e431f879b21420f141be8dc506ae435c04786c7256d435e14e87e10819428686482730c762d2c85080bf1e3a16c42218551015e435a88ecfc1206a396403f808f062a067c5ad8c2908a9435e7d987a521ae24e443a9358a1af3ecc83b893910ea1ecc9ae50a1817e110c6084273a19202fc2218551015e18ec5a590d70f364284139436b864241b2139c273223a1afc59b8a8306d62a7288ed11f1531428686480bf0886154478e85b11ea21754850863b21ae1e6c0578b4b18ee0d84139c27312621e941848b4e84e730bc8d88272a143190431f80bf18e6003c85084c0a2330d640b48fd4832b065473051099af23a2a872c4211c89132626784c90ca93be623384228ec73be43b150b38096126a850c069087e2622224c79b168909ce54087b3150d04661fc83ff1fd50356585827315da4d5c55840bf8f2a112405f811926922cec06a915a9a4b0f1c3ae87f29327227c8d140d58892035405f879525822e6c6358e85113b4f5c6c0444981aa02fc4c985e917ea2db40a985cd096a22743a290e72142112438191d71a4942ae35f8b289327035405f889d0e8a42ac87290b313261c0c8568f5f0ee6389434d86ed24964a1c8eb8098a167022487385f51b1e17c46498ed10a5a1e3413a827f04fa2e0c61a80809327439444e90ab017e1d1406a84490bea363c64990b31da2022c25d8993010a1bbc0658099232942ce44e80bf01aa42ac22485f51926363c3cd90b3235d439e0a985cd0ba212d409b8c932315439605f889d0e8a42ac8cd8703215a3a8c34d86ed0f1a026416389bea167468c05f444982a611249a550ab817e0354854c74521431b54960508983e63b127cdcecb0ba13a162f987132439035606a862b0c7e1e547428cf71f36461459a4f9b8f2a3a14566879b21513a1606a862b0f36190431f91ad113923c63fd8da681ab1e5405f863f0c5604643a2879b01aa33dc5938acd0d921aec5348b1d058e1c0c751878c81ab02fc08c88f101aa321656286c50d8e1c0c6068a5681ab0464807879b165202fc06a92e0944f2b149ff48f1817e18ac08c879b201e18ec30a80d511e226de8ae86c525b923c65588aed161629fc594934d08c11d9684486ee8a2b2ac453f9355153104663ca879b113a447206ac6410c7e2e6c85540bf823202fc2f485cd17ea1e6c3ca88f1100e03545668b270d822cd49bf88410eca1d448cb87ed0d924ddc2a88e8514d214a497684f081ab02fc4788807023217a42e68bf50f3603549bf85150eca1d448cb917b26ee4d2c294877f026e0f24036840d071e3a123b2c8070bd217349c887f308ee330236dc5ad1f35145640383c5028604f48e98c8481ab02fc08c88f10a2a1e6c06a913085471afc36d40d5900e17a42e68bf5078a05143f991c50a0a1d942a585511c4e) (ReplayFast.packedGroup 6 0x9242e68edd049202ac2a880af0a9615bc05f8f6f24ee17449818dcd0b9a0b6c3ca8115201e11f429a82550a4212b43cd8501093601b46bc804b233a035610d830121de1e9449c887501aa4d7a12ac5d102861e5412a83cb1b261caa12ac5d1028602fc7b7929d2606173408a87950f361cac24c82551af2012c293931b09351cae9b191651b0109567138499058e488c94f8d788157092408a900f0156095424a90f08c8f20148cb8cc10a4232043c482cf0e55125608a880526fe02fc21f84431e2221041e2903d0fe647143a885cd0bae363c0a182cf26c6471c75a44878092261212ac827017e02ac21a8249022a403c12a91970ea61d442eb86470286436212ac0bf015610fc2218795022a403c12482550bea363c2a4895f092a243c3ce89e7090e0ea43cd876721dd121e3ca8343017e10fc4af8d8f086a110c08a900f24e63f342e4879b114e23f4290850d090e454477748a78686020c8cd8eee892b0454807879d20ea03dc6388d3a84ab092405f80ab08861e5408a900f0b9a174466085010f3614843ce825513ce3d4424a83a90ece2c445428b3b15e62adc52590d3114d1d9e83b892f16fa1d9c8609166892b488489b824f022a02fc1ab828704fe3d3a12ac5b1093e01240dccec721dd048e08a8805017e4d149a585f51b1e17c41678c811a0d03ce83c8d068157045480790f10156092405f811504aa03cc40283c5046a1fcc3a88f9b0bea363c167837f22d210347458409002631840dc803f0246127212ac115017e4de462040f38156092408a900f092a09542fa879d046a28bc3a880f311f928be3ca80bf022a092412a8235092a17c4055900f12be28ba11ac115201e02fc6aa8234945f0d0c6c785f511fa14845a18a2f20a52d0e025849b08d63bba517c521059a45443c6848d085209ec28685c906b9229e0cf8a2e892b02ac12480bf022a16c424a85f1046a257c45342358c8e051411a85d6914f092408a80bf0f2a02ac2d884950bea176480788a692bf050c1e68e80914f16c40dd88fd0a42128424b804908d6229c3ce8341015e03dc09448a79d8e229a47ec01321b112562e685d11752050c92e82350022130401f8c610a4e32ea11ac521046902ae3ca8115201e092405f808b010e4dfc12a85f5092a23f400b80ab132a431441d890f837616c488e48fd892a09542fa80870492257c76e8795017e045412a8087049212544af85f5028e46543cd937f201e3bbc37c883b8f3a279c6689077125e2df49868e4b1b051be62d88fb8892b045412a8d8f058617d42ec824926fe1d4c3ca80bf201e1e6c1e5879d1c2645c475492590f1a143c41d89e7068632dc24a82411d8e2c445428b3b0df22adc4878a4a907716c42a780af114e20ec85f8b42914f2a1459d86f9156e434c5af483b968e1e944988c2f217e38ca12ad185049302fc08a863f0c820924007875310763b0c12a80cb1c6a363c45382c31ac620143c548a78f2a02fc08a82490c7e1904007883b0ea63b0c12a8e351eba176430a900f114e23f271ac43f20de403451c813b00da0b0c74d8e5e914f092412a80cb022a02fc31f8641001e1d4c9818d8f0586358c3f0878a84ab095408a900f049218fc32088a7001d2d9e5a186b92629271e024823a91cb40ac75548a79eba43c241dc2490c7602fc41d929d01962d542e390d69077045431f86410492003c3a980bf04aa17d46c782c3107620141e3878b1d5210345b38e529077045431f86410492003c12a8f5d0bb2185480780bf0f2a2d9c47e42558c7e0924320800f04aa209e413811484ab005c08a900f017e051480683cb06b2130429384d922fa1992124c6410c7e045405f879504aa110c21a824919ee017c0089363007e1ae44e3808e849302fc12a843f086a0924320863f0c76185408a900f0f2a1d4c0419109240a20ec2ec85f51b1e0b0c0f38d6322461e344728e350922261447e483b8c7e190405f843f086a020c88492051d86110c08a900f0f2a41bc9818e4112ce28e48bb883b05da123c0f1917d068d095612486410c7e045405f927704aa31cc02f8011007e31844e3849b0a4e01b4453863f0c82023c3ca919919ed271e3a586b484ab092493b8115017e09544c4c7251881095612492770c8202fc5aa81b90f2a185408a900f04aa17646c782c31eba23f440283c7071e103247ec8fd1c962cea47ed30d1c96447c5894255849249dc32080bf16aa06e408a855104aa201416483c7081e0b9c20642558492154493b8641017e2d540dc863b0f2a4a4408a900f08fa14d405782db0f3643bc83b8fb3127221d49af86d301ab1ae406a42498c8218fc08a80bf0f2a2624221824919ee4d8c35c88fd011d092605f8989086a110c3ca8115201e18ec3a9808304aa17d46c785c70a9209248af89c70f360f1c9168eef9d8e273e58e8eef14d1271e47289c713ce0d0c8cd89cf116224c483b8a9f15e6432455b519b8586082c0f08238a2bf0f2c91e4255822a1d4c4c48ec3017e10fc221900f04aa201416483c70f221e2c247872b251228e212ac989017e10d40418115201e0954878906f1ea204543a980bf0c8218fc8078e8b027a10a41d382c31e9f397c2a64255931241bc05f843501063b0c2d882551471271e2d88e3502522614024834084ab02fc2d881150ea6190431f863b201e1e541e58e8b027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fac0dd815b03b9045e055811704931e6c0884245857629aa0a0c6bf15e1045e3cd8141165e1ecc5a2863b01560b9408b8b3a82831e6c5a28141165a1eec54e87b3022e2cda11ac249052a2d841228234849311745f08c091832039414a8b6110a6075411acebd109a082e265865482831e6c0a081bd8d7e2c8c0a3c7bb153105063cd8b450d7e354c59481178fc2269208acacb0da22c6a079cb950b8e2f0a05fcb0b15ae2b0c2b98ae8815702fc08a80ab0c56200c95140ab822a02ac3a281470bea363c64980f3100a06f2079c1471b1e045405587450bea324c76892e3022e403c0798141041602041d186ed013230d2105c141017e04540558745028e363c2fa8c9304aa045c807820a828303cc05f811501561d140a38d8f0bea324c12a8ed125c6045c95d900f27ae31ac11a8c61007e15242a2849c81e7051c6c7811501561d142fa8c931da24b8c08b80f30f2a02fc95d900f02820924040918b0f36334462086ed0432026413a807d068608e48158f4880fb03ac03e4249815603cc08b81410491095629084bb0ec9092608a900f251a082e64a87b50e0106e61e29388828f02ac5b6811701e604543a290e7201e1c049c480ab01e605068548114822f02fc08a80ab2576045c2fa814682472d9c3d2411781e60454055874526fe2e6c04380bf25761e540a985d1218a048c981934b0a9a045c09d815f01060bb476282f0824702ac5cd808701e6174486280bf0282048c2cb854c828302ac08a8b9b201e1e546684123817e048c3ca8115201e03cc05581530f364dfc5cd8443010e05044f39077125e2df48728762824702ac5cd8087269603ce3ca811501561d1430a863b0c7e19040798805024633dc639800f002240d465181b90bea363c64981bd859e1e2a0dcc115017e048c3a281b91e5a4c0c6978e58837302fc6c9808f06121e944978c53037a2fd405f4123822a201405f92bb0e8a0b241e381b90f2217d44b88551091e1532079c6410c7e18ec30a8795017e0454055874501e6048c67b8c731b26003c46e8fc1002201fc6308e451946082c72c80d10b62306c093420b802231846c9808f064e067c3d2893912261964287849b037b110c8cc41238156045409180ab173603cc31d8795017e045495d8745201e4c0c4f387e10372034c93b854d084a110c24787890f2234fc37a82b3068e1e6c1768f4906c238fc0e881bd153e2adc59389bb14d106f683b89310f6a245c34a8a96822f324c03682c31cbd03ce055811501e6045c091cd8f0b8a39a2079c0bf01e610d42218795022a190431f80ab19ee003c008855726c5045e08a80bf01564aec3a287e103724cf408a80ab0e8a02fc95d87950fc206e48078117073e03cc21a84430c8206f41a181230f36020c1248d3f058e082c248823e849323944e741b9992601b4161878a82833b5499e92e90105045e05f80f30886190431f8795022a02ac3a2900f209a2e6c84d8d9322c903ce320863f0f2a0454055874501e6045c2fa8d8f1c424e342e28c9325c639a43778cf700be318404c82750476356208bc11501e618ec3ca80ab022e279c3cd8f5f028215420a3cc9323a90506057851504e5048e09d8f38822f4c9c05f40f38c8218fc31d86150f2a02fc08a80ab201e41345cd8aad18d631cc7e0807f18c2328c01f8b470f4a126c24e89390a1e16c44898ccf1cb103562068117081102ae08a900f017e092405580d526fe20140918443086a10fc24a8fe90c8e17342eb85f51b1e0b3c64080f322f644fc20641238492045406a880526fe02ac3ca80bf201e49dc5aa81411b1e17c4167838f1902051c0918d070e960f24204832b1c2606e20a3c38f078a45a44b6840c8283092408a80d5100a02fc0558b550f3a49dc9bf85cd0ba237340a0812326de1d2c0a38fe91f51051e29384d926361e4c24d82d10095050605f8b55022a20149bf83c506fa050c485903d0fe6103492e804b0ea21dfc9f840d5815603542fa8d8f0be202fc0a384350a9208d43ca8115201e20ec12480ab01aa17d46c785f1017e051c21a8549046a1e5408a900f02821d2c8cb87530ea2175c8bd8cb91c963d220a0c0ab01aa363c05f81470a9204540a085211ac64f043c64141849202ac06a85f51b1e17c405f8147086a152411a8115132a0954043879b028205f40408cb903ce463c13082f084ab10d44a185490be2363c2fa81bb1a0e26146b182c309221e3211ac0bf0f2a35e489d8d7322d20bb40f681e7028a06ec1a38039007626120a3c795022a403c0a380bf01562d5441d4147817e02ac5aa80d50be2363c1248795022a403c6bc916922e208d43ce81470ea235e48b881470a42095489d8d6304fa1e3212ac9e7015e1514250804b233a0c0412a907721dd095649c887505b24d720a3d1090026368206ac0ab049202fc2e685d12606095406a92050a9a124c3cd92051982022405f843f088604543ca8147068e0bb44ed8966828f33040458089028e04ec88781e322ed051e036814703da0b3400a900a81ab1e5405580bf2606092412a879d13ce04548078443087e17446e682db08fa14d489b92211af21e6c0f382f105d6197405780d484ab02ac05f93030492174408a900f0a9615447b7856f015e09543a9875121e21e540a18e5900fe36047e0903508aa30a45a94255822a403c87880ab24ee) (q (ReplayFast.packedGroup 6 0x15c3ce8aec820302fc3cd812306962d1202bc0ab0aaa06f43cd805705ca2e6c87740578aaa1e6c05581bd168202fc1d28499280207749bf93ff00ae4cfc3da937f15162d4c4988be119f210943d98f5f1535015e2aa828b1452266c4f28b1315422ae418783ab16c624c4497893b17c222245be8c53107e33cc6ca82f904aa3fe410280e5052a09cc30b885510a2015c43d884b014b029408041dd837a1e6c1d281dc8ae70c4c184831514d62a1c280d135149912663cd83a5037a4ffc23c86b922910e963cd80ab037a022c05f8b9b07960e9424c85010a2a1a6466084e1131514563928717027a2642280c08b0ba2173409e8cc11db912665cd82d887a71ecc59643a5837a1e6c5cd849886cb2e5c0f7806c84ab186c80341bd817e048c05f825508920d940de8a9d0f762cb21b2c08701161d743858e25234640ec8eb93dc837b02ac2aa879b04aa06f417242558f3602fc1b28b27166a2d1436086c3159a095453443658f360d3e05f844906970d2c15186bf0d8e0954533434b964a1b5c36c8ac704aa298a091c7530fee048c150878b18720f4a132c83920b5095643b834e82471d4c3fb87f282030d941ef82650695015e42888671dca24c46178be100ae176c6588f0b017a070c66440f38d962a5a05fc7950c8218fc05f801118e6003c7e0863b206a02ac30a8cf70f3603cc38092d5011e02ac7ed85710022003c02f810100fe1afc00d88050d724d8c09187a50d8e0c2495b8f2d05a22f7a091c5711272244c32a850f1cba1d1437d4101811e15c4008800f007e00e45a98931125e24e45f08c53122633e42b98655084a0404a1240f3817e18fc320879b011e33dc7e080ab0c7e19047ed863b206a15c40088c73001e233445f86150d7e006c6818f2d06121e944978c530ab6117422d80f300fe45348cc40f381563f6c2b88d031e5a0c243d2892f16fa41fc1ec8b7726f6466205fc795017e2e6c31d80ab0f360b94079812315da1afc578940f0469048e12a80bf173618ec055879b05ca03cc9ce83c707b22d043ae828b0c2a14540ee88050592503c701878b0f220e942878301024624bc49c8c531226156c7d28f850caa177428045bd953a155e35f8a988a2b02fc5cd863b01561e6c17280f316161afc35c8b0f281e2c2212ac0bf173618ec055879b05ca2d3405580bf173603cc3cd8adb0c760b94a07825481e702ac31d8b410f3603cc30a80bf17360b940ee940123b214548638a8a8a2b1db4145851527fe09cc01b845d08b62684498892f12722f845be8913181e4acc659427384e62d4a28aca95136a27e454c8aa123f22d4c498893904e62f84489845d08ae33e45f48655106a132447541dda7fe1afc0b9ca9d0f6a2cda079c0bf269202fc3cd875d168a389438587e107b502fe0558249017e18ec055879b02e60b9407990ee82e718ec05f81dd15de05cc5de936483bb18ec3cd80ab168202fc1e3828b0c2a05cc5de8753100a0b24701878b0f22143c0ee83a506021e9449c851512262c349078654874b10242078f111fd20a1c0b283a48a2b0f64497893918a6244c7d28f850ab61ecc280cb291626117432a86591a36039c2ef817682e71e6c0b98499891e124659687b3166d123e88986bf216505ce05f879b2259045e3dd8a9c81e71fec1e3838301e61f3a05fc795022e18ec0558b410f3602fc0b982e5091e12448ec4493983a2d4a248c0ab15a62a445548aed1a0629dc5a383630f4a0eac7ff8931125e1b1c51e8c2f16fa4ebc0248cc911160b1c5f2448f891e05cc878448f8f3618ec055817305ca045c5a08753051618543fb8d0309222d1c3d2892f091e314c4c78a1d15662c8c54d8a811f4a0eac0729460891f02ac30a81170ea618ec5a0879b02e60b943fb89391226051c249848f0f76125635c8a9689271eec54a449195ae2a9c56d8a7508c224e448986b915b2123e75287150a1e34443e54173822e123c8778117091e18ec0b9843ba6ca2bba11ac6b915d505ce08b848f017e1e6c0b9823505b3467c161cd530f6645d2149cadb04ab1ae456c42358c8218fc439877322121dc20b9c0ab022e123c0ee84990156185408b876d0c762d0424781dd017e11f41458931125e24e45f08c531226156c7d28f852566174c11a85dd19f2195432b84c909d6146c0b98b74846b1e6c31d8117091e02ac30a8b4103ba24c45f08c0f125e314c2ad8f851272244c95985d31f4a2df41458b31150e2ae45948c0908ba116c07280e7176a08d20eecadd0f662b8a05fc79b015618ec0ee82e5092a02ac30a863b0f36045c12a8d0303ba0b9416180bf16c626dc1878ab0817f24bc629934127fe351c05f41dd822e095468190ef0f3618ec24a82d904aa0f2c05581171a0618ec3cd8b410c8218fc30a916b09222d8c180944103ba312c1ab835f010635e42e38ea30e2e10ec14941dd87962d04152829d20ee2f740ee4491925e314c24890e885b302ac3cd82d884ab124c8788493022e1d4c31f87f71b460b1ca2482548927045c24790ef0c761e6c24a80ab0f360b642498499968e2d8a249c1170156123c30a863b0f362d044978c53092643a224acaed0d8a2afa249c63b0c2a12463d99186891f0f2c0798eda85b32b84161cdc915b509ce4978c530ab64762130ceb314c1095612a87bb2311095654f8a970da22a320eec04f0b7a) (ReplayFast.packedGroup 6 0x44c206ec0dd165e092c6e540dd85761efc06e90f08a031b1c5324491946a338c53741ff8bde45640adc1ef172d0376248850101ba07fc28a879b1212000c31585230ea21e243c8828122b21a2c2e685d102b64dd228ac013001e004449645018006200c3cd890909231ecc15d43d3965a2c643678a6485770f4c08b90f101ba0f4c08b80030c560aec0ff87010a461d443c88789050245642e6865d0ba107fe001862b03fd0f4e00188030ff20aee59b879b215507fe0a19169271d070615d81ff11060f8a06ec1c11c96070406e9096874b2b7c5418fff1491037606e80030c560f2c3f9875303820f4c3cd86bf1aa507060e090f10497460400141c181ba000c31583cb0fe6045c59d879b16521d4c8944117800618ac5e440dd80061fe4877879b00061fe440180dd0e7e4ffc0e086bf022d03763ef879b0006200c5a283cb000618ac3fc927310060374152835704961a6c75482870e5213642e6424b800618ac9dd83a51bad03761e580030c561fe493988070116092c1d28dd722b2020c71381eb01b90e96141917084970f2c001862b010e022c87080831bae45c4125924c86e706a49a840038f2a000a172d15523f9000e3ce80028517050c4ca41838e321e320a3c4250a81045699b8a3b0b0e290205fd2012179015e36b8a8c8057040408a40038156060c0a381830006015c05f802b0eb6029625d938b0de6264c00a825c8057015c00181830056029414582e507924e22172c003030600ac052828b017e1ed415a879b0b790a2e05f879b270a0ad489493fe814b000c14580ab0056060c5a091d90f3602ac9ff9401014a1ed49ff8a9515162d4c4988be119f210947af8f06814b2c4c55c8aa10ae60292145c0ab0056060c02b879b05160b941e491ae85cb02ac001818300561e6c14580bf168a0ad640291d085172d048ec93ff05164784a008495061e02963d28931125e24ec5f0888916fa314c41f8c0f0c7e170412a83ab1b2a4ae47fc82f9040e08145b080e510f2029477f426783a242ea015c003017e4d240c180ab1682099c3aa802b229a1c2c9df8efb11ea1a645a3842508821e944988be1169a3de429c402b80064d24015826780064d240c180570f36518c5a241838006015c05f80ab0306099c1b9889c8307000c02b80bf01560ad4172818306e71d6c25d8b6b0bae256409e8a5485cb000c05f82e50fda0dcc25d8b8b0de50dce17283cd01560ad402b80030f362d04380800f002600447e0808f25aa0dcc35f83a486e70f3438080ab1a820f149a18b5312622f8467c8425061e0ea449d883f1ff224bc5be8cb1001e004400988cd005e22fc3b68caf06e63d7c84d42e580060b943ad8e0716da3aa45d192b085cb0ad405f9273000637ac05580570f36004c008808f05ca37ac3808c4904a63f1c48a848f9746184a172c74517010ad605f800304cf0ad495587e31c1d051e3cd82e48007099c001814721e110ee304860d0587072410c4003817e051c001879b078a10ec24783d3100a1fcc3a884910586145434c4491815633042eb85cd027a20a221dc3c500ae02fc59486bf166e20143f987510e02050c4c889950962175a20bc6c714b10b661848a82851b213c42588310c7603947dd426d9e7a2962001c00304cf051c8774003828e000c87841c18f6a2a6a001c147087602ac5a08147091e1e6c323800312ee2ae2001c2d909220c3c5b18931125e24e45f08c53122618fc00185d30bba33e46588425015e4bc43d98b230d8e29946578a8103e21a8438b913a80070c3c5b1892f18a618fc5be8349017e28a45898b3116521bec36386c514d62b3c32083a9051a17645d4925f0382000c103888b05fa2a1c071850080070c3c5b1892f18a618fc5148b13051a1b1c53582550b8224c45f08c0f127620fc49c887516fa247c5b08003113622ec75e935d0a7a105c1368267226a1b8454386a511150a361878b63125e2df46588003040e0bda001c30f16c624c45f0893b107e3fe44978c5304aa17046078b7d185e2d844318c97174e000c00280bd04d23bfa133c28d04ce0f7a37dc057017e1c044ba8143079a0d7c1ac85d1039605b45cb465d827a4dd2323c0ab15c602ac6e14641a4e6145441b437397fe2f8473b83731066219c17c8ba701ca02f2247c1470f36123a1a7c27704bd051e3cd80ab028e0b941a7936116690d3e3cd814701560b9459386c1159a1b0c53480bf00ae0d3c3b680bf0c8e2d12224c1f106620baa1a7c6411b01051e3cd8449028e2cb4591917922e9051e224879b069e051c08b87bb22f212521a7c79b26c20d3a224c79b0892444a2e0c45d0b8111263cd84490d7e051a224c79b017e112402b86bf0dae1b645638a630c8e1904047464790ee2ea42e88837027a3012224c76d089119060a183cd132217dc2e8463f806e00cc2af89c48c7721545c280e5094d186e36c8a528b83185c2ad4499801e004c0088c950f7624b224bc6d70db2295a1d2c3cd21be2dea1d0cdc115bd09268498e311f2629a20dec101022a2cd2080c1bd1dbe2b3202bc0ab0492015c0808ce68697161c14acb0b05171ae45844123951e161c54a41018202015c091879d23b109ce3638a6682830e8441c82650b82125a091c0bf024605020eec699168906f636590328203015c5cd81010f3a10ea0a0c1bd00ae1e740a041bd8f36))) (q (ReplayFast.packedGroup 6 0x3dc0d48b73019a03bc075804901123f740c2818b014e0504838849d03da0ba4210806d09ba137c1ac94230fa243c207bc03b01d6043419b804901a2030c066810b07d2029c0a0849d08ca03da1f4c01903c65104637801101ee11a43124141814e10cc7f4806d05960fa2075c10d066e01242b580eb11ba11ac0a080c30f3e03da075c3370092418c08680eb031606a40408b7308ce033424f849d09b63fa49c1806c8ad7083c63a456988d6147424d450da2a611045a8447b8d962c0a086c10d007505e60bc8b0487ff0b445a243e9998e05ce0458087058a08fc03d840682830cdc0248b73093e12740d784db021f3fa482f806c8077012419b810f047e209c19b82ed0092043c11f83fb024a0ff46f082c505a20bbc0f1914718f635f43cd87df02822374075876f0075050623586b50eae43bc3d89086821f0cdc17781e305da0df48a38c7b1afa0124112810f140e2dcc2db81410f36083c35786b320ca1fb43b883d700be103c28e881d0936138c72f4141866e0bbc0f18569010e0862087c33705de08940f182ed228e35f402481b503520fa41ff8de1021e04ac2d2814102e6022c15687a1000619143f9417380be14740b9849b0a12380c5a2417389c61e4c5a2414180920cdc8a382ef03c608940da81a905da0ffc087812b0b4a0e448d48d7d1bc20e3c1be809b0f36083c35786b300be2e3c70181410a3a14340b98642821f0124087847b041e1acc02f851d093d11ee10c808b055a380c5d6856b08f6005c07b4569866e0124503812516e615a42db87a10432000c045864526fe2d12413c33705da35f416883fd1bc22d123f6c337009200ec9dd8de507f608fa3efc33718f60bb459f837d1c6d1dc607581a91bc91dbe23390648ecf29b436c8b3c89ff13fc285868c8ecb110c71647638b5e2f323aac7972431076659c8b2b03b21cfe35f8b3c83b3193c2aa8b2b03b217cc7b0940c8e570bb470a80d3050a01b2394c7c9160d1c06104888f112620b403c861708b2156a37dca890e66293c41e88c51b9d1a960888a928cdf000c549466182d2301232fc54702ba3d445b792a88cbb203c741462b8d962c8206ec00301ba155a08bc1fd0d69037606e8173022e000c315888d219918ae00190cd0c5605cc08b86d70db21afc32e8661072619bc352879f1682197a352cd7514c5197e1c986a50f4a24bc5be8c5321f61edc32f46a587260c0418a94411afa28c46e882ec8cdf0e4c24b8b511b8a26bc7618877231919863308b410f3e2e842c38b4c8cc31afc36c86d70cba428c1fb879f0f6e2b745408aef06122d8c4978b7d18a643ec1c1865e8cbb000c5958a6d21f2000c568879f15ee2b948858b63125e2df4629865c8cbf1854001879f1c762bbc91d855b08a21ad40fe8d4905ee192c1d48de306b2051432f465d800641cc59986150f3e38ec57b923b0ab6114435a81fd05ee0ea43dd8aa3070635241ab8359200a378c32581451c1a20da320c25515ed05d60ba8f5a8c57000c8668173022e1904315863b8d7e428a315c63b0dae198432e87a5126230bc3db8a810c562b22330c5f30f3e2d2a32ec309062a4a2c8508a328c8f1afc5954641800605cc08b863b22162a2436b8ad1179a18ac2b78bec8c7717cc1c98c110fa23b0c8378c050d2e0bc409e918c8c57110c34e8bb3202d184e36585728b7b204c2f68d888b0b161406ec00301b9161600183dd8d96161208bc3dd165e000c08b43dd8c260f7430a80030c562ce45928b37156a24a41878951183a2d6c151856f1ec62b7c2ba85bc8c57184c1ee90ab0c2a000c35f86d716562ac45638929061e254460e862b0c4e3df45768b6315b518ae0018825174241a47728ada8c272d141eec00307ba03722decee50b790f7600190d5000643dc0b9861300062694412866f0cce19ac33086270c5218b41ee85570c2a2d1c36c86d70c5618ec4a887b715ba2acc577851514ca367c2ba8b630e5e24bc6958d8a8c772d1c3158c1d0f4a453c41e864116c62aa452d8abf0c7629da320caa714ea296455e863b876e01244a084a101be3b0c0938de90ba918ae30a800320e62bdc5368ad10f4a24bc629855b238211444a64613800641a42f988250cce414482c844520de04f41444173800605cc06e45bd961e189c5784585964215ce3db8b188aaf045c59743cf92a20c3c2c242bb832e1dbc66d4173800605cc8ae8b2e82e705cc3db8b2082e71b2c08bc7b71679037659c80ab8f6e2cb2052c36120d9000e3ca80030c56037405280ab0576045c0b942bb8156000c3fc8173967605cc8ad424b861a292a0dcc1f1168905ce05580dd17362272055c0dd000618ac05280dd02e60aec001862b022e02ac692824b079e1d1415a934503710f3e001862b022e092c692854127ae4692125cb37270a0ad2055c0dd02e60aec2ab80030c561e6c1258117015646943a287f322c615cc6c683cf05421e442958a268ae71c246f3878a8aaf000c31580dd02e61e6c055811704960aec59b8b2922c611e2125c117000618ac12587450daa4b6a15dc0dd02e61e6c2ab81170575155e3b68117049505ce06e80030c5605cc052c08b0eb6029425d875b000618ac5c392db0bae4b8c9944541802644020b9c0030ff2200c06e824b0f3605cc00188030ff2092c15dd0ab0f6a155a125cb9b0f362ab49eb8013001e) (q (ReplayFast.packedGroup 6 0x1fb60088013001e00fc01c926f0d26328a3efc5a91efd1bbe377879f22c91dc603382531acd1dbe4088e0a8e771edc28a46ff8b5a3e62377c7d5001e0044009803f00be1e8c359c6b50f411ac639a879f011d1a162d980491bc20cf46848089010e3f743c3860905870b0c12046819a6a43546c787430da910ee21d8af48cff30ec069809e8c970c3c772464595ca177459f460f809612822d2c0d31d0d168e27082f122aa1524305402d8f321e5c2da852b102a4d6c016808b065e3a8481f8509093d15a605780d10a762b92290c81928711476754816d09c2107c921806c89b748bc39d4489941a000c51644798b563e62234c0670c1d11369d48ab28877293455c8d37167d10ce3d88b06880b1f2457c43ff86ba0d5c0c385e487eb3f5c929919087d3494c17b43e7826625920ddc6290a3e1a120bec16502fa06ea1ddcabb1512406c59f43af86c63b4c03242c59e120d6205fcb5d12ae20fc4bd80bf1446385c5ae8957107e254434080bf058a44921b9c7b715fd0d561db8aaa8633467403642c586323ab2155c7cf0e26260214ac111160d099661b87d107262092113c7cd0f960e2c4c041f99d523e3a0d4caa315222a545378dff146904b60c6814081df3dec9cf403d80920cdc2b580ef0ade16c42db803c81df127c0968467207100f60778049066e15ac01d803d01d6017c0d481f905961834141841083f300ec01e8049066e15ac075805f078609741e480ef1bc2035435986af04ca1bcc87d90f283730c2484140f78a7a2b92075c23f047a0b2c0fc403d8f363dec02483370ad600f46c983c301ed00f67bd8049021e03bc06a83370ad610740dc849b088201b401e823f07ce03dc5e583c314e500f602f80eb007906e619b80490d622de411f83c3059603de0778de10092043c19b856b00760f5c0d4818b031e061c09280af01020304036810b08821a6476e889f09ca173c07b893121f62cf40c2d10b0f4903be06a8049066e15ac01d83f307ea08fc306805f025a062c1e485bb0b6e16c4092881d01de07e408580eb2776043e23384370935042e0368c051b7d03be03381ef01b61134359849a81ab012419b856b00760b445f8860d00be06a406a8067050a09dc14181ef044e1044096818b079220442d8812501b6113407786b109124542077c49b0ef61bb486a40d5809200ec168833717e2183410680d5035201b40fc80eb2776119c21b849b07760dcc208818b02d20492075c33701821dc206ac06900d6149c0fc84410e4a19fc24d403b866e012407582c501de15ac831818500da00ec1688bf10c1a035402f81a9024a030c08584672775035629385690e9a138c3c6403b81aa030c01d40d5858a061403680ef066e012483180d50b7606e45a8810f08ce25e20dcc441086625e2087c0ef066e012483180d50b762d444bc80d5009203bc2d885b716a2099477c40ef821e0a5416280d50b6216ec0dc82cb00da0aac06180ef02fe10cc5a88b4485570cdc63d41b9821e0a5406a85bb0372183214ac393058a03542d885b7066e0b445de8c3b260a39ec26e860a821f043c057803a82570b44304410f81aa16942d885b70b7615bc19b8049021e11442449445168a0b4409588051a7e0462095c12b15e608d4576412b82562b8459d8b11212a177462e412b85260a5409588fb17c214ec8ff85dd08f104ae1d7855b0d721864595410fa26a035416282ab021e022c09542c581d60cdc06681af1bc90aae19b8d7d010e0354095c5bb07fe046619b843a821f03542dd833700920464061800f288a043c162823f0b462d14293878d09c6126a08cc049066e11a406a85bb021651145a2410b866e01240ce806d066e012416885270c12126c219803c81ab03ac19b8049025631fc0858e19018606a4155811908d20fa406a835501aa04640758e190352012419b812b01a244d42b580130c490d567ee849d175a136c0ce806c81ab03ac70c8049066e04ac0618c7f0216034406a82ab023206a423483e9007e119c21084051d9a004c1628fdd20e208fc0f682e900f6168c152806d06aa137c37790f0880b17344428fdc87d315b4232924682330aac075901f0232042c024846b093e14741f44119811603ac70c81a9066e01242908de1023210147aa8cc68a4303ac02483370256030c29091351689148619b804905a2148411f860d093e0724231803c8557012427e82aa85732bf475c8afa855703ac70c81a900920cdc09580c318fe050423492a100920cdc0758e19035231fc0a0810b05560ae2234c1e3209e004215cc049066e03ac09580d10f3e511431242ab828200643cf907120ca4c620a0c6450006192a06ac049066e03ac09580c301a2042c077817f072638640d4814108c6004c16280d50c120aac63c40d581d6012419b812b0186034408580ef02fe38640d4846300260b1423380d500f6258c15c8b4481ab03ac70c8049066e04ac06180d1021603bc0bf81a908c6004c16284670726035440681b900920cdc075812b0186034408580ef02fe38640d4846300260b14306414180920cdc075812b0186034408580ef02fe05041f4c06d030b07b4165860c828310cc24e410d89ca182a085c337019a06bc5b940f797c22b540bc853a81df078c1c9908c81d703ac0868337009203dc04480ef0352511465c810b00321bfa085c10d066e) (ReplayFast.packedGroup 6 0xe2442f807e8073035c626807f071200e4602871f01a61cac08987ad0d2e154a01cc21701ae313403f880907120f5c12f8405007201b439380d304b6256a01cc05909c6137c87f80390c1d101603f8c4d1012101439384e321fe00e4643440596de034c2a642a581a62dba12fc07f101220344ae805907121eb42d782eb0e5601340e58d650e22097c152823e87af01fc06b8c4d07123eac1ae81870f520bb43958e6309c61e9c87f42e58a96153427184f0842f035c626807f071201ac3d4872a81af01fc02c83890f860b5c4b480d7193e09dc47b40d785ca072c13b80d702d6217a06bc0d700da50f44ad407f87121f3c10b807f05af17cc3e4421787121f343e784e50022005410b8db100da3f2c0548d86842f019c0b5895a80ff0e243e687cf09ca00444b4827b193e01b4172816b0396256a02cc389066a216c17582ed0f920334061803f04ee01b402c87cd09ca1f3a02cc389066a0bb406182eb10b61f24066803f039605fc13b806d101620343fa807f0f3239ac10b808704be2dbc25986eb0e5e01641aa87dc80b30e2419a885b101610144a88d4b07120cd417680cd10b61f24061803f05d6072c13b880d0fea085c043825f16de31342ec8799015e016210bc14918ee0f541ac417f810a020c040852e807f0e2401f407f8fea0cd41c4885b0e51016656a8ee315cd00be406802f155500fe7918faa80730e241998f55233a0bb439580cb01a61c447e58149010e061c12f8faa805f0e244068809005e17cc626803906661cac27187970a9616bc88b4039901a2024732402f8f922aaa008c3890f9a1f3c5e58c050e4205848aa81eb24b5003e41393d5001e004c0088039256e00bc01f8900805f1edc28a800f00724adc2978d8100260044017807f02fe1f546d2831711b60e0c3b79054807f14bc3698d80805f1f540088013001e0f6439d82d726c61c2c017872f0dda0f544688efb00b2420404c402f8a5e360401c92b7064a085c4978bdb07b200bc01f42d78a5e360401c86d3256d085e2978d81042e1e92155c3130402337a11bc28105ad023e0728700807300e4413405f8556089a02cc711273500e600d805927aa1cbc3ea80130022003c01c805f11a2364c1ea808f0f6e1cd428a85410e0a1bac37684b52102097404c80eb84ea08ea02cd3d5003600bc2978d8100fe085c01f849312a100fe3ea80130022003c8f587dd0f6e0ea44688515210201a438885f7096a489c02c402f8faa004c008800f0c2a23441ea87b1128a1ee43db88db255e145200dc6252086003c0098011003605fc9ea401b8a5e360440286252086004c008800f0f72236c00d838327a9006e009800f00221894821802f0f72236c468801b007e14542978d810c4a410c10b87a5125e2f6c4988c2f0026004400782370f621f744a2861525560b2c74280ea846f189482180130022003c1d487b1128a42043888c6881d720b44ce403f8c4a1edc821401b8c4a410c009800f002223443ec852f1b02085c3d2892f16fa004c008800f174e40d43d88945177a1ac400d402f9e5a14bc6c082170f4a003c0088013126230bc01c88dd00be3964017833706c20b7c17081d1015e08dc1fd8124805f0044009800f1052251472c83371e5a234431290430072017c01787b911b60d5c41b8b9504be3d04075402f801e004400984991f8214bc6c086252086085c3d28939122624bc5be8bdb075200bc30f81750fba1edc32b872f0a2a17647a086ef120100be31283d70752003c008801311a212647e0852f1b02410c10b87a5125e2f6c3db8515005e1f7430a8619206a4aac3cf8771177a1da2017c625208614bc6c082170f4a24bc5be82f71cb20cdc00780110026314c4988c2f007e233401c802f00be1cbc3eb883b1072156c35486b5011d20ee312904300260044007803900be1cdc5f8854090730be443580a305c6074411e4837859609dc11b405980b24c7224cc499104d20c61688dc689330044009800f11a24f54409847f11661262416c0130022003c01c805f047e08ec180832b066e07447968cf51cb10aae5bf82aa8a5f1894821849f1f82004c008800f0f6225143db87b911a2145429788da893f20b4a128797093d1fb62f98e851f8d127e32787ed0022004c007803f00722eb42d7849e905b004400780130fda006c3cb86c1011d209e31290428fdb209c0098011001e20a44a288090fd920a63128a36904f1f2469447eda0ce34a2349c5b50d2519262fe88ae8c4b000c694456d907a23141f1449f822234a210bc56f0022004c007803f00721fb404782171b021ae436286bf104d085e3f6808f0ade0044009800f007e00e446e849f00361adc36086c326c65094471849d0886275c4ce82171cb215dc3cc9034893f1e6441494250ade0044009800f007e00e42b686250fda023c48086bd11c62e7c24f852b1f8240d4342857d1cb115b641494250ade0044009800f007e00e424f852b1f8212743f688dd08861e54088899d0c9215c42b6903490531fb404780130022003c36488e30f3240d42bc85811f820aa472c47ed8022004c00787ed0f2e24fa3f6c00f0022004c01f856f0f3e40d401c926f0fda15d424e801b133a1b2c2219362904f15049b19425093a127c221852b133a161c7e048058602004c008800f0072017c18988e317e208f400d88cb17a5)))) (q (q (ReplayFast.packedGroup 6 0x83e0058c930e0a1bd40d38743167a2aec187807d12622ffc583813d127620fc6178707011e0a9c3c8822b0dce280c112907b041e31dc5448dd5036d08ae59f8b15160e04f455d86f304b208c41b88a89257a0f5411580891b450a9e0058c930e0a2cfc37a81a7167a2aec187807d12622ffc583813d0e0e023c1638785044a08c41b88a89257a0a9c158c18f0bad08c69b487c0844b1d0c382807d127620fc4988bff167e324c37a86e7160e12ec25e813d20f6003c54483710f560f7c2ec83a90ba23454625863d199901f659e87a50f3e3ca2005c08f0e861e240058b3f045a089403e422d8f6a2a8a03ec743011e1e2c166806d00162cfc59e8fb515760c3c16382b30f12069c58a876d145a27a437686eb09f2280c007879f026a3ca45a98931127630bc41f822b06b20d841c3816902da0f9454483bb033e32bc5278ae50b6201f42a98f0f12f908ae1d4818b03020f7c1f18371033e2a245278331019a3792005c743011e1e2c16687891f6a069c3518b3d0dd6134c036879f1e52002a047c22d0e0a1d0c37588111576069c58a8b3d0f3e2bdc0478a030f1a406415982cd045601a41188a8908c224ec41f83e91e121f440b08e8105620f52118c06903a64ad48aa816b04620bb2158cabb08c224ec41f82b107d32aec55183f525e50ac60348f091a924aac583422b845a1c143a181a70dd6023c501878d059a08aa047c1a70f3e3ca457b8b3d045a204455d830f0e0a1d0c3768b150d46002c0478a4f04560b343b8827707ea271c0fe8bd4811f1c14376808f0fa209e4115408f833e1c1437585d909ae01b416687710f1a2a8c2878cf32022196a005caf715760c3c58a80670016293c071808f0fa2327c5ca8ae51cd63e8a047c06915760d841cd8f0907ea1bea005c06700d22bdc55d830f162a086c51689e9133e08ec5448461126224bc49d8c2f16fa314c41f8c1905621f441b08f0915460fa4678800b001a023a158cb95160d08ee03481d3268d08b60d38b15167a208411d86f50e06324c384879f1e520ac411689310f4a095e18a910b0076293a116caf705a208b459f8be117fe2c1c12b8ae50c8a3fec3e080af1c6e0d848a3813d06ba2a244d5860d0e61095e57b82d1045a363c99e8a4f062a038c1eb892f16fa095c21a84210a9a121417d81fd09e5108606980c902d21ccc49e87b5075237645514257a4ee1ccc3da83a904ad0ac659087a9167908ee0d3823b03fa0b443a1878d167a1e7c3758af709f23cc406a8a4f062a038c1eb892f16fa0bea12bd2ef154508ee16887430f1a08b427984fb0a5a1bb4245848317e208ec7af832b135508b63a187070f1a089626986ea834f1d0c0d38225045a1c1c294878c826f04dc2ea422d834e1d0c11686770cd61e0429186ed160e439c0a982570ba24734007824d00d908b60d3880f044a2cfc3a1878d0e1208b43da8aa308420ac45834421834e203c59f8b3d044a1d0c3c6881b15760c3c3cf8af719261c243a787a512621ed4551822d185e1cec007820f09e609644d18b9d084223e42398a89036e0dc46e9474f8ade15d42c18ae5149e17ec8fa473b8e1208b48f28b06844b1e0c112422ba0fa2c1a112c2cd0e861d3c163800f17ae2c1a0d3c7430fae0b4416682c7044a01b40d3800f07aa148c3c48705167e1ed4551822d04561a2c3148d34845706c481b92a706b1069e3eb82cd0e8608940d384f30e761bac3828b3f0f6a2a8c115822da2b234d2115d20d1a69089638385290f11069e3eb82d1058e0b343a1820d0456089411681a70e0a260437686eb0f121f4c04d84d31e11069e59e82b315760c3c0fe8805167e1f645518b53126224bc5ff8c2f16fa20a437a870719261e140d38837151220b43d58af70bb236cc3454837834e0e1c9678d490d1520b61dd82fb015e037c0718125149d20a63a1874f8e9e1baa402c743100a1e242958ad10afe209e3cf8af6900b15bc6498785034e1a343478db3031a17ec0b58125229d1f667338c1f07d11f5e3a18b3d0f161e44381852b0f5b2c843d4c6d115a11d3e5c48b0684bb021c12e874d9e220f0c206473b97122e72161c1b50b6e386211fc5b3009a0b0c11f47018e9e1d3400746ef96761ac63d88b3c8d53000c580462580062c0a0dbc9c7036d183e13a82d48b43006403584e31a1d084e0e482128a830344298c5ad1f1914566c79302893b00cc01a82fa89330cdc60a44938af6195a231c227180a180c1c687ce87b70cbc40c87ae87af160c3d2425f8e1605fe3e5869909c20f6a06bc7cf0c0636c203fc0d70d4601fc069825f00d62174298817f233a51a20bfc6a300fe034c12f806b0a6244ba06bc6a300fe032c06b817f1eaa1a8c2d0425f993e01b43e8814b89c6152a06bc85d086a118c2a58c9f01ae4674025849c81af10d4750849c80ff217401782ed05e23d942a6854f1d42327c303843503ce05fc645808902964f1202cc08b07a900e61c4835d24b6019c01c402f8f3200ba01cc06b04f6182c626402f805e2b9c03f802f101a2aac02c807f10161fd412f802f805e005c00a807f0fea20343e482d71752403494e88ad1d8500be03f87f51016016401c80d707ae00ba202c6b715f50f5e3e4879915ce097e57c8b071a6e28fa10bc7dd0e6a2c0206bc21701ae3134390870b071200e403f8059280e496c3d489b2842f) (q (ReplayFast.packedGroup 6 0xc86a80230f9201fc2d7879707a61edc84e43d398fa2cb203fc8630006435487b82d70f92008c2a5906f027a220c1e9879700fe1edc5c943d387a61edc3ff4883888a3014786487b95661edc55d487995021edc544486b8cb2358468d48679c862c12431c79510a5217e7708c9f0e423b0242ec6c314b9214e1b98b06909f0edc619475d8eb61d740074841a3be291233ac6750f5120ee3008bea8c1701ac033860b25ed202664785fd19563e321d8c089010e1daa0bfcaab07622a4a011c023101205fc6fd8705289920e6056808089231244547483788a2045a417c3c9081920b635e8a5c90531aec56042d39f2a2bfa0bfc0230e3a327c5ca817f0e0a31443ca82d30f2a1e5c1b98fce85a7085c87b40238f2a20243e587cd004601ac9f986010bee181426e82d3005e20a473e8aa2905300bc40487cb0bee39b2169c8090f2a1e5c0bf82d31bda0b447368fce85a705b416982170739008e3ca88090f961f340b6806d03a63c2413f8793004617b43388828804720243ca944f0046182c2d788298f5e39b404e40238f2e2024833802282ff1c54404817e853f0ab414f878a900b0e24089835d0152057401f47d9836a206c20847d78f1a0ff43c4447389ca3aa423947a993020e5450d4783836a16dc34747818bfa33ba3a7c331251d065632b81950ca904363e7810d0f991cee590800315f51cc653b8a790c32000c5444709831e050233bc70907320e6c60286768e131fe43354677930221222d1c5a30fa119ae3e687cf0e422602063c0c7010118d639094568c1b18d430646378a16050216ac40b08220a8416a460d8c6e003a2f0caa30bc229b4a33876315a20b6c18b88151c11178655185e10d321a6c222843d03de07940368081019215343038f048bc32a8c34886df195a47da2b2c97d0a0a1bb2296c019002a4eec34d45198e8e1d2400744fb97123d5a279c80b0f950166044805889a72c8459e84ab8d722caa246c6ed0a0a1bc2245c6ed0de6136425f407f80fe42720eccd5709aa0a247ba407f891a2b942d7879700fe2a24a3388090f322bdc2458b1503b22c1a03fc333005e2a8c03f87970f5e16bc0888e7c80ff1e644058809091a2b943cb85af0ec62cac03f87c71842074a246c5350e51122e4058cfa842f1e643e484ab005e085c53c418786ba0d5c0c383d4890723cc7ee42178f922b543e485d90916120c25588090fea2be4735897f141a2aac5808ae7160e0c0c6048571076e12345f08c2f1b52085c4a8895512ae20f462f8913107e156c15b85190a2e195413484eb28da41242184217876e085a246c94f042f085c74a44838f922be4269848d0f3213cc3e48ae70f9212ac0178a790f92176424144f389a61f242ec84ab091a1e646f087970f2a2c1c5608ae715fa269c3db8afb04be2bfa26fcac115fa1b0458044d38f922b52246c7950f923c9a245c7c9095600bc2ec84c306720e0c6f6880d09ca400c3cb860b078a059c20882d115fa29e457c8f2716021b0456087991bc22b9c241cb99147d11ce1ac928902c201b2238c5ab04ae153478d846f81920202210c54b0a9a10fc7a88f1106b10fa60888afc87cf0e0c1ab415382a62ea4040431996562aec5368d9915450b1e12d835c8563206c9a942a788863e0a075c1e101d646aa14bca490b062bc211cc56515e6292c2c08acc844b08e4525856f044a2f34566879f1f5d095e2fd9028847308942b78bcd0f3e1592118c69b0d3207cc222806c8457034c2ff854c844b1e7c8ed4115822a45fa107c3c306ad069e1e1800e811f023c0d3839306560b444088c3b17f6059c98241a786560e4c176808f00761e5c0668c050379023e1c9832b011e069c63d82eb018e07c45b78c3b1f11069e1c9832b05da023c015902d188d023e3e1881310221fec3cb839300560cac3cf82ed21f20baca03828503c6023c2ea85d109b2516471d85031c8e01b425e800f07ce252a047cb031cd6023c4978c5328b61b2c5758ad900c2290a047cd131c5e44e43d24083949e2bdc572831501c63e8a015c32b010a138c26c84df09ca4a74015839305d6216c0f180811df2108c026846f08e215ac00780830f2e4992041c813035a285c205407d9a262bea015c08509c6139494e8b5109b20cac041837d00fa08340f182ef039e023c39186e50f2e152c8c6802b047a123435a408f85a208e203ec08306fa02142718b5109ca136419580811df201f406882e9009a1e5c7e9918d0055020e19582ed05d6032c0f1808f01030204041408f8f2e02142718b510656216c26c8ef909ca152c17680cb05d6078c2118471009a15ac237800f011e3d5c015c02b1605023e3cb92df0b8502161958e5b1fd20c62041c0850106003a03ec32b05da451c75484e30aa1002e0058705167e38dc00587031642023c0d38b3d041e0894368807d04ae2b42112c74305a21e4428787071e221c246498b15125e24e45be8913160e04f41128c830dce280c06a907b06b61e7c1d48732844b2c1c9b48b070baa175c6c7861520e61952107c00b0e0a2cfc64987070dea069c3a18b3d04362aec187807d12622ffc583813d041e0894379825904620dc454492bd05620f52112c705167e1bd458a87030e862c8459e830f00fa24c45ff8b07125e2df4649814f0eda28b44cf86e720f61e7c5448f290f560a5c6fc85e1105d) (ReplayFast.packedGroup 6 0x203c02b87d101e629bc33e93bf152d19f673685ed01b213cc33e40f385b636ac079408d81b2023473640d98e162a5c06c867d8cbe2a7a06ccb6f1016035c0b4879515460364736465f8d961ae43688a9d15322a34407870518c5099677d8dd51e8103ce3dc8e6d208a17b495a8a6f09e62a7c54787d521ee204c4078a8b153a0c6c07985ed1df63d040e893a106c22fe431385751521015e3dc8a9d0faa43dc73690450be6015c54a847f11c61f443e5826501e63bec22293a105d2199c7c642658be6405c87f90510b5a19f432f85d080af39b482285f30f722a743ea90f70f46193c470805704ca405c8c684b511c60fe62f988dc84cb17cc54e90f70f46238c13287d10f960fe4537933106c220945fc8beb07fa074421f8445009a090488648e3830a03ca02bc64f1cda41142f98a9d0faa43dc3d188e31aba015a1fcc7d10f960fe441248e38be6033c8c68b6f096a2372470c5f30c9e1e8c2b7859114723d9451a84b5019e2dbc46ed0b92669236e629825480370b4429588310f261c1438a871d1876314415881b30a163b2420682af0035234661e871517d61a6c3e988cd83de2602465cb9707221d3a44bc0af1071224e00190f690d719bc551485d913e08c2427c5971799095e7c685fd019e3c6c60282571d2203120e0c30b038111d600184748d0b35a434247e78afa21aa32fc5f30cbd136e00184da8167000c05947c1800649ea387c0031aad0ebe18183ae8d031a049fc45c18ae2170222ac57d08a91bfe09f88448b133214151419b8b12066a32ec57d19d105162fe865c8087000c02140cb97ce01fa040c0cb010104e609c8080826704cc040413f827e0202060c0c10101031606280808187030c04040db828a0202054c0a90101005e00b80da8293005c0a44015802a0522372ca450d7e2922139c6bf04e51ace385818516091ac63ca8d3489bf1d8c0c2870309bd19163f38b3e8bff17fc238440b8822224c20545e190ba2bf22b3c645162913ee2ee8eb689df456427d413b82760202063d441018e0bb2252d3d30c8e084e3dc861a83873cac5284185815a000c38593f882eb15d46328b6281931c3c8ac80c9002a11c43e440c9913e03243cb811101a611e206cc4790f91032644f879702224c7c23c80ad00061c2c06c85ab208a178454440ad8e1e227c09e8213015a1f246c781c3263e11e423880c91c9a0b1a056c4a50c2a084c44f813d00061c3c38181750c4e45643168629001e09642ea84bd0dc63124492807b030a2ce459e8af7221613bc04080ad01be03d47d186ff15c913be87081e5048b1b645364185894a05d43168629113e04f43879159001e175425e82590dc6312403d870d18ee3c441b089250c4e084c38587030c2a1ec459b8a8716762ae48698185015a020487081d103ca0914427418595ea037c07a8fa30dfe2b8a0bac00302ea1ac40e1817500061c2c3818213094a227c37a84ef0d661ec42b39073128e30740c246b380061acc3d8910a8d6704f40a78361184e063c359831d18ee003a359c18f06c2185400185d918ee003c6058b410f4a24c4497893917c2314c48987b116722a2458a8af70c821b5c1b886bf173206822b3c7b10f8219142e945138c8e2ce2277c0031c510aee0b3840c83b3484c8208b868387129444f813d0e1e070a0bac2130e161c0c252889f027a1c3c59b8b13167605d457181c39b1e17544a486e706be0d74492818f112e159c0a04175945227940018b3f150e266c30a814f0b0e070c18487a5126224bc49c893b185e2f6c5be8913107e3fb40ba85d90bb607641db836d1b3e310c75e82bb16c10766514899b0692053c55c81d904de40520ecca87061234f417180af03b105d632b865502ea144c730836d04de348c0bb41c38c2a161c51489e500062cfc4cd814f0612070c7ff87a515722934498892f127230bc5ed8b7d12260b847f680af03b2176432b865502ea144c0bb41c386363b9449d883f125e2df45ed8931185e0edc37b8fed1116310c1f082690386065c77644a5913e04f425282c702da1742252c89f027a2fdc387870b02a6232c0408ea902d613ba109c89f027a1c3c25286e70bae1c3c25286e5113e04f43868d7918ee000c6a4800f1816233418e85071b8a23848aa8213065e1aca252c4a525a52336001801d0e1a016495e48cb82a612ec2eb8161028a01b420c8080913b15d46bb8b6290fb10dc6a8403f82d6327c2f980cb04ee00fa354c6a921490efe1df82990fb906862bd855b1b52124c32a82b7034213ac43e88d70861224e1509026811f023c60641d9835e3c0a03bc79711262c040018b3900ee1ec459b40778b662c0445f8003113a01dc3cb807f0be62dbc0ec48bf819e17d42a6489d8b66152c716889d1c2640c434c48bb8d52347244ec797164a2c6c03b93c28b773dd44f5898d0dd501de3548cff166e1e5c44985bb00ee2272459c8ad07162dfc64f87ca915b1f3c3038db080ef16ec3fa8b39160243fc453843f1e1246da03ac07500ee1d02453c5b300fe17cc7b280cf263922760048b0091370f14205489382222c02444c00316562b443aa8003285e3112442c339173e205c16885af047e022c6d14883866616cc0688fe5220a4984177486383c209023ffcf75198213e4024945488771c0435a43d388762c4a174c16905060ba41ce407f90c6))) (q (q (ReplayFast.packedGroup 6 0x1db44b1804f07761a0457243bb95122cfc55d89e91dca24c461783bb0b0e32ba413c0030bd22b943cb8b3d22b225542ec80031c261094338c89d104d056e6c785f502b5002e001800b0ce22574027467192964ec2027c003167a013c58a8955167e159c3b98d8f15ca3b944988be10a8623f434c45438006250a027c00322b217b40f9895a8017000c2a18797167a002c0ff804f14d9002e0018797167a2a240058a4f12aa1764338933715ca02e46588b3c8ce3150c6c785f5172e07bc4a445438006002c5278a890ce2257c2f98d8f0ace1d8c3918339009a150a4afc0031512002c527867112be258e5ca894b1c25257e00187c90acd19c64aa85d9000617a43388797167919c60018f3715c9013e001915910360b3c38c87930a563bca005c00300161c8c59e8a6d1d1e002c4a491590bd217bc40d81b51c260b3c38c8b9727721e4c031818b0a5619c40278c9d002e049a4a4c003177a255488889591292256e4a1869a9293000c3918b3d162a2b947728931185e444454481d105be0d844a4887692b3363c2fa8e130e320dfc5cb843d1d2209dc4a7c0db06b9002e001800b0be6363c2fa85e90f2e253a43bc00321a9002e00187c910ee25647bd91590016159a4acc7c900062b44001887712b2002e00590d492b3000c8b64957929630143504955800625540c2895700fe2cf24abc00312ae442a4aac00312ae2a244ac869b03de363c3e48955167925663918a6d063e2cf24abc30112b6257c0f98b9512ae2564754943c92bf3c04179495da85e1c8a4adc16b12b607cc03684e52879256e1808f0105d525664ab8d791d523fa46b8869a92af0c04176495580060b6c885494f83de2e5c2b3494d83a60bac1788301015e319c3d2494b972a000c2f688770c6a1c8c43b9111172a0e2c390869b04ee0d740018b3d10ee29b45ca87211d22036c21b8ef2929342b4227800f078635246f547c1897a3be43e04567967a2ce43658566928f0f048de8945896a4bba49fcbe1017524b64968ad08eab1d5434d45679642159c49f4943830a435249ecf57028217322b3cb3d1672250c49e85669287109459f8b3d16722c545838847030a250c57285870a722f8436c893114da1e94606910a92872ce459e893d8886242e36b8ad08c572cf459c8b15121645b4568862b21ea2c844a184430ace2b9459f8b07108e061449e4943964224fe59f8b07108e061434c462b967a2c542b7858715ca2f34315493d95761b645368c0d151247b41b88ee517f224c40e88be11dd124b636b8b38922b061434d490f81a63012485c90b104a43d4590825f01e5242e4128b3d21b62c844d28b06920f4ce43e5413782da05a409b84bd107124062f48e0090b703142a747af803209d23b5c28302d201b23aac1e503de01b409d928685731e5c15c43e98f922c0452e86c307d1159634c85650de1026677d870b28461a644be8441086e022c04c82748e471c8c3aa87630e511c8e3cb8fce866b0cd4088851501a2260c42d44ff8a9a152c0678b6f087112fe58a8c4f16710ffe3488ad104b2283c3ac90ea867f2e3c16342758dda1bc428284be848f39443b44009801204420a4c7230e5a019c142827b050e0bc4123835707fe061c1ae90e31386021c05489ef0291091e0d482470f6a4342090c7b90351046e2da87970f323f72016c02d00461e543cb81111a6900b601685b5102a1ebc29581210a9e046c2504121902a1e643cb802d0b6a1ebc2958795086a10fc19f86930236048423c90210d1a09d404580870c9909d681f84ff097e38143b5877904ea1bc219fc1990116142481f402d902a16d4016833e91fb10943cf909886cf1d8c3cb836691f31d0c37648f78d221e8c72a86b900162caa479c8f318ee17442ea8503001d23ce0a18bae88170e4c20582ea91d738341ad4559a57a156425a87070be2175491780da91cb23942d2cc9f07321692472c8e5180a034c1cd8e8691cb1a6422292b48b4b327c0f982f1193e07cc3038c050a921a7a2d1c85f0b4a327c2f987c303e6168c34f45a5989a169460240eb841a03aa471c2af22c123863b08a3e91bb20542d587ae8eff206c168852b0f251d360d6881b0efe14a43a648c98786050c1ac46338006211a317c62f0c66003a03dc70100f61ad231cc63d0c72003a456c78b1bde1daa449c3170351018e40d870100c61c0400782c90f1521ae3688b188fe718343f943e98f2e0fa2417c1ad105d212638c8c40899b195432b84cd119119264078648893306d440d84988ffb3fec29c8f13120d1a9634d823103e607ac2ff467d8f3e2a42337c1c903e9197e30f8f9e83531e5c0d4453f8a7a14fc08241a98d4a197c54c81a914a61b243b18a8c835306a43cc8a90835306a419e8a3506722a2c337808d152919be69b886a835306a433780230ffa4ff2337c65f0ec644520d4c65f0ec62a3454c87af0f321e54a17856f0b5616cc5488aa3152a28d402684571a6e06a454581fd28862fcc54e465f8cde197a0fcc8ad03f230da32fc97b1546008c9fd44f38b6622fc19e807f114e17cc87f8f6514720ba41ce827f1df609040248f7485a7220c088408d81b20234079c89305a5036655093f900063872046c08d154633f40468aa30ff203644c0865f152e2f2c1418f0081b3023455180d91091023623f80d91cda17b42798a9f011a) (ReplayFast.packedGroup 6 0x1bc038805300e6014402a80e1025e02844fa85770afa01bc038805300e6014402a80e1025e02440498d690f3227b41828a0901c6080404e457780de01c4029807300a20154070812f0bfe35a43cc89ed141215dc50287630b31028611189fd014217fe500806f00e2014c039805100aa0384364812e8143024c04b80a11ad21e643ca8a1113da282451686190fcd088e18582228b830444506422384464ae41db87951459088e037807100a601cc028805501c204bc04a8091118a225435e8a150f2a28b42e081d10402088a2e0c06f00e2014c039805100aa31542dfc7b710ad166635e89868afb1b245004559886a152a2a1cbbd14190386029807300aa01c4028806f01c2215c3cd87b71459127e3d98a2888ab1ecc42b41fb8b16164c22a40e189b6127c0fd809101261e8c36c86d30dba288450a8a010e0621cc3cf9457200228244f682250652038449c8875020f038c083449f93fa1e5c5128325093e285436c8a210e061b74500879f188228245028b631276122441f852f876e4ae226fc7d5091107ee039807100de0154028805309be28840fd86cf130d07ee0fd869b030a283226fc1fb00e601c4037805500a2014c62a8987093f1e5c24f41fb843601cc038806f00aa014402989bf09be261c0fd82850d9e23e451044df843626fc29784df1ebe2882297c69711f2288426fc6d909b71e5c51244bf8f3e2822014cefb005218d438586992846026426a912b193e4ad2014c0292535127e3698a2488e3202c06b4455940a03444f6422d81662c82032c0650459113e8d092928813072c34d43ff80162cf40b8c007164223dc0b843e59642002c87a4381962a161c572406580ca06141b3cb2105bb002c59e80b38d9623dc59c406580ca4b0c7d38947078612ec82140658f7e002c59e806505ba159a032c0b3067a456406d80651a1a23ca186c7bf1c6e211c69a830d07020f941b38fa700ca02cc8ac43e58f7e38dc423830d070234d40058b3d030a324c86e43af830a254c1cfc25306b90e0669a85ef027a0e0447940b386fe02ca19ec4bd245e45bc8ac430d8f7e34d44238e3700162cf42b3830d05bb0cf416e4367896a3c440368947119224d4059433d800e42b42278065208612d41e192ee861b002c59e818505bb23dc59042bd830a310214ac5a91845090e03685fb1841020e09e88f280171ca4041800b06cd020e041872880831a6434d844503ca07bc2ff806c8017002c0204083960e01040418b210486032403f400b80162372121c723008217a434d81e503de11c2041c041278e17a42d5869100fe3dd48f28a391eae0ffc29740659f4e136a020c7970e5201fc032872300822c8426f869b0d3207940f7843d088a01b4237854d000e2c1a020c0411be5013e19e88bf00920314431806c80831ca401190d5160e1c8c0328b9f15762c54041854d015e090c5518a39096a12f414a8a4f033e0ebc54480d300da1e5c1998041009d0a565cf8023110622fc062839f192601b416692e684870194041854d162a090c52788bf192648bc013926d018a127c12d814314560d7a121c08300ca15340578723173e2aec0118b3f162a0c343cc8af708aa21c4617901b1512034c505855925821fc483e40658f2e0192081c8b319c9019639485b30206019454441038e5216bc4448b0680cb2cac527856f162a14d42cc85af19122b442be890d1182228c4378103052a2aec0cf88ef00ca2cfc551802300fe12fc30a87ed1cd5040e5278307162a0b6c391821b13d228b40e882431576067c22a8cdd02060b7437d83e507660ed403c88a10d820af2121c72304863bda14ac2950a6a16bc6448ad10aaa2cac52783070e460ce423e85bf0afa228c16f83611dee205c16888850a8610222bec45718a636e22a1c2af047d132e392871923e5120e3bf8ea90b522482207c79b05910eee36b8ac08593330c57e4243973e0ce416885b30b5e3f7a0ffc6c5025d078600189c883ab204c6d341c78592206c0da87d9081e3aa48234171800e2c8404190f482b7012408c808b0905020e00180831672001c46a8b2081071f243cb85f50106000c6c785e90016010600180230e4616bc5cf8abb162a0b3459f879915ee1a14527857d01c60c34499819f1546282c54489fb07523f547a8854f086a036c0f0921b048207f4020809d99d60bea041c003000e43b2027c883009a0672005c72306660272003c00300162cac0038b3f0be62e542fc8957022207bc4138b3c800f001c001800b1656013c041811100fe363c0c28e1a8107000c39f8b38809f000c59c87230ecd001e3df800300162cac0278b3d000e2a242a18c0d104d001e001800b009e001c59e404f80061c8c0ad8110800f013c16d800303fe001c572815b12b24442003c003009e07fc58a83d90f7e002c59589550d2217644cf89e9091214d42c387b51dca3bac5518931126e24bc49c8be1127e314c48985430c66113c856800f02e20f0c6f586150b8a18e432a865701061bc457b9099099603e412185c1196a0adc0038e79176207540e341ff800645642f5881b059e1c643c587931bde19e4116874d25ea003a027c00305b61db43df800b12aa12240278ae502222cf41dd8b150006002c59581ff104f1b1c536404f8006002c5958d8f1092056c90b400b80062554244800b0f2e2cf44138b150c56)) (q (ReplayFast.packedGroup 6 0x4645108599013a27c404880930f4a24e436b887514020424057850c812b025c0fe8599012a024c09589f9075615b46ca412b813a27c40f88119144216643d18091012604ac50286bf14322d4489a84e313da089489d8d6d105504ae04e89f103e20464510869d08860c1208cc07300e201bc02a805100a604643818715093e215a08cc11913fa04ac04e89f1012e07f42cc809501260a7c516812f07520f8c462883d1116080214fc11913fa02744f88295040330344fa412f90060a7c09787f2823304ac04e89f1012e206c1008a2d02323ed414f812f8e9614b410c4119813a27c4095881b040228b40978a010232281404b81fd0b32132c15689ed0f3a282408380e3204508060958119140a02744f8881b05a230f41008766855b0464502812b0b26132c4f642018e2a2fac3c04119825602744f880970b3208045b187a51412162c2c68a0113da4cb4236811913fa44d44fa852f052b025c0fe84df076e4a0c462411985a220c41568118840314d4095809d13e2025c0fe85990122024c497893916fa21d410089fd05a2206c61e848919be27e46e28f1113ea4b944f680b90b1a0422100c93b107e24bc5be809703fa16646ca92b913f20ea414a412b942204ac4fe8489012e07f42cc809d13e2137c1db88c5107a30744458ee513ea28140f887a51c724afa095ca1108aa2044514820108422814504812b109e2802095c4210256282222ac07300e201bc02a805100a6150c514857d0e0611522dfc5970ec908062cc85870bba0804772457d813a27c404b8fb5053e1abc34d81e50431150e04e89f10e2a39ec6538beb0f9914be3ce8a2c85370a6c3ee44df8b3214ba12bc5ad04ad11de2d28551088a074c17844218af61ca2151c5990f4a2d8c2b781ff979a2812097c52b1a7e1834418877f05a21d4400781ad105e3aa434540d585a2035204bc489012e1ee44fc401b8efe006c38d8bea812f01cc038806f00aa01440298097075204bc38389fd07820f0c1e2800f145a07fc50082a314421afc50c846b0d6a1d5c2df42a3812e04bc1d4870713fa0f1451687b10a8628a20ffc3a90e0e27f41e283c10786003c3d1812b0f42283436b8a21177a07fc51482a3142107fe380881b08ed04ae039807100de01540288053025504be039807100de0154028805303fe28142c38575142228243cf879d025e28b435f842083ff07fc3cd879f145a28242bf857b1402284433c84218afa28820ffc07300e201bc02a805100a604bc2b786bd00e601c4037805500a2014c5e685fe81ab0cdc304409780e601c4037805500a2014c04b80d5025e10840ff856f09121afc51086b9142a2f3450285870d9d10862cc84df14121e7451684210e3224443db8a1d0f6228a43a78e0f239618549558a0c89bf1e8c2aa84df0f41035604b81ff0b320254049879b0f3e28b450480d5144219e438c88c507c61edc4fe8a0d143a4bbc25a86fb237a2f5c00788c90f620e0c5144719983a1c6233cc07300e201bc02a805100a615bc2ba8a05179a19e206ac79f14121e6c516809703fe365c06a857b0d9f28442bece110ecd035604e89f10b32025404987a5127224ec43a883f020e0f8c4f680d513f907fe2cc8a0103fe28442c7857d084310844fe457d83fe2844500858f054628a423988110af911ce1c185a708e61f32151c7230d9e28243ce87b1145907fe5008599013a27c4151870713fa1e9449c887503fe27b424c857c83ff01cc038806f00aa0144029810703fd1c1e2cc842192e64ae2151c07300e201bc02a805100a615fc0ffca0902571e7c0ff4097813a27c4039807100de01540288053012e12241db89fd052a04ac500858f0afe164c5088a0913da1e7c24c82a3025d0a5604b8489076e27f404e89f100e601c4037805500a2014c50285870aea16345088a0913da1e7c24c874c8257014c02a806f00e201cc028809d13e2025c2b78bcd130e12241db89fd052a28442c8857b13da282419b879f025e1adc0958a20852b014c02a806f00e201cc028809d13e2025c2b78bcd130e12241db89fd052a021478883590e0e28243cf812f0d6e288424c877f08e61082383c09d13e215542c19075058627b204bc09712721c6209cc13900d9025e04b8488844f1fe411341078b32024404981068df701a4039807100de01540288053113e1c1c37d8986812f244c039807100de01540498051012e014c1db89fd0f16284432c92f10c2a1b3c2ec8a09141a1e7c2e8813d0b9a04bc3c992891c451e4e2e685d1027a02744f886b9142a1a6c76e81ef24411e2e1db89fd0e9e1d9e3d88a288e9f204c1c1822708e61f3a3a6c12f0e7f1afc51047298d9e1c8e2cc8f428e3316643d246fb8d962882367c61909111af63628a008b33166418789fc8c671afc09745998b3218ca2bbc57713d9166604e89f10b3228843658a1503e20c046dd46798d96261a2ccc5990c670c244fa45998b320c544f645ff8d72261a2ccc09d13e200ec50085ff1fd21b442cc8a1503e21d3a2ffc09d13e200ec50080690b3302744f886d1142a1c94606457d8dae28822bbc03b060b1b5c500422381a238e40f6902081c31ea4490409d80de01c4029807300a20154070812f013a1b1c51242019272244c978409d813a2884037807100a601cc028805501c21b0c09740a186e222aa04ec22313fa) (ReplayFast.packedGroup 6 0x1ec44f281df1eca27142b7810683c304d40dd8223136106ee04e89d5037627740f089e90f3e04144f0830f093a22e449d8135138a11844e687b1139227944079066837704144f0830f093a22e449d81350d961e944e8856f0dae06ea14fc1050dba278214ac10513c21b4c4e842018d96277209ac9c1020a278409a89a90b1a0804699422785a2234209ac1350403089c4e0413f820a1b444f04135826a26b44e0810513c202744ea820113ba1e7c4e2813f16c61b2c48189d111720a7c14a89b8853f0c0408282a313c1080609a89ad138204144f08201137a162c3d283010da2274414f89b905470c6c6be89b0853f04144f08309136207c44654295826a26b40f089e9020a278401a803305fe0c244da8dc51361080604e89d5026a26b44e0810513c21e7c4e28b63040226e401d8225861226c2100c105040104d64e0810513c202744ea86dd0da61b644de89d113ba04d4112892f16c609963cf89c4844b270404e822513a9089e04e89d5125e0896629879f027f04144f089c50aea18fa09ac10513c20ca418f8325135226c44dc811990e61dcc80041119efa2722083c033006e158430c812a820b02743cb89d4813b04644f0812b013a04fa05ac6d71379027605a89a9062a041c4e681350d72274436289bd013a1edc4ec409d813a27142ce8703179a30344e089b10b1a041205ac0b5139a041c184830f062626c44dc89ad007607ec5624107806a00cc17d8037006a1ae44e888b51172247449d8c250f4a276436285870e0626f462089c0816b02d43518035006600dc36286c70d7226f44d689d10092044411282fd116a247461289d904be041a112c3a9076e12644dc411186020c2479789b0820b0c8401a8031006600dc35c8cbd13a224dc49c891d10ea1afc612810513ba276405c87031382310408841fb86562f640f88391172d02d60fd80b5136204644f086bf0d8a1b1c35c89dd137a26b44e881f106562f6420d8fe883f704644f086b913a207ec4e0811913c226e405a89b1006a00cc36381e1135a27a41db8611117224ec4159135135107ee08c89e1137202744e280350066089435c89d103f624bc5be8611076e1e744f442259372080618789e083f704644f087a50d8a15bc0dd40b5825604644f08309016904fe35f89dc816b04fc4dc80b513ba206c4e681fb03ff24bc5be849c83f704644f086b913a21e94772856f0b1e27040ddcbcd137902d608c80b4827f04fc4e68037006a04644f0831b0d72274424e88b1116a30bc48e8c250d7e27644ee8703101e1a6c4f281d111dd04fe01b80350232278418d86b913a20f643ea864f1042127445888b5117230bc48e893b184a3b944ec89c9138217cc13241358d8e26b2097cb8f04b60e8a095c1e113d1046678a809d813a2722084cf1f03de327a04ec09d13c204244e6857b000627a401b80330c32158444389390d72274401a88ff123a30944ec81850d8e26b460688cf1361044636289bc821302744f0800313d2155401a8033006e04244ee86c5137a04644e085750c7e347c36386b911fe26b44e8891d184a27640c2877f181a044208cc09d13c21b144de8f7d0d722742088c9b9063626c2084c09d016b1afc4f0409d8d46044404e85ab0bd202d408489dc801304442d5880b0011042635b86c113a23c744de40b5822211e405785e9004623744f28301016a47ec74b89b1137212745fe901a816b044446e830108f202bc2aa8035006200cc4d480a1137a160481240a1902a04442f484790b5614ac05a81bb02c60b047cb409d800627a404e88ff123a02844ee8023020f1ec44f240a1806a00dc39a86aa813b000c4f489cd0c3200cc01b8562812f1e7c4e285750af6270483089cc812b04ec41c40919c3a2c12039c3cd06ae094c1ac813500da01bc3cd8b6f0dd61f343a287f500e613840ee4073826a4c72038c73114f501be12d8253027e04d4259806c80ab021c0c340538eda2ef4028cb0100462c0a00dc4890ece014400d8a25013a27c402a8a0d019601fc2f9810300a627b416988a70b6613cc78487c51eca13fc96c80c480a7014c504801b144a283402a807f0206202c50880cb13fa34dc244405580a2006c2e08a2480a7006c3cc8a2480a3136c00dc01b1422014c02a806f00e201cc0288091130e1ae450c8421097d006e029805500de01c403980510122261c35c8a19025e1d9c029805500de01c403980510122261c3658a211c22014c02a806f00e201cc0288091130e1b2c510880f013a27c43688a01003627f435c8a19012e07f42cc89f90f363654516883d118a137a049c3830edd0246039807100de0154028805302322884319811914420c1404e89f1012a30344fa85990122024c6208a05014227b42c68cbd017230aa050c09d13e2025460689f5012e07f42cc879f141210841518a11125e24ec5be883f05f6037c16189fd052a36540508a2d13f2089c51440958232288404b81fd0b3202744f8809513ea042450c86d7140204ac3d2892f12722df443a82fb01be1e7c5048421020e28444f682c313fa0a54097c79b145904ae08c8a210dae28040848a190ade1e7c504857503fd042608c873e812b046451087a3013a27c4039807100de01540288053012a27f419581090256280401d82250c6504ae04e89f103e207ec17741098232288404e89f10aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c13a86ed01b214642278e9109dd025e3cb80970a3100b61548d690059025e2dc88150f32008c3ca8089076206ac04b809d0d1a1a243bb80d9018e315434c89bf12fa1bc206cc5e90085031e0118795001602d606380b50f622b3a063c7b1163d02d635d82be813b18b469a4097902a300a031c52b00bb37d4130403587123f440864033892a2a62018c6d914b9009601a8fe9007600940188873004a00d43cf80330db21b1c5924035865a0bac01a806b004a00ec19687a300ba07dc3cf8441016a1194211887309b2077202ec1eb004a00ec0184035804a00ec196879f05d640040f98ec6804b00ec19680250006031c01a839300c61fec095810d0f9a06bc04b4035806a0094063832d00ba027205ac0c305d90276001809d016902f614e860e816b1e8c5a0800302f22b5465880af213e036204ec34901210176001832d036a201c048837d1135009606e80250a2a0e3c85a402581ba027401a832d01f204cc05a802506fa4112012cddd0056006c23e83d90f462d043d28939122624bc6298b7d17b624c45f082db020e47243d88fc3208a429c02e85db0bbe236c1df80e5026a02f429e82b7020a21540bb88d311ce196401286cb0a35041646484e91b5a003c0c98104826b00ac00d886110ca21544408f18820f32fc65840b5806a027406e8133007603e41ec8393177a041c497893918a6244c05a8d9b026a17643e18b9504c604fc3d18b410f723f0c4b78a91151e1864658865702a210bc54e413f9f7e094c0f38b83129d04d61c98d6b263902d601a80dd177a02741c98133065a04d459687b915363efc63d80cd016a457209ac03501ba02743db81338f462d0401d8133177a041c4988be1177a0e4c3d181350bb243d43e88b210c6a1c7c8004135865a15a463d4133861a2cfa095c8111ad60432070cc6d06e5031e2d880d1216a031c7f440dd813a00d406e838f216a038206ec09d006a0374070c32d0f462d0469a839318f602bc066812b0bb20382095d31d10a503866588ad481bb16c40689001018f10fc2a7409d80c634d42db81b5018e02747f4821d27f206d406385b701ba00ec04e8fe9043a0384007851f0d0e45641968653025604cc2e48ec708d6452c3ab90d48267198c49580c282570bcc0948d6520ea0d72070cfe911924fe206ec5b7036a031c04e8fe9043a0cb40da85b7013a3fa408293f8818f0cb43d186290c5a003c06380e101ba11fc59f87b915420df41e08df681c31ec40704107820e04467a58a5a820f2d8c136410587820d5c14e840681c31e8c19686290c5a003c063803b1ed5031e2db81b50a56071c49040638b6e018a05acc05253100d61898034813b14942f58686812f104414082d480c706d401d832d102603842054035807600d4530809714d6018c5de8ef0812f00ec52e80030f6229b2031c03b14b900d601d8033065a0bac17681eb03e6030c01a9000806f1764626403590e6299c35f8a63194e043c08e887c806700ec1c98a6b06fa1ed452940318f3e3b1a015c10513c200cc4dc802b006200d41898315135a00ec4d440358062041411289e0806302744ea8265006a2734018892f18a604144f0857b020d00d60158135022200d414a89ac806b00ac09a85a9020a278401b89dd006a1b2c4e8403580562f3409a4031805604144f0809d13aa00c44d68035139a00dc4ee86cb0f4a025c4e84037805604d42d48033137202744ea82d1103614ac4188701035a120c764868c806b04144f0812b0f4900c6015810513c204d436986d913a2277462081e110921c940188e8d139900c60158033137204d42d485fb245500ae08289e1137a02744ea8031006626e409a8035136200ac111403580c607fc03189bd020a278401a8fb1135100d605a89dd026a04144f089bd00c61b444e880fb006626e401b89ad05a200d44f283370f6a26d478887d9139a163c3d24063820a0c244f04037820a3cec4f04031937a04144f086d713ba26f4018813f13a100c64de810513c202744ea8031006e1a6c34c842500c627342c781330e0206ec063850f09021e7c46f89c518a6041a063c1350d3210f434d80fb006626e415187890f1a077c168840300da031c0fa4133937a080409a8699087a1a6c07d82a3006626e409a81bb053e26b40f7806d034a04ca151c13501f600d44f28033055a26e2031c09d13aa080409a8699087a1a6c07d89bd006a279401989b900c606b4151806d037604cc156cf110f6a26d20ddc1e5037504ce237813302dd0a8e01989b9035a206c09a8105059e0a0c3b981ef08223b2436d834484471b744d64201826a1a6c4de81df1b1e27220efc1ef03770a7c4d64035806626e409a80350376077c620820113ba204407d8beb289e1f4c1678c9e840300d409a81df188202d20efc035006626e438589d903be1fec3db89e8816b041405a89e083c304d442789c483bf00d409a9069139106ee01989b9026a16f44e44035806a2742095c10513c202744ea857b04c900d608289e1006626e409a8c01040100ce08289e1037600d40198611076e04aa0ddc10513c206ec04e89d5117224ec5a986d313a21b7404b89bc837726b40dd89a9020a2784187809d13aa00d401989c9000627a41db8611117224ec1eb8264837704ac09a81bb1362034408289e1006a00cc1db8611116e221c0f089cd1392) (q (ReplayFast.packedGroup 6 0xc0a1818f0256304c86a412b8006050c837854b0aa2046c4cc811f0b62047411e805d0aad046e0a18089023604ac7e6835f1b1e4a1c7ab818d0266130437f84d9081104ce0a183591f9a12d4909813700d904ae09580ad170648bc1298d8e8257006408d81431089046e0a1818f250e046c7098143031e4a1c0c59141087a02b474888388237050c0c785d1250e1524709407f81b61752028ce6f276a29a2017c7fb078a11ca011c0090d62008c3ca879900120144735800b0f2e01fc7e18e6d005e2bf45738a79160204ac7b8811b0af22b043b184048257008c004879500162c04736802f14f21e64573879715fa01447e1807f1cd62b542b8811b101a169c74e8217105a2bea08dc73512fe2aac1aa83031b3e0fb44a8845b08ba20f407c40f195fa32d4560407786de35ea028c009025601dc0a4805110323b6403b821b00a204cc3cc879700960fa42da88190a56114c349811b0582141c200868c80ef00240998ad5025604fc0288799001204cc3cb8ae714ba29e419c85211582115c03b8bb71d2e013451f90711b72074447d8c2f1a4501de2908afb01e23ae2028c13300122b54095807700121e5400587990f462b9c1aa81351016014409f8a790d8629746f08a3f0ec20d84238807e827f1e540058009026a202c070407780121e5c57e800900ee05240a8407780ee00244148afa80ef002455580090f2a002c693942f027e01dc00481330f2a202c335836115aa002c1db88e114f104fe3cc800915cd01de0048ac1027e04ac15486c100ed04fe0048797027e178403b4151801229720a4c6c91581046e29586931b8e142408d413f804604d2099c7950016002409980231a4d04ce09985ab026a3e3440585fd0cd619843e5413580121ac2099c009057104ae3cb800915f9006e00d8e78805700ac00d84cc8243006c01587fc820f00ac0ca41058056006c1464103803600ac0e040f9803641fa06cc02b0036167a065c01b06ed032600d828e818f006c1bd40218056006c01040bf803600ac7e440b58056006c77640a98056006c78540a18056006c5b0409d8056006c42c4097803600ac42a40838056006c41a40798056006c428404f8056006c03c4043803620ca020c01b109900b600d884a801301fc0418795001602740508009012e0482004c041010600b43cb879901b2479402185ab278e00243ca84e30e5a0a1c02787690dc60abc9588a38809f020c0168797001201043cc8043278e138c3968281050e1e5404e80a108f216ac06c800b0b7627ac0278f5111e64112050c7990f2e010c2d593c704560ccc05084e3263238fa050c3330f321e5c02185ab045600b406c91e508f200243ca922f0e1e0f6c04084b503c63d5470a8247074502760208083005a1e5c3cc80d923ca010c2d593c708f200243ca809d04560284917870f010212d403681e7048e3b42050c7950f2e138c0368287050a0bac1978148813b0104041802d0f2e1e6406c91e500864f1c23c80090f2a002c3dc81a91202003c12c8925012e138c0368287075e4ac44f782af13c5025e3cb879901b247940218901001e0964016847900121e54917870f219e49ac4a386ed096a44643b5824701510106041802d0f2e1e6406c91e500864f1c23c87950016032422280410d361a944df876b0dda1da49358120805b1e643cb80430b564f1c06c802d01923c6c2228c5500821a944df809c805b1e643cb80430b5600b415488dd01420ccc4e9402d8f321e5c02185ab278e02d445f802d012e3c5a05ac7990f2e010c9e380d923ca06642d5804b0d26274c7ba822b1eae021628c8ca881071e643cb8043016a16bc0418795010a01fc08180bf00160cd406540bf8be64ad41528f64810702143cc8797008602d42d7810300fe1d8c3ca800b018e03e401185f31eca020c05784f31ea2174430a80be81f3031c04287990f2e010c05a87630f2a002c07c8bbb10463e8464c8de11a6e385a07cc7970f321e5402180b5010a031c00586850195037669b8a3281971ec41e940c78f321e5c02180b50b5e040c03f87630f2a002c10a812101071e643cb8043010603e2042c7990f2e010c05a80cb0ec61e5404282150015021604287990f2e010c05a85af020601fc3b18795001603745e38c99177618640638d8f0596056c70b87b903523c4446492b107520f04334800f107a4e2c4a88ff2818f1e5406587970f32010c05a876300fe037408340858f321e5c02180b50b5e040c04280c6820717c461040c78f2a032c05a807f27f21e643cb80430b5e0cbc7f080cb0ec60df4715810522e635946c7854906ba0a140f387c101b502d603f80b50f321e5c02181850d36040c6c7922f004e24f425a806d018e034c0f58095027604b494340c78f321e5c02180b5030a040c6c78027127a12d4917869b018e01b43ca81f511264b0409e87092425040e05a81850d361e540f781f304ee07a41418b83129e224a05ac1030f2a002c3cb80b4820f4fe4082c7990f2e010c3ca810500d612d469c8fc70e1e24f471e850709c62e1c2a88b65015104163ca87990f2e4bbc1e083c3001e4e1c25d91e682071e643cb8043004601fc2f981030f4e43fc7ba870f0baa1c4c1724083871a0b5c04140f99d0a01b206ec885173e0ce416887490b5e08fa063c75503de079409685cb00da11bc41c409d8f32) (ReplayFast.packedGroup 6 0xec51f42ad8d722bf2154c02316060c2453c42218046088458141198db21b74580811915810a96011830f16050a8e3fb87151a0a37ec2708f08853f0ed4050429d851a2c1a14ac02316060a744988c2f199207443da8b05052a0d2407981a51df62bea14ec29500462c0c18d86cb0d7e1e9457d8afd0dae2b040258ad50aea06d214ac349052a39fa14bc79b1d62297214acb0100462c0c3da8b050fee1e6c57e86b90d8a2bec5f18ac0851f1e74573428d80460a2e58182818d7e09763cd8afc848f1ee43ce8b068453091c70e42218d8a2b0210ac5750bc60c6c44e87a509a236bc49841b58f3e2b9a0d2c02308f505ee01181b4824b039c17c817b1f450276025847d15ca1e7c5278af701c62a2405c800b167a163486586a3042a2df4629873305f63eec8e084a70abe05ec04e889111b210c400284150412088429f40bd866e030409240818f3634d2025cc4100961c2c3cd82bd1a69012e02582a70886384c62080bd1afe2004040846f0f36042c86a408181e62f342d8844300962d446208e13017a35fc4008f51054e3be46ad81a5010236d4282835b0f3610720d2c04b08861a74233828b04521ad205ecc410e2a1e6c86a408182d23aa4400404b979a16c483084430d3a310402580fb0e4a1c0c05e81eb03961e6c04081a50aa23aa47e841a59ea21dac1ae41618c2a39ac6c78f9a817b310402587030e4a1c542218ea701a649dc2a88ea902c21e6c7e58e1d2241012e3cd8bcd1882012c60284431c26327c2a8870b0e3e16c4830869d01a626fc3b58f5106ba020687d911080972f342d8804b051616bc830884f0886384c34e8c41034a07ac040879b10ba1c3440e80d30aa23aa40b3816105da20e41468281017a0d1c12e80f4851b4174809840d068d0a2e83084431882043c77c84f922350206221869d03d6384c6208d7f1086154476e8ef9010106965e685b10096110c709869d188219bc75389bf00320a046bf884303490a06830844318820af414086b508d6122a140c75722361ab424d41e583ca27da136c54b0a9a10fc237806c84cb11dc2a3869e84c715342a580cf088a0a22130cb3b1a66293201cc7050dda0d343e640358712043401a915502c2072c01c4207840e0ecc17b42578046336458142478f7e34d472188030e8a06b211fc0231f3908d63688afa845f1e6c583422b809e2282112cf091e82233477d4223866e37f210ed0fd1301028e05182f8842f2f645a884411fd106fe0b181be842b23b44518e9e8403107c34c40f996fa03e20ffc32d1ce107d660081cc83ab3dc460081bd039b23c40ea8f710e163bec34c8445087a2fac1fc82751e8209dc64f414d839a1e8c0fa814d0472033c61d81bc83eb03ac3c08c5b00f9073e3658afa829b073407581cf101e0534933807c829b03ac0e7880f039a05345b780cf0265053621a84e301d6073c40781cd1f7a1e8c6de81330e4e053488387b921b907860248fe2829b031433185850299073e7c380ea826704cc3658296839b03ac0bbc7a30fbe095c11c40eb81d615ec0bb8f45039d05de0e787a301d615ec5a081cd03c207d4392817683eb17d457c41e98c0a327c2f98f09029a198a0f0c1cf0f4603ac2bd8b4916821b4c6208b0883bf181464f85f304a21eba0e6c1cd0f46279c5a080cf039e03ac2bd8b490da6262458441cd8f46073c075857b16822d242b781cd0aa5073e0ef80eb0af615bc5a487a31682297c0e78f1d1612279c02481e10aa6033c03684a10a4e1b2c58741e18f46279c5a081df169210fc03680cf0ade073c2a641df81d615ec52f8af90f46077c0018f290f62450a0efc56f16921e8c5a081cf1e3a279c02481df21fe3d9421a80c503c21ffc49e84fd0b990786001806700d62dbc1288ed10f960fe49b588f90ef63f720efc0eb0af62be20e7c7a301d615ec5a081cf0be62be20e7c0eb0af63f148a141cd888605de3698b0881d71e8c4f38b41169215bc5e68aeb1d1207345e68aeb2116073c5768049086a10fc0ef806d02ee153407580c482ef10fc0ef806d039e2bb45e6843502ee326c573417782ee000c34041df917e2b9a0e7cbcd046907365e68aeb1d1201242a58e2d0df2128426e806d0d722bb423380eb10b5071e35c8afa835b34d443381ad19221fca0e0c9bf13e506ee4778a78836b1afc58141ad8f7e34d44338e1d079a0f2c007875b00461e6c3f18b0315fa1ae457d81ad0d7e22ea0d6c7030dd613e43c441ab8116021c0a041a5933215420ccc67f0f0104263038108832b3dcc2df8109980a04220bbc06b08d1056e040854c82a31f0c8fa8b6e81bb29c406e8a76817f02fc5e24135888a04d20a4c0ed024d04fe174869e826f29e47d58a92826b1c5c35041339486160c57540098266002400c8143026a17cc80485d0826b21dc099c0091b3a12f47ab8d8f04a645bc1438fd882572cbc1848a80823704a4093822f068100260a181330ba217cc08d928700063f341e1812b04a601541418ea900121bb409a81cf0d5e134c3d8919f167504d6095814302664a1c12985d100063f341e180551d5200242f9811b070a09fc14189010316021c41c8545018a04d43cf8475043206dc7a487b11f9d04d600187a107a623e43d8862a826704ac0c7818d24c604cc7ab412b80120224145818f24c63d5c260806902860d7c37f81cb039a))) (q (ReplayFast.packedGroup 6 0x29e414a81f5155505de53c810315fa008c58182bf0d72162452e82a715f504e609c8dd9242606240af8014827304e4549805f0fd6091c32141399a2a02445498e7f0fc223c40fc81cf1555040e3cd8d3501b206d40118b0300be2be458381030752045c3d2892f17b62df462986190fba1cbc2ad883705ed045e0118b03061e0c541898309155628fc52e8a790726078c0ff4103960e1ec4582802300be39b468a825b11661d0c1f3882481b3017c0118b0300c71e7c075405f80be04e4114405f8452008c581817f160a040c53c817715f61b6452e805f0e42303202fc10314f205fc582805f098a074c0bb8afb0cee2c1c4c08f4106e5017e0118b0304521db403e810314f2008c58180631556017c1928327057a297202fc10314f205fc5828677160e045c0118b0300be2b9c2ba8063155608a44bf8b63126224bc49d8be117b620fc7fe87b71ff22bfc38581a301b20f7c1b08f410bb2260444e84252111068e4638e7f0e5e31343b8898082ef008c58186cb0451040e0318aab00462c0c18d805f022e08a4573857516c624c45f0893b107e3fe44978b7d17b605fc58282951526193c60c8669111605dc2628f09051a19ac3fc8b071ffa1edc0818aff044a29720bbc05f00462c0c0318aab04522b9c18d8b63126230bc49d883f022e09a44978b7d0cd230642ba8be11ff22f6c0bf8b050eda193c4bf804110fe068c1f180d91ffa05da0bfc43300462c0c1408228822f045c114876d0046018c0bf828b103d05fe03181170ff20d54583411780c62aac0d68b0502fe045c4c0838b07320ab20e7c29514f1045e0d68b0500462c0c114876d039e045c58341cf835a2c140118b0300c608a43b6825682ff06b458287cf035a2c140118b03045226040e783a900c62c1c0bf8e0f10a5095e0bf8ee100f906b611487b315fe1efc70e8d3504ae06b2136c02316061e6c154425d80461b44581405f80be2b040118b030dae08a60318aab160208a45828e1115260a5413a405f80be2bf40118297160505162ac826c80bf008c5818ad500962bec6898ad500be051412e8b04853b0afc52e425d80962bec0d2822984522c0202fc05f045209720adc55902b50a5e56a85a90d722f3457d4275994a29e212ecb0504ba2c1c02f8e111cd909761698ae700c62aac0118b03061e0974560857f0f4a24bc629802316060b4c573825d158215fc30a879b01e109760118b0300be200c14b860c846b2bec35c825c80bf2c0402f829c82ef2c1c3fc8117858601f202fcb0100462c0c66b806315560a943d88b051602008c581806315560b4c57382750c2a05dc4978b7d0f6e2bfc02f8ad502ea114408b8fe680bf018c3dc8a9304ea1dc44c082351a2a0b4c573805f0cce0d547c6902f147e13fc062417780462c0c5738b630d961e9456a817715f50b4e16986311a690b4e113806315560b4c53c82951c222a4a169cca5044d08d60c782d7011608d43f782270c99073e16181ce846b0b5c0118b0305a61fa411a8ac1052f14ac69f8296846b008c58182d705a608d41e593e701e50b4e03182d307a10b5e0c780630c1a0f5213ac023160609d4583860d0ea61d7c16442c380c62aac33b8463055b29e414a8a9284eb39b40118b0305860dcc3d88b0504be09d457d874305590b0e3f28d35101e2c1c1b98e7f04eb2c040118b030db21b5c03e8a5d044a2b043858dbe844f2c0409cc02316061afc75d406380c604e4580421d82f62c020d9d2ad04e9018e0318227043a1ddc3bc881b0e3630ec5f586030366103434582b1855e063c285800e844f08740118b03044e2b043bf8a5d10360ac497b87d3072e1b4c0858afa8563089c560852b103622944c0422780462c0c11a881b00c6008c58186dd0d8a297457e874b044e34d2031c1391602018c10ec2291609018e09c8b0100c62bec38a8a1280c7018c09c8b010562206c161821d142619b43c2840c843b0b0c09c8b011036018c0118b03043a1f4c61d81b3081a0b4473a42c382722c045f585290e361f5a158c81b05622fac30085290e361a2c1fd878e8563206c1588a1318761e146ed42b1903608743e982b1187504e609c82c316090a363b682ce82731efc1468d3480df0964129806f001e12bc25c813881af05ec57e86d701ae01f216ac6d701af012c560406380c634d40318b0705aa204c06b42d5870639fa0d3c3c1034d0b0e0118b030d96223457d406380c60f241e3800f100e0b0c3c88023081e2c0a161c0231606148c28f82a187762c02031c063111a008c58182c305aa2c041508b050dae2b0428f800f0786387216ac02316060b442958eaf14b9018e161802316060b3c1688062859f008c68c42c380462c0c16782c300f9035e3db80d715fd0b0e161888d16090b3e16782a10c1a063c317864d228a0b4e7088d34859f0fc41f583f30d1a1a2c33a8b05058710cc1e28e1c8583008c3628b02857f008c58186dd0d8e1b4c5608afd00962bea10bc1a515f6008c58186d90dae2974560832b042d07ee0fd8a5c8573071c57e42b7980e056a154c6c515f904660118b03056e2974739802316060adc52e832515560ca451f82a914ba008c08c8b02856f008c1548b0305722bec1878315056e2aac51f8ac103e2008c58186d711962c0215ed135147d0ae6154802316061b4456082b780462c0c18783151556) (q (ReplayFast.packedGroup 6 0x1c141808c4d1dca17644988939127632c45f08913107e14e42128355007e44140f88a3f15f6067c05b8bbf1a2e39dc32d83e107c618741358080807f00540068b0510a61c1473f8023160629743638afd0856061c7af8d648073008c581805f15f200bc56a8587001a2c1400a8aab015e00fc5838e7f10a603844128705189a176401c403f80de00540068b05015e00fc2ec80231606017c57c802f15aa161c555864b12622f8429e842501262bec04c87cf0fee344a04cc38903a61c44079406f805e2b5405780231606017c57c8587002a2aac325893117c214f40068b05007e1764212809315f610b4560893b107e24bc5be830f189a1f44549836105ce0ba46ca83ab00de07f41f083df033e0acc50f8a3e8127024c62687d101e60ba466a4093980a1c2c38f815d01e64b1c3f18c1280df008c58180af007e17640068b0514ba01bc3e787f71e9901be0118b03005e2b5400a8aab00be2be4325893b107e0034582836107122a4c07989cb18da1fdc580403f80462c0c02f8af9005e2b542c38015155600e61878cb0805f0034582806f0b4a00bc01c800d160a01bc64f8e7f10a600fc129880480730034582806f193e169457d8023160600e473f811303da39d201cc02316060034582806f0b4a00e2037c00d160a01bc6268e7f1f220292037c0a5001a2c147c8870510a500ae2a88477088a1a5c95a400d80562bf40068a791c86008c58180930d8e1ae40378a5c8127008c581802b0591020602088e880df315c57d402b8f7e0202006c7bf1a6a1e6c02f87bf001a05e42ec801515560dc408c80231606024c3d28931185e0b840578afd00462c0c36286b91582200457d400d8056003456087bf04da34d2015c02316061efc69a8ccb1c85003600a8aab06e204640118b0300be2be40498bf90f4a24c45ff87ab04e21bd461782e1127620fc4978b7d17c21efc69a8e1d12fe026401583a9079a412c03b83df1b9e34a40cb8df91116028c274800d0152025c749402b8f7e34d41478e431c3a005455580231606017c57c811901261e944988bff0f561bd46a182db0dda1bac037837117f209c449c8913125e314c5be81d10f7e34d44bf8be90f363f5457e814f040e00ac30b8097005a085437e8ad51e3e2bea015c6550ab613ac01540999c863fbc70e40938f7e04e469a406180be2be40118b030b1e2b042c38ad501d60afc030409180462c0c00a8aab0636017c57c8ee508c21e9456a8ae70b1e0afc560806194ba1e7c0ca82b880632c1c6af8b0100462c0c0188d5f1602017c57c8015155608fc52e81f105e202bc32e822715cd00c651f8449006100e67c8807c805f3e44167401b8046006c5814015805e00540408afc805f005457e879b160e1ee4549802f1022024c1e1870100720dca017c02316062c04017807d002a040c57e402f8122008c581811714f2005457e80d906121e94497879b160e1edc57f8939122600bc573805f15f2236c629893117c21ee4549838307b22b540308ddf0d962bec7a085d90dae0682049c01515fa1e6c583805f0f722a4c60080d48123005457e805f005e1e6c735402f9d76005600a8b05013200bc04883c5160e1edc57f8093044d02460118b031986005458280910132017c06ac8110706043470f85a6805f026400a8b05043a204423980231606017c00a8b05013200bc7358ae701222b5408b8a7912fe0ea40d384e906122d8c0ba892f08b603e204cc0231606071c1108099002a2c143fd802316061afc3638b0114ba1c541688d05187e2faa04cc091002a2c1408b8a930d46008c581805f062e0b0456080990d7e2c04408871505a2182c7da88ad187e0abc5f5806d05761f4a048c015160a008c58186bf18022c02010c7fb17a100563df8091002a10ca00dcc41038d0056011805f160604640bd8b010f3a03ac3d2892f18a62b9c1e2801b15aa1efc3518867002a0ad430a81ab1a3603c410c8a3f01aa0a7200dc17b1602008c02f81190f7e2c0c08b8a7907b22be44bf85871dca1774498892f12722f84617893f18a6244c0bf8d3510ce13ec29d879d078a0ad40108ae70c2a0b7c12a849306ea006a0bfc0231606046402f8af91dca24e4489893117c217742c3817b16021efc69a88670a720f1415a86150991045e0bf879b1a6a06cc57f8117035906ce0bf82171602017c36f81b503662a4c3dc822e836b1b7c43341b39022169c6008034835b085c580417f95fa008c5818cc300462c0c57e86b90d8e07ec57d411787261dba081c02305aa2c0a06bc60703d102960118b0301ae2c0200ac0a5020623c45558015022e2a4c14a8a790fc607e208bc7e31165040e0bf80a5002a040c57e80231606046408b87a482ff029409cc05f00462c0c3ce80ea822f24bc5be8931185e2c1408c802316060ea404883c515561b1c17b8a5d03fa4c3c0e881e3037502965838d270272040c57e80231606071c08b801500462c0c38581a303be1f4453c913d014905de01187a08273040c57e802316062a4c0bf81c6802b040c57e80231606071c09c810315fa00540d68a93036605da0d1c70b034506ce0118b03052a2aac15a8cc2835b00540818afd00462c0c6628d14802b040c00c817f152634546ec921302be005444f81b3234e11147af417f8f6a2c14359817f0347077c0f592b5088a33520bfc7b5160a) (ReplayFast.packedGroup 6 0xd3437640098046000c9fc801d096a12ec37486e306be0d7486783a9034e238c15883611af2003c004818106d617442ec816d00c2496413f8085107202bc04a87b116762a1c57180b71dea162c567879f043206dc7a4409580060ffa042c02300064fe4670921b012a1ec404280070f3e134a04ac02303fa0dac59d8b3f15722a1c5718fe71ffe22e4526893b1a9e046a042c02306d61ec40058ae515ee2aec54489a10aea24bc5fc8b7d171900762eb802300064fe400e850b03b201fc2ec91591b1e0ac41af835904b218e437780eb025a20e405780b70f6201945728c2d157632c40618327149d0076129835d050e1bc2009c00327f212f45fb85d5003a01bc00992e280df008c59d91591b1e2c4c2c38ae28027142c129916f050e0d6c7ec82af0025018e00193f9027a172403180db011201bc65493b280df008c00193f900c6036c04481431676146484340638046172400193f902862cec12d8b870de214640c290868077007400193f90076036c2e48b868077000c9fc801d00c601a40b6816b0bea31dc95882c7012a00ec02c800e80c7000c9fc806304b60cfa031c023003a176459d80171572018c25d8c0b0bae2bd430a862916262efc526806f1072037c2ae8887061e30c2037c0c5016d018e00193f9001e09645c78c76803b000c9fc84bd003a04f40a180850046000c9fc801d0112421200ec06315ea12f400c800327f22cfc00b8bf7157200740c7862d16260d64754851d0dd6108c397845107d900765fb801900064fe403792e313be456400e814080df18dc8ac9239067a094c14382af06b5018e25e801900064fe4031801717ee18f431c8259237a1bcc754806f06b5018e25e800327f204f40a18089010a018a044c143027a12f40568413237a01b420c800e80c7008c842401780064fe400b808900c600ea044c31d0baa069c4a2403b80462b8c06f800327f22cec04481a7078612ec605803b01ea175c57a8b370c2a3e8c18486d7150e009456740898046000c9fc80df16762da41af92ef150e096426b85d70c2a18e457a83091f45005e00193f90112018c0638023015e176400193f916762b8c00b8cb11816069c5b480a8818f20e400193f9011200740d38bf7018e0d7c12c8638818f008c0448af515c6000c9fc8b3b107212f45fb8615003a069c1ac8b690a3a108c22880a902e900765fb8003007618a400e81850ce5005e00193f902d602dc5fb801716d2069c1588629091d02de0118ae316762bd40578ffb17c224c49b38cb10152030c13040a980462cec1848a868113008c00193f91676175425a84bd107223cc05783611e2235e455c8a87063641aa01dc0231a6a2cfc85b8b3b0e8e42b47558023167e42dc69a8b3b27f2022c05484bb0bae022430a8af5215a2c7c18e936b1746277c0b68ae3256202dc60b80df01ea3e8c1848a870da200ec56740b780462b8c69a8b3f216e0c749b5816702d605b4934808b0976175c2ec93f901522bd48568b3b256220e460b8e4905a210941a98df1113a0fbc18a8de5149902a631c92ca805f002c35c802f165502962d287ce814717cc006409383960d3a048c00b0063000c018407d8952003203bc4e5029501ce06d800c80df1d742f240638be2363c788839e80c305b41d3405f9af21caa01cc1a9153d002e0058b3c805f018c3d24015993e0512006c00d160a018400a401b83a2335200ac03110a600545558023160600bc53c801b15f600345828091126230bc18d803906c23bf416f40398062214c00a8aab005e29e414a8a9300362bec01c8253001a2c14385809112622f847a085d9193e2e4456a4039801a2c1401888530e16159200dc02316061a4403e802316060054555802f14f200345828091126230bc01f825d158200c44298be100be2be414a8a930e0a00e42628e771e122b543e88c9f04a60034582803110a61c1447c801b15f900fe18d8ff08073097400a8031160e0d5402f8af9002a2aac0118b03005e29e418d800d160a02444988c2f1272244c49d883f00622c1c01a897f005a1db401c803f0102197c04b403f80622c1c0068b05005e29e4048892f18a62f6c02f8af90c3a1f7427b873d026100e60188b07001a2c140178a79012224bc5be8bdb00462c0c00a8aab0636017c1df82071e8d00d61b7807705c21f6c0ab403180462c0c11a879b15fa00c40068b05005e29e40488931185e0054555802316060a54549831b1986357c1518ebe80630034582802316061c54661402f80462c0c0188a5d1e9a00fc017800d160a017c3fb8c6d1e7e00d40794031806200fc01c80231606017c017800d160a0b6c00a8aab07520eac1d983b5026e2a4c1c4811303e201bc03e87f7006a3b6a037ca930faa003458286df00e609643de8d2909d20282018c023160600bc56a80151556017c57c864b127620fc4978b7d061e00fc01c800d160a0be406f803106c20e241f080f30326067c6368a3f0fee0cc46f282a0806300fc3ea800d160a01bc549803115f603cc63687f7034a2c02037c023160600bc56a80151556017c57c864b127620fc4988be1061e00e42c3800d160a0b6c4bf8349022644140f88a3f15f6067c73b83e107c609ac063815502b232c201fc03900462c0c02f8af9005e2b542c3800d160a0054555897f160e39fc42980e10712044c41282ed0eda)))) (q (q (ReplayFast.packedGroup 6 0x3bc375415390264b943e982cb130104de37586d501df060403640c1861207ac16c81b9150e1b5c0a9810f00a20124184805b02360c0409b8157041e1e7c7bd81e5022606bc34c843701de030483a81c702dd083e16c8309021e014408d86d702ae054c7bd810a83d7016c08d820f000506e6184823880b7046c028810f00b6000c1688c3b102207aa087d0cb0449016e018811b0372052c00187b70f72025401c8b6f00b606bc0e3810e837308d40dc410f827a0b1c0b780c1030a003205ec0490b6e15ac0f2911b001e043c4ff80bc826301245b98e1903ca029c2338130847300c48e142358062088c38580028447052c011c7b7004507ae1cb8222831f063c0c681a903b904a60c081dc82270e5c0854109831a1baa077c049086e02f407740d980420364025890904e61edc59540d9809604a4010c44302261f7c084880118821a7438f876b01b2025411a802103d508d6018823381521f3a06cc2330226042440084430d3a07445a880af0096213c85087df026e03645f74233809642842218b5104662d3c19086e4846742842218b51044b08940304113979a00c42d490b7022508be0cb87d0845b065c0ee422980e607620d0c61503b9063e0c781a100d9089e0cb8c4c844b0c1c01d4221902607fa100c363007106ee0e3806c817b06bc05e4183837601cc3e883111e1104ae6a2812b027a01cc100869906ca13840ee412b83b204ac0e381b5040213049d6806d09f20b340c1421984323b8210fc7d11f5a2faa10ec0fb2569085e0e3821681270e2417682eb280e024a10cc7cd036a3c2210bc1b500d9024e1ae8c770125021e043809300a908563db8094841f20440ffc7cd0f9606d45f54117812a045c0f541fb83ba460c00641f59d86330490181d883e316c46104045808a06ac0ec41ed812a07ae3db800a83d3125c7c08a66818f0c3c18580c682ff16b40bf41df80ce104a006c5d5001907762e6800c83b31744006413b827600320e7c5c50019072e25b800c838f17e400641bd8b9200320ddc5c7001904f609e800c8287050c00641b7896200320dac5f7001906ce31e800c835b18b400641a98c5200320d2c627001906862f7800c832f17b4006418f8bd600320c6c4bb0019062e256800c830b12f40064181896a00320bfc80f101105ee149806282f316a4121402b8b4a00aa02ac20f00a905c61c485a282db13542d040b398b202ca0b5cb590109059e3028fb68223044403741598742018a0abd08300c1048e091803882ab4e9404a4153a516020a0a5d10b001505168f6800a8283415c05b41399caa002a09bcb4f00c1026604c8002826310dc7dc412f8b9e0032096c639001904ae2eb800c804f021401386c1010504a604280270d86031a093c7b90071008e011812a8237008c1b540518046014208cc0230491045e0118624822b008c31541138046159a086c02303b9040e01181bc8203008c11c40ff8046045207ec023036d03e6011810081eb008c8e740f18046449a076c0231e51038601190c281b7008c84840d98046279a06ac023068d031e0118a68816f008c58840b38046265a056c023156d02a60118824812b008c597408980460d0a042c0231669020e0118acc80ff008c2e1406f80462bca032c0231681018e0118ae080c3008c542403b8046292a013c023164d00760118b1c802f008c5a240138a9a15442cb898c8013008c7d9824b156d000e001887710cd001e04189268007003400193f90012050c00b80db04b6001c3798c491a8627bc25d81a707a9001e00193f90012050c28c88bb0076005c06d87b1000e004c365801c800f050c09e8007004d00ee004800327f2005c06d8143027a018c01d8027815a009a01dc00900064fe40a18519210e0072013d2d9004e01b4007833b1ca1007601186ee802f000c9fc80090112004c16e802300064fe40048089027a1ec459d8063245e324c8434013963e1ec439d40098006002400987b1001612f40b885d48013008c00193f90012005c63b835906ba0b1c12988f322b2363c030800f18162d0400e803a80c3063c0c585d725ae20e200ec00327f2005c47987b107fd005e011800900064fe400b87b100c200741c28d79070e12d4097807f1d52456426e88210f12159a00ec00327f2002400b87b1001600746a181850459007600193f90012005c3d880610cca0074032831d02a6000c3d88a891576002c1b0806f00da05a441c80df031a003c12c835f075225044588c2f05be074405989150e7501be12982870dd9019600b87b1012901860018064803b000c00b87b10016007403291ec803b000c00493f906fa35e41c384b5025e2e8c03f401780462cec00b8ab9061e008c0018017167600249fc801d070a35e41c384b51a7204bc03f8ae30bb201bc2eb803b1962063444b40178012000c9fc837f1e2212d45c3807f00de005a00ec02315722a1c59d83610012000c9fc8645003a01840978d4302da1bd40c28b1f010a074437b8bf9115215bc35c891916521a543cf84251c5a4d9a042c00327f2484c87183b880c3008c0308b3b1072037c4a0883d1172231449d83e10f4a15bc07f8a4d01da4d9c7cc914280c3008c59d800327f20b844518c2f16fa230c49882f726220f7c1f087a503fa037c10f819301fa15bc5358a4d0252049c119930f107100760b491190852) (q (ReplayFast.packedGroup 6 0x19c5b782510dda06943cf81d9234e4312037c08300da3c241278357034a016426081dc80a301bc028800b007600542d685fd00ce049a037c1ed00a300ec02887df07c9014601d80150b5a17f43ef805100ce16b42fe802b0a6207c42a580cf00da10d498e8283018a348400b81e10231019e45981f102a23c32028c0150b5a17f4041802b007600542d6801d0bfa14c40f8854b1e12014421a87d1029a0a1413d80c50f4a01540c3892f01162f6c1088cc1034224a201dc01502fe00ea030cf750de101367bb81dc807700542d685fd04c6040a00ac5fd009a16a400a880f0a563e5c34781630a990056026802b003a019c056800b002a027c037401580c200ec2d485fd0a2222c461787b7012a3e34057801504020b82033c02b013e013406380670096110c385810c80cf034c052892e802b3d4403381690716266400a4067a63a0b1c0338014814b2df4063804d0b5217f40158f8d1ea200340ec818d035a003c05280c118ed031e02685a90056031a069c13320ed031e2fe854b1f1a02267a880d0809b01343248e1101e50136026800b005617f43db809502063d040608126809b00ac00e85fd013e04043d2892f16fa013404480c71e810226015801d013e04043d2892f16fa0224063c0c10149018e7a8806281130134015801d013e04043d2892f16fa17f43e7931d0112029602b80a4811301f409e8f7520a20762026c02b009a0304079405b82d2057c0688550809b040c015804d011217f43e787d100b61c840638f5105ca1544333843d0d2e0774260808b046e09040f440c783b2034482840c18bfa3c2402d8bc109463b2c006409f8bfa027c0d28f5103b101a65408a471666038c90f9310805700c401581d300d203040fc80a90e2218140c081dd001a062428c86ea814b2aec0528a4e818300ac1c480f28107020c2a640698056052c6528068814b2a8c6798af680d300ac0e9860501a900ae051803100564c7406987d10e0a07e403480c1015100ae01880a300d200ac06080a5018e1f3c3e880b70a9a15440548775086a121417880d10276078c0e486b51d8d03460068ec303b103062fe85a90a9900ae05180d3005602de1198c3b0fa100ae03485fd0b5200ac041c1fb03ea152a015c5fd189a00ac70880690b52056c069817903ce093c02a81870116084400b4069814600c40348f410fa207e438280a9263a034c087854c80d300c403487d1194a040c015c90f005501a604180a50fa21f3c0548c3b01a601a438e80d08107020c0cc80c10205020e05287cf0fa202a40418c3b1eea01f407940a5814a02dc05440838aa2152c06985950105035608181d307121c7c222813f0aa1031e07c8541022e03e42fe80c70b52056c06a814b87320e6c0bc40d5a63a034c17882ed03c60352063c11703f203e42fe80c70296034c98e838903a606040fd414b8bfa3e34087c5510cce3dd40ee40f981f2045c0fc8031015103e67c8800b022e1c140518c4d024d03460688fe50aa2263400c823b03ee4842063c5a5018e002c10a8f410e1600ac0d1838903a60ba413282b6818f169433b802b02e2034c60292b50fa2111409f40c1813e034c6028230816f1c542d2821c813314646c84083987602a203bcaaf0d722ac2034c07f0a99017e06392310159016e02d8f51001a076426a905080b715342a8866709aa0772029c3b3053d0146393802380da327c2a681690fa1004e02880130706015a009c0510faa004c3ee87b700b6015c011805312362cb402586cb0d05014e05187d1263a1c4409e807d0a06069c16240238026015c02d80a30fa2014c011931d0e2204f416240238f6e1f7435386d71659004e05187d10c2a18640ee81d9004601a417a801300be3012009c0a303b207740288dbd1eea2d5c2a585510b36004c7a88fab00ad01a6051931d1e820574031cf750aa1008e05181d900464c7402fc13d00ad008e3db8aef1ee6008a02dc0a30fa207643ea87dd0f6e015c09e8c05263a1a0c3658b2c8087179c021890480a7014405187d500ae036c0d3850300fa3014081405181461f5405487cf0f960d8404c8057023642bc483906d10f1004e3ea80570146036c0d383c10b4e0fbc009807f0a9a01dc02f8f5103b2140c0064013814604b40ee81d90316072c09e805f045230144cc8012807b04f40138d3100e50076060811b003a014c0014027830a1baa00ec01d0005008e3cf8016803b046c02d806317d61f44018814b0236014403181c700da0b2c3ea808317d6043c02d801d004e0124060830100464b9c01e80f100d20216246816c807b01242b581092666003c01e8d848107046c0318beb00a2043c02d801d1ef601ae03681c70fa101a6995931280c701ac034801d0216046c0dc81b500d60144087805b003a01241808d0b07fa1f42013c81302a620ec3c1852517d500760608003003a02dc08d805b0441007600180c1010a016c08d801d00c6009c10f80f8804f000c060801d0146018a00ec0c1010a000c041805b00a2009c0e381b500da1b3470d801c82db094c8b781a7037a4902013c0270062000c02d8051023605b4018822282db14d432780db021214cc3e88beb072a06042738d0f02da2edc22540278182009a0f2c5df0bb60de402188bc8373016c0ff811a831f46f400781ad03b9055e0c681df031d04263ab810881df) (ReplayFast.packedGroup 6 0x30743258158806b1e7c01d803500120454365908f1b3d00ee01580570c961e7c01d4043816625aa01dc0350012045439c87370056015c2c3801f015224c4497893912762f846178913107e1b2c57583b7061e236c28b8ff918da261c1348a7c806b00ac00a8adf079e002401a879f008d00d63cf802b002a2b7c00f86a30dbe00243548af102d6192c0ba892f09ea2df401c402b803e0024054825f00122dc200fc0f3001202a402a80199dc208640e38c0480130064004880f032e22ba00cc0f31c22002600f803b00121e7c2528035007600ac021800900321e7c385859d002a35140288efb04be1a641b08dab0f8e0ba421b828902ca017c1d286bf15b629fc7ff8a4480bf01240a440358086002401a80188077010c01d80198032144c05580190c7501463e888cd0d3500663cf80098086006400e8009226a017a00cc019003f002c0288043007607b200cc043002a006400f806115762b9457b8b63126230bc033caa300523bec1338a8880c3014400fc0430076006643d80f300c22ce4323801500c22b9457b8b63126230bc5f08575008600ac00a8ae508c6065c00f8019180a1f14544809d027a06c40b780af1d3d0186021802b08c6193c00a87bf032e006400f8c050f8a053c09e87b710f2263c56e8aef243e15d45b18931125e24ec5f08c2f16fa20fc1348069036205bc0578ffb0a7a016626780ca803f08bc19186988033065c1c48635003e089c609925b18ee1c7c60b805900321304097405d87c635341f0404380860f9202dc4eb09da05d2021c04300a1015e00a815880870154021801680ab07b486e83dd015500d638580348087065c0218055035a06a43b8804b001e0e3409e8c76808b0ecc04b4035832e011401a40558eb21d5c02a81ad001d010e0cb80550ee2010a02ac7590eae003c0a1812f03021b8c78640518f720232026c62301ce3e8a025cb6f01dd010e0cb822d03020614784806d045204f4163402b8056005402188f5020501160c092b4808700ac081803b8e16055c0cb822f031e06047844039824a0a64003c0070e8100d60d2822c805f04f4792402b83da24b405580238dae0fda00fc051044d0056018801f01e20054030801f0016085400fc031003e00bc38a8c41004644cc011802b0f724e4a015c035003e00bc38a802b0236028c3e883611e1211142a8854b015e15bc68081d1026900d600f802f00561c540118a7f0d8a3cca011c01f005e008c00f87151a5a3a6407d804b00563c243e88c9f01ae386c13e82770f3e070402a8db700b201ea011c7151a5a3a6407d804b01461f44144828300b6057c01188f90e860764263809b0d6900be00a801f0152328442f80f2803f00c401c801f006a2c84015814515122a8c55d8363002a00bc4988c2f05c202bc01d85970146153201dc02b028a2a245518abb06c600540178931185e0b84057800b007e24ec41f8939122604543b6911104362c5457b80ed1d9e0d8c4cf85350f7e028c2a685b1149e067c7ac836900860a441d68617045500d601a801f024d00d601a801f0f722a5c35c879f153100d60158015023603ac3d2893b107e24e4489892f18a624c4617801f007214d43df80a301e600ec9ec8bcf00ae3f0c3dc870515222a2c54b87d10aba00d401f836101be010c5fc82e10326067c0ed80af090e28d201dc7b923dd007e01c8015003e0184026401f8056005400f8145164200bc49d883f1272244c01c8af7001600540758b151576267c0158a890a6a1efc051803b00ce293c0cf80450752109c0398dce809b165c01580a300ce013200fc01500c2085401c80150056028c0308067003e165c026cf6f0112153200fc0150072028c03380610056046c29a87bf01d600ec3d28931127224ec6178875122620fc02e804d003e01141d487b7216221ec01a844d00e70db402140678b6207c42a68f09019e02da022c061014600ac0338f09071a10fc0f885511ea226640224067814602dc031c13d06b1017602680a300b9018605188b300e602a202ec02b01ba16c40338878809b00547e1403b814600ac30a81d9027a02dc1c58f09087e058201cc03b0072049c01c91bb00721b443dc8a8c807300ec00a80390056028c02681b3025a018402e821480c3028c45982590152026438281811e1901763db886b1591010e32b8f530085013602681d903ba166c03140398072022a01dc7ad001500e6051805d02060054070802b0e0a1f441b0803b073a348413c828300c215442a580af00fe047408f8241062e443401c8a6f02363402045c0f300bb028c081805d00e71c143e88f09001b0604006803d807a050c28c405d83da1eb4015801501c2046c3d2892f020601bc61d80b700ba15342a8807f1eea034421c81dd02fa050c03984c70c6e41d404580f480bb005403780b71e120e2c0818c3b1bf600ac04180951eea034421c81dd028603140d5800f0c6e141c070811b0f4a24bc045805c812b020c2a5811f023a038408d87a5125e017468587870efa139c7c581b7018a022e881820d0d69020e03f8f5101a2152a037c13d01a215442a580cf00fd014609e8c04807705a40af85511eea003200ac0310bfa00542d6803b00a2203c295868f036230ec4b04051807600542d685fd00a23d9c0b38f6f019e10d4062806f0bfa3d9c7b78435018a033c0b3806d0b5a))) (q (q (ReplayFast.packedGroup 6 0x28c7b981e8806b00b40e68000806700b4000800b000e1efc01980eb0082011402180350075010e075801d0f4a24c46178be10086290453d8ae91dae2b5c05c8ce31a463fec7fb826f00b10116020802d0042008a020c02d006e1c2c0008e1b003e085c47a803f82263d0201bc70b000231040ea4033805a001c01980370f3e00fc07f803b0c2a010435f91b4808300bc02081ef042d010600c802f0f861a6a017c001070600bc0ec403b803a1e9449c8913125e2df45ed8931185e00ec000403f8f3e00b40ca8446807743ec3dc8027098500de00380390067001c016803701fe00cc01d81d103de00fa019c7b9006500fe00e87a5126230bc01682df06c200f610b8f4080773bec0164037800206540ea4033803e29ba016c033005a46da019c6cb237600b6016801f015500b600f8612805700041c18c6d002e071c0da806d04a6383c1ae83ef06a1009e021801d00020f643df87b7148e2a041df8fff19ea066c13781e5020d007e00b8001038e06d45b7806d04a6021200bc00107061f4498e807d031a1b9c0d383e6802b29242c88b0e801f2c3c54e83bd0025001e000888d000d0036000800b872635d2004c08f0001001e0cb80070002204c00086cb0b4e4f2a003cb390f6e2cb423f800180620002002c41715b5000600680f1000a00040068029000e00243dc8aba801300540028001001a00a400480070f722b9458a80671772192a003c00902360fd400286df002e1db400a8aa3024625bc5458a8f152a29bc3258931125e24e449d8be1185e2f6c5be8c53122620fc13486211fce0be40038a910f3e2a643638207040a002c3ee88f50e7a11f401580b50102197a005c64b127620fc01640018002002c093800d802e0014382800d000a005c382803d001e007c8678c16803f3c241ad825300d5003e382803d1e120e7c007400d836a0032007c01f03760762000c009002a0004032879f0696002400a800100ca1e7c0bd4001800a0d9c01b8033006e01dc1db80090ba6001400b8705007a00dc007811b0dbe1db401d8001000a005c382803d0f4a24ec41f892f18a62df45ed86df0eda001c5d282f9040e037c01687dd0e5e009c6a18839015e32c42ec8229001a3c241ac8c77154900b630e861f00f2013c43688a100ba067c3288f69196100063d2893b107e24bc6298b7d17b624c46178be100862c5c53f8e77000e0bdc17c80bb04d20104434888f12461b4c016803f0fba0efc03a8001041100fe30a861f03b23da480e403b806e00541494037802a0024007811b0f4a24bc6298b7d17b6005c0028037252a0fd436f876d1f861ee4003867c806f001400b87050e861bac0c08027007a10ac6a181371e120d6460b81c70451003e00b8005006e003c019c7b9006500de382803d071231341ae81c7036a4ab2007c017000a1c140048743021235bc01386ed0302074c95a81c7039e06f4025813704a209dc12683d105e2003c06180a7037e0642015c5db041500160f68015001200141c087b715ba161c586400581e600ac00480170eda2ccc00a8add161a487c0aa8ab30c9624bc5ed8b7d18a6001c5778931185e00143cf8b23006e2a040228500806f00ac00a803b15b9001e30c804d0fba05d427b82990536001a015c02b000a005c00487b715762c5401b803f151205dc0798b2b0c9624c46178045104d000600080e8808b006438a812b1a8a04b40c18c7706c21f1c37b80d1175500fe01b8009162a2aec325892f16fa005c00287150076303418c403b802e001438a8c4d0bb2071c0da806d03e63b9c4a6403780122c5455d864b126230bc5f0830f002e001438a8e990d320744212803715121bdc1b087d10bb219c201bc539006e03ca015c01522ad00160f68009002a00ac55d8ae5162a192c0158b21000a12aa016c93910ea24c46178be10da20322002c79f0d4600ac0238a890012046c00a8ae515762c542c38939122600ec727892f18a624c46178be1122e2c84599899f15ee39dc3dd8fa302ea2a8c01f802d11ae04e43688ad10c82011400281d708be10c45fc805b06c219542ec853719da1a52022c0e5126230bc01f802d11320104228892f0f761a8c08d893b107e314c5be891f17c2005c0828121016211642ec80a1008a37e414c888b07be07f40e2836108761ad437080870dea03f43be87d2808f00ac59084ab002a00ac5728009162a161c01d80f3125e314c00b879f15ee47040238138807700ac590803b0955011e1c48331220a3fd417580cd036a4c6201dc79f00562aec187801515ca002458a8587164224c45f08e7701e624ec41f892f18a62df4617899f15ee190430b803b00e202ec01f802d0082025c0298df911160f8c1018651024100ee0158abb061e00545728009162a161c59080170da204e4568821b0076293c0248331033a418c02a403b927221d44978b7d033e038c05f402b8056011a01cc7b7161900ae43d8051005600ec3cf86a3002e1db401c864a80ab3fd41c4925b036a13c417640398b0e24bc5ed8b7d18a61edc5778155243e156c3ee84f50071014600a867a807700ec023c5730f6e464a01dc79f005600d630c82f4805700247e1401f836a04a200bc0170012007c0548035024e045200bc0090152007c12f802b002d00d648381c7036a3c246d8402b803e0024054825f274e00ac00a803512a2) (ReplayFast.packedGroup 4 0x34011400f801a001c01c400d805a00548db802d002a004c0028007001a003a00bc00106c22fac16f8441003500563858001002e085c0da8042801b000400a8f7b0019005600f88f48027001401680a31e6a00b401b8007000a43ec05180db04c630142cd806e801f0c5c30d400d842e00fa002c0050156003c0028007002a292418a87a5125e314ca2d8b7d126230bc5f08adf005a0044541800d14ce00ac3cf8a9d05562c92008c0b919c6348c1b0803a801f00b44728005000e00b45878a4900022a0c790892f17b6003c00983830752028c3e88063180900160168007006a001401390fb00020e4c008809307de0d64a03813d2466301410b80da804f001401a802d005600a2002c007006a03fc0198e570f4a24e4489892f16fa2f6c4988c2f062e01040228027000a18640884005808a001c01a80ff0066395c3d28931185e24bc5ed8b7d1272244c18b8041004e1854016879f19a6006401785d90f8600140e180ff1cae1e944988c2f17c2210405c8f6d1a45009e3db802715b901160038033028101060198035000e0c5c000802d0e1603fc72b87a5126230bc0208217036a084c021c16d031a077a020cf41002e0d84248403b9e8207442ec814719a900d601688e5005a00d406c803b006a001c03f80a30106153201dc033005a)) (q (ReplayFast.packedGroup 3 0x24c46178be10b2200240078ae51a4607445278a8915ca02e434e842501ed003e002800d00122ce4010890a801b00240028007001a0054888400d801a00240028a89003a001c000803707021e944988c2f001e3dec00b803c801f005401b88f4801b00240028a89000e2c5452785911e4224c45f08c2f002200dc5724009a1ba0016002800d000200940f4800500020034012802d0012111a006c00d0156003c00687b7272d003e00690fb000a0004016801b1ef6085c024800f066e003400e8013000e0e0c00c84c301b6161c60287a5035e04f4498817302de30bc05787b715020b8c0e88241047a0fcc6f188ea8037) (ReplayFast.packedGroup 2 0xc0028007000100160028091000a0854002801f024d001e40881ff0e3a30ec10b8c8c800b00c40028b39048a0024000800b000a2ce412280051672191c0008007066e0034004800f1ef6042c0898217035e1f4409880bd01e601f4281802e801f00144964007800a2ce41228007000a2c545448a4f1e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  intro h27 h45 h52 h58 h59 h61 h64 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3297,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z907 27),Z3991,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1630,Z2369⟩,⟨⟨(R u71 Z308 71),Z3471,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1821,Z2480⟩,⟨⟨Z548,Z3722,Z548,Z548⟩,⟨Z1375,(R Z4136 u45 45),Z1375,Z1375⟩,(R u71 Z1997 71),Z2776⟩,⟨⟨(R u71 Z720 71),(R Z3922 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2232,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3313,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z961 52),Z4007,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1851 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z570,Z3817,Z570,Z570⟩,⟨Z1391,Z4152,Z1391,Z1391⟩,Z2043,Z2797⟩,⟨⟨Z760,Z3938,Z760,Z760⟩,Z1530,Z2256,(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨(R Z1003 u116 116),Z4024,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1731,Z2424⟩,⟨⟨Z448,Z3614,Z448,Z448⟩,⟨Z1191,(R Z4104 u45 45),Z1191,Z1191⟩,(R Z1901 u69 69),(R u52 Z2653 52)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,(R Z1423 u91 91),(R Z2143 u58 58),Z2829⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,Z1562,Z2272,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4041,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2464⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,⟨(R (R Z1292 u25 25) u58 58),Z4120,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1949 70),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z668 70),Z3901,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R Z2195 u59 59),Z2853⟩,⟨⟨Z872,Z3973,Z872,Z872⟩,(R Z1610 u64 64),Z2343,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z3995,Z921,Z921⟩,Z1635,Z2376⟩,⟨⟨(R u71 Z312 71),Z3483,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,Z1830,Z2484⟩,⟨⟨Z553,Z3756,Z553,Z553⟩,⟨(R u27 Z1379 27),Z4140,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z2003 71),Z2783⟩,⟨⟨(R u71 Z727 71),Z3926,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2236,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,Z4011,Z980,Z980⟩,Z1701,Z2410⟩,⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4092,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1876 u5 5) u45 45),Z2613⟩,⟨⟨Z576,Z3829,Z576,Z576⟩,⟨Z1395,Z4156,Z1395,Z1395⟩,Z2051,Z2803⟩,⟨⟨Z771,Z3943,Z771,Z771⟩,Z1534,Z2260,(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z187,Z3355,Z187,Z187⟩,⟨Z1031,Z4028,Z1031,Z1031⟩,Z1742,Z2432⟩,⟨⟨Z454,Z3619,Z454,Z454⟩,⟨Z1198,Z4108,Z1198,Z1198⟩,(R u6 Z1918 6),(R u52 Z2657 52)⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2161,Z2836⟩,⟨⟨(R u65 Z821 65),(R Z3961 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2311,Z3204⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2468⟩,⟨⟨Z496,Z3690,Z496,Z496⟩,⟨Z1312,Z4124,Z1312,Z1312⟩,Z1958,Z2742⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R u123 Z2206 123),Z2857⟩,⟨⟨Z878,Z3977,Z878,Z878⟩,Z1616,Z2356,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3999,Z937,Z937⟩,Z1639,Z2380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4080,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1838,Z2541⟩,⟨⟨Z561,Z3760,Z561,Z561⟩,⟨(R u27 Z1383 27),Z4144,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2016,Z2787⟩,⟨⟨Z735,Z3930,Z735,Z735⟩,Z1519,Z2242,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z4015,Z988,Z988⟩,Z1716,Z2414⟩,⟨⟨Z424,Z3574,Z424,Z424⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1883,Z2639⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3859,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,Z2061,Z2807⟩,⟨⟨Z778,Z3947,Z778,Z778⟩,Z1538,Z2264,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4032,Z1037,Z1037⟩,Z1746,Z2439⟩,⟨⟨Z463,Z3629,Z463,Z463⟩,⟨Z1207,Z4112,Z1207,Z1207⟩,(R u6 Z1924 6),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R (R Z2168 u105 105) u122 122),Z2840⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,(R Z1582 u91 91),(R (R Z2325 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3433,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4050,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2472⟩,⟨⟨(R Z521 u91 91),Z3710,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4128,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1494,Z2224,(R u52 Z2878 52)⟩,⟨⟨Z886,Z3981,Z886,Z886⟩,Z1621,Z2360,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3309,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u91 91),Z4003,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z566,Z3780,Z566,Z566⟩,⟨Z1387,Z4148,Z1387,Z1387⟩,Z2028,Z2792⟩,⟨⟨Z751,Z3934,Z751,Z751⟩,Z1525,Z2252,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u116 116),Z4020,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1724,Z2419⟩,⟨⟨Z437,Z3579,Z437,Z437⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,Z1890,(R u52 Z2649 52)⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨Z1419,Z4164,Z1419,Z1419⟩,(R (R Z2138 u41 41) u58 58),Z2815⟩,⟨⟨Z787,Z3953,Z787,Z787⟩,Z1543,Z2268,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1757,(R Z2460 u64 64)⟩,⟨⟨Z471,Z3645,Z471,Z471⟩,⟨Z1215,Z4116,Z1215,Z1215⟩,(R u70 Z1941 70),(R u52 Z2665 52)⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1477 u89 89) u125 125),Z2188,Z2845⟩,⟨⟨Z856,Z3969,Z856,Z856⟩,Z1587,Z2329,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),(R Z4054 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1797,Z2476⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z4132 u45 45),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u71 Z1988 71),Z2758⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1505,Z2228,Z2889⟩,⟨⟨Z896,Z3987,Z896,Z896⟩,Z1626,Z2365,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3298,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z909 27),Z3992,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1631,Z2371⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2481⟩,⟨⟨Z550,Z3724,Z550,Z550⟩,⟨(R u27 Z1376 27),(R Z4137 u45 45),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨(R u71 Z721 71),Z3923,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2233,Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3314,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4008,Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2594⟩,⟨⟨Z572,Z3820,Z572,Z572⟩,⟨Z1392,Z4153,Z1392,Z1392⟩,Z2045,Z2800⟩,⟨⟨Z761,Z3940,Z761,Z761⟩,Z1531,Z2257,Z3052⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,Z1733,Z2429⟩,⟨⟨Z450,Z3615,Z450,Z450⟩,⟨Z1193,Z4105,Z1193,Z1193⟩,(R Z1904 u69 69),(R u52 Z2654 52)⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,(R Z1424 u91 91),Z2154,Z2833⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2274,Z3198⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1773,Z2465⟩,⟨⟨(R u27 Z484 27),Z3663,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4121,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1950 70),Z2729⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1482,(R (R Z2196 u41 41) u59 59),Z2854⟩,⟨⟨Z873,Z3974,Z873,Z873⟩,(R Z1612 u64 64),Z2346,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1636,Z2377⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4077,Z1110,Z1110⟩,Z1832,Z2485⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,⟨(R u27 Z1380 27),Z4141,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z2004 71),Z2784⟩,⟨⟨(R u71 Z729 71),Z3927,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2237,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,Z4012,Z982,Z982⟩,Z1704,Z2411⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),(R Z4093 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,Z2054,Z2804⟩,⟨⟨Z772,Z3944,Z772,Z772⟩,(R u27 Z1535 27),Z2261,(R u123 Z3088 123)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,Z1743,Z2433⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨Z1200,Z4109,Z1200,Z1200⟩,(R u6 Z1920 6),(R u52 Z2658 52)⟩,⟨⟨(R Z630 u69 69),Z3880,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1449 u25 25),(R (R Z2164 u105 105) u122 122),Z2837⟩,⟨⟨(R u65 Z824 65),(R Z3962 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2317,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,Z2469⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,⟨(R (R Z1317 u89 89) u122 122),Z4125,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R u123 Z2216 123),Z2858⟩,⟨⟨Z880,Z3978,Z880,Z880⟩,Z1618,Z2357,(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z945 u91 91),Z4000,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,Z2381⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4081 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1840,(R u52 Z2554 52)⟩,⟨⟨Z563,Z3762,Z563,Z563⟩,⟨(R u27 Z1384 27),Z4145,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2019,Z2788⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,Z1520,Z2243,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z4016,Z991,Z991⟩,Z1720,Z2415⟩,⟨⟨Z431,Z3575,Z431,Z431⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,Z1884,(R u123 Z2640 123)⟩,⟨⟨Z607,Z3860,Z607,Z607⟩,⟨Z1416,Z4161,Z1416,Z1416⟩,Z2062,Z2808⟩,⟨⟨Z781,Z3948,Z781,Z781⟩,(R u27 Z1539 27),Z2265,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4034,Z1039,Z1039⟩,Z1748,Z2450⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,⟨Z1210,Z4113,Z1210,Z1210⟩,(R u70 Z1935 70),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z648 6),Z3884,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R Z2169 u122 122),Z2841⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,(R Z1583 u91 91),(R Z2326 u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4051,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,Z2473⟩,⟨⟨(R Z524 u91 91),Z3712,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1321 u122 122),Z4129,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1496,Z2225,(R Z2883 u64 64)⟩,⟨⟨Z889,Z3982,Z889,Z889⟩,Z1622,Z2361,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3310,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R (R Z1661 u41 41) u49 49),Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z567,Z3784,Z567,Z567⟩,⟨Z1388,Z4149,Z1388,Z1388⟩,Z2034,Z2793⟩,⟨⟨Z752,Z3935,Z752,Z752⟩,Z1526,Z2253,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1000 u116 116),Z4021,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1725,Z2420⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1892,(R u52 Z2650 52)⟩,⟨⟨Z613,Z3864,Z613,Z613⟩,⟨Z1420,Z4165,Z1420,Z1420⟩,(R (R Z2140 u41 41) u58 58),Z2817⟩,⟨⟨Z789,Z3954,Z789,Z789⟩,Z1544,Z2269,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1760,(R Z2461 u64 64)⟩,⟨⟨Z472,Z3647,Z472,Z472⟩,⟨Z1269,Z4117,Z1269,Z1269⟩,(R u70 Z1944 70),(R u52 Z2666 52)⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),(R (R Z2191 u41 41) u59 59),Z2846⟩,⟨⟨Z860,Z3970,Z860,Z860⟩,Z1590,Z2340,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4055,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,Z2477⟩,⟨⟨Z528,Z3718,Z528,Z528⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z4133 u45 45),(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1506,Z2229,Z2893⟩,⟨⟨Z897,Z3988,Z897,Z897⟩,Z1627,Z2366,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z913 27),Z3993,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1633,Z2372⟩,⟨⟨(R u71 Z310 71),Z3473,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2482⟩,⟨⟨Z551,Z3746,Z551,Z551⟩,⟨(R u27 Z1377 27),(R Z4138 u45 45),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z2000 71),Z2781⟩,⟨⟨(R u71 Z723 71),Z3924,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2234,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3315,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4009,Z978,Z978⟩,Z1693,(R Z2406 u45 45)⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4090,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1858,(R u52 Z2601 52)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,⟨Z1393,Z4154,Z1393,Z1393⟩,Z2048,Z2801⟩,⟨⟨Z768,Z3941,Z768,Z768⟩,Z1532,Z2258,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3352,Z162,Z162⟩,⟨Z1011,Z4026,Z1011,Z1011⟩,Z1736,Z2430⟩,⟨⟨Z451,Z3616,Z451,Z451⟩,⟨Z1194,Z4106,Z1194,Z1194⟩,Z1905,(R u52 Z2655 52)⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,(R Z1425 u91 91),Z2156,Z2834⟩,⟨⟨(R u1 Z804 1),Z3959,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2304,Z3199⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z4043,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1774,Z2466⟩,⟨⟨(R u27 Z490 27),Z3670,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1295 u58 58),Z4122,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2730⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1483,Z2201,Z2855⟩,⟨⟨Z875,Z3975,Z875,Z875⟩,(R Z1613 u64 64),(R Z2353 u45 45),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R Z3997 u45 45),Z928,Z928⟩,Z1637,Z2378⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z4078,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,Z2486⟩,⟨⟨Z557,Z3758,Z557,Z557⟩,⟨(R u27 Z1381 27),Z4142,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2005,Z2785⟩,⟨⟨(R u71 Z730 71),Z3928,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2239,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z983,Z4013,Z983,Z983⟩,Z1707,Z2412⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3570,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4094,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R u123 Z2637 123)⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,⟨Z1413,Z4158,Z1413,Z1413⟩,Z2059,Z2805⟩,⟨⟨Z775,Z3945,Z775,Z775⟩,Z1536,Z2262,Z3097⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z1034,Z4030,Z1034,Z1034⟩,Z1744,Z2434⟩,⟨⟨Z459,Z3623,Z459,Z459⟩,⟨Z1202,Z4110,Z1202,Z1202⟩,(R u6 Z1921 6),(R u52 Z2659 52)⟩,⟨⟨(R Z631 u69 69),Z3881,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,(R (R Z2166 u105 105) u122 122),Z2838⟩,⟨⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,(R (R Z2323 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4047,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,Z2470⟩,⟨⟨Z504,Z3707,Z504,Z504⟩,⟨(R (R Z1318 u89 89) u122 122),Z4126,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,(R Z2218 u105 105),Z2859⟩,⟨⟨Z882,Z3979,Z882,Z882⟩,Z1619,Z2358,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u91 91),Z4001,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4082,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1843,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,⟨(R u27 Z1385 27),Z4146,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2022,Z2790⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,Z1522,Z2250,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4018,Z994,Z994⟩,Z1721,Z2416⟩,⟨⟨Z433,Z3577,Z433,Z433⟩,⟨Z1172,Z4098,Z1172,Z1172⟩,Z1886,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,⟨Z1417,Z4162,Z1417,Z1417⟩,Z2117,Z2811⟩,⟨⟨Z784,Z3951,Z784,Z784⟩,(R u27 Z1540 27),Z2266,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4035,Z1041,Z1041⟩,Z1751,(R Z2456 u64 64)⟩,⟨⟨Z468,Z3641,Z468,Z468⟩,⟨Z1212,(R Z4114 u45 45),Z1212,Z1212⟩,(R u70 Z1938 70),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1475 u89 89),Z2170,Z2843⟩,⟨⟨Z850,Z3967,Z850,Z850⟩,(R Z1585 u91 91),(R (R Z2327 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,Z2474⟩,⟨⟨(R Z525 u91 91),Z3713,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u27 Z1339 27),Z4130,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,Z2226,Z2887⟩,⟨⟨Z892,Z3983,Z892,Z892⟩,Z1623,Z2362,Z3291⟩⟩⟩,⟨⟨⟨⟨Z35,Z3311,Z35,Z35⟩,⟨Z957,Z4005,Z957,Z957⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3546,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z568,Z3789,Z568,Z568⟩,⟨Z1389,Z4150,Z1389,Z1389⟩,Z2038,Z2794⟩,⟨⟨Z755,Z3936,Z755,Z755⟩,Z1528,Z2254,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1001 u116 116),Z4022,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1727,Z2421⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨Z1186,Z4102,Z1186,Z1186⟩,Z1895,(R u52 Z2651 52)⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,⟨Z1421,Z4166,Z1421,Z1421⟩,(R (R Z2141 u41 41) u58 58),Z2823⟩,⟨⟨Z790,Z3955,Z790,Z790⟩,(R u27 Z1547 27),Z2270,(R u61 (R Z3129 u45 45) 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),(R Z4039 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2462⟩,⟨⟨Z473,Z3651,Z473,Z473⟩,⟨Z1286,Z4118,Z1286,Z1286⟩,(R u70 Z1946 70),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2193 u41 41) u59 59),Z2847⟩,⟨⟨Z863,Z3971,Z863,Z863⟩,Z1601,Z2341,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2478⟩,⟨⟨Z534,Z3719,Z534,Z534⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4134 u45 45),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2230,Z2894⟩,⟨⟨Z898,Z3989,Z898,Z898⟩,Z1628,Z2367,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3300,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z916 27),Z3994,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1634,Z2374⟩,⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,Z2483⟩,⟨⟨Z552,Z3754,Z552,Z552⟩,⟨(R u27 Z1378 27),(R Z4139 u45 45),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z2002 71),Z2782⟩,⟨⟨(R u71 Z726 71),Z3925,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2235,Z2905⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3316,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,Z4010,Z979,Z979⟩,Z1698,Z2409⟩,⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4091,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1874 u5 5) u45 45),(R u52 Z2604 52)⟩,⟨⟨Z575,Z3825,Z575,Z575⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,Z2049,Z2802⟩,⟨⟨Z769,Z3942,Z769,Z769⟩,Z1533,Z2259,(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2431⟩,⟨⟨Z453,Z3618,Z453,Z453⟩,⟨Z1196,Z4107,Z1196,Z1196⟩,(R u6 Z1912 6),(R u52 Z2656 52)⟩,⟨⟨(R Z627 u69 69),Z3876,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u91 91),Z2158,Z2835⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3960,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1569,Z2306,Z3200⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4044,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,Z2467⟩,⟨⟨(R u27 Z493 27),Z3689,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1307,(R Z4123 u45 45),Z1307,Z1307⟩,Z1952,Z2736⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1485,(R u123 Z2202 123),Z2856⟩,⟨⟨Z876,Z3976,Z876,Z876⟩,Z1615,(R Z2354 u45 45),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z3998 u45 45),Z931,Z931⟩,Z1638,Z2379⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u7 Z1116 7),Z4079,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,Z2487⟩,⟨⟨Z560,Z3759,Z560,Z560⟩,⟨(R u27 Z1382 27),Z4143,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2011,Z2786⟩,⟨⟨(R u71 Z732 71),Z3929,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2240,Z2909⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z985,Z4014,Z985,Z985⟩,Z1710,Z2413⟩,⟨⟨Z421,Z3572,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R u123 Z2638 123)⟩,⟨⟨Z579,Z3858,Z579,Z579⟩,⟨Z1414,Z4159,Z1414,Z1414⟩,Z2060,Z2806⟩,⟨⟨Z777,Z3946,Z777,Z777⟩,Z1537,Z2263,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨Z1035,Z4031,Z1035,Z1035⟩,Z1745,Z2435⟩,⟨⟨Z460,Z3627,Z460,Z460⟩,⟨Z1204,Z4111,Z1204,Z1204⟩,(R u6 Z1923 6),(R u52 Z2660 52)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,Z1457,(R (R Z2167 u105 105) u122 122),Z2839⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3964,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1581 u91 91),(R Z2324 u105 105),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3432,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2471⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨(R (R Z1319 u89 89) u122 122),Z4127,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1493,Z2223,Z2869⟩,⟨⟨Z884,Z3980,Z884,Z884⟩,Z1620,Z2359,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u91 91),Z4002,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4083,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1846 u116 116),Z2586⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,⟨Z1386,Z4147,Z1386,Z1386⟩,Z2025,Z2791⟩,⟨⟨Z749,Z3933,Z749,Z749⟩,Z1523,Z2251,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4019,Z998,Z998⟩,Z1722,Z2418⟩,⟨⟨Z434,Z3578,Z434,Z434⟩,⟨Z1174,Z4099,Z1174,Z1174⟩,Z1889,(R u52 Z2648 52)⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,⟨Z1418,Z4163,Z1418,Z1418⟩,Z2135,Z2814⟩,⟨⟨Z786,Z3952,Z786,Z786⟩,(R u27 Z1541 27),Z2267,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1754,(R Z2458 u64 64)⟩,⟨⟨Z469,Z3642,Z469,Z469⟩,⟨Z1213,Z4115,Z1213,Z1213⟩,(R u70 Z1940 70),(R u52 Z2664 52)⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1476 u89 89) u125 125),Z2179,Z2844⟩,⟨⟨Z854,Z3968,Z854,Z854⟩,(R Z1586 u91 91),(R (R Z2328 u105 105) u125 125),(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1796,Z2475⟩,⟨⟨(R Z526 u91 91),Z3715,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4131,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,Z2227,Z2888⟩,⟨⟨Z894,Z3984,Z894,Z894⟩,Z1625,Z2363,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3312,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z958 52),Z4006,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3547,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1850 u116 116),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z569,Z3803,Z569,Z569⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,Z2042,Z2796⟩,⟨⟨Z758,Z3937,Z758,Z758⟩,Z1529,Z2255,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1002 u116 116),(R Z4023 u45 45),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1730,Z2422⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,⟨Z1190,Z4103,Z1190,Z1190⟩,(R Z1900 u69 69),(R u52 Z2652 52)⟩,⟨⟨Z618,Z3867,Z618,Z618⟩,⟨(R Z1422 u91 91),Z4167,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R (R Z2142 u41 41) u58 58),Z2824⟩,⟨⟨Z791,Z3956,Z791,Z791⟩,(R u27 Z1552 27),Z2271,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4040,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,Z2463⟩,⟨⟨Z474,Z3652,Z474,Z474⟩,⟨(R (R Z1291 u25 25) u58 58),Z4119,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2194 u41 41) u59 59),Z2850⟩,⟨⟨Z868,Z3972,Z868,Z868⟩,(R Z1609 u64 64),Z2342,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,Z2479⟩,⟨⟨Z540,Z3721,Z540,Z540⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),(R Z4135 u45 45),(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u71 Z717 71),(R Z3921 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2231,Z2895⟩,⟨⟨(R u27 Z903 27),Z3990,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1629,Z2368,Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
