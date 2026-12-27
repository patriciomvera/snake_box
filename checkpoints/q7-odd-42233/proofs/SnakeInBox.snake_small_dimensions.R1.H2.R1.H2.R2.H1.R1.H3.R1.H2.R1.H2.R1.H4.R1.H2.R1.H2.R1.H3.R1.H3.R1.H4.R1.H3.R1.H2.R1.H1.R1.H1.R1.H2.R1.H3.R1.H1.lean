import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1835504 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 7315267629) (lf 126457663250626) (lf 15638257865)) (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 93091568025198314593222676) (lf 13893198023) (lf 1657385142991847472)) (node (lf 14832345237) (lf 104466155389082) (lf 50033349713947) (lf 3260685)) (node (lf 1026915284316102818) (lf 9371810785588751548574) (lf 12986944728738600517664) (lf 3162439))) (node (node (node (lf 147339658756124) (lf 116558433779736) (lf 147339658756124) (lf 147339658756124)) (lf 3288719403) (lf 8560262138234951729288) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168998) (lf 123709085573321) (lf 8523800631)) (node (lf 14966579355) (lf 106115557187765) (lf 53332555816989) (lf 3195163)) (node (lf 100617059360931) (lf 12953559201) (lf 1876131) (lf 3473749))) (node (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 129207314768067) (lf 130307833233612)) (node (node (lf 10404224882845128286226) (lf 1867876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719541) (lf 46734814781461) (lf 69826438225983)) (node (lf 1008911880453079196) (lf 35738356211759) (lf 121510733455517) (lf 3260715)) (node (lf 89464347826477860678565896) (lf 55530505150531) (lf 15906676933) (lf 3391845))) (node (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 105564995961000) (lf 15906513101) (lf 69826438291535)) (node (node (lf 6241361947) (lf 139653412798566) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 53332287234073) (lf 3195139)) (node (lf 55528894275619) (lf 106115691405471) (lf 123710025195727) (lf 3391803)) (node (lf 10994736874783114616866) (lf 125908377247941) (lf 15638257831) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 48933703852101) (lf 15638241449)) (node (node (lf 1252017190694215698) (lf 128655343566906) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103366442524820) (lf 16040714439) (lf 958515)) (node (lf 6375612447) (lf 33539064504365) (lf 122610379350219) (lf 3211535)) (node (lf 56627600613411) (lf 1581121) (lf 15101321437) (lf 3408201))) (node (node (node (lf 13691617436) (lf 125354526933016) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 58829040083011) (lf 7315742797)) (node (node (lf 119307280490633) (lf 126457259802696) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 123159329751240) (lf 1908921)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 53332555767885) (lf 3277089)) (node (lf 1035923583082487970) (lf 5033730115) (lf 1925315) (lf 3359067))) (node (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 5167996997) (lf 1957999)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 121510599237781) (lf 1720444884026638398)) (node (lf 3422871587) (lf 69823350956063) (lf 1008927827197329564) (lf 3277107)) (node (lf 128104447385737) (lf 55531042054213) (lf 128108474179749) (lf 3408231))) (node (node (node (lf 99516071190675) (lf 116560447045686) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 8707854109071898132676) (lf 140203773452495)) (node (lf 4093878293) (lf 33539064487979) (lf 14564368585) (lf 3326211)) (node (lf 55528894341157) (lf 140200686117047) (lf 140202699612367) (lf 3309885)) (node (lf 102816082649251) (lf 1026937276964839618) (lf 1908841) (lf 3391859)))) (node (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 110514274869385) (lf 61030076604459)) (node (node (lf 86871620378770) (lf 1572928) (lf 86871620378770) (lf 86871620378770)) (lf 1499191) (lf 53331750412361) (lf 1666396741098422322)) (node (lf 4228112407) (lf 4094124061) (lf 122060556427466) (lf 3326223)) (node (lf 56628540203047) (lf 11806208975238511067168) (lf 15101305049) (lf 3244363))) (node (node (node (lf 148439304618014) (lf 98967321215016) (lf 148439304618014) (lf 148439304618014)) (lf 7449600047) (lf 12175256455500821782594) (lf 7315742797)) (node (node (lf 7969822186296669536392) (lf 119860995244116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 5704933395) (lf 7315628093)) (node (lf 53330676293663) (lf 864795044787683484) (lf 6510321693) (lf 3309861)) (node (lf 31338833174565) (lf 13356277955) (lf 59930162274341) (lf 3342687))) (node (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 6241755205) (lf 7449960495)) (node (node (lf 120409073901723) (lf 125359358771296) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 120960776315028) (lf 17114587327)) (node (lf 11476967587) (lf 69823216705583) (lf 53332690034767) (lf 3473717)) (node (lf 8560118005452542083208) (lf 11953940565911115702338) (lf 61029808136231) (lf 3359083))) (node (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 7449747535) (lf 1076488969238724782)) (node (lf 10805813403) (lf 105016045559979) (lf 15101272217) (lf 3482023)) (node (lf 99517145063587) (lf 105015911309471) (lf 1144037465621479582) (lf 3375425)) (node (lf 1053937981860438178) (lf 56630151028807) (lf 7047274569) (lf 3252619)))) (node (node (node (node (lf 11275534473) (lf 100065759117336) (lf 11275534473) (lf 11275534473)) (lf 15906218149) (lf 128106595131529) (lf 15906726091)) (node (node (lf 18143619768341) (lf 126456722931776) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730988573316399126) (lf 5436448841) (lf 7852564565)) (node (lf 12819112095) (lf 4362575901) (lf 122060489179290) (lf 3211543)) (node (lf 127004935774371) (lf 106115691323553) (lf 8302034753247350751392) (lf 3342675))) (node (node (node (lf 13825851550) (lf 109962437656616) (lf 13825851550) (lf 13825851550)) (lf 12819243183) (lf 120410282221763) (lf 893005)) (node (node (lf 50029725442067) (lf 128657088397396) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542169) (lf 1744981) (lf 208914457788476)) (node (lf 10625612834976808796184) (lf 35738356244535) (lf 123709890978005) (lf 3408169)) (node (lf 89464347826477860678582308) (lf 1630403) (lf 13134604255219358924836) (lf 3473761))) (node (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 14832738507) (lf 8523735119)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 1777753) (lf 1843393)) (node (lf 1400995) (lf 96111964126363120197550110) (lf 69825498701855) (lf 3473719)) (node (lf 32438613270563) (lf 125907840311491) (lf 13208400238713586106406) (lf 3375473))) (node (node (node (lf 117110136348821) (lf 105565599039546) (lf 117110136348821) (lf 117110136348821)) (lf 93089501971846011145191444) (lf 7449862223) (lf 7449747505)) (node (lf 10805813397) (lf 104466222637226) (lf 52233044189259) (lf 3227913)) (node (lf 125905692598437) (lf 140200551833775) (lf 53332690051153) (lf 3522881)) (node (lf 3020251173) (lf 127007083520195) (lf 7047258153) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (lf 4094009381) (lf 1646665) (lf 15638257833)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 14966972619) (lf 1657384043480219696)) (node (lf 14832607389) (lf 1548349) (lf 12765570287955625001034) (lf 3293453)) (node (lf 1026919682362613922) (lf 9371810785588751483038) (lf 12986944728738600452128) (lf 3211591))) (node (node (node (lf 1417373) (lf 1245208) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 119307280507029) (lf 119860189937736) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 123709085556937) (lf 7986798647)) (node (lf 12819095703) (lf 106115557187757) (lf 6241869909) (lf 3277083)) (node (lf 127005875298467) (lf 7121298999747529801888) (lf 1925351) (lf 3490133))) (node (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 981897982156300482) (lf 130307833233580)) (node (node (lf 10404368998033204142098) (lf 1884262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 102762974726248130400632900) (lf 1720444884563640414)) (node (lf 2617548835) (lf 35738356211743) (lf 123709890928845) (lf 3309867)) (node (lf 101716168335497) (lf 55531042021443) (lf 15369543845) (lf 3424613))) (node (node (node (lf 10182836931263069331474) (lf 102266795671606) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 105564995944616) (lf 14832738501) (lf 140203773485287)) (node (node (lf 2214830101) (lf 139653681234026) (lf 2214830101) (lf 2214830101)) (lf 7084382990303170461848) (lf 1549287205720621080) (lf 3219847)) (node (lf 29140078370853) (lf 140200686117051) (lf 140202833862875) (lf 3440955)) (node (lf 129204361732267) (lf 954875284611965122) (lf 16040911015) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 99135754527527676485877768) (lf 15638012073)) (node (node (lf 100615582834835) (lf 139650460008506) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 16040845519) (lf 974931)) (node (lf 2080595991) (lf 33539064504349) (lf 122610379350171) (lf 3244303)) (node (lf 56628540153895) (lf 11806208975238779568176) (lf 15101321433) (lf 3424585))) (node (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (lf 7449468971) (lf 58829979623499) (lf 7315742821)) (node (node (lf 6789122479188201341064) (lf 128656283091016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 123159329734856) (lf 1777849)) (node (lf 1318945) (lf 106115557138605) (lf 6510321749) (lf 3391779)) (node (lf 1035927981531652258) (lf 5570601027) (lf 1925283) (lf 3391835))) (node (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 7315497035) (lf 7449960551)) (node (node (lf 120409073885339) (lf 125358956118106) (lf 120409073885339) (lf 120409073885339)) (lf 12953526455) (lf 119311307415701) (lf 14093884494345342271550)) (node (lf 3422904355) (lf 34638576148527) (lf 1008927827197264028) (lf 3375413)) (node (lf 6789194545579406164104) (lf 55531042086981) (lf 1062977070777794724) (lf 3424615))) (node (node (node (lf 117108257235091) (lf 1490998) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 5436465227) (lf 140203773452463)) (node (lf 6241361941) (lf 11584834534455804051498) (lf 119311307448473) (lf 3350935)) (node (lf 10773132750418941878306) (lf 140200686117039) (lf 140202699612319) (lf 3277119)) (node (lf 129205167055019) (lf 1026937276964864197) (lf 7047274597) (lf 3424627)))) (node (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 119310502125705) (lf 1630363545496281162)) (node (node (lf 100066162573463) (lf 119859653066816) (lf 100066162573463) (lf 100066162573463)) (lf 93696104730989123407855654) (lf 5436465225) (lf 958565)) (node (lf 6375858207) (lf 35738221977629) (lf 122060556427418) (lf 3178773)) (node (lf 10846928735012546469922) (lf 11806208974138999439392) (lf 15101305041) (lf 3342667))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 91277957943850287122169894) (lf 12175328513094859710530) (lf 893029)) (node (node (lf 7969822190145161576584) (lf 123159530176596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 6107586627) (lf 208914994790492)) (node (lf 35736342732825) (lf 864795044787617948) (lf 6241820749) (lf 3326245)) (node (lf 31339370061863) (lf 13624713411) (lf 13134604257418583777348) (lf 3375457))) (node (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 4362477613) (lf 7315628109) (lf 8523735143)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 118761551593620) (lf 140203706269886)) (node (lf 1351843) (lf 69823216705567) (lf 69825498701915) (lf 3359031)) (node (lf 8560118009301034123400) (lf 112713432342723) (lf 13208400242012188368966) (lf 3391851))) (node (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 5302214727) (lf 1144045712696787118)) (node (lf 10537361557) (lf 105016045559963) (lf 14564270233) (lf 3514795)) (node (lf 99517413499043) (lf 140200551866551) (lf 1144037465621381278) (lf 3408193)) (node (lf 1053944579064422562) (lf 1468216364308684866) (lf 7047274537) (lf 3449251)))) (node (node (node (node (lf 13423018121) (lf 102264782405656) (lf 13423018121) (lf 13423018121)) (lf 15906349229) (lf 8560262142083443769540) (lf 16040943819)) (node (node (lf 84628054252200188107210760) (lf 128655746220096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091751) (lf 6510223437) (lf 7852564533)) (node (lf 14966595743) (lf 4094074925) (lf 1810525) (lf 3227927)) (node (lf 100617059377319) (lf 12953575601) (lf 1892581) (lf 3375445))) (node (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 129207314784459) (lf 892973)) (node (node (lf 50031738724379) (lf 139652204838996) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 48933972369477) (lf 1711431637323710524)) (node (lf 123705863954585) (lf 35738356244527) (lf 123709890977997) (lf 3424553)) (node (lf 89464347790445215167578120) (lf 1663171) (lf 13134604257418382180388) (lf 3490145))) (node (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 15906480331) (lf 8523735087)) (node (node (lf 2214830107) (lf 128658162139236) (lf 2214830107) (lf 2214830107)) (lf 12416622745) (lf 53332287332425) (lf 17047486656)) (node (lf 1351717) (lf 96114251527134608856825886) (lf 69825364451407) (lf 3522871)) (node (lf 32438747488291) (lf 125908377182403) (lf 108203214782563847118569510) (lf 3408241))) (node (node (node (lf 810733705035423890) (lf 109963645616186) (lf 810733705035423890) (lf 810733705035423890)) (lf 93091568025198314593337380) (lf 14027448523) (lf 1657385143260479568)) (node (lf 12684894365) (lf 104466222637210) (lf 52233044189211) (lf 3178765)) (node (lf 125906229469349) (lf 140200551833759) (lf 53332690018385) (lf 3547567)) (node (lf 7315234859) (lf 127007486189767) (lf 57731139051561) (lf 3391869))))) (node (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (lf 7315234853) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 125356808634426) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 16040714443) (lf 974965)) (node (lf 2214846491) (lf 35738222026805) (lf 12765570287955625000986) (lf 3326221)) (node (lf 1026919682631049378) (lf 9371810785588483047582) (lf 12986944728738332016672) (lf 3227975))) (node (node (node (lf 1679517) (lf 119856968712216) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 8560262142083443753096) (lf 7315742821)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 114912791199944) (lf 1684415537855905846)) (node (lf 14966579351) (lf 106115557187741) (lf 6241869901) (lf 3490077)) (node (lf 127005875364007) (lf 1597507) (lf 1892547) (lf 3178841))) (node (node (node (lf 3422773267) (lf 126455112319016) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 1053955576194228418) (lf 130307833036972)) (node (node (lf 120407194837147) (lf 1917034) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 102762974726248130400632852) (lf 1720444884563640382)) (node (lf 2885984291) (lf 69823350956087) (lf 123709890928797) (lf 3457327)) (node (lf 101716168319113) (lf 46734412161093) (lf 130307766132933) (lf 3457381))) (node (node (node (lf 10182981046451145187346) (lf 105565330604086) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3691421747) (lf 15906480325) (lf 140203773485263)) (node (lf 4093911069) (lf 1531963) (lf 123709622493385) (lf 3227907)) (node (lf 55528357437477) (lf 106115691372719) (lf 123710025195679) (lf 3506491)) (node (lf 102815948431523) (lf 1026932878649893058) (lf 15503777959) (lf 3539313)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 99135754527527676485861384) (lf 1049465172316979368)) (node (node (lf 100615985504407) (lf 109964048269376) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 8781650092566125297862) (lf 974899)) (node (lf 4228112411) (lf 4094124085) (lf 121510733373595) (lf 3260687)) (node (lf 56628003266595) (lf 11806208975238779568160) (lf 15101321425) (lf 3162443))) (node (node (node (lf 647199) (lf 128653061865496) (lf 647199) (lf 647199)) (lf 4228243495) (lf 58829979639883) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 6107603027) (lf 15638143161)) (node (lf 35736342749209) (lf 106115557138589) (lf 53332555767837) (lf 3178789)) (node (lf 1384489) (lf 5033746499) (lf 1053968771944300706) (lf 3277149))) (node (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 5436448837) (lf 8523735147)) (node (node (lf 102815008776339) (lf 126458467762266) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 121510330671253) (lf 17114718431)) (node (lf 10699336765825203077155) (lf 34638576148511) (lf 1008927826794610844) (lf 3391797)) (node (lf 8560118009301034123428) (lf 11953868503918762827842) (lf 1892455) (lf 3457383))) (node (node (node (lf 99516339626131) (lf 119858981978166) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 5436465223) (lf 1144045712696983758)) (node (lf 6241624093) (lf 11584834534455804051482) (lf 14564368537) (lf 3416479)) (node (lf 10773348923201055662114) (lf 140200686117023) (lf 1144037465621479630) (lf 3309887)) (node (lf 129205167022243) (lf 1630279) (lf 57731273498697) (lf 3506547)))) (node (node (node (node (lf 145140366901257) (lf 92369177608216) (lf 145140366901257) (lf 145140366901257)) (lf 15906250925) (lf 128107132035269) (lf 1630363545496281130)) (node (node (lf 100066162565266) (lf 123158187999296) (lf 100066162565266) (lf 100066162565266)) (lf 93696104730989123407855638) (lf 6510223439) (lf 958549)) (node (lf 10805829787) (lf 4362575925) (lf 999920078253801626) (lf 3227925)) (node (lf 10847144912193109418018) (lf 12953575613) (lf 15101272225) (lf 3178833))) (node (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 120410416455883) (lf 7315693645)) (node (node (lf 7969822190145161560200) (lf 125358553464916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 6107586579) (lf 208914994790460)) (node (lf 53330676293661) (lf 864795044384964764) (lf 6241820701) (lf 3227943)) (node (lf 31339370061861) (lf 1614019) (lf 13134604257418583777316) (lf 3408225))) (node (node (node (lf 46730922074131) (lf 1474612) (lf 46730922074131) (lf 46730922074131)) (lf 4362477609) (lf 14027432139) (lf 7449927759)) (node (node (lf 837756402579759250) (lf 128657893703776) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526453) (lf 120960574849172) (lf 2089185)) (node (lf 11476983971) (lf 69823216672815) (lf 53332690034719) (lf 3408183)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 13208400242012188368934) (lf 3457387))) (node (node (node (lf 117108525703317) (lf 128655075131446) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 6375989323) (lf 1144045712428351662)) (node (lf 12684861595) (lf 103916399583387) (lf 1008925627771322520) (lf 3547567)) (node (lf 125906229436579) (lf 140200551866543) (lf 1843297) (lf 3440961)) (node (lf 1417261) (lf 1468229558850871362) (lf 57731273269289) (lf 3187075)))) (node (node (node (node (lf 13423149193) (lf 105563317338136) (lf 13423149193) (lf 13423149193)) (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 84628054252200188107194376) (lf 139650862661696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015777091735) (lf 6510223433) (lf 7852433461)) (node (lf 10671579287) (lf 4094074909) (lf 53332555817045) (lf 3424537)) (node (lf 127005338443943) (lf 12953575585) (lf 1925349) (lf 3391829))) (node (node (node (lf 1812111379) (lf 1376296) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 120410416439491) (lf 7315693645)) (node (node (lf 50031738740763) (lf 1785946) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 48933972369429) (lf 1711431637323710524)) (node (lf 864779649745649816) (lf 35738356244511) (lf 123709890977949) (lf 3162411)) (node (lf 89464347826474012186542088) (lf 1613893) (lf 15638241477) (lf 3514795))) (node (node (node (lf 46731190542357) (lf 126455917625396) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 14027432133) (lf 69826438324327)) (node (node (lf 1946378261) (lf 139653278580836) (lf 1946378261) (lf 1946378261)) (lf 12953526441) (lf 53332287332377) (lf 3162371)) (node (lf 29139809902627) (lf 106115691405495) (lf 69825364451359) (lf 3178809)) (node (lf 58827831861283) (lf 117111747322053) (lf 13208400242012120989734) (lf 3441009))) (node (node (node (lf 954848893111279762) (lf 116560715481146) (lf 954848893111279762) (lf 954848893111279762)) (lf 93091568025198314593337364) (lf 14027448519) (lf 1657385143260479536)) (node (lf 14832378013) (lf 855787295844155546) (lf 52232909905995) (lf 3195149)) (node (lf 125906229502117) (lf 7084410014100092207262) (lf 53332689952801) (lf 3178821)) (node (lf 3288703013) (lf 113263121064130) (lf 7047028777) (lf 3416479))))) (node (node (node (node (node (lf 141841429446674) (lf 3359103) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 48933703852103) (lf 15638241481)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524836) (lf 14966972615) (lf 958547)) (node (lf 4228128799) (lf 4362575931) (lf 12765561280206010400794) (lf 3162383)) (node (lf 1368103) (lf 9371806279240076607646) (lf 12986944727638820388896) (lf 3342663))) (node (node (node (lf 1679533) (lf 123155503644696) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 1663051) (lf 893035)) (node (node (lf 101715094446217) (lf 125357748158536) (lf 101715094446217) (lf 101715094446217)) (lf 104465886920854) (lf 123159329751244) (lf 1908953)) (node (lf 14966841503) (lf 103916399665325) (lf 6241869853) (lf 3178785)) (node (lf 819750800968704162) (lf 4765294659) (lf 1892515) (lf 3277145))) (node (node (node (lf 5570256915) (lf 128654135607336) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 5436448843) (lf 130307430383788)) (node (node (lf 102814874558611) (lf 2080894) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 121510599237829) (lf 1720444884563509310)) (node (lf 3422855203) (lf 69823350956079) (lf 1008927827197329612) (lf 3211569)) (node (lf 128105521160357) (lf 55530505183301) (lf 130307766132901) (lf 3359079))) (node (node (node (lf 10182981059645553156114) (lf 109963377180726) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3959857203) (lf 15906611405) (lf 140203773485231)) (node (lf 6241394717) (lf 34638710399019) (lf 15101272277) (lf 3260675)) (node (lf 55528894308389) (lf 106115691372703) (lf 140202833862815) (lf 3522875)) (node (lf 129205167038635) (lf 1026937276696404162) (lf 1071984270166769830) (lf 3359091)))) (node (node (node (node (lf 13020446866) (lf 3473791) (lf 13020446866) (lf 13020446866)) (lf 15906218155) (lf 128106595147973) (lf 1925227)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 1712209) (lf 679987)) (node (lf 6375596059) (lf 4094124077) (lf 122610245001371) (lf 3293455)) (node (lf 56628540137507) (lf 11806208975238779502624) (lf 15101321377) (lf 3195211))) (node (node (node (lf 647215) (lf 139648178307096) (lf 647215) (lf 647215)) (lf 7449468967) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 7969822190145161576596) (lf 1736788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 5704933443) (lf 15571026104)) (node (lf 53328528793625) (lf 864795044787683500) (lf 6510321741) (lf 3227941)) (node (lf 26940786663461) (lf 5570617411) (lf 1876069) (lf 3318163))) (node (node (node (lf 84672462880915) (lf 105565196386356) (lf 84672462880915) (lf 84672462880915)) (lf 4362477615) (lf 6241787981) (lf 7449960527)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 120960776315076) (lf 17114718399)) (node (lf 11208532131) (lf 69823216705591) (lf 1826911) (lf 3424565)) (node (lf 8560081976655523119240) (lf 11953940561512800755778) (lf 65428391780423) (lf 3539303))) (node (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 3691405347) (lf 6376005711) (lf 1144045712696983726)) (node (lf 85837127663781805736280084) (lf 11584825526706189451290) (lf 15101272265) (lf 3449251)) (node (lf 10773348927599370608674) (lf 105015911309487) (lf 1008928926708908190) (lf 3350935)) (node (lf 837765199746654370) (lf 56629748359235) (lf 57731273498665) (lf 3162487)))) (node (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 128107668906181) (lf 1630362445917274154)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 93696104703966975552176150) (lf 53331750395977) (lf 958517)) (node (lf 10805829783) (lf 4362575917) (lf 120960977551514) (lf 3277077)) (node (lf 100616656707747) (lf 106115691389105) (lf 15101206689) (lf 3211601))) (node (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 129206509478091) (lf 7315693613)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 12470404363979179180050) (lf 208914994659388)) (node (lf 53330676293657) (lf 1564735) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 57728185999397) (lf 13624729795) (lf 13134568226422339960868) (lf 3440993))) (node (node (node (lf 46731190509587) (lf 119858847760436) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681343016) (lf 13758980293) (lf 7449927727)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 990910679573102740) (lf 2089153)) (node (lf 1368227) (lf 69823216672799) (lf 69825498701903) (lf 3424567)) (node (lf 1400875) (lf 117111747289283) (lf 13208364209916567142438) (lf 3285391))) (node (node (node (lf 117110136316053) (lf 139650191573046) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 6375989319) (lf 7449944145)) (node (lf 14832345243) (lf 105015911211163) (lf 1794139) (lf 3383707)) (node (lf 99517413531813) (lf 140200551866527) (lf 53332690051161) (lf 3473729)) (node (lf 3288703019) (lf 113812943986883) (lf 7047258185) (lf 3219847)))) (node (node (node (node (lf 368669) (lf 109961363914776) (lf 368669) (lf 368669)) (lf 1433647) (lf 8560226109437932765320) (lf 15772246187)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 12396644407632502292552) (lf 8523800679)) (node (lf 12819095707) (lf 95507501207548606221221916) (lf 6510321755) (lf 3162395)) (node (lf 127005875314855) (lf 12953559217) (lf 1876163) (lf 3424597))) (node (node (node (lf 3422724115) (lf 119858042454056) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 129207314800843) (lf 7315693613)) (node (node (lf 50031738707987) (lf 1835104) (lf 50031738707987) (lf 50031738707987)) (lf 11511056563710617518104) (lf 51132995624981) (lf 2089087)) (node (lf 1008894837821505688) (lf 69823350956091) (lf 121510733455565) (lf 3195179)) (node (lf 89464347826477860678582280) (lf 46734143692867) (lf 15638241445) (lf 3375461))) (node (node (node (lf 46732801155093) (lf 128654940913716) (lf 46732801155093) (lf 46732801155093)) (lf 105564995961004) (lf 14832771277) (lf 61030076833871)) (node (node (lf 4093878299) (lf 128658296356966) (lf 4093878299) (lf 4093878299)) (lf 12953526425) (lf 48933972287513) (lf 3187075)) (node (lf 55528088969251) (lf 106115691405487) (lf 12913153249393756454942) (lf 3359035)) (node (lf 10994520702001000833058) (lf 125908377215173) (lf 16040927463) (lf 3457393))) (node (node (node (lf 954862087519248530) (lf 1523770) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568025196665124454420) (lf 14966989007) (lf 1657385143260282928)) (node (lf 12684861589) (lf 103366643761306) (lf 52232909840411) (lf 3244301)) (node (lf 810742502202319010) (lf 9371810785588751548590) (lf 12986944728738600517712) (lf 3342661)) (node (lf 4094042157) (lf 126457260597442) (lf 15638257893) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p1835504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101433d4a73887e12323eac7e10fa929c60bc81d48e9f1fcc3a747d38ffa1f4a383c707006129be298831d0d6d08be118822f052529b62ac86c694d7016c18e827c8e0700843d78702819b03340074a698c4e1ad2533c51f11611f7e3ef87e10f712946528867a8dc31b8400346e384ae0084371874694cb189445c4a6382a20612530c15505f1297e403867c94bb147c3594a5b84160be23b5c6a3031e17521adc6550cae00c43b5835a94b319743614a578c4e22e252ac17b0e2127d60aa81aa827f0454078813e8f8f27d43e34a538cfa294635a864392961f6a320c641004e190a3c0c7f50f01293e34f8a4d8ca61752525c19f054129262fc89c6948f23d43628a45867e21921c0c86b0d42231a1bfc38100660dfa072c7ff0f6e14c435b80e50b0127de4fb88f4838f09040f841c5838e07142124a43893a192c2f886270cf52906145828701fe01f251fc889060e226a51ec2b104da0ce414947a1895a136c3d047e98fd21a4251dc4db095a271251cc26704ca218a51bc69d0d3622d251ac167146a277a383c7f50e0d28d64a1827a94670ecc222497f8ba625fc2d94a3184ce09ea517c62b0d6528b612a8682945717ac2d94a298d2a18cc1e489678d66259c261479f8fe61e7a513c6970ff5289634985f70d6623a42da47c38fe61f0a38ec7f30e39286e50d880e9447187c28c4a1f84ca283c1558a1e9443054c2d649658c6625944fc86b28f171fcc3c54a1f8ffe1d5c14a4a1d80e20a223adc77b0eb5286e3e685d29433187c1804a178c661b7a3fdc7fd0ff5285609b8586942728343bb4a1193961b0a3fdc7fb0d65283e18a86970d6d28363f087de94170cfc3624a098c4a16d2385c70b00611eee3de87ba940f189c3594a058ee60e323bcc00b01a61de2501c9250c2928060ad85b493ff0c0c35b49fd861a1ada4fdc6530d8527e649b87f893ef19ec403c80713eb20243ec49f380ee02d24f8c9850d6d27be4c286c293db16044f5c6b713d3252c3da49e78c96174a4f2c26504f5278602889e08de71bcc3dd49e380e20a324f0c3bd09a5277e34d89dd82ce16d230ec61d0601276e0d7867c93b3188c2d9493d927a00c24ebc4dd13ab04dc2c049d3831617524e8c4db093a15fa376c18b0d22175437687e8939f0a4c4e6c80d0eaf1fcc3ab49cb901a1f2e3f987ca926b1a640b3827b128624d2379c9b90de61f8a4e4c009001616b20dfc255037d271e12a867c938b0f2426149c38c9a1b0a4e0c2cf054925de09b89768ef3111428c46f58dea1de24dfc65d0ba523a647487c2937b0b1c14349bb893a19ea4dcc49d0d0526de32e85d48d7718ac35d49b586720a524d9c62b0d6918b631683cb0b6526c618182868dc31fdc37049af826e0e4a384c709006126b610181fd072526ae1328294935304c41a18390934f016c13e49a5860a0e3237dc6fb0041268e02f84c48dbf0f242d946dd8dbe1b724d0c8030f4613124cfc05f04f91e862d987a109852676217842b12011e363fa878c86630ecc22b83e8865f0cc4011832e8def1adc3fc86f7100e23d24cdc19f03a5266616482a087c7118c1f14997914213bc45f499588c60fa24c9c993107217e445349938bfa17dc4214991918217ac461498f931e22a42fd8844931f17b42f78838931b19a401c498b842e00a24c4c3450d89261e359898592821fe24c1c94304f1260635083450d8d25fe49b87be8ed71c343eb876a92fb061c2ed497b80e2034c027495d88de2572388c321050d1bae01886eb0e2125e618682ec92ef12742c2497581a614623c4c78908191e763ce87fd0f6925ce34f86610d8525c616386ae92df034c180473b8fe61cea4b6c9410f7d25ae35b896991d21d3a4b3c8e90f3d259632985d292c70d74151496186e60bea3d9c6c312821eca4afc24300711d363a6877292bb11c4361474d8ffa1d323c4c7890f831ff43e0495b91fa1cda3b8c65d0bb91d4e3a988090ee11c7e3fa871e92b3182c4a249578d8e11e436247218fee1c824aac3e10051254e16382a292a30c1c35b494f887e14624a6c7210fee1c624a5c7fd0ff51bb637687c892930b0415147c58a72144a3d1c6f30f451e863e287e10f41251e3fe879c928b0b6435749438de21d424a0c809100d1cd628f86b685031fc439a427984f21a24140493f85d61d7e37b875e927b1c2c3c2c7f10f0924ee16382a48e831f5c3a0493984ce0c3413d493790121f1a49ac699079216e2499c32b00511bbe1328807101a1bdc377874b0ee21d5c13e838d01320a52498c22103bd24be1d4844908620f3c496c78d0fea1df2495c6250c2924a63158612924f18ac4788613124b1fe43e8c8090fa1248e123803891e31a5c47849218c96234a0dcc1b90f8e202439b491f86ee0dd401c491d8eb21f363f087cc9237063c0c888ed91da001a48cc0510989245e08182fa922b0bec09385129227034c28946f18de21f12488c18b0525243e2b5890d8ad200e247fc00702d223fa485c43b0051242633389078cca00e2384c7090dfb0084371c6e30df9241632585d48dbb1b74003490380b20184480c00711ff008436e87f50df523f6404875291f710fc47cc5690a2123de19082fa91eb1a841a786c491e718cc478c3150d6923be1e488a491db00c437087f70e1123ae384803091d31bbc3ff48e780ee134a472c0f30051) (q (ReplayFast.packedGroup 6 0x13a45954b4d969a1442290c521169d2d461828a7a8c531264314867a969f02ec2824b4d8242145a579caa715e52d2e0d082a0969303cc025807a87eb004c20583f5081904e609c8aa70b092d1e22986fc934f1cfc0f0430b84ce0c2c4d34aff84ce2bfa570caa715c107ee18786b503f60baa561c65b15852d161a9835111d52b261368ac896870c1c09b838c94cf14ac5334b41895a1c32558cb0f0b021c1c0718ab0967f154c587857f11d61bf437084470966140a59ec51f0aa627f44c286c68e4f04e438387268217042c02180c2927f062c2ed47ad821a2c9a075c267061a27f435a8453127e14dc07080eb05da09f43a787628a6f14dc37487ac80572be4133830d13fa1ad4297893f166e1b1c406880b0e9e1cac51882ed05d605743818b270e8600ac59dc62703c12cde59b8af984ce0c3452a87ff0ff21d3c3af8af8967329544b48a62966f155c2ac8267061a27f435a852f127e1bf4475865b0d8a2034405874f0e562c9c176493f84ce24fa59ac8030f76160224bc52f092d2cce47486b4965f1bf459788ea8c63058c13f4041861a1d3c133827d160227f452a852f0dd20102214c35106a6099c18685570d821c2c47586e50dfa2bdc21486310c252cc62768822965f155c587895d0a5e2adc2c24b2d87be172a020c71700ca01043864b2b87be133a594c3db099d2c9e1338b0104fa1ba401e872301852c961338b238e1a1ffa58ec267061a2c844ab880d10161d3c4a5872b15f62c044fe82ed0a662c7438f86fa9643099c18687010e0e1c8c59089fd0d6a14cc29a86fb127f2c040fd893f0e952c8613387ff0ff21d3c3af8b1d05d92c7e030827e963b099c57d827d00b2030a58dc4b100b21312587c557161d2c66329885c8f63193442f455f8dd61ec42af4b178c9a235258ac4af09621b82589c48300712bfe1828afe9623227419c8876961f25742bf4b0d879216da585c64d11892c263298898960f193446d4b058c9a226a581c2df05962062580c30902c628c257fc05f14f61d3413e4afd860a04c41c64afb84ce0c2c030827c95f309f406e82ec95ef1c8439f81e105de00f40614af58026103231ac635093619ea579c1390b052bc60b385b695df120c5194aed85da1c3c40945298a5a14a437e4aeb912e17fc44c4ae9893a13842bf49a389ba268a573c4b50dc90fd61d383f495cb1274326867a95c701442694ae18272161a24bc4970afd2b7e12a838a95bb09543d44adb831626da56cc49d11552b5e219878d0df52b5624e8aca95a71eec2bf4ad1867e2242567c6f510252b3612a82b707152b2e2ff860711512b261a78294958f202c3614ac584aa26e2561c24d0d012b061a983510e112afe03286e70e2d2af605f89008e2b1c5437f479984aa1e6255dc3cf000e1dfa55cca8d0e92202a55bc1390dd21ca255ac0070f0d2ace1e584c295631c9c09c47e1860a1f82557c8c7117e2ab62a988bc951f09b41494a45948a2a3a555c1e30c412aa62fc8836954f126c24a8708954b2314461864b0c292a8e43a862b10e12a864158a43103d12a6092809288ff11fc2544a9f890e10024dbc69f136d2a7646a851f119d2a6e19f834f10c929163638a8d14892a4e54988e30c56237254cca8d138621d254bc64b0c252a5609080d4952716cc46e4a918c5616ca547c8791302218a546c6a1069e1b1a2b8c48b0cea00cc2b9456d8ae200d42b64a8b824a0242544c1250129248649088d4950f054c1434a85950620cc159881495070af4158881894fb189c31988da94df234428f88ca94d722f4440c51f117d1e3e3c788810d6528d650b854b099d285e2698101099d220635a830d10b2147c42b47ef80121fba404c9fd0d6618cc42d47fd861a18cc3fa89690d691fde01280d48feb059c49c47f38bd621123f8c87105a220a23f7c0710fdb0a2c144821703011fae220843b0a120f94267478f8f1e1aca3f4c4e90fcf180435747e184ce1f5e15b816704f51ef619c82b107151ebe27487ab8c0e1aba3ccc6a30f311ea609b82bd07251e6613683390562062c14987538ea60e2a3c7c8830a3e2202137c26504dd1dee2f78a348ee31a5450b476f8d3e1dc23b3c23514f900863b78020800f1dbc00347338ede1cca018c7af00611c063eb87008dd31f5c37446e78fae1b9a372c7f10dc91cbe3f8872e8e371fc438d47158fe21c5237cc7f10df11d863fb878e8e7f1fdc39f46a58fea1a9239ec7f50e791c363f9870c8e931ff43f4414d8ffa05323a2c7fd0f551cae3fe87608e0b2024382472590121ea2387c77b0ecd03be3de80ee84671f8411946a58fde1a92348c7ed0d211c363f586908e0b1f9c34844b78f3212da139c74904e508ce3a28232829b1cac0a640ef8e4a03ba018c70f00611c06386803080431c1401046ff8dfe0082374c7010041001e37480068dcf1b9c00346e58dca001a137c68904dd25962f589648ddf0abc377435b8ca60d6a49ac5fb126928963198a24946b1a6c51a4a178be2285a479c69311e5298e34b8a6a94ab1a5c53749b38d2626ca527c5eb149d27f634b89fc93bf17bc4ef462d8d3218b249cc697127124c61058a628e230b5438842d385a629520fbc1f7126128ce22b8a32950318243574a7f82e205dc0f8426f84de05ac2da4a7d8412097a53dc13705720e3253cc1030a9a29de013833494eb) (ReplayFast.packedGroup 6 0x1fe439285028d231c3c40245db8f461a422bdc2b9133d15de20783b107c912f629c84d0885317e4214449791ea21aa184c2b7061110a60b38a0887eb1b0c4e1865311bd0d461a8865b0d890c3e3ed867a86130cfc1848acf0d8d0c2e21d84a486130c1456f42bb89c20fd2097c49d09c22ba424b85850a6204ba128c30f0c761ad2115ca4f0c66276c2da4015802a21520ecc2bd026e0e420ddc18b151d06260c485d4836f0ecc22b83e4836b2d2426a41b393d2161a0cac7bb0b05005600a88c682c700ec04441398e9e09f2071c4f30f55005600a88be818723ac32689a6802b005441e402b893a20e200ac30d04ce00ac00a8b3d115e14ac4fe87f90ebe250417686c712ae1b1408782670ff21d7c175822b05da1ffc3a7870111d61c8c59284b1162a030c0ae8b1e808325a44fe4015867e224400a830b0a5222bc2a98267061a27f43ff874f0ff21d7c40087d5141a1e7c360855706a62d14390804101c6016403080c305de04e40ec84bc8273099c4fe835300c2155c1a887010e521ffc40187bb067e06cc57040e384fe06dc0da815d162a13142bd86808083099c1868553127209f45808afb02ba0164214401f92d209f200ac34f061a0aec5818041002a147c3fc894104ce1ffc40187bb0ebe2d04361874f067e0d441a989c30cb2038a00ac04110061eec3fc89410d861d7c3ff874f0e760cfc1a8834f06a60c341338139003e058c1848529156222bc02c84db0cb22d1438587270e421be4140858301860054177865304a219dc0ec8195037514a629588ae8273010440187bb0ff225043618267061a1ffc3a788af0272018413f815d097a19645a244bd962a1c3209cc6c3067e0d441a98138836712f438641398cb214a2020c33f06a20d4c18689fd14aa1ad4297852b0c7618cc5538ac10dd222d432c87290d86203440788110f96010450687bb027213643a086af0f561a042ff889f036622dc1f885da85770d441a78353061a099c15d8b390aee1ffc3fc88030e9e1d7c39289410f761fd449c827d16021b0c0ae805f00a621a445a82cb138619643298b45158222dc57b85250bfe2cfc330c4d90d5d15de13382bb16720d4418689fd0d6a14bc28f86270c762b0438186590e861b0c406880b0e9e1cac49c87ad16c100ae01586da89c70adc44841b18cc20fc450d8972805700ac2ac8553061a099c27181b10aee0ab459b8af90ffe1fe43a787570ebe09f414a82ed007a02244a6810a8aef155c2ac855307120c341338b030aee27f43ff87f90e9e1d7c4a082ed05d61b1432d864d00621c043a187230eca030c00f80dd03c2057413f4765800200f418481e08aef2cc43a085570ab20c34133851b0a5e14c42bb857909a201443b286c5101a203c3a78a0d04fa09fc0da86808ecb0c3432d88eb0eca1ad43ff87f910061d3c4a087bb06122cba3b2c63b0df906c6598834f0d822c0c0d889fd0ffe20043e18a0d0eca189c31988c50b3a23023b2cb310e8219ec24e88a10fd21eac46189df11811d46128863b0cf91d062f486ae836315e4298852f0d82155c5a28ac103622d72271c5590aa60c3413382bb16720c2c59b87ff0ff21d3c3af827d12722c0417682eb00a6057406187230e822504362865b0c9a0782185c2bb04ce2ce4186830b13fa1ffc40087f90e9e1f543af827d12722c04029815d0aa610a2185c6c104ce0aec59c85570a5e15e45a28ac1061606c6128863b0ea2283433f402b8056293436186590d8e0d441a989c3005606c41c484b9061a1d943ff87f910061d3c3af87bb14d6038e3808b450f4e1cfc27180e30e4d1d9617289fd14aa1e3c297863b158106c615d87fd03621d94526c80b129629ac4fe476585761ff436386c3138619643298b5715960d441a9826705762ce45ad874f16022a9c3b2851f0f4b27f44f4857e83630c3413386ab059606c4406880b0e9e252c13e89fd00a2146c26841b1951a2a642ce8870805713dc56987a5101a202c407874f0f96252c3958a0d16be0c3435a86330c76189c4fe852f0a36295427b8267167600ac1758b3109a2014413f81b7036206d4526851b09a2014413f815d0d5e2d8c5ac868096c7196c0f087030e852cee18686b50c7627f428d8a5504ce0d4c1a88b3109a22a9c028827d04fe06dc0da86810cb22cea5afc2a916060d3c01547a58d8e0d441a986c30712270c32c8b3116761ffc3fc88030e9e1d7c3dd835106a612e41868b450e0e1cfc3d28b5f0a62138c071c01f04ce038c06d827f16c30bbc0ae81e096bf1c1c3d284b90e4e2d74271c5830b0212742714b5d8a3614bc268805106121bf25accad511812cee18689fd14aa2d62569c4f7061a099c15d8b3915a62034405874f12961cac49c8b0113fa00ac35a815d0a5e0d4c1a88b270df60bbc39e8b3a95a713dc546886b0d86194c32c89c305761ff436382cb16ae2b2c5ad874f0ec92b2e26c84e10d5e2b2c4534765857624e40ae8b01061a099c13e835106a62ce45a28aa706162bdc2978ad30ec92d6e1a8835304ce0aec59c830d0ffe27f45acc6b50e0e14bc31d86fa96af13a43f487ab0ffa194c46c4aff85722bfa579c08f05451f9e27987e68a5323ac38085290e522bca185c2bb06162c0437e4b55867e2b361828acc96a70cfc363412f825e1c225a7c47d094d18c654a85168613099c18486309657))) (q (q (ReplayFast.packedGroup 6 0x2daa560c69515812bee34e8b1a8fc31a7457d46e78d361f82115c3a9045517062e086e6965f05445974bc7884211f42124b1f809a2c7a5e2c2d101c52f0e34b831513cb0aac4f24a6d8d2e29b25e0c37305412efe004807a977b29045c6800916d92b962fe8ae497770c344cf4bb980be0abc13e4bb7860e1ef216bc2d705152ed634b830d0d692ece2ff86ae976328345164baf860e11e45d6cad10f792eae0a881809753065c1504ba78d260f242958b76935b26b42da4ba5828616d257ac3bd0b65256e14b895b037916c6005807a8b0b14ac35941c18bf6004c15e813704aa12742c287b70f721cec3c58a0d03822bd42d889b895f30ae457c4ba38d2618ac4d985b50606056c1434ba1829e06025cfc6a1068a17bc5cec18b0baa1f3440786c49737154c4c04b9989f2184a5cbc697062a099413e43c58d2a14cc1e284c2972b0b443574b3f849e2cfa5c9c63b04a619f223cc3070d6911be23784790cf52e462208510971f09541c94b8d851601245204401877210025c5c0d305fd2e2618a827c96ef18cc5bb49678c4e1a544b34b878a56281a5c2c3b507d11b7e34c85f70dbd2e0e069851697031a54521852b16ff1f6c4a58a0696fb12741e4867b093216ca5bdc52b16f30f243498b778b661bc440086b2967b0ed41f2435b8d460d6a373c3b5167909ce373827296eb02d4059804901292dce03b84d096e3108c3b1842496df0d745b780f311ed2dbe160828896db0a9457682a296d71a7c3624b69850e2d9e193832900512d961ba86670da52d8e301894496c30b6416d801896bf1a4c52946df8c4a1b7a5aec59d0b462b9e438811310e5255e2598ae68ffb1a4c3fe42278b3e168400741078d8a255c083822711d51e9e3d3851296b70994155829296b304d4296858096af03fc03d4b4f8c96217a5a0c83110ba212c4278799109906ee461887f0d4606ea59fc2530e110bf608180f705f90d6e156835a967b11941f24b3b88ae110a59cc21304bd2cde31985b4965f082c0f744fb88de13ea593c289051a0b640c04b25862a1af2112c3cb07860892590c2c906ba292a020c04112712c7e08e8090963b17e43914b038a36283a580c30504ce1dea13cc31d00b609e257ec24b07152be629589db0d1e268a184c6030611042633285690da5041e08381090d8d2bde11c825e95db090c0d44ae1848a06a256fc69704aa0c545294ad387161ad4568c94b0ee508b61168223071524061df890095971a5429186b6958312b429184c4956312743404a998ee6252c5074a8f848e0e1253ac1eb06ea0c02536c315068a0994155880d10261d3c3ab86f504f60a4c0d7c1af14ab0c541c549a585560ce44d24a4f8c9a1b12526c1170129286e30186ae93b70c5434b805f0a5609f43a787ff141d269e0b38a24933f1a5c00f86b492ff1934495433d867a2bf24b9c35314d925961a2829292bb1a9c2cc47bd84aa1ef24aac1670bf2095422787750715253605a80b1022e050247fc421169e10923fac79d0b011eb630586ae8f4f120c28b411b823605023d1c1690b691e3e16d876580ee0a223b1c3b108011d2e3e485d48e8f059c424420d85f60834180435b84ca17ac4ef877b03161efc18a893711fa175414b829302220d6a394c3070f311c8e3498167089d043e08785b28dd717e432685b30ab7292424cc7c10fb504ce18c81330725113e3e185b4879b0b1c49d82a100920dc4048431b86e60be2115c449079908960b088fe84070dec04841ff8d260c6c31f86b4822718cc34985eb0d3e194c11586c50d86044c11281ff0ba625fc4b287c90f9611443e0894b0fba16d435a867b01da080c37d895d0e0d07fe329869f04561b1411286c30bd618cc34981ff0fba1f6c3e1894b0b6a16cc35986b508a203b4101849884af0b1c15041ff8ca61a7c11586c308ee07fc3628225022617ac31986930cf61c1c37587950f0e095c2d986f110021acc2278579093d095e23b83a707e508ae32985eb0c661a4c406880b101e1f0c3e5894b141a16d42d98a4f04561acc35a867d0406050c228822301da1bf438187470e62095c478816a83ff194c34f85eb0c661a4c0ff86c3101a203c3e18a0d14ea16ca0ffc1ff0ca61a7c2f586330d261f743ed87d90f86252c4a085b50b661acc35a86c504060f1c076822509331bf42ad41ff8ca61a7c2f586330d2619ec33e8499080a16cc3df86f11282200436286b30d6a08942ad80ed03fe1bf2112c6530bd618cc1168225149e1c863e3867c8e0316942e3c5a7001d156e23b84fb822623aa184c19f059e0742128c05304d609f20f0c4d109a6040c4aa415d8b8e1724234410f877a133a075c4ad0a090386016883c818705140fc81e0805b00541848723005a0adc27d402f81c214da016c0eb061a099c01680c301d6043c3a5802e821f27f42918700805f03ac4fe85350a660c34291826704fa12fc390810f05da1c343b1402d805a00bc2ad8b1c81d70c3413385750e5203ac061c7ff0ff21d3c3af894112722c0417582ed06a21b140ae810f018503ae12880ea8e53156c4ab898501d51c8e36c8ad086130c2427dc6d9112109462ae855b061a099c4fe825109f6149429382ed0dfa1c3c475881306a11c861868267163a2c9c57683508e030c34133875f12820bb41a88957021e2c8237cc6330cf5042e38f810a8d83) (ReplayFast.packedGroup 6 0x1efc49b89048c63003400485bd07d20cc401286310a2130d661a86c4991f212446e88e11116238c44e82550c960c1c5af4c8d8d3e1a844394c8b824e047c28a4c89984a005444588850226221a63fc0f301a931de544860910aa1a5c63f407b98ee01ec01a80090f4e03540798c84990f105c268497984ce25e2642c6a709a131de2d08c76990721144438899159a2172640c8d3110e226442e8b51105531fe00a887e98ef01ec01a800d00120cdc1de85e907d20cc41f38025004e035463b86010a2a153c2b0848b1512301c53e8c6b118e1b1c406880b0f86252c2d986b318db31b445a4c778ad214522dccc770f86230434985b898ef20343634c2f984a16e4548885f02ce211a544cc67118d0cb646d865d11b101ee2d08a890b4e1e9c17980cb05ee0cb400483bd18ee153c2b085ab185e105c20c860b07ba134403d8028985f17a43068c7d05b230ba63eca7d18f2319c1fa880d0f8630942d988c098f70b641434c7991ba1a4c46b88ad11c623845498499148531de54487a705e6032c17b800d0012144421a83e50052105c20c860b09a201ee0a9807a98eb0e5c639c8c30733044c460439790922374470886106b621da03dc037006a0874130839707320d743888b7500f52a262d08a8898df2a844164a89865a00341de85e907d20cc41f3802508ba105c20c840f0c02182c5448c6e98cf1a7c4614a898ac216ac0a9854f00122a246348c66951300dc01a8c71070a2a2438882df00fe02c2633cc6b14fa0cdc6338c71118e1b1c40687c30f9616cc46d88d910862b6c4384c7186ba1b6a633c68b18cd31be2d58549091931b629588d0865b16842b4836300121e9c17b82f30196144421a8153167a182c1964c6b8d261a5445a4c69917e22bc26e882298cf22fc45788c50a56259a632c86b0d46230a631c86710ea21cc521886e98c323c4359888f0a56225262fc5231199317605a8a810039316e3d38a330a2d31662618c57895a22f2331c6630da52af605d8abc883f0cc420f49c58d161a144e249dd8d0a27722b3c37b0ace1b4a2adc4290c4a156a62acad11599314e1868bb50d231a441764c518a3a268a627c4d3142e01ea051c4d50146133a626c6051841312e1bd808f054d30863348c2098930c541c642c98592242a623c35d05f5248e245812712450d9e1b38365007131161618a4a988709545294c418586242a39ac30716861dcc4a58734987f074c0e8821104bd30f61618bd2894b009407c84a50b3130ee2d2800e968f290403e8023030129560d283790541057614582890fda05741004595816202ac0788595028124ce1b986d29217067c15245078a46141a196c037006a00a406b843f04c2190410e4201865a24ca083c5130a22032c48540e7862a1dd43ff880d14aa0e344788a0f0402041c0738b4698730b441678018986f182c27482cf0d5d28461bc8bfc936f197450889b6986b194c4614c338c4a2312618c25503b130be0b88286985b1b6445f42e9901a202c3e9870d05d21852615c83d15ba208a192c325064600a2614c35d0541309e0f282f8984b1a4c34b885a923712bc258891a9847032c0144c2187f6179a60fc5410a7e00a207dc0fb0ec91f5e34686850fad094615c825080a71a5c029827c88cb119423384d4983b1a5c0704c1b842e30660818332982f086c10c828e982b14ac5174c138c02107c20d84f30031304619b86d28b0b1a542c24c0f82f60a2a606c6430cf5151607b8bdc89230fc4248840a8a87150c2a280289817002449d82c700921fb2604c53f0a2d301e31085ab047e07ba602c2c70511300e08082889803062c2fa85d897ff002c0484bfd8cd61b4a5eec11d17b92fee313885e97ef049c5fb4bf98a461aca5fbc11f0a252fd61bd83790071063e0c5818f02d5094e18b825307151cfe091804e8c5b1acc35089ee862317dc5bb42219416261423c40ef93de28ba02bc52b145e20043ea892b12521fe43928a0d0ffe1f0c401862b16ee18b42da867b0cfa0f0c0a281f9092a088455388eb0e7e1d8458a86e103ee10c405f80570a420c442be80ee97e711e45f8c98516a52fbe426826d10952fb622c8444936b0aac4da4beb96461aca5f4c885106a221c1ad886297cf22140b3883497cb0aac15b88329683213c426830716812f8e28c851101ee03525f0c0230a992f7e319888497bb013406a4bdb909e212c40b884d17b30acc19c8b4297af214c42e877110a12d3e5a7885c94cf299c4598523119111ee22a85190a2203dc22f854c88ab11ec22a84a697ab0cc428c851101ee118c2a647f589ba04dc3fa89a297a7066c1504bd181fe0cd25e7c2cf060205540d44bcd8472074a3bdc8c1112220f418a8633056e1dea5e5c24500712df643289db10312dee4ed882296f3299c359435b8c660d6a5b5c5ed16f12cde34c8b7c92ab1a6c4aa402d835a00b257cc5ed16f51bae31286ea81c31afc0704a6d8d4229b24dfc69d15f119be2f58b368c5f18bc5b544298d3610a2336c69f137d152633680370cdd151e2a380250a912df62fb8b7c92ab0adc4aa402d8d7e00b25afc63316bd2dde3498b76974f17dc5d340e184ea0382227c69b089d2bfe34e8afe95231a4c54849658d422592580c2b71601276e15c89da97931a5c5924b378d262cda5b5c69b0f45268e34e89a2945f1a4c5174b1b8cba)) (q (ReplayFast.packedGroup 6 0x118c1f28419073a15cc1c38383001e168c2458a890c42013c5978209053a0a7c66d81cb19110e76093890c86ff118c5c2436d87d601ec23185771926105c20c841516ba14e42a084cd07aa0db464b8c8706fe16ac48382df073a2dd264bcc870c16180464b82470cea0e0c2d5843f05962bb428c8bdd0549325e5398c970071321e2d58cf8920f33d41c3436d80f60fac6498b5d07aa133420a8419082e118c2bb8c8706da0dac4834c87990e150429c85ab0d5233dc67cc123023e33aa67bc14106fa02d467acce7001e024c286804e99e70c34183884e99d7013c0074c8786f60de4483c90714e600e25aec33116ba26523fbc88512a2225a1f5c07b08c6146c19b83bd0bd20fac29c84cd0fee33ac0938573006e0e0c1c382cb072a2cf4305860115120a246434ceb8fee01ec1f58c1f099a14e4231851b066e0ef42f48ceb07aa182c3008a89190e1b6c16a82010fde33be1478173001d321e6128c8699d701ec649c463036e2d741f24c87802a2224442862b06592d760058b5c980f1fbc0074bf7951232223fbc6d10fed248e34988c08fef01ec3fb800b07662d723fbc3eb152601ec60f84c7099a150429c846307ca1064491860b0c021b5c1be814104c21fdc2d689c902ae05640a98091043a24ec19747fb94fa1fea5aec3650a312a4e01a811f14661462491c07b07d6150401b80331466146406a860113911bae42286eb11b10fae1de807b08c60cc44ca83eb124631ac28d85e90c022a2453e8337065b1acc3ff87f90f86250454985b3065a1b12491c00b06ca1b4428c436581ee047c06a407b8b7a01ea0aecb67051901ee6498bf7180e33ac1b28cdf02ba01ec67881b712450d96675854f180e0b940ae807b066e091c1af8375047e0dbc2d18365190e327c069843b036e0bfc1818b670c1630941cb86c71016252c35a863316ba225c42d8a6d108533ae603815d00f62e44674c913001d324e6498c069247248c64346758c0219d2643c62105ee145a603c5bd19d605746748bf719da33bc00580390f4e122c63f8c87180d33be03d815d19d22fdc6778cf187aa003a677c1b70a2e03540128b3c980f06dc60383e499db144428981b718fe321a675c07b02ba33a45fb8037047e08e467383b5036e10ec007841709a231fc03885130da215cc30581830db23312674c3311916339c01c851109162e14603c027180d339e1238aab180d33961ed8ce39942316a670c9130b72144266fc03909062e0a66ec06b09a1336e10089e299b31adc2958a691171335e47188bb115a23845c088d699ab1a5c34a885298a7099c62947b18f622182667c653110d06ee43581bb1079331e46988d510de2414420415d8b7a0572662c07100de0cbc10e802899872a2465fc8c7197b21fc60e8854994f189c4624c958c4e222263ec62711c51fde056829d01691e2601b837c82bb057403d87f718b516e61d9800e82bb05745fb807b192a33142dc8387197a330c5fb85b9194e0e1a2dcc6d9198e153c19b83bd0bd232fc20b84cb059613b43c48603151231f41458c7902b616e23c4ca7d0f12231c363880d101e1f0c5068ccf02b60a2c66a4cbf97ee32fa668ccd1001d33565f38cd3984a00525f3cbe71099333e2db8ccd914e236c4218ae511a11e2634288a1118220f445f8823002629f42d9849d0f11331e5fb8ccf0596333420b8cc6999b333426883b3036e003c3058cd180922db2667c601198d333628a8ccb98fe1342664c2c10fd9331e0db8510998b32540ae8bf7070632f46538cc389ce32fa660c071001d32fe2688c7f18b532f601b8a330a2132ee0268090992b1b4464a4cb18d2632c265cc47910fd32de18a8954992b057462d811f18fe144422b83b3192932d60c1821c9967136c45f4cad8a2e3286069800e920b062c482415d82ba324e198807b0a2e1fde0698365876a003a0aec07b06ca0cc4645863119260e1c1c18ca10fee31fc01c85110ac20b2c300860b151205746444ca18662145a649c33111f200e2648c8dd117622b45d388d686cb00cc19885170fee14442a78337077a17a46358cb319220d94300860b192531fe0258c7e99230cc428b8511196631ac01987f70832105c2a78243066e0ef42f4837f0c02182c6488a890d8e202c4a58cab19420c0c163893b18160a24048809f195932ce2f4836b18d60ef453e8891118232c62d986f1195f21fc4008478995b01340488c7f016932ae53e86b4995300cc653c0370ae532963cf89be8fef0f9c1f5800b0fed18c620a845d07d5103e012802706650ec620783b107cd01ee2d085ab0c6201ec5fb803906ea316c1798a330a22153c1b7835f066e0ef42d38c9d193e17a4650ca7d184a3284363880d10161f0c4a585b30d6a328e44b831510b5328661288dd10c2227454988e911e5327e64688770d46238264ec6a9150d18c603d8bf7007216843184c9b90ca218c43a8833060e0954325862714a5326612a8896992f0d9436d4c9191ba323c3498365070232423c4c4e10f1128263498a088c6316ac0198631001a002462d80d518fe009464acc8707c918c62d0863100f6003419b83bd0bd20cc41f385ab0a22049c01c837506de1804305854f18d6324e1c08c9113961b1c40687c314fa16ca4e5c84311b2236c4388b1b13962b6a375c8df0dd62262648c84911c2238c43b8a930316) (ReplayFast.packedGroup 6 0x7a62688071001e17a42d5815905f229f418188c10d26043c3788801152905460a889950c0e0f8a0a8c1ef00f60cc45c183bd0bd216f41f483e70c620ec46358025004e182c30081e9001e16ac0a88303064229f463582630b661bc440086ea82a30be40a88d2e8dd726cc35e85c9917e14ac45c426394fa31ac46c8843112e236c636864b04aa1fec69841e997061b545a5800f151216ac2a48209007207a417c83030642172413186750dd609240c385d50f922ebe4a58caa95232a4447489b2969703442b285148b932384424889d11c631f42dcc64b18850cc622b833116ce172417c82fb02ba034c47281e50b71260e66d89ca83df16f44c181ef0c022eba54ac9b31189291667e84d083df29142de8509169606dc1f28025004e118c0f7457198e631e20f7c5110a2e2d342b88a950ae600240f789c8969729142de85090c162fdc60e898307ba182c2de82d504021fbc5a584cd19de307a5a5c983082e13445a58a32983b142452286da9697260c20b8d3e948b260c2de8c9509ce12f45228601169506960d282a0948b260c27384bd0b7a32545228b4b836e33f2522c6d90b7a260c27384bd192a28cc28485bd0c163214683898309ce12f464a807b19f633fc68f854f00722a245a58a45101a1d5c60e8bde96971aa45a58cd09a0f237444588e110922184580889c990b260c27384bd00e216f464a8bef1465260e4c185bd07ce180430583e9004a0cc44ca850900f6321435482a317ba145a4c1c5bd07ce18041f480250662265428489830a22145c68689c91529260e2de83e70c160fa40138331132a1b64207898302a60602680c833159a219265fc9f9140d31de2ff8c76946733f462d8a33006a31fa642cc9f197d307660e885d1062213c51e884a980f226c43a88df0f32211a5f4c7571a2d260e67e828c8a1314242ff8601036e0f944c183e68a1334cc2de8baf0dae14225efcbe910992ebe0db83e51307118c67e8c848a13182c03d8d330b7a2ebc1de89830a36307c2848c07110a2f9c4438bdf109a21e433788e91791301e6128d2d0ffe1f0c3a78c071927236442288990dce2172603c5e91a92301c53e8c2f11b6210c44b890710b5301e68585ab03521aa415045098a121b4c30d8d009307182c20b8baf077a324c2688051180e221441a8be7110e213443c866f062a0adc4c14c07980e236442288991a6a2172603cc250bd2301c5a08d470c66341a603c5ab1a261aa45b64baf975e06dc1f2860d08c6103c16c8cfd05112ebe30583bd0bd2301c6a0851b099a35146a488d9108a226443986330d262eba6a4cb771a8f210c44b872910e135161638d438516054c3f64c078bd2221441a888717be21e434985b30f821f6c524864b11121aa42d58c069a83105c6498d3f89a234f62d58cc09a77226419c88729a6f199c01c4d33877a17a42de899507d20f9c198860b0dae34cc5bb88c09a671b546918d331a6e22d445b8d399076223c4298b018c662c0269bc52b11a2210442c88951a6b0adc3fe4d33881e009c67e828d02a62c9a698c7db0cf932ce4508cb3115d343e68788b69a5f0a3414382db00f92fc65f88950947b062c51e4d2d8d6e33cc4268a0f10f10d2e679834b1099023604680389a571adc3598627147d34a65678a0a9a4f2d4c58486c281430a8405082a69a4b189c33e404d809a003a588cb111115348e441852b10f93486161828699ff159467f85129a3f10fc2b085109a3b144c28b85691465346e410883b15ba223a68cc899171e21121a6c87f0a5227f21a5c31510f10bbe17682ef06960d340ee88ec9a2f21fc43588911a2b0ce40dd45298a5222fa688cd1110d1326664c88429a2701240074d118672223a687c52b11a534364ca83e9066200940138517169a2a5400485710ae607be310803703dd342e3338aaa99f733ec2684d098c662ed2166c2cd0071341e2d988e917690b360cd82a1054e0b3465d4d058da634042884d0382ee0a1a67bc11310e1324e6498c5b19ee1342680c4851465218e43c834510c533fe0678bee99fb144467b851699f7144c0258bef8b56003a51cca3917dd33e6150800f034200e267bc12118fd33d60d282a6949b02d43f78a4d01612a8e4388aa30b65336e442833f112d325e0db83e508c6144264ac5391329324e2888ced006a28ca644c339112d2f6e3fb86b7145e28fa5aecbdb10b101ee1da807a8ceb194c32688de872f1fe44a086c7118d0cb616a828884131584246407b8b7a0cb403d846304120b9428d83370aee0fa41f28c1f082a182c30081e716ba16ac33a843f0a1a0bfc1818b67072e25d61b8836f00710e5e6128a89072e27c461a46758c42091c33a848b12ea003a5aec37506ee28865398038865b16f403d84630412146c1de85e907d20f942668c1f0c16180453e8b5d184a0cb451084270d66321e3ff88010f861f542d988db152e23625aec15d02e616b2196ca7d066e3094544832c94430dd41b18261144216b40f2891f043a15a41798518965f08fc11c821c95270e140938a9294e715a43328a72921b189c43a49078c962b7a104c5bd04110fae34b8854873b14f40144387914222fc4628b8111850dfe1bf8c950d650e0e34a88ae86ff27f41b6ca0710bd0b16161828a853f0b141454209876a0fac03d836d0a12339c093837f183e16ac26685390a16)))) (q (q (ReplayFast.packedGroup 6 0x22822c2c9850b0936de1c186270cea14a46d5849d117d36d62ce83989b67344c3f6439991820e646d8c6d51b5936be23c88909b5b044c4634dab981a1aca6d1c83b1886223a1ccc87f1b460e643058dab114e22d446d8b8111a136ae1cc860b15f10e661cc88c71b4629f463585e90dae36a641e88c51122361c6214921908222544908c429b4f1f2c4ca4da39b46182c6d2c8c115f322fc45088af0c662be26d1c87f11820e6463588c71b361b5c319889108f21ffc3ab8d17107a3686158886a9b3f20ec4348729111d3676028828a949b01dc16d84ed149924d641e889110aa0adc1338934829f053c0074d9b858e16ac6a28b6d0b52344a6ccc94b1acd365e29486b29433286446345458a22151428c405980c20162399c7930e6605aa6cac7d10fb11a46136830708f20ce43484d938ebe0bb25afc24f0cae2d7a6c8c8871112192c41a89c710f1363e24284449b1b237c44d8875147a211a6c5c8d5026e20b26c4c17b0589361e32588c28f1300d43c4443d806a002c21e80d50a3136163258928980f085c07a8028975711445d54a3f947e301a6c0c64b0c4e2b7c43c4d0f806a00cc33845c98fa6252c1bf851b1a1e172428886271b01360e1a688549b03109c54b4d7f8b7e0a1a6bec9f90ba935ee4428307112d35e608c8123016535de6b987f69aeb23646878d738c661aca676cced1ad135c61bb8c75001d35be07a83329adb116428c4d6b8a26135408f8c7e9ad3144c63f84d49acf22bc60a88be9acb19244994c238a16308a0b9c4d50fda0a2c0b98c1e98db2f6c6918c6d0b9218ac23c888f182a22526b1ccf30d69358649c8b5c9447034c5118b8a99c3008c6704d5f8a523576448895110fd356e45f887f16862242111c7cd141a195c2ea82230cf9016602c8224956b2ad41f94d59969213426abcb4918b535560f38b8a93eb08f44fa4d5396b208926a8c2170426072a6a7cc17183d35366998c1e9a9708fc17d4d4998b613526a0c1e705fd34fe43f826710a934d6441826710b107fe31788e903fd34ce1938d028e7f31d439f8038984f083465d4107983e041a236c46d0ba52eae22985b293b314ec23444e589ca309a03dc5e9077a276403d420b84162eaa5d1c3cb0c7a16ca1d7c7c112962e8a09ec477075e0fca078c11501e204f2617c7d3129628bc63c892885d3202c1748c2e9a3f01c426a4d0d915226ec4694d0b91aa2b6433d4d078aca144a67fc7d5101d310e1838c4289d713ac4734cfd8116003a668c28b0b3e16846684cfb88de11dc3ee87cb0cd912de00384b699df32ec60f81b499c301e46444cdb8b8a01ea66cc30d0ded311e1928c469977307c2894c95888a2e0a58dc94111862c6c4624987930e1b12644cc1f09a92e3e0698b8f1225321e0bc8c1e990b144c28880cb087200a263cc51b084e144263ac0d31226083417d8519183e0e7408184590a9930be4a58a68873b14ec1ce4c278a72133a611c20d183d307621e803897c3009c5f04baf9082235456d886e971f146422c8b67170b0bec17f823f03e12d9616a87ec81430284231807b0bfe2e3a5a5c03901a214624c1c98311b901ee03d80a108c616f45c24417882e06a24cac83d1186274c43546bd9166127444f4577940e2312284cb671a5d07be41d818b10d1079642f8a0f113501ee0f785091696028423185bd0aee07bc03d86d30c921b5c3548539183e13342a084c70a360ef42f4815d167a106420a83d50c1608340688141016a2d9465d8a7d0b5a079417c83030546309463286bd0ffe1f0c3e58c2f13292d960688b65144115c60bb828a83df15c41da81ee8ae32d2c05084630b7a15dc29c8c1f099a01ec1de85e905ca05745d785490ae2083420a83d50c16034c28680d1001e12340f2803918ea0be40d0821304912ebe2d48c1f0b5632841064b8f8c022cf2284c3b50a1128de51b88530d32216a5a5c0a108c616f45c280a1183e0ed45a54b578d520e8a5a5c0a10a1601ec10681ee882f08f420b4b378e461ffa050c3b501412a8e66c8a6911a9122e2458672952b192c4624a5f95120fd252dc8a109be208a501c8a7116a137c41449cb991222123fdc6250c9a2cda20bc237043905464e1815087d3225c4c0887082a3226c4c08874814307bc0a883bd0bd2280c3fd83030142144467084270b4e16f46128a7d190e32aa050c1ef0ff6280c577851705ea032c5a68b8302a201ec52f85a7139615a401c85bd02ae028452d83e8814329f46128303077a17a454a84170c160f74268802916ae084c050824918ca192465587ff0f861f2c2d98995932a2a8c4e98842952b0f9452dc0270dae0cd24e5c1ef0ff6280c0a8830314be169c2a783bd0bd216f461289cb0cea296c361869f11be2a4446c4a5b975e202a3fdca0303de01ec52d8ce1184e1fea52fcaef1959296e5778cad02b20be250cc65d1189280e0f78a0312262fba501c1ef0b5632b403d81ef0a1e28624e5c8dd1522238a4cacc2f11b11fee288851308ae308a375c875068a226a356c9c30c9a297a318c67513dd0f9e3138a0314d10f8e44c834510e50ec644c8331862a29a20f6c89b171e211a0f4c1ed060105460f7807b02a207a423184cd183e05765b38a5b02b907a60a881ef0b7a07a420b84cb0d5a06dc1458b8302a6003a0f4c1ef02a216f403d81e884c721c444b83451395) (q (ReplayFast.packedGroup 6 0x1c3e679870f066e1b4c48e8c03191e32760848d36991f28e434a8aa30b921ffc3b9874f16ba320e2bd88909807207419c8818923b1674687470f8e1e28e467982ed016e2472387c72b0e1e1dcc402834d16b9247634a85130a3634b440286f5123a2d725fbc2e101c52d6e289851908b2167c2224a5784da0aac64e406d9182230c6d8806c94831b5446347f7867e323a1ccc2ab055e2072017c1fb005e0bb2036ccc70dae1fdc03682c705b20b6c520839907d92906635888711a622646ba882b10e6265e40286f517b10e663fb806d05b20b1c1cc87718cda220a1ccc7f700da0b1c16c82a918d60e642958be91ae50e661cc88b680db230402386af18d601b4459888311a6225431984790ffe1f0c3b8899680db011c357806d09e62be4461406d918601b443f492d8a322f8422c8c1918061532036cc6b00da14ac6b988050dea1ffc3e187f7112219bc411815b17b221ac6418bbd18f62f8460c406d8fee31ac43e88b7111e208418386330d6a1ffc40287c30dea19bc68d815b125a34841628a41081e01b42a68c82925b223c6888a5710d11fde661892d18d61fda496c2a9110e236442e8bf70ffa0b8442247f7917e1fdc49682e105a2278c5ef492d9122215429583150d6e1ffc3cf89bf16b6206a3fbc87d116a22cc4478853125a23cc16782e1100a34443fb882097ef221c45b88d3113221745fb882a998722fc4618047115e34fc460885515f2330c57f4be997d21ffa676c26d10ca2d0c40c46bb90f2225c44d8cf30d75339e46888d30226235a663c9211185330e27986ae993b039c3ab89b4991f0ae402f81398272039a603cc1705120a2c2078c069907144c60b828b051235140bb8d6e982f012c079807c92330b8435744c184ce34b46798beb0ffe1f0c3a785bb098209fa347c68f12320a225fbc26713b52f5e42a8b5b84ce2bfe5bd889094af0acc5a1498f931e23024f3c855123b21fc45788bf11222bfc41147f78dea2d423a6cc830e9a324a3f8c8c110aa224441e855b11891f1642d88311492213a271c00b1b1e146220ac2c7177904fe523887e822b22ec47186990c4a292424c85b4808f230c0238cdb082a045436b8609027e17a42ce885509c620d46c0888889c7215441e830d04ce1a5c35384cf09a6146c0288d2d0ffe1d3c271827c882b045436a8414837731944ca891d03751d4e52b8da28abf1d4c5ad4415808e181c30481150dae17a42af859d008d023604682a2822b04fc02386091985011e09f80470c162f5c08a8bf7184a105442d88d10f8a1b5c1f647c5910a0c34133860b108613a414886d70fee225c3ff8805056e09543a786f504fa0e4c3d48051025620a43f884d3083202d220ac13f17ae011c305811517ee18cc2f486d7082a20d4426887909cb1c8c3ff88f2882b1b5c4f341158a72139420a895d0f8a04546764047808e23023fbc8850fee2ed428d8623096f0284267404797ae248425c813f184a17a427b8633182e28e4632887f10aa21ac18686b50dae1ffc44887c30e1a1a4433785b30756011c0b084b6982f18cc5eb8921182e04fc61285e90dae21fc45088bf1ac612743ff88010f86283403d8a430cf6231432486d30d4e0de41bd84d3007231fc4a74c178a72335c67681b716992f5e490813f0dae1b545abcda51182182c2f4863313ce348c41a8879109a1c8c3ff8bc893cf182c4f1c85504ce1dea496cd3910f91e465eb885a8ae3119c32342e9882e339c153413f85d204fc66d8d9f0d520ba460f813f0b42086c275c071087b167c007421b82fa0a2a09fc2e9027e182c16c821b1b3e0ba43c8813f0c160b6410d857119c2307c35388e700361074007841d1a060eec6a88519035600cc06a441d950e055c6a843d78ae236b210dc1b7192e028428883d70c8e133460b413f8f220ba425c85e909ee183420184e9027e319410d86410142338466b84eb099e134c00c851b0a7e01c436b892d0606107464e800e883b10f425384010839260e68786d2925b29f435c87ff10021d5c3e58a0d0faa331c6c88d8d07da2ddc4f38a970c9618d41d48473045624b4218421b8b5636e405083dd07aa191c10d821913c6003a390c0711b590fb66a38884827f0ba43c885e91b760fb416a813e87db323c0898982827f0ba430684e91b76190405084d300e2133c29f84eb0032335c6708a7d0f22327c2f486db04022a1c007843d094e10741f683b70a3204fc1b28b57049636f439085d29b7b19d432588e29b7718346dd80a107ba0f54323821b0432278c5f74dbb8c1a36e627484d31b6f01c46dac5ab1b5b16a40074791858e1e443048cd09b3f1a9c2674cd18b7e33423c8c2c705d224843c88641139202846708cfb0b5a055c0a9893b04ae0a2c1bd8077012133ee21e83bb17ea15144a94cd78a72139c26749219b5a23023c8c2c70b56366c2d4860b192e003c2b8cd1f00e215c460f466d908221bc39488948733367c43e42e985d20e6430486070bd21b5c2ce86d50abf231432586270abe227c43d8839111a1a54621455f8c4e22bc34a8b811242220a1a9ca3f11110ba66da83990c12181c2f484f7118e22845448cd70cea329c1c1857510fe22bc41e88c506a62034405880f05d21f2c3e98a0d096212bc3368189152e18a437283f10f2210c21a9c6c30d8a0d4467d83530abd335e66b88c51b6e) (ReplayFast.packedGroup 6 0xe1c4828bf710792fce1b98b35118a22fc34e838706622f143ff8ca510452f5e42a889111862be40178a89118e2f5c2948a0f0ff2250436186c50a9e0cdc5f8cc75044d2ac62f88ab097af167450c4b3594ea042459a8038979f0c0410681f097770c5456e4bb98682093c1c84b7b90722f144194b6f84ca1c320d9c1b3179115e618a83930ee61ddc4a58a0d179215e433f4b578cfa284c1c94b53849e19f257cc85515f223025a5c91f166a00e453acdb501a629d259ac0d103d22cd257cc8af118618cc57c87ff17752cd6019856b0cca35c257cc891117e18cc3e189df0f3e26fc57c883d10462bfe27989198c162462332c441169515c62b48109087e199447c851917c215c417b8620924307a400747a385462f3c15345638e9e1e8a016c87f124200b42a78aff0ac62a24693880b129622bc4488695060e050e534814295ff00b42b188c6957313bc3d54921918600b42b1892093ff044c44b468f84da2ae2258c17b0b420afe0ea81d1046e06aa017c02f11861b5c0168a890a9e22bc34a88c70a52044c32988c1057e1b0a13fc7cb132900be461887f005e09fc45744af906e2414432427f84fe2a24257802c84ff00b42a785690ad612c434a8855117e224429480391abe0c1c1bc8803100a30f43dd86f5107a27442f9825511421ea44118bc5118209fc3198da88af7251c4a5874913fe1a3a29ac2cf097f1b445e9803889631a5425888bf0a5222846af89e913a112c6258889110d61ca441e44b18d2a215445f889110d6357c4ac880509e61bd45ec8822895f153c34a8afe869b17ac52487c713a509fe61e8d9a83f7163c5ba402f90fe00b41a685630a9e1b6413a8cd504ce2a242ba84f7005e231c4488bf1067e0c14299853516a62034405874f0e1a252c39584b1095e12fc0fd82eb04fe1bfc0a286e488a7225c2bd8828805f09d466a8267111e22ec1828bf1067e2fcc5a984531016252c395802e869b0d344614abf90162d4a1a6c02d0a9e09d41a686d71512231c32986c31016252c6c148899112220c6918627166a1aca1a6c02d0a9e09d41a686850d1a319455f82d1117e22bc2948d5f10061eec4e888a109e62f145ab86ae957f22fc4488b7b115d2796433879910710d361a6802c926b0ae440c47a38556279413e8161157d130632588b8897722841828934869b21fc2a788af0f4612ec294834d117e22443ff88030eae1eec4e888a1178a038c43582a905c2345225dc69704ea22445b784b10a520d3445f88c11322200c31984c119621eec25d8d5296df099c34b892d0e0a23443fc88f288c311842534aff8a52231c5f888908f47099c57f88be8a5b1a745dc40618d3a018429684c48c6f18dc3d149ad8d2626b252bc6a114ad0b0635f82c0838313840e049058be62412283c4ad0a0d0ca61948b6e85df09b4177459598fe165202bc69500ad26b631f89ac94af0d1452b46bb984a1aea39fc0d30e7d0b065448c3483bb0b040ee468f8d121a3a2afc2ab0abd297e35f8a5e932b31944ca43b18d2e0ec25ddc69718c106c634f81b096bf17ac5af4ba38b363342111c5eb0445129608084a49677038c62e49b78d3e26da404cc25101115ee34e857a93a71a8c4e94b158d262e8a0aec02702b928ce2668a32920b1a8c4824b0f8d463002564c69517f1014e13580529537099c5dd49b584ca26d252cc69f14b128f666f891292e71a8c51e4967895a3142497c6a115911fde1c487f6890f121c1fe43b387662cea0c6c6fd0df623ac0c686dc925b099c34e852b164627f20cbcba9032e0de461f418d8cae06342ea47e18116089a3aec17b18f51d561dd85ac8e4f2a1444845dd9536231a2e4cd630ffe20143ab86f51a021a8c14a41dd82f634841cf81d480db17c42f98838805b172436c804700da172401682d50dae22bc34a88c30a5221fc46385dd10d61abc0ee8bc50ea9077626c88c71186194c45f8695151216bc27b84f50b3a100c4628627140e20043fc88030faa25043dd86130c2a30d4587892f03ba2d1458a89668bbb194c43f88f5057f202c4a58a0702871674462402d8b92011c036892d0dae2a2416586af09b21b641488cd50712230c457852910fe22fc42a834d118e099c18686530ffe1fe4401802d0f3e1d3c3e589410f7630d44b986c306a22c3c5a287070e161d743c28143012e2f1415f88a10fc212743938586828722fc45784f51046100c02f89a304fe04f458a81430bb924b62e486d910fe24b466a88c30a5221ac42a88c70ca63362496c6d70b9106ee461883d0be606ea2e4c87f112201b42e486d5070616744964b9589de2562496ca8912592a8e2788b94925b2a8c4638a19125a2312551c8e111be19d4496c62704411fde1cc82b3102d172603685c9115e1d562ce83868b9321fc02385c90eaa13cc16d86ae8eab17243aa82c712591d564578823117e1a54295889112a2201437a8bd910d5172643f8cd50b922a2402380150eaa13cc48c475599aa22bc4118bd71a6a33cc44a88590fee235a387c2db01c5172643f806d0b921c3c4578bc50b3a33cc66a8aa30ffe1d3c42a8cf304ce320c411470f858e038c49645c980da011c4578c8f0f560aa423d848916c21c3c170859d0d2a17243aa8d168913108c21287630912330e3c486d2991f01b445784f30d561c3c496cc07125a144a601c11f16b5))) (q (q (ReplayFast.packedGroup 6 0xec642e83b111bd0e760178509006e1674113800b01a633441068301066a0094105c39d088a082a284c509007215845f845098aca2fc2105c2f50a2d032e17d82f90196034c1058d2e894b1b1c4c286b4887b0a9c58f830087b330bc3e443b98432142213fc8c51122215449388c083f7089c2cf80d307722e0a039c02f00e600b636c802c80e700bc36c807280fb09fc4064073805e01f42c4807280fb01f466340b3918a26dc461407d80e6153c54480b3003607ec2ce88c70cea0fd440687cb00fa12c4036899480fb2a2446383f51016252c457869500fa0f643588a6911890f6621e83f483f700bc03981fb0166162c1ec82c7177a16fc35743d9805e01cc2ce854f151207ec46383f51122202c4a580b30aca158442a88f10c461294354802f00e607ec2b085a10b3e0f64222852d9706089a1ecc02702fe0f642e544a58b422db42cf8b1f0072145c1b78cd1077311141068cf683f70b3c2c58a80816700bc03985650a9e2a24278859d1a06007405988c706b222441dc82db03f50ee6405894b19aa21544788331121a29b442340b389e20b442c787e1016501ce01786d900e50d7e132852c859b20ac089882882a70d841af8038827705f4284407d951233545b48c610dd614f45034073951201cc635807d12420b3453e88c7027632ac35983030a360c2c25289130a2614440658d2f02a61d52166c2cd12410c2e1f1834513fd0b366358a890b5636b40698c7512260cdc28d8a2318ba0c0c5738051009e020c46386b70ffe1fe43e1875712821e442b88b090d8901f603f8073118e19d453e8c6b00fa2a24166833706de129436282c71016252c65586b30606146c5438511183a16b2166c07f00e62724463854900fa0b34007815902ae0c04153830b05410b3633a8a7d18d600bc1dc83bb0a32144428d86b31002283444882cd00da271c683c8c102262112166c2cd0b260822645c9ff113101fe2d485ab001e034c63a8519087e25d2039c02f00fe14ec2ce807d17e201cc1c280370ef2089a039cbf1066e00bc03f853b0a36167454485a100e62da463088c696d3202c4a5873f9122283c42a4073858e01cc5b4453d827621aa252c6750d8a10f6405894b112223c442a430b85a22c7a03fc5a1122610f203ec02f1a020344544807d18d6248403f8a7d118e04ec359851b0a2504ee3fc89411122046633a898881030344683407f806a00cc017807f023204ec29d853d073a16ac0f3800f17161cfc5b38080823300bc252807f00fa34044908035006613c408c851b073a16ac0f3800f17161cfc034830300a22b9a08cc119006a322c185859895cf224463586b70ffe1f0c332879092432b9c43b466584ca0aac2ed44a580fe034463a892080ff00cc01a866480fb00bc03f80d1006a2a242ce88c70cea2fc419b838311221b14405894b1a0e146c29d853d073a283c35b877900fa2154181817d051904ee068851280ff00d401784f102761674681801d17e235e409182db015a129403f89130a761de2681c2e1150134060688371041a0e746834cf7804a0cd22dcca7d0b71337e42e88610226216a318c6310d6533663168cf699a3352c17f4c3d987a18825f6cbed113e137440f4bed89b613844104bd38846108422e84a692e7225c4388973108512c630482d909612e7e49d895f12a52e0616787ac95b321ec41a81c1103501b603688450bfa22a2552c89511aa0cc442c4a598a322fb4289441591aa362c56c8586822b238444e88dd1092238c50c85eb0ab60454430815b0829276e46a88ab105a070442349cf86de2f4a4d5c8450c4a292248dc8df173e211a3b7c2ab056220c2365c84b10ea21942ad88328ae30aac4d5438781fe02021acc6cb07c61b2c52c86ea85a708ec0e9402f8ae21b5c0178cc682eb044c461402f8ae200bc1ac82d3107a0b5419082890e2205f40ba88c7115e1a5429488c30ca617cc2ce88c5070e2e145038c170ffe2f1413f43598ae222bc294802f06b221523b6c9cf0d89176e00f86b68aaf176c4d14359917e231c34a8a8911860e24172859d118a189c5c08a070ffe20043fc87cb0faa250455289c3058208a42ac85570e1600c43c2876d06b20994382891b027a1dba399c43f0a2d038e16f80e28ae300bc27b89db04ea22bc46188bf11221b6c668899111821a642b888c514fa361c2948d671b561ffc4008b77093612543e18a0d0faa0f0c3378a4917262a5c4958431028a1cca2b8c5711695334601789db0b3a23144578695117e224429488c3070e189c503870f1002200c4118c690faa1eec09b8a970b02109c2a785a10a32167c650408985660222658c80d0f961752652cad10f5107b644d8d8b03d916e646c88971086236c2f985b8991f21bc1a6884099070dcc5d44bf397e62382630c6750d89098e46c88dd108617cc13146cb8cea1b2a62ec0d3144630f428c41818416060410b8b8a987b10ec5b34c358ad635c25ebc64b17ad300601280230c892e3e5c780d309522e14141804e96d32d9c5b4828902fa305c5c243d988ae0f642318cac8af7202c34a857a97f301a40074bf3913a238c43b884918fa28645ebc5f3120a2be63e389c680e70b6c5b38b69051205f4039802895272a4c2e549db805e2be445788bf1122215434e8bd70a520c545f9886b04ca276c411859d0d6e1ffc3e588c51186) (ReplayFast.packedGroup 6 0x1a4454d80b700a215220c0c06d0a9e122c1138c2305f20c04320818111820c0c5b3850f08d20ef454882628ae3319443f8cf310aa1a5c6968801100a283437a889118c626943328339143e231404c85659542209a2a4cd1d09a9122e43f8891060e2a14211c06d147e189c211882b108a234c44c8255026e2d5a211ca3f18ca01b43368da70fba290c4f2888c87ef1a5c2ed42358c820282104c569129d060603688c114fa20f40c088550412277c24c8c6283030604454420993a621543e487c113bd060646f88d310ba127421484990cf505465a387ec80d3005c06580690ad60ddc33185a701a20ddc29e406980d21b5c06540698196005c0a883f70a9e15a411a86030bfe18042d384230016034c01c818119a229d418186a904120a2c03488c10916098e4ed889a841f29f4635820f1946098c3788801182a2a92107ca690ffe1f0c3a78263041e216a131c6df04c620e40b38850846b032c1fb856902a2005c2d384230016034c01c8cd10cd60dd453a830312de08d411e82090bce166c1fe813b0a92158616d87e68a932304462848b9366201437a8891185622fa09dc2d90275108e61d801687ef005c0a88701002e032c120800901a6244c01c8519087e10d4211424186ea2ff2105cc990715054636a80cb802e032c2d385a302a20344093853c8413116c53c8c9482a3082c0a880170b46169c2d280cb1952003c0698a3d179e0e545f0820884171b640a8c24102a2005c2d1859b0e02180c2f08c0b07ed054600b81510e02034c2d185a7019632a41c28bce82a3005c12085e10c06166c2d185a5019615840a8870101a600e466880d30072302c1b7845b12de083410541518196158400b82410c021c04069803919a2032c1c080170b36168c2a7830318d629f40a842478c4a2552120c6db002e168c2d385a5019615842a483fd0482257c12385e68483090401c85e7001e08f44b74241891609042afc96f001d152600b80cb0b1a16242b085a30b4e169427786af001e00e40698b8319a22bbc222842516c2116a29ec033179d14ee4f886c281df2314460864d01dd05460a886b48a5b1adc3198ca284ff13c468141518ffe1fe43e1894102a222ec47188dd0dbe22b2104c1f11715032e10486d9002e168c06583cd0e01032e10480170b46166c2d385a5006a00dc00780d318ea244c28c8337070a109c24284810a5a17a430185e1181609fc06587b109462c2c3a3452d8bce0a6c2c886ae81971fc425187b114fa032c44e8cb71091032e63587f10f6229f458288f10ffe1f0c06545099616231a229c897155216ca107c8b5041e114a131ca0904c5128e58388dc894318cc46043cd81a60f34489445b804a29da21cca6d0d89082600b8209006e16942d385a3001e034c489851908b2108e5f0854d03e2040c5c543f7918e2c2c3f843d385be1f9a104c0170b460e1c10480d3079b35b43bc4247848e19ca1dcc61319fe1b121cec3fb18250e1e380801684c72c34455420f90b609944384209802e244c38041e58c9a22e20a7cb1711ad04ee357841303a504661678a4a802f005c36a802e819716d4460409f8fba1ffc4e38a07108d02063fb893480ff14f46514073859e273a016c4810835005e017802d005e1b64544801700fe020404f8337019601cc5f9892104c619d4630853d101e246c5068113135501ce00b8081013e032c039802f023230040a78b670c8a04ec1078b8a829f00bc03980170102027c06581190a76116c29641198c0e1684113870f1572034c5c7832702fa334454940cb805e1674065814f16ce191c0118d550771032e2d585a9001e034c62e85610aca00e4547823f187a334204fc08100fe005c544802f013e032c1818b67124231ac0a7826319561fe44a08bf3023214f20a7c53b08762e0c6da409f8102005c039859d013d04562f989c6813f00bc3878ab9044e0024069820d171d020603f8017005e01cc2778a89058e34043d586af18d617a4040833706de25d42b084a11b36152453e8209013e238444e88dd1092238c50c8a4901e30ebc3ed409f858e3184405894b19561acc181851b050e0a2451e8599029e0f3404f893a810300bc03984ef058e1abc3d582a10546032c5b383270a76128c5d08b8d0516022c04f895d0ac200e467c850907a610e432089d880ff005c0178b9500e5005e663807f073a0cdc0178a8919aa005c08a859d01e2318428d880b0102252c1c2823f194e1ad41818b8b044d0456470889d10ee2184424831504aa062c2af4017805e3354039807f073a0cdc54480170b3a231c078851b01020e14049823f044e034c5c58387009d03c6630880b1296281c0f2401789de005c1708d79070a00dc1fb407f873a0cdc017807309de2a241b8836f1702163c66a80f10072158403f8571022903c601780730b1e33542778b81073a0dbc1b883371512181c2ce80f111c22274430884918fa28642cb40f180323184405894b194e1acc28d80390ac212842118599090203c428a45978be62b7a2c7c073005e13bc5c0839d06de0dc419b8a89178a2a8c51b85e90072158403f8a7d0ae2238444e88611092286456f457194fa19d4362880b101e252c50686b5194614f418a87c48a7b044c44c43f789de182c00b82e116e2165c5ba420989420fdc60e8208873b0e74663450983d616a418080d317dd)) (q (ReplayFast.packedGroup 6 0x29f40a0810b123230940d5818110ba0ec44228b1d0ffd06060c082088357309465185b883030604423835b10bd06063b7864b069a20c40d5831504ca0602104c8710d96192c43a4141939213a40a088c314fa309462783bd118223140d5ca2b0de220041988854828329f42748673150a050441588d311be21cc46c8845026e1a4c12a85f9021e1dcc3ed8d19177226a40998683062e2a9a0a0c4e9028206ac46d8bd7108506ce3e1866e835720f454a834c828321c441988750d2617ac325810f0fb60452087c7c11296043c28d8a2e80b71b5c448804300b61b5c0d580fd8b5616a410440f9828203e407e84d08357042c2768a7d10aa0c540d988df115221cc46c85f7055609940d541b38216215443582ab04ca0c543208a7d02163094276877b05c21abc05084cf09a6146c028801f803e2f220d5ca91030327844cf405b80861b5436b801b00b6060453a85ab035608ec45f88a11046127453a813709c22cd4460885506ee18cc0d980390a3623ea104ca75186a003c01c80d3041108ee2cc82d9183e30fc3538571099d06064618a7d0daa0604612885503ff22fc45083150be21274462864b14a1060636a805b117e228416c85f1118a290c3ed83af1181016e021805b0daa06040838027095616ac53a85a9186a0ffc51041e390de219c42588711066127431987230fba28b20c0c5691695016e36a86d71392230c53e88c50c960f6402d8c8f1181016e53e854f0da211fc46089db0c9606042cb81d71486365430a40438dae224443f805b0086011c27686af05c21b5c0858b4111860c544358799107902062fc8b7680b7010c02386d700b613a435782a903fe02040f188970ce6226443c86930c6617ac4278d6309362a6a0f1c05b03c607fe2748043008e1b5436b8b2b07be087c29f84d3006a1e242ce822718fe138c36941e38daa016c36b84a104c5073e65d8c1f1ab102062748043008e1b5436b80190cc6122422a85110a7e129c3c4810880b71b5c44886d5117e006c02180470dae078c0ff805b0da6247402186d7008e006c0f181ff00b61b4c12c8c9d0036011c42a8315010208ec01b84850a222f8c28d8c1f0012283c0bc81ab100220140e78a0d0dea092c4d78c6e8477011c1248bcb0ce22d6c355823b18fe073c64384d080b71e2402d859d1805016e3c4837d12be016c11c86ab039e05e465d8c1f199507fe36a86d703fd096636a801b0dae12c40ffc59d11862a141a9864b10fe0c1c21141e38daa006c02180470dae12840ff81e30da60eac61282590066343c2d48c9710fe28e41838d630ffe20143a786f516ba02044cf893900a2056c26986ab187e055c15f42598dae010c00d83ab0da6011c16982a904b2309436986d50dae0fb42df80390a36199c6828d6887db2f2c00d850f02b6073c11d803887571b4c02382d905a600cc6878c3f0b5606aa169c6d3008e092412cc109090a27245f1424980722f2c16941e38942011c19b81e3184a092408f85130a3616fc40286f516ba0c5453d882284931e241be895f00b608e415481cf02b6143c65c41e3808e0b6402d8033023e30fc65d841d0355016e3c4837d12be2f32021c6d50dae15a42b586cd00b6010c448406583c609641244043821613b404b8c650972019448c8b410086181c10f404397ca28e46128bdf0c160ce43a683ed0c6623cc34885c90ffe010c3e1870d09160eac515460b90e621c4580883280cb01942ce810b184a21fc27687eb10d6042c51c83070c161a4405b885518120aac4cf8b3d15c5182e31180390b562aac2d4800f183e33722b1c06b09a5122e1558307176a267c34887ff01ba158a032c10b09da319442a869710d60aac0328d0306a62fa4198406580ca21fa085c4ed16e601dc16d8d4f091501961368307012e12e427b8a7d0c82122c612885508f21a44155899f0ffe00f406e875700ca26d40858712891713b416d88e701421aba02dc6d50dae016c2ce848b1121126e3ff80510f862bd4269448b8942122a131c87f09d222fc18382631056206441487990d26205433987f70d75122e45f887f1046098e4358bd90ee6252c491847883ff2a1446183ed0d2618cc43f8be908f1016e2b486d50dae016c245860903fe087e2748b2b07be14fc20084a7083507fe36a86d70ad219b442a8697194e098a02dc6d70daa15a43368a390ad629f43318c25035a098c274860b0d5e0aa43a3889910f2207444d8895112e213c01c8cf30c9617ac4cf821f14a2294c0ff805b09361b8a3a3cc2514fa22fc461887f0d7711e43ff88050bb61f0c37a805109a60ef4515882917b221c2336c66d091619cc358c01b0961122e00c86b1091621fa358c4e90c0e2cac5b8853f094d19b653e86630ce6224433688be8ce713a44ac466d918221fc34984791002201450686f518c62f64637466394fa22441a988c30ee20fb432586930bd6326c1a68835102a265c23c450f94721ffc402874f0dea143c5ae46458c8a191e43c8a9b109d19162df85db94721ffc402874f0dea2e245ae45c1836e170431045bf9ac62f24426459985b234ca1ecc06d132a23041ec88c48b2f219c453834d1071163e5ed86b90d2635ea2c6c7750ffe2d7459286ba8b13324c44345718b820282245c48b1b0e28fa287c31504f5098e43f86d710aa358c2b888010a3628344488c630556) (ReplayFast.packedGroup 6 0x133c53e801d184a146c0328d790da61924015809f95d6223442789a7106d00ae4c9809f0f8600ac3ed894b17920db2032c0f916e9011e01685a3005a166c0238065036e065c0e0cb3d0a7e1aac5224197836e00b42d385a5167a14fc6564065858e0b3c16880650d5600b42d38183099e134c627853f169201240cb85690ad600e41bc8cf4832f002c36b8a59006e07cc13086411989019616382d106e61aac2678c4f184631d2023c02d0b36011c03281b700f6131c62d8511163e1b44151407b846a1aba032c02d008e019400d807b032e15a42b586d1034a00e20cbc02d0b4e1b5c50886a70c82042413080d519c21fbc67d800e81ab0cbc0bc8cee80f700b435784d301aa01ec2b4856b15162e7c6274047805a13b45d9804682f307cc65a402b9326342c33d867d0f8a3264214802b108104260cf8c3e81ab00b43578a1709a601ec6278cfb0b8d01ee02485e1054901961b985a70546295402dcb1f179d011e01686d709da042c50d86af14fa190405084cf09a6146c02880471326224441e8855056e07fa023c02d06e6308c2ef86d2805b00b436a86d700ca13a461b80d500b605e46cd8c25008e0aa416886a9187201ec1de819711f6042421f851b066e15a428c80b7039e070443c88970ffa20da0e7c85d10b617ac0e741c1862a1adc3fc88050ebe1bd44bc838d110604dc40d41978ec62f4a03dc02d008e30e435482d10daa019406a8c3700b6366c2d5818309d2313c0cb842100162a7a023c6d5005a019406a8c3700b6366c61285ab02f213a436b86af008e15ac36880f9038207ec0508619148a146c1de85e9039e01ec5bb889680f70284311831517921ffc40287c30dea01ec4688c9910521ea442141fb89a6313c02482a2838307041ea8419001e01ac05a41c189a601ac6d640d589d21eac30383df18722f1c10f405b805a019461b84e90dae035416882c700b60ef41ea81c11466134428d8c2503560dfc5bb87ff0bd61d3c2c441c186e616b40cdc15902ae10f20c0cb1f054d0356320802d00ca30dc27486d70d5e028426780470da2308c06a805b93920194274805b189d035653e84e90d5e17a461b86410142133c28d858f100228346c887ff0e9e042c0cd4047808e24cc5e0815715c10196032859d01a9019601680d50b5605e436a86d700ca060415482cf0d560b1c0368183065e07ec2a785690ad61fac522851b183e14fc2d48b3d001e134c01c805100920ba4311864703fe216442d881710a2070441841ff95362f244428b37106907ee01682c70b560b3c0c186ab00ca065c2d48c96839f2ddc42d4197839e1b5c0168179065e134c5a485190c36186430f86d3043a0de4130418181aa019401685ab02f21b5436b81810d5e065c2a786d103fe366c0fd81b7098e145c58f8b6c83f70cbc61281830b52003c5b682a10092135428d8c1f082e188c0fd8d630b7e21e20fdc7ff10061eec0fd888310f62ba440d41fb8e9e066e4f18c92832f00b406a817900ca060435785ab0daa066c0cb8d9b19de009c25585a907fe29cc0078b6d0a8a023c30d803903db0de43694197805a05e40c086af033616ac1eb81968337325c2638b90832f1b5c016817900ca060400d81970daa33bc01384ab0b520ffc5398bf505a62bcc00741818c1a07fc0234065805a05e427682d10d5e183402385690ad61b4436687eb007229140cd8065183d05e61b98b3481ab00b436b80d503f616840bc82c70b3e003c038828b051205f42e18ce1066505e601680d5041205e436b86d503f6060435581ff09b2153c42a86970b4222441138b6d163e01242a4851b06fe20044018a0d0f76105410188d311522ba441541819122215418a869703020c5454086af19b608ec15c82b7102905e636b86d51122215434b802d01aa16840fd82090036011c0f684d90d5608540bc8b6d163e151428984270a360dfc40187bb082a189c12242158dae1b5401680d5041207ec0f684c70a22109c42a8891194e09120bcccef02f2075410a85ca848b23c440088050faa1bd44628613152e19246088c8083db011c4488855062a1a5c357818185520b3c11d8a3309a2146c1bf8801100a283437a81ed0c4e01b412288d3115212740c04245920e20f211dc4cf09a6146c02883f704ce21fa0fdc02d0dae0dcc11380d318ea25842b48c2303f6316c68f4209805a13b416886af19b6134c035822681ab1b5c36a8891005a29f432080d509da042c16886af10aa17a430680a1099e146c5e48801141a07fc02389330c92342c6868203917e03f652188a081ab1b5c36a8891005a016c42a80fd059e07fc06a893306e6272468780910545035601686d70daa224402d885501fa0b3c0ff8a7d01aa109c46188f110021f5454b88c481ab144428c854113920d944c180d483ff15a42b584be81fb29f40d588f100da1ffc4008723141a210441c88451486211a02dc02d058e272402d8157001e0eec07e819b076a33844878cfb1a9a144207ec1a9048a2bb45b68a8b0da5016e163893b04060a82021c3150cc900b602186d500b603f4274860707be087c2b4822701a6146422a802c81fb016c2ce80fd118506060368a2d108903f636a805b01fa215436b8891194e1a5c0ff414189da340a07ec0430b42042c2cf8c35044e024c4bd405b8dae224402d80430daa1b5c07e84e905ca))))) (q (q (q (ReplayFast.packedGroup 6 0x85643788d5112a234431586908413115420f407b8ad215ac01c807b003e077e2d1801683830c1c5d6407b8dae01ea069c8c10bf220f203dc01f0a9e01a40ef807b0ad215ac00b80d30406158463481c1115e082444888c1118a21ac4118d6706720acc5688d5a8413220c43c888510361a6409b888881a7231410180d3115d080e015899280f701ec0efc01f0387166c00b407b918a007c00b85690ad601a40e181df0382080c2b0807b10fe22fc44888c1107a21ac4118339186236643b9407b803e005c300866b00d2256416c819d00f6104c0e8815b14fa31ac46085b50de220046af4203805622fc44888c1114220f431286df04aa07ce24c89b883bf077c069c87f03e6034c52a82a903f7215446087fd1079034e44880d306722154460883d060a091a069c8711096034c41941f38a6a224457f8a3903e60ce44f341f395fe21bc5be884a83bf00ac42a8891118212ec43f41c3803e22ba0e0c2c714a900ae301802a80f7181403d41b7833e308208dc11b0a3106d60f8831a834308f417c419786f20684153418385722a6a098c8d11052210c64c87a9112d046e24083b714b1043e687811f0da503e6309892519550356228844d0afd02b60da8512814f0974538406f82622cfa032c5a50da60df4104824307fa179a023c6d3008e0de40cf80390902179a023c37d041200aa016c5c5014100ae335819d03f5007e01685a3005600b400f87e90c021b5c03780470cd20824610829b0da5011e037801f005a13a42cd860114fa00ac36a87e905521b5c02383bd07aa28cc52c802509a202dc28d8c1f00ca033c01c80f90cd628445fe833712be179c20880ad014e19cc06a858f021e046c3fc83070d12364a08dcbdb117e1fe4402875f0dea043c1838ced05d9043e44280811069029e3208a7d065e3094597837f0b1a056c402874f0a1e1bd46b0887880cb13a430085a700c901be00f802d0b36180453e802b0daa1fa436b8569008e0f542e384e90c021fa42cd8a7d008e28cc268850b0a360ef415480a7186e25c4168806f01ab225c5548b7680df309453e806e81a71b9c4a1842880df0dfc3ff88050f861bd40378307107a09541c98081105204dc468406f80de2212053c4e909a2146c1de859b14fa013c2548561123230941bf87ff0f861d3c229887f11822154373883c80df2f9c2dd4047855213a426784d30a3614fc02884a7084a2d8461c80a7184a1912015c01f09d200b430086d50fd2169c0158047048201bc01a866907f6308449985a5034e33a400789190386034c0498421099a013a037c3cd00cb33c4267853f001e129c1fc841a808f00ac01685a7003e13a43688c3b01a6308c62d84ce804b15142228a59004a2f7200fc02d0b46007a015c5a30059007e016859b0056007c02381b70381011e0cb801f805a01bc269801f00d61c0200fc06f09a6007c023802d0dae01941048071189e2d240058a5880cb01bc267851b003e335c0158047005a1b5c2b4856b00ca180c16c8c4f0d9a002c01c83fd00f706742f3406594fa264c0c1401f805a169c03784d3003e01ac61d401f99ae019403784cf183e07d426980510a361b5c53e802b0552011c016807b05b2313c6128b4918ea146419b84271122035408d81df003e17dc087401f90de007c42c41df90e2007c42d410f893a36ac32882e5145e043c5bb8a2510021dcc1e387d50c2e075c0a281df17161d0c181870303c704d41c6411b90ea007c42f40d590ce007c428407b85c601c6038870080df1aac015406580561aac0f9402b805a166c015802d0daa011c36b81b700f613b426384cb18b62d3405b80650a2215a408d89930b4e153c53e87ed184a224445f81e30d222b644424065805601ec01685a7036e131c5c18c3a805700b42cd8065005a011c36b802b003601bc10480d50c06286c1018033187e178c10a41ff8bee228206ac02b00ca1b5c06a84cf09a629f428d805111221b5c2c788050dea00b44c986d7008e1b5454281ff013e2d7210ac6d3023e05ce2d28a5881ab264c03780650daa1b5c06a85111ad6109c369864914fa05cc44a8897111a226c24e8c2f061d05ce46088c50d2624a43ea8cae81ab0194016806f040600cc36b802b099205cc32082610b4e0352101c6d7005a011c10182098cd2330a101c0390cd62ff412186a703f7179c2d283fc80df1b5c01685690ad6046c03286d5008e264c03784cf14fa146c0c1c8910b1e22fc4008805141a1bd441e82551372219c5db887a80df00b401585690ad6046c2d380650daa01bc3f7800f0b4a00b2037c02d0ad215ac2d3854f030630ec005803907fa00b433580470dae1a9c19786410bce08f411b821d183e1354028889114fa309454288c113b6176c6b1833110990196016859b0056019401685690ad6046c2d3806f0fde30ea037c047095215ac2b486d703f6034c01c804f19a20dd4037820d066907ee380802c83e7133c3688c228237180c3668039033a179c2d2848680cb00ac032802d0b4e011c0f9402b8daa011c01686d709da00ac50d8a170ad6007408d8b7483e730ec00580d31ae2024c48984c9009d019601586d5005a286c3578065013f1fbc380406589a60144267851b13261b5c53e8047005a1734612809f03c62a1442a801f84ca0c5400f402b8daa011c01685cd0dae13b40858a1b0d5e) (q (ReplayFast.packedGroup 6 0x21fc46088c511422e2c2fb86ad001e153c64242598eb22834450849d137219fc2fb84a282e7169c0b94213808e032c2738201803e1b6a024c603059e01220f2c3991032212c15c88648307213c1a288608197011c045801f16c6286c16e86db04c6335c29c8d56811713b41708a1a808f005c02382e10fce022c02380170c06007c0658aa30db5032e02382e1002e032c2788a1a8197007c06581828117005c02383d3008e005c36c801f0196060c380808b0591060e648835303ca21f2024c309133608440c24047808e29f4024801f01962154457882300be22440c1887e808f1b6410082dd070e002402480170c06007c0658047033e0b240e68b1f030a2f8412c420185ba012400b801f01961b641cd8a4b008f011c43f830d10a9012600b870105b2005c5b1801f019601242c585910db2301c2894049803e231c00b82010012084c59380491882007c065886b10fe0bb4236c80b08ab252c53e83831b2d0bb61a786a108a9084e00f80170db6032c1818395188a011e53e83830702084c46b888b049221dc176804684270e0c43588c510fe14a432686f684030b6400b8b630c06007c013817718f6080410986db03aa13bc00d43539142230445f87fb1189079644f8353116a17dc0f24455949e2312229c2cf1435079645d86bd10d207944fb40c98192003a228c01f118d07ce2fe82550c4a07cc214444f8d461734427883110c22c641a28b9c84ef17f41e4827680f7099415b86a100f5111647981af0ffd09de3198276887f1dcc5aa443d859a20ba21ac9e91595106e20d885a87331fdc1cc884e884720ac46688d318a2217220fc83f095a20ea0e9c24710fe22fc4118855112221ac0e98980883b18942fc89c70fb61f4c49487d912821b244a584f9145d106e42886df10a5105e3a481490bb105fe379835a80cb0194446409d8b4205fa04dc6850771019e04d809d0076019a20ac6c10d65104e27786da882317ac32a846d0cf50df601a837c87831b841e086fc87fb088444843f988c6134a03ac07502061342058c4ed05b601dc058436b91b21a641b543f1914e044c454436b91520dac46c43ef85fe0be408f838486b712741ad43ed8aa618b21ecc049189d01fe18a807e82031e7c6598101115d0f5e1638b6d0066048c0d48256879b1684145859b16da089e024822680ab1a5425684df1582130c1e2805d00aa2402141c0510506198426243b78a3e1b0452e437b91ba23442a988ca86f32a3443540c5818a145a101c01f1179034e535882310aa20f45078ad11775023e1bc85e9011e034c36b819f04060b3c50d8109054a029400d40d38b36034a047c3790bd216942e3859b0072159c625837b011e067c2f282a313261aac61c8bd286f300dc0198a110daa046a0dbc37906f606dc01c43b18d8608c436343ab893a147c6d5439d8c0e1ebc1ef8b61084a164c595438d908e0b3c43a437d806e0e121bac9d111410db663389fb11850dae4e8879d14750d96349863314b90d6e09b84e10b0d0d4e53288b4861f192c08a41398d2e0d14155826502710bb629588ba85d30b5412b894903460542171c2cf15010b4e216865f0c25000e001803d0a0e03ac23a8432837f09542f8849d002604dc2c387b70f721cec3c58a0d037e102c2e88ab0853700b466b427d88c6152a13bc6b311d22bc2131c4e7097908ee11d880284c3008c2a5425b93d608e20a8c7ed0092054212cc90b0a26145c24181788493231c00f8244848f2c442ee8862848b315c457424391420f2462c423b8f7608e641188bf13aa224211ac523111d087e18386b883f708345e882fa83db1a6c13e41d3959e2d420dcc4ed0ac506be0b385f90c66113a0cec3ef07e223b209cc315027105e6092811a82e7074c0e8825d0309046e2b7801f0ae5040662b8a67098903ee0ce825b03a502d63e08a0902c218bc4a58a2f13662eac13b831d0e921bfc4ab853680f301e416d84ed01f602d2073c2b1031606e44e940cf862a095454c838a80f70c5434b8345141e039c402874f0eae1bd413d81af12c9007e36a801e809f11e462187ff108e210c41c87c30dbd009633381ec803f007c00b85a3003e005c2cd8024808f09b45f54025803e01ec0128035002e05cc0678700804b087c00f8069002e009403d86d706fa011c3008039036e2f5423d839c808f007c00b802500f6169423d8069043e1b5c1be86cf066e046c2d3804717c2306401c848d001e10d4286854d02022c9c027808b13cd011e320801f00d2144c2888c7f0072003c21a80c90052011c6a2832f02f1011e00f8069002e180c023417984c205e208dc01f00d221fc00b802500f6169410f86d706fa0ff408d848118fe2f8c288854500122f8460c8b2703f6007c00b85e5054907ee15482cf03f5087e00f8017004a01ec4c686d2843b0abc1fb421581a22962107c5a70fd9011e369837b0406011c47c4203833e313209dc9cb10e1019609b881e805722cc47788d0804b007c00b85a3006e007c00b866b00f62ff4121803300d216942cd8a7d04720de41b58337004a296405b8c7f005618042f385a710fe224463580650c02080c6368c530d22201440c884b0dea2d0c09d82a90fd9080e2b08c530d22212a032c215110500ae0198c7f006e19ac5fe859b06f20dac2d3802b00ca080c00e86a90b2a1fb4457820f1189) (ReplayFast.packedGroup 6 0x149c292817f13660c5c37486fd0e2e23ac096827b0eea1ddc0338bb084f704b43018841057a09ec1c8886f066e178412b40678f861c742d9840900cd05fe00982bd0d261ffc40087c30e3a283450485b302fe28b20ffc013057a09540408a2f078e0f243ff8801100a1f0c38e8a0d0dea2824516813302ff059420486e90dfa1c5c475812d00cd03ee00e80fb107e20e442188370a3e2e9c1b2883b100601e43dd835b102903ee53e8275003a03ec533851f0a6214bc29580791126228c4658825093a129c15e8137002613843ee87e50f861c7437a89ad0e2a019a07dc01d0b9a03ec44b8893111a07fc1b2849d111e1ffc40180790f161eec40e8ae90576155449e40fb84aa03ec28782bd02fe228c45383650ffe200440287c3141a1bd45048a2d18621ea4099815b02ca0c0c55389bd06860f72287c829104a207c1b2849d0c86129a07dc255003a0b6c03c849b0ffe20043e1879f141a28b44dc86bd1146229c504815b19663674560407985b613b403c80fa837f13840df44cf897e12be2de84d2890b23143008d86889f01c46a2441f8c4e2b921f1c051060630121dcc3b919a2144c58985168773034448a42af8c9a24a20f0cb4903f505f6145817d03c20a2204ec3df0c0e13a4212842108fa027214fc06910fd07de42e88310d7e17cc22741ab8b9a0c541c48275070623142548a691076121414f81ab0bd607da14fc7ff10021f54506879f0ff20e0c31384a9152e20fc20f842d085e0abc42486d510820a7c521881516f609943518bea855f250434f83470e0a133c135826911d907be64f838317e619d41878485046a0abc12a83e30a4621a40f788b9068a26dc31384f907710f8e43688cf1a4a1f1c56d430f87c62194419887310ea24345bf830e87c7143c1f183450dd632fc257450f8cea31844c3880d0c4e1f2c46f8461108d1436079811c889f2174227884a837723146c381ba8a17361c46244a98c4e12a223cc6930c6611e2283cc55018d13ae421889719322edc509867c80ab148c02a44e580d2214c564885681c3309443f88c110aa18cc0708bb50ffe20f43e185f913b9138e4538839111a139442840a18142335a08ec4e3023a0022271c04d023a002a267c55d06921b1a265c315159511c616887e6889b11c43498bb9072623ac18b86fd089a16ca13dc343025a0e4210bc2c70fd2022c276827b0f1e007410b807913e600a41d0840e89930b1c0d182a11276048c04844a78bfa28b2230c5f313a502761ef8461094e172c013809c8983362425fc5a109d512ee27686ae868f196c1a386c4880f16942d38d12880b101420384c28617091418541d38d7e074a07cc60f01f104061c1810089571a742ab42598d2e096209cc6a102710d666468358883b1a843b641ff8d3207fa090c64d0839033e15b80ce821f048408740438d2e010a254c5f3120d128e350868e89370e0c5bc44998d462442245c6991475122634a8b868663033429e40d78bd618da063c6970661003e063800e80d701ac007404b8096003a005c00b01ad002600480d6812300240484487870622dc43e84c10ea506fe15e81be890b20fc291883a846b08d44494025806e00cc08d802489032cfc4dc447f978a228223dc51f06b511d63618d27199d060e0c1884a87db230c2f9883c87bb20cc5628866873f09541cdc64313710e664dd89c711190e1e19c8734869f21ac461887f107a1ca4448430b870622f445789a114b90bb6435834511210b2641d8ac9107d0abe62f88b6854b17cc41f429f8a56268a14dc01f050b0f4c36d41b9854a055c5b640b19646283a04ac07705b6007403c8095149a0f843b2898b0515025605882db09da27cc08b81b9012909ee03b829e84bb147c1f6425992d609ea113c315141e25a43eb41ff8a3a0f242fd87a083ef309453e86b3100228340fb8b4f0f8907de6128a7d0d661ffc3e181ab0b6a059c42388450c961fc207ec77d0efe1cf438386dd004207dc2aa84b50a4100b600b86af0bd2007c14d87af005a07fc267851b01fa238c47088ad11ae2184313849d1432096207ec0170d5e00b4269801f05361b6c3d78a8103fe03f463b822712c503f600b802d099e146c2f480fd11a623545d788590c4e289c3e440fd802e00b426788c50cea146c07e85e915aa217431382598d2e36aa07ec5e904261f2c3ee80fc842719d44ca41ff802e1abc01684cf183e007c0ff86db065635fa0ffc01705360666065860c82e7307c26784d118b60f7447240fb80ee253203fc30b00fe1292065c01f198e02d6023801f0c06022c06584e909ce006c05a82d914fa1b6c0b981d502b605dc60f814f06060a1426a83bd01f623040c2c5b70d262cca0b9c39f029f287438040ed93360e6c62240b5808e022c06584e90036180c10982dd02e6067c3018047019613a4045801b04260b740b98199071206b400f80b503aa056c0c281f5118e007c53e8c2509d203b407dc1ff118103b627488a107022314460864d14121efc37887c112821f4440087db0d8a25fc65586b31a4a18a411480ed0dc502d602380cb0c0613a4045801b04260b740b98199030e03ec125825d073e07c400f88c7184a215405a886b055e2cc205ac01f070229f427384e9097209640a788d5114a23442fb80b51a61096660f801f070229f4274886b003e099412c8293069e))) (q (q (ReplayFast.packedGroup 6 0x7be2d480c482b329f435940c581a2031465d801f041a0d840ac81e703de0c9c1b88123118e16ac675805110d607a61f78890818b05640938125184603145a6415981a200d410a81270602056419840c581a20bec106843b03d20314014444d8b3a316a220c65716a502e63c3878301ae058401080b90dc110e632987b315d110563a2894b0706299c50386b30d6e1414281863b0c72037c1d6847315ad0c4e09681aa83c70c4c0f1408181022362203c3450ca62e7441e43ef827221521f6c18b19621b0a161c51b00f5020629184ad0c66105435987f912821c944e180810a090a7e1618c41080e0a220f7c033006a07bc1f742358592202c4a583d5053e104c11a88f307d9104e29686b287fb0d9446043fb8d2614cc559427d82f60a1a03ac2e100ee1d945b9810b09a601d413e43ed916a148c465437b8286231c1f2894b0daa0dea1f2c01f0286231a1eac14308a222f40a188c70daa22044a589fc87a70b745404143929634241cf8c73061a1a5c4a5814286f7299c4fe436787aa16c4269430b892a15442bf42b387e611cc23b85028417134c2d483e4818b040c07f80c5088233aa046c1a50119082603584d2827f0824463813f02a3168c585413f841206ac2b081510c020acc1c088c7027e0b24105889085930bb4362420b9016203c4a58a0d118218cc52482c8827f231c393838100d221fc123813f1016204c4a586f5112211e4183820a82a31b640a840818c661acc3fc89410d861b1c1d88659021a23ac3b0808108920f0c21942e999ce0dec2a98113119905460a88601041306ac66341518356331c2d188c7161606ac16a8cc707a60064185806910fe0fb42a78455101623d443584c905d233240a88367072a305c49d83fb050e2e841048be10a290fb64638cc7161611b446386c30d920e0419b82e88617231c0d58cc707a631a453e8b0b070609145578a67115e1acc3ff87f90f3e250426286c300a20e042648b648357231c071859d0386166c36c8aaf14ce0e0c52f880b129615da071c0e30b3a0c2c0348855112206ac187c59b11850c2e463887f11220cfc42a883d0a0e2312071c0e30c0e0e0c46382b30e4e1674585830b00d221fc1238381148e202c409894b0dea22441838a6907160954423430b8c0e0acc1c088c70b3a2c2c1c188af05da1b14405894b117a148c2bb42b3882625c2071c59d01c506ce1b281b30ffd05f603b817c854b2b2c1f18ac084bb0144602422b80d613420f7c97505f1038e11584b90706038c463805d178a09740f7890d10da2194034887f0702088212ec4b907a61b6400b8a6711922ab415941ef918e1a8411584b90706038c02e8bc517ee07bc2b083ed0c4e097403483fd10fd097644983dd10a907be00b81ef054a2332115c22b04ba1b64463805d178a13cc185839d0f5e0b8418783ed90ea226c375885f108e1a8421c430f8f5e0b8427986d9178a21ac463805d061e22441eec6a1068a031c4c286c4861f0e74463859b03ed0c2e02e8bc5070621a445c888f0d42189c1a282210d8a21fc405894b11e21c3c272425d825a22ca115c8c700ba2f142ba812d04560e0c43488b11172189c12e42b389720e0c5e28c8d0537329c31840e389720e0c463870f0a460a6c5e28c8d09e62464071830e8537231c5e284f307a6246403dc85510d620f403d889084570a6c00b42118f9607ce1f68994825b04b407186da81fb03f411541a785b22a02096c7af0db60b5416e8019013902562b0809480bb2c2c5208b0b118e007c45e88bf118a0844285802b0c4e147c36b889100ba21ac23881b701a6208c41e82c712e21fa426c849b0616201402886f5180a0c0c56e405d917e2c2c463801f117a147c46286270422142c015889100ba20f40f9887f048204b461085a70b4a00e41bb8330825b0a442d381a680bb2c2c108850b15fe224445f88c7003e22f428f88c50c4e208c09b82b3025a19cc457849b18d21ffc401880506161f0c3dd86f500ba166c2c38239118219e433b8555089904b645f801f117a147c42a817f100620143dd86f5025906de0db8118848300dc019811b04810d6e45088af049328a4460421184f600ac2858509003e092445e88a1117e29ac448821110aa1214411835b0f6a252c1b2839e84232284535869704220f72242ca6b11420b6c25d83dd996622bc514839f8b362302124c27b0a16142400f8b0b0d0e0924108c8c5114222fc5358891093a189c5038801100628343dd84a706b620f40458822814b114c0cf821109ea02944e0439b8c4e2972184c2d109750846184819f059e266c150821115ed0b7e16f84ba84f72c2c0ffc6d7118d07ce5db8ad1043d05fe50780c7153904b615c8649062a04dc6248393066e19e4369854f0b0503ee1a4812d189100ae0158b0b08a100ae462802b0dae193446340678792137c261402b805623143268a408057142c2ff8a7d0c0612142f4802b11b622ac42388cf113623541cf83648057142c2ff8a7d0c0612142f4802b00ce21044688895088a2162033c83d00ce03ec271851f119607cc42b40fb8a3e224a033c067112e22344d3884e80cf309412a84e30736281a015c50b0bfe29f42428603003a17a4327865101f6210445288d1112a019c413807914ce00ac04040678c06210412a85ff11a21a4c46482750bd20af400981ff0a46) (ReplayFast.packedGroup 6 0x8a418c838e8003002c46181ad040222f455788910d26000442a86330bd623cc18a87ff10021fe45af87c30f9628343af8a2b0cde11bc0b088bf0aaa1c2c475878512ae03fc01886a316dd00c601887431186153c43581110bae17643248d870d1a030c05440ff874e1b841f9826b0756173c38240018016230c10088bd0002056c079c1b3117d00160028c0481130c0c1838c0510fe00161b989610a1a254a000c2750016230c34985af035a080445e8aaf1122153c45f8a6b0aaa154410186330bd606cc3ff88010ff21f0c3e58a0d0ebe1c94220870b0e5e1e14000886b137a0b1418180ff011205ac0028147174a051405486490756175c09e82b2815324cc369887f066e0baa044c1f5172635941994001840222f445f85510aaa2abc319800b118622442f585af0406200450684410e161cbc38d88050dea1ffc3e587570f8606cc0d6854f01521924369833700020c5c0fe86830afa0e3a000c6a302d609bc0c780010532022414940a98d4617545c9818e8017166c4608693040222f407984fd09f2180c084894505b2153c55780a510d6168c462805d112216bc3158a2f049a1ffc43f879f0482002c143828b16720a0c0ea80a9003605de33988ae8017080455785a3118a18ac45e805d01e613e451788010faa18540eb88030f761ffc3e188910a9e029443585af049a21fc32084270c0604244a284d905b2056c0b881770b760ef40058b67144a22843398aff0a8e06dc2478468836f22fc50a882280172e14005828881e704242a78201155e029443585a3118a017445e8891036e05c40bb817b14fa093443f80f904820c0c53f8b27170a002e17c80f300960ddc00541b782120b642d188c500ba166c53e89b101f104261008aaf0b46224445e885502fe1ffc3a786970a9e0294435826505562e5c5e188050dea20043ea8315118a189c02e86030c260f9c45f842d085610bc0fc81450aaa240c4578193104604dc5318b3f0725029630182cf1422114c0db8109003613b405242b5826e208a14bc59b01690a062d082618b3e3284613409b810a026a126c30711821a4c34884ff01f1087e606821e846f0d3441e4233873226ec41c42039182331c1b2820281fb192c54b86150c6a03f433e42318f4e046a0ecc2bd13ae08cc09981d9062e1bf411884fa8467329435a421b8d2618cc12a8ad2840b0f8c35b41d18b4e01220cec5a706e1064e17084ba82df2b0c4038350829716840bd81a7006e006c05482d68293038c04ec60709d2027201bc17b0c120b640e881d5046e166c59c89bd057d00ce01b80330235049e0a4814b0465044638582810325031653e80c50d2613aa042c085124503163498870810b021443585a1018a0b1c1f540c58706031426083ea818b167c2248b6d1a2603142e1828b07d503160ce83830892044427388bf089203141c1819d022216745b68d1309aa146c1f5821b183e109c1ff8b1f079a3014081802908be05bc4508127118505be36b826118360a84180823d179d049e1c184e70d0a231c5578439104504461c186af0b7a2db426783d9095d039e303809c818b021422480c51245034666083d717fd031634b838309d21eac0f78607109630e404ec3df0842109423e8400810b0fac49181ef12460214148819d0892006c258883c810b115449180d100ba03144e987cb0fba039c0ce81ad00321124042881d105a1b6404e8564810b034402e89d30f961f743a887cf0eb6062c3448685056a126414b8111024e226c3138d250cf6093423587070e5a1e540424127994e034402e89d30f9e1d6c34482b50932062c342829702221f2c3ee8751035a19ec33e846b049a1c1c3968795010a1b6404e8d0a810b11ac22380d113a61a5c2d787c90fa606b430a8127010a127c2ba809d1141049e0a2816e818b0174073819d035a006422480d1070612e444c88df105611b434986270db2027446988a9093a004c27089bb0fba1e2c205840d024e0eb4062877d0f020aea073c19d035a006422480d10d0a115402e847301ce237c4158627138e1f643f189410f7608144c488c6840b007c36a88cd013a234c23d88a881cf034422a805d033a0a44541868913a61f3c3ad849906860d044e987cb0fba0a445418255138e039c340844b040a11ac38487cb0fba1f3c37a8d25026620b204ec38303de0272239c46d14fa2be44e9446d8d26236222ac59d124509865fa86cf0da212320cec19d07060fac0bec4ed05b605f20cecc25070601dc0ce84ed123208be26884d308c62cf20dec6d5198d06761c18c2505b601dc6a141918fbe26ea0a6c18b045d021e0138260810b004c0c582b501a21a24342895b037a021c04287390e6e24dc47e8b0f13a60644308814d033906061b9818112c1114666084d08893166c49141ef83de0e0a1f7c6ab09a50f4635584d08777208c448897711410dc60248c3700350d862fc87f281a3248c1c180d102820fac2cd83318ce6085626086b083bb050416e87af0036166c0ee84b081a303441c184e904290c9e2fe88a081a3034445085fd107908be5cd89cd12c908562cd806c81a31a5c0688854838b0f7c233845f038a2cb20f7c4e901a106463448685045e06442ea412788e611ac20540d187060f7c25f84d2818b11241e8400d83de031400680d1006608540938bce842b034406283bb0a31)) (q (ReplayFast.packedGroup 6 0x37400a88bf118e037c0a886c281bf12e4295868b0b360d6a06ec015118e12e406e813f06da12e400b8021117e14ac34a880d101604044a5820481bb12e400b8245118e319c01082c704ea005445f8cc705c613640854021897203940108081838622f2010c0e50b3622fc29588c70d2a0374405894b0d66154c25687450a06112c35b82070a0a037c40887bb01ca16bc04083a900421dfc4e883ce8103327c06e880d0f961e7c40588bf118e154c25684f701ca020425c852b0d2a130c26c84db17da340c43388a9107201b43298415127d037645f88c70aa6039406e88c7193e16741fa40dd8b360392060c03d01ba0302072c081117e231c295869501d2044445e84ad0aa603bc64f814510ce21c4439813d09b62dac2f6879b0f3e03940d8863d0c7e250439286fd0d8e0ec4282810d11d5051645f88c70aa612b41c4852b0d2a0514406880b12961d1435986b70a06141422580df040e1c0c3b4870d0946099418f4145918e22fc2a986c30a5605120a6c5050d6e02dc18182fa828b154c329836a827b219c2458870822f01744f78158822312e4034887f027a045c04088bf02222e9c43341118222231a08bc13d022e22fa09ec081117e14ac453813d10221eec00a89d0827b231c43884b900d221fc088c015151903a604088a1118222fc2958081027a22f408887ff0f3e136c4e288bf118e12e4040813d117a01a412380e900621b1a09ec0e9118e14ac2a983e9027a122c3cf87ff06c904f64338b9b111903a6295880b1296044407488bc82231a5425c80691aed03a629588c710221eec2a980e913a2229a074c52b101a1e7c24588a08103044445f80e9118e12e400b88bd0aa6327c2958695035604fc4908cdf04ca04f404b8d07055a0204329818b029a336429d86c3083a18ec31c831d10220d541ab8ab7154e0652040c695010104f64908265095a327c29584ab0879044608880ef918e00541c080ee822303a425c81aa81d304f41c088bf118e12e40888069117a154c07480ef8b4622fc29580ee827b231c0748c72822321fc08888c709720dec405801506f1044607484b9118e22fc088806910fe005443588c1151a045e319858482232bfc07488bf118e12e445e85530db60e0408886c7066e04f408b8854827b231c2a9837910fd045e47b8321182e0cb2088c80b12960ff2074c8bf002a166c074410b8a561a542ce863107ea15ec5fd40e98702231c29586950b3a0a6a001c4ad0d2a251c4a58745078a130c35b8a07077e03a437f86fb0dca1e34001405583121d4402a410990be106c4b686c481ff168c02e40ed802e168c023404985ba180c076804881f313a43d640f182ae06840d440c98db20f4c18940578d4617ac3e487db0ba61dac2088ab4805f00cc3694015802a015c0648aaf0b3600ba02bc03100ae07fa00ac0150062032455788c700ae0b5425f832d05160cac2e18c8880af030c02b40c98dae00c200ac031002a1b5c55740158062005416e80c3019618243d781410036029c2a78cef19760f6c1f080290b42032200ac01f118e030c078883d10aa007c00a887f01f221ac15682650062030c02d88c7118a153c461865d0316107419b80ff0502230207fcc2f0bde1d2a07cc01f118e00c42a782cb06ba30a40ab80f9035208f418082f919420c8c60f8c8481f3030c078c59b00af015c460405b95120e042d382cb06ba258c0d285a519fa016a00ac83d118e215434b80c3118a00c41ea80150fb62a241c088bf05961fa420f88a0818700c436b80a9918e167446085a302e9015e08988c30c661afc55786930062153c46280b5107a015c43f80690152215421487bf0de21f4440082af18f21aca054c2d5013d015e08988c30d7e2abc05a883d0bf2231402e86330d2600c4172805719a60b5405483af04961f6c405846f0df2125c5278b45066e1d8412b8953034636cc061813f06a61af202bc11311861afc55780b5107a17e402e88c50c6600c41c088bf059603842ac83af00ae1f6c4578ae50fd22282061c3a508de00c416a86bf155e13dc08587e917fe228408b8629074610c418180f8815300c416a88c500ba03c433e4031806216741008aaf1122000441e82550a9e230434984450c6617e442a80a90d6620044028a0d0dea292451686490da60cdc45f857d071e0e440448da08153080453540318402000441e88bd112201744628627006223043498a490fb6252c3e98b990d6500c61008a6b118a189c4488001107a095402e8031010a1a5c30988550fa607bc3ed83271a4900c646286271122000441e825504022abc02e88bd140e20044028a0d0dea19fc69288bf0aaa15f4193803110aa1c3c41182bd15ba04cc18b8089154e2ee4435403184aa0adc2bc400b81ea0472000c001118216740188201117a22fc2a8855514d6002c00088c10152230c448805d118a189c52e87ff10021e7c3a78a0d0faa290c54b88a1085613f457f882301fe21540bd80c281ff04dc15c857904f22cfa061c60905b219cc13e88af05060a2a054c60907061a5c0c9833110a900c600088c10b3a231431382010016000446086090b3a231402e88bd117e15442aa8a6b11862244018817f0d66126c42a81ef03260852018c1ad1002201450687d50dea2a5c30a8145148610ac0fc88a102da2bfc396873110461c1c3818137049e) (ReplayFast.packedGroup 6 0x1a5402c803d13a20c5c3db87b50f96040420a84170005016600388a0808b12e40038cb3008a008436b801f117a12b445f852b02960d6a003c04500421b5c00a802b000a007c45e84ad117e14ac34a84b9000e0174031870f18d201642628051011212c4295806104221eda044c01916c2303a031c05d000a00ac00a88bf0a561a540ac87ff0f96018c279891903e5018e295869502b2200c3dd8060800f1674010801f0056001445e88bf10d6230c00388c080c312e4634823880b312e46348015117e14ac4a3879f0f6a1ffc44885810912362a02bc815070e20da003c6a3095a14ac34a8365174e18cc2f581b30ffe20044a58beb16ee051c3e58a0d044609c41e183cb000e1b8420880570f2623ac325855508660eda022c855000a21ac132802b18ca008400f88bd095a22fc2958695008a02c4448402b8b3600842d1802b097231a400a88bf0a561a5436b823b02b1011636b80208057008436b802b0ac22bfc020c5a300ba166c3f8402b8042007c45e84ad117e14ac2cd84b919660d6a002c02100821b44015800500420b440228bc10546068c2d28cfc808b001401584710b46008436b8015117e14ac34a8d2b01be200a020c02b000a0b4401080410cd22fd40464041804201041b489330056001445f852b0d2a02946ae8801141a168c2cd808f08e2017453e823280831b4c01040058056008400f88bd117e14ac34a86d700822b2c1818045000a168c6954045917e008401586d70082007c45e8acb06ca166c651404190061eec25c80210dae31a400a88bf0a5608e201ec52b086a2742015c02b117e00f4460804109e62e9c45040418082008401584d9002a22fc29586950dae224415a89ec808300840228855062a0102022c01f0112010636b8890807b008401584d9002a007c45e84ad117e14ac25c85af007a0c0c02084f5012e018c4e887b70f6a04043a280510a0a301405b885512c20c3443f4041917e008400f88bd002a00ac26c85af007a12b4295840300c61b5c44880890fea215201ec4ad0a561a5456589ed0ffe1fe4401879f0e4a1eec26284c30a06141418580d513a200f41d48105079e2aec3be871f0f1a1c1c06084330ca2076c1f3402b802a008400f88bd117e14ac36b80611596200c3dd89d10056018c04b84dd047100ae45f852b0042007c45e806115961ffc3e180450d1a1a5446086330056215402080db04b101060158061008a230402080210dae0cbc1b9801f117a005425688bf0a562b2c3fc87250a0a02dc106833501b221543ff87c301ae0f2c34682910d7e12e40b480590df604043528b810ef500ae01086d7003e22f40308acb118218cc4008a0d0ffe1f0c34a84b9058e25c42f485b502b60a2c02881011702230c448883d022a366c0154041917e14ac00a8021003e22f40308acb0c6612b43fc87250a0a02dc3ff87c30d2a258443f8521017e010442a8971137a17a450040418a561a5431980d7044a010406dc5b505521d0206bc6330d2a28ac461406180421b5c00a801f117a22fc295830300c202e41a58ca312c202dc07587250ff20d9205cc303003e22f404489bd02b60392030c30300421b5c00a801f117a12b445f852b0d2a02e43da806113a21e6c3928505016e258443f834b060e0b1c3d5888c81730c0c00f88bd12961d1428280b712c21674695406186060054010801f117a12b445f852b0d2a27440308967062a20745e2888c80c3018c26e89d7098a09744274045808a008400f88bd1596200c3dd88bf002a14ac4e887ff0f3e018442a896700c711fc41140618042007c45e88bf0a56005456588030f76274416387ab11410116010801f117a005425688bf0a561b5c56587f90e4a141434a8705008a018428187ff0f860a4425c8855058e25c42f480631966230c4608b8101e618cc5158b15107a05940af83a9157a09ca031c4ad0a562b2c3fc87250a0a011428188030f761ffc3cf88010d2a27b426284c30616035406d810500a20ea4145815b01ca018c59f87130e3e1e3438386dd018210cc328833b024d0186010801f117a005425688bf0dae09d4496887f06e60374256852b15961fe439285050a061ffc3e587c30d2a0a840c3806109b6230c46089910bb22c540d983ad01720aca030c4ad0a561a5456589ed0ffe1fe440187c30f3e1f2c39287bb09862bec03085030a0a0c2c06a83a9118623044c8810501ae063206ec2d1059e0372072c8970366226206ec021003e22f445f80dd112e2264427883702ce06ca06ec021003e22f425688bf0a561a5406e87ff1002200c402879f141a1eec37a842301ca0c544df8131035e2052072c52b0d2a205c418885b09ba04dc2f982550c660fec2c381d90cf903762968a5c80c712b43ff87f910061e7c39287bb098a14144eb8b59007a018a02dc2690dc1008645f84b90a561a5400a805b002e22f41228021198e039440580dd12961d140a640e5802a016c66388c70b3a297a010c05b198e231c02d83370582008463880dc81bf1eec1ba40dd9016252c06e88bf0a561a542ce837e80b71b6c45f852b118e008400a80dd01be1a542d1859b022e016c07040df918e067c36d8999164221fc19b859b1012168c3fc805d12821b2206ec02101ba037c36d8c45072a0a7a06fc0dd117e14ac34a80df1016252c35985a3194d037e25c813f1966)))) (q (q (q (ReplayFast.packedGroup 6 0x343c0928932801705540058a60816713b4115408f81160672040c36111b217cc4214063811e0b2c00380b70f5e018c0408c290b3a02fc0368187118e005405940bf8f5e231c0a088231512005445f88c314d610e445040b780c6331a052c94b0e8a0292058c80b12961d1445f80a58a3e297434380850a050236270882280c7166c04088bd000e0234031808f16420b2c3f485a304f6027645f8993184a231c52e87ff10021f0c50683ab1a16333442884291071025e52e86b510b20c5444a408f81021b6a031c08100c61b6a040c081073e1b6401e8cc710aa001c27382e3058e2e8c4b8408d8b4629f2040c8c7000e139c089808108a6230a040c8c70226230c2d780070db2113c015406989b208e201fc89511a2216446a855b108100ee01f803a80cf124c32a867a8017002c180406386ba2524194811d11ed018600c809c80bf2a5c169842f01f9016e00a858080b3078426884d308c6152c07b8916809f139c17186d50f5e30e40a4403d912206f418a86d5118e001c2738697007a06b40a082e31502327c2ce8b0b009e01641ee887280b31a5c36a88c7062a001c01e81ad0282139c1718a81193e013c585827503ca189c06383dd04421ffc40087f9100a206443f874f0faa250437a825101f6011c54b8359068e22f4217842d09fa13e4475805b17d5013e1c686eb105a1bbc630403d807a167441e84a9118900f601e80070daa231c273884504aa013c28d859d141e2c2c46f88010c4e283456f867f0bd201b43a0848f07be30e4212404f8daa231c003859d009d01561ea843e809f211458588df0c4e2b7c595806c807b00f4461404789ce14e466b844d16521684650403d8daa231c00384e704ea0b0c4638021106612a42ce8874804304e402884d0800f22bc001c4b9008e000c02785a3002e018a001c003008e13c401082db0d5e1b64003859b011a2e8c01e404f80061b544638b0b0042011c16d84b914fa230402780170196169c2d28bf9041d013e001804709e2008416d86af0bd2001c34a88bd0a46019c6d58b7708122282023c0551182000c003806100be22f425c806910fe168c02a80cb008e1b544638b0b14fa1a5402c80810f8616cc1e4804f1119020634a87ff1b5d017e02a80610b4629f4003800309722b243ff8801100a1e7c50686f50102136450186d900bd020602a88c109ee001c033404780c2168c02a8021000e12e42f48993128a011c26c88bd00ce2302030c0030daa331c02ac0030b36015436c803c80ab12e42cd8017117a01543ff8acb060602043e4800700c1015625c8003000e0084046859b002e22f436a88c70f3e1f2c0408303159620045068054811b1b640a5405580da2a2402a883c8103167c2d0859b00421d7404082c70372344c60240818b36001c03680030daa231c2ce821280ab230c45088230ca60152033c5230d2a019c3198ac880cf1ffc3cf824280bf148c256800700ce223402f8a2880cf001c01080030daa231c256852300ce2d8c4c985750102207c41c863304aa0af45248a2d0266196c32c808d0796127c3ca87970e0e1bf41a48252811b148c5bb40678d2a0b3403383f081030f24291831080f72244460886b107a0c1c158821a80c7000c278802105b61abc2f48007117a148c46088a107922dda01dc03b052900f60108007029601b401e406194b600844a3894b054900f601080070296000c36a803d118d017e40e84df111900f664f88911186101c4354021807a000c36a88c70972008402f806901c1017e01e80070042264c001805f114e18cc36c84e280bf22f4291802100c200f400386950972017c50184df102e09dc40a405f917a148c256803d0491008600380610036008401e80030daa231c25c80ed03a222f416683f119be148c02f84df15821e7c3ff8a0f0db2322a030c021007a000c36a88c709e201842298c7280c3000c36c803d0055008600186d900c600f425c80030daa231c03084f1010201a445e807b00410206001803d00c6018427886d5008a01ee1708a1b198d018625c81df00c222f2031c03d00061b5446380631096060c350800700061b5446384b916160422031c03d0972000c36a88c70d2a2c2c1c08234807b018c01e88bd00f6000c36c827f00c101ee45e852300061b5446386d900f5018e42a80030daa02042ff8a890c1217a401e88bd000e231c031882305a21b6444888a10996200450687ff0f961e7c29184ad0d2a20f446180cf04aa194c19b8681054210144be40638006025c36c80628103000c36c8aa3007a2154031c8bd000e224429184ad0d2a132c3ff879f1046017c26284df114100f625c81c2800f12e401e8081000613bc36a803d019212e400381ab17022bfc030c8551046148c02f8891008621aa01ec4b900061b54277800710aa12e400186d509de001c01e8059069621fc02289191046099c02f80610572128454d406180061b544638c8b112e114c31981e5133d016636c8002808b0384463403d80061b6425c80030daa13bc0038069117a148c34a803d08261ffc3a788551232224400186d5062a331c411845306be21aa01ec0030daa12e4277800700572154460883d088a2242010c52300f5001e4ac813e800b01746be81588007008436b88910056230c003802b008a01b425c8cb3004200146328015003e22f425688bf0a56) (ReplayFast.packedGroup 6 0x2436b8381118e002c36c801500ba1b0c405894b184a02d45358158806715fc2c0849d00c900a62cd800900521b54463800b000e01741c082c91016252c273886b184a056428d84d100a207a2014c00b052e166c003808b0016002443583eb117a29f404b88010faa1ffc3a781e500ba215413288c511822244411861312560c545e18a6300a607e40b0899c801f231446088a1077618942fb81908017000c457800f0b56002c2d480cd121202a2005c00f00161872007c00b0b56168c2d4800f0b3a00a46758d3d03f600c636b8cc68053002c2d585a3001216a401480b30b3a024c09280348053002c00785ab0b4616742d4803103ce150c014803319d605e401ac6d3198d00ce01881eb005200e400585ab0066079c00782fb0a8616a469e8d1303f61b5c1d0856d025100a600585ab0062079c00782fb020600a428d83030b4616742d4800910d600d402180511a7a01ac0fd86d719be10f4132821c8087011c675400f806200242d585a313ea187c2ce85a9006607ac0f3800f00960bd40668029164e00e4498804d0a86118c22f84d309d213b4021404d8b56168c00485a9009600c40f3800f0052167417a8b27126207ac066803913ea187c01980b309a2135427384e908ba010e00d83ff091a15b436b86ab04be072c015403383d6079c0068107183e00e424185a9195900c600585ab006216a42af4031801616ac01885a900960c02018c0330062119c22c86208063002c01982fd00620c9417c403389a21354274859d0b8100c6005802902ba168c2ce80430a9600be36a80308017002c17b85ab0b52012c2ce8009023e01340198043001e3284017837d0daa152c21b84650c41010e26884d509d21702017c04d0012002c17b85a90b563284025800f023e00cc2d1859d05e621ac48f88c7193e00bc310862308ca00a410c828d0062309466f82e900fd00be22183b308b21352005c5ab0b52168c2ce804d005e002c45e83370012016436a8377110221ac03180510085018e4358ceb0106319404984ed04120ef40e78a1f1121010e42a80431121016602680090b461674017800b066e00c445e8c9f018622fc1cb851f0e7d01361b180a8808f024c27683f9016500be2d4802f064234f4196402f8b5200242d5859d1a7a33ac091802f0066011c0f382f1164d011e17f862108ca2d9a019c909151d00be30f82ff16ce116422b84d48017002400f800d005e0e14005823f05fe2d9c21d8c08805f054c399853f183e0c946a0400b801a007c19b800906fa0e1400585130b3a168c0178031807a337a017c00d0235002e00f88c7001221ac350851b0a7216746688c2506061adc3fc894100610026004801f0152002a016c59d198d002e0048007005a0b1c16582d100160784017820d183e3522017c009000e00b416582d1058e002c0f08b1f054e055c65083b507dd002e01682c7001200cc612802f05a20b2c0058007001a0dbc01c80471692098c00a83d10a3614fc0ac8b3d1006134c3dd8068808f309453e87a70a3605643ff883d1182215445085fb0e4500ce01682cb058e0024003801f118e003402385a10b36167c6508033066e0dbc58d803910aa1fe43d38b03112100ce2cf85a119422f3c0198260805f00b461c800709d200bc2cd80e6805f013401682d1033600ba026c009003e00b400382c705a213a40b98023005e2efc1318c2509a2146c0ac87f91282169c4638337151200c600a86c6805f00b416382d1000e13a4004817300460d9c61c800d0b5a3284300820d06de0a7401c8ceb0f4e13345e3402d80160024003801f005a1ebc27487e90d5e05cc013864101421b6c1ae8c29064a03c2016c007001200c4005802f0b42166c2cf81b9005a344c02684c719c5013600480070b42167c650801f09aa14fc62386da8063139c66b85710d5d00be00480150016001c00f88c7001a00bc2d385a5089e32846128031066e0dbc1ae80390f4e146c0ac87f9128220f436388911182089c42a4031834a2f3a017c00b0012001c00681b9005e0cdc15081570b5a2ffc0cc8308805f002400f800b131e23043498a89002a29f400388c7163612943df87f9060616d42d9815902b60ef428d89bd09aa028c5a483b88017002c0038c37059e002401286af09ce0d7410040258c12180c0cc400b80e60b3c0048ba9179e32842cf80ca8013018c1b98009059e01cc64182a300162f3c08e802301ea06d2005c8bd00c61b5c1b98009059e0a8c0038c83023230dc36a85a90b3a013467e8d1300620c044b0801b0ece0c0c00584d509a20ef426c86a703aa056c491825b0a3e29bc46986330bd60612005c3030a36040c2a5846309a6136411d89230d6d0026004802500c60dcc36b86d5010e002c081802f04ae254c08e8301047a06a42d18bce80170dcc18d896101ee0474153823d0352168c0f84009804a018c36b86d5010e16ac2d3800b005e258408780f7001100be08183348017018c1b982570016254a012c02f0b56001c031802f0b520dcc36b86d50166168c2ce8d9b03c2016426a84e9004a2cf40d4845b030100be03183730daa001c05b80bf005e013458f83b5014500be180820d179e071c01740bf80c6001c1b986d70daa254c15182d10d56016205bc06306e6169c05b82a7032e29843d180f5021e002205bc06306e6002c5e082d10122)) (q (ReplayFast.packedGroup 6 0x21fc1368033005e011419c813b11360d8402e85d5007e18943e484b3096a1cac3e9892912560b4c28082e705dd0116393800510fe21ac1368033005e12643ac87cd00ba02044e9403f8d461bb441b4033805e00cc00b803f006b002c53383830016000c002887f111e254440187bb004a208409b8c6900b500ce01a802f006619cc002834e806b00cc2ce8673005e366a019c035005e001401982d9058e0d3a019c02f008a00cc357859d0c1a05c4390822e8067007c45e803f09b216740058015004a147c00289231aee200c3dd8032808b36dc145403f8016001416d800700f212ec276807702fa00f400e81c9051e103c105403d80ee13b416d84bb001601e400284190eca0a2c60d84d6807304d4037403580161b6a017c0250016001443f8003005e22844578891002a00a441184e107761ed44a58479073d00c6012851f0e4e21ac002887f00ae07044a8402f8ac2000c012800b000a21fc457889110461fa42cd82a9058e1b6c491886b003e0e1c45e4029842e022c04a40278fda03445b640198d3e00645aa4025801622fa010c00b117e007c00580d2801b0954002887f060e1ea2005c00709ce001436a800b001a0094171814110d6091c0f28020804b002c00684e7000a1b54017808f1436022c435824705520086002834b0daa231c43f889110aa208c0f4814314ae0264502400d89ce1b545b181a7198d002e005883d000a21fc44886d5118e015442a400b800a21fc44883070daa231c19f800b09ce05f40068971107a208c2ff8255057a2a24461838b0033194c694400d907a001443f886b001622441838799061d002e448800b000a21fc36a88c7067e0c1c41e821b1181002e448800b107a001436a88c709ce0aa4357860d05620af443580e1042e208a005c00b0daa00343f48cc6801b1b54002800d058e091c005807b10fd003600586d5000a0112005c4e70daa231c1ce859b007a013c0fb40098dae002c2ce86d5117e224445085f1000a21fc00f88bd118229ac10189230c662ddc400869100120f1c50680bd01761954240400b91421b5445f88c5003e001443f805d0be2127436b889114d6189c10f400992460eaa002c029002a009c00280190012002c02e86d7118e297c108880c800b001c014802104ea001400c800918ca002c01884ed09d2006c44882dd0dae231c01a800d0196009405385a1183e339460f84d500c633ba018c005003222441e9803080430084014c6d9004f00144484021800a224436b800b10aa1c44010817b004e032c45e402185aa008435780090032005400586d70bd20174463807d14bd008636b8019198e1b5c014800b00320054463805d00120084435402989d206aa010cc65107a230c03683ec800b000c45780210b5e00640de88bf0016231401080290b5e00e406585eb007e22f402e84b9003200246328203124629ac00a80a50ffe20043fc83ab000a2ddc3ed87c30faa088c3928ba51726017a01fc021001630ca01cc00b004216bc53e800b00ba00a40108009046e21aa014c0191185008600c88c3000e008446386d5003e22f400c800b0012017400a88c1118a22fc31380a50f921f6c0f98a43114218242748b2b0f5e0f7c0e28a348043002443583450032319401c880b1296001c01488550d2e283c18a851b0dde2cc401040298052001c0058a7d003205f401f867300c100fe004800b005229f400c800702fa006c25888a1001221ac1a28039101a00640148007001629f446187cb00161afc01f8a19009500fe2fa883c8053000c45788c1001221ac1a280391016252c478803f005220343e5885500970064004817d097e02242588994807f002c02e403980320024632800b18c100a6004886b068a1afc00c800b005223144618a19013500a600188af1016252c35a86b30606146c4788855005213a401c8289097e230201cc01905b201b2014c8c11652168422840278016017453e80190012231c64f804719cd008e1cd89f9120900662cd8019001629f200cc59b009a00e40148007001600246128015007e13a4300804b003e05cc4638381050a169c0138023022e006447f83670a36338a025c04d002a00e4612800b0012012c36b88c7070229ac08b404b8072002c02e80290fe100fe01c8c25001601740268029132600fc00f88bd00a6228201fc029009a005400586410072309402e8009118e0e0408b86c30a36203c506803f0096027445e404b8072001c005800d0b4e016402584d5015a018e5a4823080b313b425b82de807f00fc4c9823280a70eac45f404d8b36002c02e803900521b643f8404b8b4a338a01cc007001600e4273804d009622f403884bc809b166c53e404b80721b5446380070db2139c00480290016012c4078a0d009a0e7444888c105da2314090883c809b00e436c800b00ba00a4448883d064e271a025c00910d600e436a88c70d421b64005805d059100e6003803906420b540a740478aa6029456340398db622fc005805d003e22f4014859b14fa005405287db118220f452488908053001c005808b00522d8c2cd867309b2139c53e80b5002a00e446386d7117e22f4052851f00871ed401940398016001c014859b016a22f45b184e7002a017453e800910d61a8405886c28053166c01440358016005402e86c31016252c462885514d61a5c50340298052) (ReplayFast.packedGroup 5 0x2e012800510fe003c00b830510d60ce4411801914f50006007886b000a21fc19c86a10002203416080ff1415000600e800b0002003c4358017055600340028a390eae25940c3887f125e020c010869b060a1d3c518816102d2056c19c86a103da00ec028878b004a00740058a8d03a6204c37782e10dea0cf40f189a5071608b40b18aa70256092c57f8719015e02ac0e688a10782136400885e908190086460800f10d6001443f8023151a00844064023804e0072010c00f10d6005c155800d000a28e43ab8965030e1d3c43f8305067200740058a8d03a6204c01086f515f90086304800510fe0b840a081cd0706056c518401d9122003442a800510fe003c4358305003a1ef441e401d800a21fc00cc3d50ee5003e0078006802f003442a400f801a215400586db0032003c0c985e90282008461b80250016001443f801f117a005428f889107aa1ed43ed88c10c662ddc45089b900ce0f1c24e80390b05003e00c8c37003a006400b800e803b009400e800b000a21fc00f88bd002a147c1ea8042804300644618017801a005a00cc01909da2244010801f117a009428f800d000a0d2c43f82d10046254440286f51a7e215441e802b04aa0adc1c983f70256014459d4023801a0faa010c02311220034002887f118e0cfc16088130dea2154566883c8033008c006800510fe230c42a8891107a006401088c680470034020401d8046208a00bc59b011d003e544800b118e003400a8855000a21fc44883d5157d002600488c2801b0034007803d000600bc00682db001e13cc35785e915fe00cc0028486801f001c006800b00f213b403a801c801b00cc00b8027001a009402e8031114202340074031802e003400d85a1006d009e005800080471384450401780161b6c01788c3003e22f4012851f001a2244450883d037e208a006c02f001a009c01182c70f5e005a013c02f0ce6005e00b80348047009c00681ef00661c9c4358025000a21fc01f801f117a015c0188023113500fe005812d01c5009e3938033005e001443f8d3b0375003601788c3004e22f4001800c804f002c100400d805e00cc012800b000a13dc01f8177001a13a44b885e9004e29f428f80b90d721ffc40287c30dea04c434985b50b66056c1de89bd081e28d2013c03300ba0b1c0178025000a231c2a9869f08ea20343e585d5030e24ec12b81230122009a006c033004a22e44478821116a20ec02e86251492284c006403f82ee00bc01f883710860d84019805d000a21fc0628030807f00fc042886b00660174230886b0d4600cc017800510fe1f243e787d30eb636346c28972807f21ac0c586a3000a))) (q (q (ReplayFast.packedGroup 3 0x18240ee4009800e003c004800100221b5c04786d9118e00344354011801e000400280e103fd003e2cd8008801b0054002887f151a202c1ea885480130034004801f00590026004800d003e2a2400788c7000a21fc42c801507ca202c1fa400f801a007c463800510fe003c52f885507ca202a007c5750029003600081ff001a136400588bd0a3e154c001800510fe12743d28854801b319c35f8001000a331c1e98cbc801730b400040098db20002001c0071142000c4638001000a00242cd87e905ba0b540704009800613a400080c9198d000e36b800191220074007886b0002231c00582e1000622bc04580f90011) (ReplayFast.packedGroup 2 0xb542cd80cb013d003e2d1800d9186000436c80150006003400086d9002e1a7c00780130bea001443f88bf0ca612742708010802f07fc00040118d8605bc406880f10221e2c50687bb09221d44097400f904600340d685cd000e0024001840300020b7c0be860c801b000436b85cd000e0024000883d198e)) (q (ReplayFast.packedGroup 1 0xa400d8001002a004c00a800b00ba004445e80010dae29f44638381008d00562cd800c802713240248009000e113c0064011801e003400380010012) (ReplayFast.packedGroup 0 0x78003080600240038005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835504 : (runProg 6 (evenMask 217) (s1835504,get4 s1835504 0) p1835504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h43 h60 h61 h107 h113 h120 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1835504 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),(R (R Z1798 u67 67) u107 107),(R u124 Z2681 124)⟩,⟨⟨(R Z473 u66 66),Z4081,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1295,(R u71 Z1997 71),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u70 Z677 70),(R (R Z1480 u89 89) u125 125),Z2294,Z3376⟩,⟨(R Z894 u66 66),Z1583,(R Z2458 u64 64),Z3642⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4021,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1113 7),Z1849,(R Z2750 u125 125)⟩,⟨⟨Z556,(R (R Z4103 u43 43) u107 107),Z556,Z556⟩,(R (R Z1370 u89 89) u123 123),Z2042,(R u57 Z3012 57)⟩,⟨(R u71 Z727 71),Z1508,Z2333,Z3443⟩,⟨Z935,(R u128 Z1629 128),(R u121 (R u113 Z2523 113) 121),Z3712⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4040,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),Z1895,(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R Z601 u5 5),(R (R Z4125 u43 43) u107 107),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1402,Z2126,Z3231⟩,⟨(R Z789 u72 72),Z1539,Z2362,Z3522⟩,⟨Z977,Z1699,(R u113 Z2573 113),Z3776⟩⟩,⟨⟨⟨Z440,Z4062,Z440,Z440⟩,(R (R Z1214 u72 72) u120 120),(R u70 Z1947 70),Z2823⟩,⟨⟨(R u6 Z642 6),Z4157,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1421 124),Z2241,Z3319⟩,⟨Z854,Z1563,Z2410,Z3591⟩,⟨(R Z1027 u5 5),Z1736,(R u113 Z2624 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),Z1810,(R u124 Z2688 124)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4085,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2003 71),(R u57 Z2918 57)⟩,⟨(R u7 Z695 7),Z1486,Z2304,Z3384⟩,⟨Z902,Z1587,(R u128 Z2464 128),Z3653⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4025,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),Z1858,(R u56 Z2756 56)⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,Z1375,(R (R Z2062 u72 72) u120 120),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z735,Z1513,Z2340,Z3472⟩,⟨(R Z947 u67 67),(R u1 Z1647 1),(R u121 (R u113 Z2531 113) 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4047,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u6 Z1912 6),Z2806⟩,⟨⟨Z613,Z4132,Z613,Z613⟩,Z1406,Z2156,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u1 Z806 1),Z1544,(R Z2378 u126 126),Z3559⟩,⟨Z993,Z1707,Z2583,Z3786⟩⟩,⟨⟨⟨Z450,Z4066,Z450,Z450⟩,(R u57 Z1225 57),Z1952,Z2849⟩,⟨(R u6 Z650 6),Z1433,(R u124 Z2263 124),Z3327⟩,⟨Z863,Z1567,Z2422,Z3603⟩,⟨Z1041,(R Z1744 u66 66),Z2647,Z3835⟩⟩⟩,⟨⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R u70 Z1095 70),Z1829,Z2716⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4092 u43 43) u107 107),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1322,Z2016,(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩,⟨(R u7 Z703 7),(R u62 Z1491 62),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨Z916,(R Z1612 u64 64),(R u128 Z2473 128),Z3665⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4032,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1130 7),(R Z1874 u5 5),(R u62 Z2761 62)⟩,⟨⟨Z577,Z4114,Z577,Z577⟩,Z1380,(R u57 Z2074 57),(R u62 Z3178 62)⟩,⟨Z749,(R Z1530 u126 126),(R u62 Z2345 62),Z3495⟩,⟨Z953,(R u65 Z1670 65),Z2560,Z3757⟩⟩,⟨⟨⟨Z421,Z4051,Z421,Z421⟩,(R u56 Z1176 56),(R u6 Z1923 6),(R u56 Z2810 56)⟩,⟨⟨Z622,Z4140,Z622,Z622⟩,(R u124 Z1411 124),(R (R Z2166 u105 105) u122 122),(R u128 Z3247 128)⟩,⟨(R u65 Z824 65),Z1549,Z2384,Z3568⟩,⟨Z1001,(R Z1718 u2 2),Z2613,Z3801⟩⟩,⟨⟨⟨Z457,Z4070,Z457,Z457⟩,(R u57 Z1232 57),(R u7 Z1968 7),(R Z2855 u120 120)⟩,⟨(R u70 Z661 70),Z1456,(R u124 Z2268 124),Z3335⟩,⟨Z873,Z1572,(R Z2431 u107 107),Z3614⟩,⟨(R Z1053 u69 69),Z1752,(R u56 Z2653 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4017,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),Z1841,(R u113 Z2732 113)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,Z1348,(R u56 Z2023 56),(R u57 Z2954 57)⟩,⟨(R u71 Z720 71),(R u62 Z1497 62),(R (R Z2328 u105 105) u125 125),Z3424⟩,⟨Z928,Z1621,Z2483,Z3706⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4036,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1144 71),Z1883,(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z587,Z4118,Z587,Z587⟩,Z1387,Z2117,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨(R Z760 u8 8),Z1535,Z2356,Z3509⟩,⟨Z973,(R u113 (R u65 Z1682 65) 113),(R Z2565 u49 49),Z3761⟩⟩,⟨⟨⟨Z431,Z4055,Z431,Z431⟩,Z1190,(R u70 Z1940 70),(R u56 Z2814 56)⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,(R u124 Z1416 124),Z2223,(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1555,Z2392,Z3577⟩,⟨Z1009,Z1725,(R Z2618 u49 49),Z3826⟩⟩,⟨⟨⟨Z466,Z4077,Z466,Z466⟩,Z1290,(R u7 Z1978 7),(R u56 Z2869 56)⟩,⟨(R u70 Z670 70),(R (R Z1476 u89 89) u125 125),Z2278,Z3353⟩,⟨Z884,Z1578,Z2437,Z3619⟩,⟨(R u6 Z1063 6),Z1775,(R u56 Z2660 56),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1799,(R u124 Z2682 124)⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,Z1307,(R u71 Z1999 71),(R (R u56 Z2885 56) u64 64)⟩,⟨(R u70 Z679 70),Z1481,(R Z2297 u61 61),Z3378⟩,⟨(R Z895 u66 66),Z1584,(R Z2459 u64 64),Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4022 u43 43) u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1850,Z2753⟩,⟨⟨Z557,Z4104,Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),Z2048,(R u57 Z3014 57)⟩,⟨(R u71 Z729 71),Z1509,(R u62 Z2335 62),Z3446⟩,⟨Z939,Z1634,(R u121 (R u113 Z2525 113) 121),Z3713⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4041,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R Z1900 u69 69),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R Z602 u5 5),(R (R Z4126 u43 43) u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1403,Z2138,(R (R Z3232 u61 61) u64 64)⟩,⟨(R u1 Z795 1),Z1540,Z2366,Z3524⟩,⟨Z985,Z1701,(R u113 Z2577 113),Z3778⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4063,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1215 u72 72) u120 120),(R u70 Z1949 70),Z2843⟩,⟨⟨(R u6 Z644 6),Z4161,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1422,(R (R Z2247 u43 43) u60 60),Z3320⟩,⟨Z856,Z1564,Z2411,Z3593⟩,⟨Z1034,(R Z1741 u66 66),(R u113 Z2633 113),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1824,(R u124 Z2693 124)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2004 71),(R u57 Z2921 57)⟩,⟨(R u7 Z697 7),Z1487,Z2306,Z3385⟩,⟨Z907,(R Z1609 u64 64),(R u128 Z2467 128),Z3654⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4026,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),Z1860,(R u62 Z2758 62)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,Z1376,(R (R Z2063 u72 72) u120 120),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z739,Z1518,(R u62 Z2341 62),Z3479⟩,⟨(R Z950 u67 67),(R u1 Z1649 1),(R u121 (R u113 Z2532 113) 121),Z3735⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4048,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u6 Z1915 6),(R u56 Z2807 56)⟩,⟨⟨Z616,Z4133,Z616,Z616⟩,(R u124 Z1408 124),Z2158,(R Z3236 u64 64)⟩,⟨(R u1 Z809 1),Z1545,(R Z2379 u126 126),Z3563⟩,⟨Z998,Z1710,(R Z2593 u122 122),Z3787⟩⟩,⟨⟨⟨Z451,(R (R Z4067 u43 43) u107 107),Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2850⟩,⟨(R u6 Z651 6),(R Z1450 u61 61),Z2264,Z3328⟩,⟨(R Z866 u2 2),Z1569,Z2424,Z3610⟩,⟨Z1045,(R Z1745 u66 66),(R u56 Z2648 56),Z3837⟩⟩⟩,⟨⟨⟨⟨Z161,Z3886,Z161,Z161⟩,(R u70 Z1097 70),Z1834,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4093,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1344,(R u56 Z2017 56),(R u62 (R u57 Z2951 57) 62)⟩,⟨(R u7 Z706 7),Z1493,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨(R Z919 u3 3),(R Z1613 u64 64),(R u128 Z2475 128),Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1132,(R Z1875 u5 5),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z578,Z4115,Z578,Z578⟩,Z1381,(R u57 Z2081 57),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨Z751,(R Z1531 u126 126),(R u62 Z2346 62),Z3496⟩,⟨Z956,(R u65 Z1673 65),(R Z2562 u49 49),Z3758⟩⟩,⟨⟨⟨Z424,Z4052,Z424,Z424⟩,(R u56 Z1178 56),(R u6 Z1925 6),(R u56 Z2811 56)⟩,⟨⟨Z625,Z4141,Z625,Z625⟩,Z1412,(R (R Z2167 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1550,Z2385,Z3572⟩,⟨Z1002,Z1720,(R Z2615 u49 49),Z3803⟩⟩,⟨⟨⟨Z459,Z4071,Z459,Z459⟩,Z1237,(R u7 Z1971 7),(R Z2856 u120 120)⟩,⟨(R u70 Z664 70),Z1457,(R u124 Z2269 124),Z3337⟩,⟨Z876,Z1573,(R Z2433 u107 107),Z3615⟩,⟨(R Z1056 u69 69),(R (R Z1768 u3 3) u43 43),(R u56 Z2654 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4018,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),Z1846,(R u113 Z2738 113)⟩,⟨⟨Z552,Z4097,Z552,Z552⟩,Z1353,(R u56 Z2025 56),(R u57 Z2955 57)⟩,⟨(R u71 Z721 71),(R u62 Z1499 62),Z2329,Z3425⟩,⟨Z929,(R u128 Z1622 128),(R u121 (R u113 Z2516 113) 121),Z3707⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4037,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),Z1886,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z590,Z4122,Z590,Z590⟩,Z1389,Z2119,(R u62 (R Z3183 u61 61) 62)⟩,⟨Z772,Z1536,Z2357,Z3510⟩,⟨Z974,(R u113 (R u65 Z1685 65) 113),(R Z2566 u49 49),Z3762⟩⟩,⟨⟨⟨Z433,Z4056,Z433,Z433⟩,Z1194,(R u70 Z1941 70),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z635 6),Z4148,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1417 124),Z2234,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨Z845,Z1558,Z2396,Z3579⟩,⟨Z1015,Z1727,Z2619,Z3827⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4078,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1291,(R u71 Z1988 71),(R (R u56 Z2880 56) u64 64)⟩,⟨(R u70 Z673 70),(R (R Z1477 u89 89) u125 125),Z2280,Z3372⟩,⟨Z886,Z1579,Z2440,Z3620⟩,⟨(R u6 Z1067 6),Z1778,Z2663,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),Z1800,Z2683⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,Z1312,(R u71 Z2000 71),(R u57 Z2914 57)⟩,⟨(R u7 Z688 7),Z1482,(R Z2299 u61 61),Z3380⟩,⟨(R Z896 u66 66),Z1585,(R Z2460 u64 64),Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4023,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z1851,(R u56 Z2754 56)⟩,⟨⟨Z562,Z4105,Z562,Z562⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2060 u72 72) u120 120),(R (R Z3024 u43 43) u60 60)⟩,⟨(R u71 Z730 71),Z1510,(R u62 Z2337 62),Z3456⟩,⟨Z942,Z1640,(R u121 (R u113 Z2528 113) 121),Z3725⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4042,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R Z1901 u69 69),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z610,(R (R Z4127 u43 43) u107 107),Z610,Z610⟩,Z1404,Z2140,(R (R Z3233 u61 61) u64 64)⟩,⟨(R u1 Z798 1),Z1541,Z2368,Z3540⟩,⟨Z991,Z1704,Z2579,Z3780⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4064,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2846⟩,⟨(R u6 Z647 6),Z1428,Z2260,Z3321⟩,⟨Z858,Z1565,Z2412,Z3595⟩,⟨Z1035,(R Z1742 u66 66),(R u113 Z2636 113),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1825,(R Z2696 u120 120)⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,(R (R Z1320 u89 89) u122 122),Z2005,(R u57 Z2922 57)⟩,⟨(R u7 Z700 7),(R u62 Z1488 62),Z2311,Z3386⟩,⟨Z911,(R Z1610 u64 64),(R u128 Z2469 128),Z3661⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4027,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1866,Z2759⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,Z1377,(R u57 Z2070 57),(R u124 Z3098 124)⟩,⟨Z745,Z1519,Z2342,Z3488⟩,⟨Z951,(R u1 Z1653 1),(R u113 Z2537 113),Z3746⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4049,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1170 56),(R u6 Z1918 6),(R u56 Z2808 56)⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1409,Z2161,(R u128 Z3245 128)⟩,⟨(R Z814 u49 49),Z1546,(R Z2381 u126 126),Z3564⟩,⟨Z999,(R Z1715 u2 2),Z2594,Z3789⟩⟩,⟨⟨⟨Z453,Z4068,Z453,Z453⟩,(R u57 Z1229 57),(R u7 Z1965 7),(R Z2853 u120 120)⟩,⟨(R u6 Z653 6),(R Z1451 u61 61),(R u124 Z2265 124),Z3331⟩,⟨(R Z868 u2 2),Z1570,(R Z2429 u107 107),Z3611⟩,⟨Z1048,Z1746,Z2650,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4015,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1099 70),Z1837,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4094,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1345,(R u56 Z2019 56),(R u62 (R u57 Z2952 57) 62)⟩,⟨(R u71 Z714 71),(R u62 Z1494 62),(R Z2326 u125 125),Z3415⟩,⟨(R Z924 u3 3),(R u128 Z1617 128),(R u128 Z2480 128),Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),Z1880,(R u56 Z2765 56)⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,Z1383,(R u57 Z2083 57),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨Z755,(R Z1533 u126 126),(R u62 Z2348 62),Z3501⟩,⟨Z962,(R u113 (R u65 Z1676 65) 113),(R Z2563 u49 49),Z3759⟩⟩,⟨⟨⟨Z425,(R (R Z4053 u43 43) u107 107),Z425,Z425⟩,(R u56 Z1181 56),(R u70 Z1935 70),(R u56 Z2812 56)⟩,⟨⟨(R Z627 u69 69),Z4142,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1414 124),(R (R Z2168 u105 105) u122 122),(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u65 Z830 65),Z1552,Z2386,Z3574⟩,⟨Z1003,Z1721,(R Z2616 u49 49),Z3806⟩⟩,⟨⟨⟨Z460,Z4072,Z460,Z460⟩,Z1269,(R u7 Z1973 7),(R Z2857 u120 120)⟩,⟨(R u70 Z667 70),Z1462,(R Z2271 u107 107),Z3339⟩,⟨Z880,Z1575,Z2435,Z3616⟩,⟨Z1057,(R (R Z1772 u3 3) u43 43),Z2657,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4019,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1105,Z1847,(R u113 Z2739 113)⟩,⟨⟨Z553,Z4101,Z553,Z553⟩,Z1354,(R u56 Z2028 56),(R u57 Z2956 57)⟩,⟨(R u71 Z723 71),(R u62 Z1500 62),Z2330,Z3434⟩,⟨Z931,(R u128 Z1623 128),(R u121 (R u113 Z2519 113) 121),Z3708⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4038 u43 43) u107 107),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),Z1889,(R u62 Z2770 62)⟩,⟨⟨Z596,(R (R Z4123 u43 43) u107 107),Z596,Z596⟩,Z1392,Z2121,(R (R u62 Z3184 62) u64 64)⟩,⟨(R Z786 u72 72),Z1537,Z2359,Z3517⟩,⟨Z975,Z1693,(R u113 Z2570 113),Z3763⟩⟩,⟨⟨⟨Z434,Z4057,Z434,Z434⟩,Z1200,(R u70 Z1944 70),Z2817⟩,⟨⟨(R u6 Z638 6),Z4152,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1419 124),Z2236,Z3317⟩,⟨Z847,Z1561,Z2398,Z3581⟩,⟨Z1022,Z1730,(R Z2620 u49 49),Z3828⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4079,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1292,(R u71 Z1991 71),(R (R u56 Z2881 56) u64 64)⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),Z2287,Z3373⟩,⟨Z889,Z1581,Z2444,Z3632⟩,⟨(R u6 Z1069 6),(R (R Z1794 u67 67) u107 107),(R u56 Z2666 56),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3880,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),Z1804,(R u124 Z2687 124)⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),(R u57 Z2917 57)⟩,⟨(R u7 Z694 7),(R u62 Z1485 62),(R Z2301 u61 61),Z3382⟩,⟨Z898,Z1586,(R Z2461 u64 64),Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4024,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1852,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z567,Z4106,Z567,Z567⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2061 u72 72) u120 120),(R u128 (R u124 Z3095 124) 128)⟩,⟨(R u71 Z732 71),Z1512,(R u62 Z2339 62),Z3469⟩,⟨(R Z945 u67 67),(R u1 Z1644 1),(R u121 (R u113 Z2529 113) 121),Z3729⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4043,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u6 Z1909 6),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z612,(R (R Z4131 u43 43) u107 107),Z612,Z612⟩,(R u124 Z1405 124),Z2154,(R (R Z3234 u61 61) u64 64)⟩,⟨(R u1 Z800 1),Z1543,(R Z2376 u126 126),Z3546⟩,⟨Z992,Z1705,Z2580,Z3784⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4065,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2847⟩,⟨(R u6 Z648 6),Z1430,(R u124 Z2261 124),Z3323⟩,⟨Z860,Z1566,Z2418,Z3596⟩,⟨Z1039,(R Z1743 u66 66),(R Z2645 u123 123),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3884,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1093 70),Z1828,Z2700⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R Z1321 u122 122),Z2011,(R u57 Z2928 57)⟩,⟨(R u7 Z701 7),(R u62 Z1490 62),Z2317,Z3388⟩,⟨Z913,(R Z1611 u64 64),(R u128 Z2471 128),Z3663⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4031,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),Z1869,Z2760⟩,⟨⟨Z576,(R (R Z4113 u43 43) u107 107),Z576,Z576⟩,Z1378,(R u57 Z2072 57),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z746,(R Z1529 u126 126),(R u62 Z2343 62),Z3491⟩,⟨Z952,(R u1 Z1655 1),Z2541,Z3756⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4050,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 Z1172 56),(R u6 Z1920 6),(R u56 Z2809 56)⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R u124 Z1410 124),(R (R Z2164 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨(R u65 Z821 65),Z1547,Z2382,Z3566⟩,⟨Z1000,(R Z1716 u2 2),Z2611,Z3792⟩⟩,⟨⟨⟨Z454,Z4069,Z454,Z454⟩,(R u57 Z1231 57),(R u7 Z1967 7),(R Z2854 u120 120)⟩,⟨Z656,(R Z1453 u61 61),(R u124 Z2266 124),Z3333⟩,⟨(R Z870 u2 2),Z1571,(R Z2430 u107 107),Z3613⟩,⟨(R Z1051 u69 69),Z1749,Z2651,Z3850⟩⟩⟩,⟨⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u70 Z1100 70),Z1839,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z527,Z4095,Z527,Z527⟩,Z1346,Z2022,(R u62 (R u57 Z2953 57) 62)⟩,⟨(R u71 Z717 71),(R u62 Z1496 62),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨Z926,Z1618,(R u128 Z2481 128),Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4035,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),Z1881,(R u56 Z2766 56)⟩,⟨⟨Z580,Z4117,Z580,Z580⟩,Z1386,(R Z2086 u43 43),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨Z758,Z1534,Z2351,Z3508⟩,⟨Z966,(R u65 Z1679 65),(R Z2564 u49 49),Z3760⟩⟩,⟨⟨⟨Z428,Z4054,Z428,Z428⟩,(R Z1184 u8 8),(R u70 Z1938 70),(R u56 Z2813 56)⟩,⟨⟨(R Z628 u69 69),Z4146,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R Z2169 u122 122),(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u113 (R u65 Z834 65) 113),Z1553,Z2390,Z3575⟩,⟨Z1004,Z1724,(R Z2617 u49 49),Z3823⟩⟩,⟨⟨⟨Z463,Z4076,Z463,Z463⟩,Z1274,(R u7 Z1976 7),(R u56 Z2865 56)⟩,⟨(R u70 Z668 70),Z1468,Z2276,Z3341⟩,⟨Z882,Z1576,Z2436,Z3617⟩,⟨(R u6 Z1060 6),Z1773,(R u56 Z2659 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4020,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1848,(R u113 Z2745 113)⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,Z1365,(R Z2033 u8 8),(R u57 Z3010 57)⟩,⟨(R u71 Z726 71),Z1502,(R u62 Z2332 62),Z3441⟩,⟨Z933,(R u128 Z1628 128),(R u121 (R u113 Z2522 113) 121),Z3710⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4039,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),Z1892,(R u62 Z2771 62)⟩,⟨⟨Z599,(R (R Z4124 u43 43) u107 107),Z599,Z599⟩,(R Z1400 u60 60),Z2124,Z3211⟩,⟨(R Z787 u72 72),Z1538,Z2360,Z3519⟩,⟨Z976,Z1695,(R u113 Z2571 113),Z3775⟩⟩,⟨⟨⟨Z437,Z4058,Z437,Z437⟩,(R (R Z1213 u72 72) u120 120),(R u70 Z1946 70),Z2818⟩,⟨⟨(R u6 Z641 6),Z4153,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u124 Z1420 124),Z2238,Z3318⟩,⟨Z849,Z1562,(R Z2404 u43 43),Z3589⟩,⟨(R Z1025 u5 5),Z1733,(R u113 Z2621 113),Z3829⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4080 u43 43) u107 107),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1294,(R u71 Z1993 71),(R (R u56 Z2883 56) u64 64)⟩,⟨(R u70 Z676 70),(R (R Z1479 u89 89) u125 125),Z2291,Z3375⟩,⟨(R Z892 u66 66),Z1582,(R Z2456 u64 64),Z3641⟩,⟨(R u6 Z1071 6),(R (R Z1796 u67 67) u107 107),(R u124 Z2675 124),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835504 ok1835504)
