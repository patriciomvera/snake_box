import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2313253 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131957099724906) (lf 548883) (lf 548883)) (lf 46734143692867) (lf 53332555735073) (lf 141304359002361)) (node (lf 10404368998033204142098) (lf 14832771277) (lf 16175145161) (lf 3457321)) (node (lf 6912663591) (lf 8117540287063797563540) (lf 140203773485287) (lf 3514795)) (node (lf 3825655833) (lf 53332555816989) (lf 16577781943) (lf 119858981978166))) (node (node (lf 1695919) (lf 15503794375) (lf 9445746397715736690848) (lf 3162371)) (node (lf 6241394717) (lf 14027448519) (lf 130857723322570) (lf 3506487)) (node (lf 4094042157) (lf 1108004269683425430) (lf 13577312605488510795824) (lf 3441009)) (node (lf 11584834534455804051498) (lf 123709890977949) (lf 9187586568371679461560) (lf 136351925076026))) (node (node (lf 5704491029) (lf 8560262142083443769540) (lf 61029808365639) (lf 3244301)) (node (lf 1302559) (lf 12396644407632502292552) (lf 15906726093) (lf 3227975)) (node (lf 130854635831471) (lf 136903762026697) (lf 811091) (lf 3219847)) (node (lf 68723570860061) (lf 9298167940976811278492) (lf 208915598639164) (lf 126457259802696))) (node (node (lf 10330428896601853558792) (lf 1679437) (lf 62129454243913) (lf 3277079)) (node (lf 12819095707) (lf 5704933395) (lf 61030076833871) (lf 3490133)) (node (lf 169328549183508) (lf 12765561280206010400794) (lf 2007253) (lf 102264782405656)) (node (lf 105015911309487) (lf 15101321423) (lf 1720444884026638398) (lf 128657491050586)))) (node (node (node (node (lf 1245321) (lf 136355548954736) (lf 1245321) (lf 1245321)) (lf 1459212463857246274) (lf 1585320401457250336) (lf 141304358969569)) (node (lf 120409073901723) (lf 15906611405) (lf 1925227) (lf 3522861)) (node (lf 3825606665) (lf 9003002018649834291348) (lf 140203773485231) (lf 3359079)) (node (lf 466969) (lf 68725718605853) (lf 1693419988264484920) (lf 131953610063926))) (node (node (lf 5570207763) (lf 44535120453701) (lf 7181459523) (lf 3227907)) (node (lf 85837127663781805736280084) (lf 14966972619) (lf 68727060930667) (lf 3440955)) (node (lf 1433647) (lf 14564368585) (lf 141303419363561) (lf 3391859)) (node (lf 105016045559963) (lf 139103053766861) (lf 16980598971) (lf 1736788))) (node (node (lf 14228324501) (lf 8560262142083443753096) (lf 108203214782563847118798886) (lf 3162383)) (node (lf 6375612447) (lf 132505178595533) (lf 139104396091597) (lf 3457353)) (node (lf 7583703085) (lf 136904298930329) (lf 2023669) (lf 3441021)) (node (lf 12685099164) (lf 53332690034767) (lf 9445872513900345131228) (lf 138551887888456))) (node (node (lf 101715631349911) (lf 7315497035) (lf 7047274569) (lf 3522841)) (node (lf 14966841503) (lf 14698586323) (lf 69826438291535) (lf 3440987)) (node (lf 34638307680295) (lf 122610245001371) (lf 8121147447) (lf 119856968712216)) (node (lf 140200551866527) (lf 140202833862815) (lf 141304358887647) (lf 139652607492186)))) (node (node (node (node (lf 1679517) (lf 139654620758136) (lf 1679517) (lf 1679517)) (lf 14295867589) (lf 141302345490641) (lf 141304224686305)) (node (lf 119859250970779) (lf 6376005711) (lf 61030076801099) (lf 3424565)) (node (lf 1333122668064718856) (lf 14967005383) (lf 9372026984762366017710) (lf 3539303)) (node (lf 136901614297241) (lf 68725987057741) (lf 141303956299993) (lf 1523770))) (node (node (lf 5570256915) (lf 12101532526851584983048) (lf 2007273) (lf 3449251)) (node (lf 14832345243) (lf 16040845519) (lf 68726792478765) (lf 3277119)) (node (lf 3154468903) (lf 16711950553) (lf 9445818464107210014928) (lf 3375481)) (node (lf 1126004373065261210) (lf 123709890928797) (lf 16846250203) (lf 1917034))) (node (node (lf 1252030385236402194) (lf 58829979607107) (lf 131407277777095) (lf 3293455)) (node (lf 4228112407) (lf 132506252353737) (lf 62129856929895) (lf 3342667)) (node (lf 450611) (lf 52233044189267) (lf 2023635) (lf 3359103)) (node (lf 34638576148527) (lf 69825498701855) (lf 9335178535360133824700) (lf 126458065109076))) (node (node (lf 7969822186296669536392) (lf 6241755205) (lf 8121032777) (lf 3277083)) (node (lf 1297054836638056472) (lf 51132995510293) (lf 140203907735787) (lf 3277151)) (node (lf 105015777091735) (lf 9224371956933029675162) (lf 17114800375) (lf 131951596797976)) (node (lf 1144019320927797406) (lf 140202699612367) (lf 140204578693311) (lf 136354475212896)))) (node (node (node (lf 647215) (lf 56630151028807) (lf 9445746397716005191888) (lf 1157564759124410592)) (node (lf 4093878299) (lf 6375989319) (lf 13355938164155175485482) (lf 3359031)) (node (lf 1342104577880981547) (lf 16577716375) (lf 1974385) (lf 3342701)) (node (lf 1531963) (lf 105180088500219139439820828) (lf 141303956054201) (lf 123157785346106))) (node (node (lf 46730922074131) (lf 119311039013063) (lf 2007237) (lf 3383707)) (node (lf 12684861589) (lf 53331750395977) (lf 16175177963) (lf 3195205)) (node (lf 7449468967) (lf 16711884953) (lf 9445818464106941382832) (lf 3473785)) (node (lf 4094124077) (lf 139103053717661) (lf 2072701) (lf 2080894))) (node (node (lf 100066162573463) (lf 129207314784459) (lf 135255501365446) (lf 3227925)) (node (lf 10805829783) (lf 1080987069898653896) (lf 62129856897071) (lf 3375445)) (node (lf 4094058517) (lf 51133398278171) (lf 2040053) (lf 3473791)) (node (lf 69823216705567) (lf 15101321435) (lf 69826438225983) (lf 138552693194836))) (node (node (lf 50031738724379) (lf 13758980293) (lf 136905372803303) (lf 3277089)) (node (lf 88521290514584) (lf 12544200348022960848916) (lf 132507192058063) (lf 3408225)) (node (lf 135252279746710) (lf 1810525) (lf 17114783975) (lf 102266795671606)) (node (lf 6644342851) (lf 9371954918371161129118) (lf 9445881521099733975230) (lf 131956831289446))))) (node (node (node (node (node (lf 17314627602) (lf 136355146301546) (lf 17314627602) (lf 17314627602)) (lf 46734412128323) (lf 1585320401457348688) (lf 141304359002353)) (node (lf 102815008792731) (lf 15906513101) (lf 16712016073) (lf 3162411)) (node (lf 56628540203047) (lf 9003002018649834406036) (lf 131407411994831) (lf 3162467)) (node (lf 8120639543) (lf 51133398294605) (lf 2023607) (lf 123157516910646))) (node (node (lf 13825851550) (lf 15503843527) (lf 9445746396616225063072) (lf 3187075)) (node (lf 4093878293) (lf 14966989007) (lf 137454793089226) (lf 3522871)) (node (lf 7315267629) (lf 1108007568620961942) (lf 13577312605488242360368) (lf 3457393)) (node (lf 11584834534455804051482) (lf 121510733455565) (lf 17114833147) (lf 138550948364346))) (node (node (lf 10182981046451145187346) (lf 8560226109437932765320) (lf 61029808365607) (lf 3260685)) (node (lf 2214846491) (lf 12396716465226540220488) (lf 139104127639757) (lf 3342663)) (node (lf 1450033) (lf 119311307448473) (lf 811059) (lf 3375485)) (node (lf 8389107757) (lf 9298154428528259072156) (lf 1711436585126035516) (lf 128656283091016))) (node (node (lf 10330428900450345598984) (lf 5436448843) (lf 7584161895) (lf 3408153)) (node (lf 14966579355) (lf 6107586627) (lf 61030076833839) (lf 3539285)) (node (lf 169328817618964) (lf 12765570287405265141786) (lf 2023543) (lf 1245208)) (node (lf 105015911309471) (lf 17114603743) (lf 141304358985967) (lf 131956025983066)))) (node (node (node (node (lf 1638537) (lf 138554572243056) (lf 1638537) (lf 1638537)) (lf 117111747322053) (lf 1585320401323032608) (lf 141304358904033)) (node (lf 102265185861787) (lf 8707854109071898132676) (lf 61030211084363) (lf 3178801)) (node (lf 7046897713) (lf 14967054547) (lf 140203773452495) (lf 3408231)) (node (lf 991289) (lf 53332555767885) (lf 206716307161144) (lf 136351656640566))) (node (node (lf 1812127763) (lf 44535120453641) (lf 1594332549051342914) (lf 3260675)) (node (lf 10805813403) (lf 16040714443) (lf 62129722712141) (lf 3522875)) (node (lf 3288719399) (lf 16711885013) (lf 141303419347177) (lf 3424627)) (node (lf 104466222637210) (lf 139103053766813) (lf 17114816747) (lf 1785946))) (node (node (lf 14228357269) (lf 1663051) (lf 108203214755541699262988326) (lf 3211535)) (node (lf 2080595991) (lf 123709085556937) (lf 16980484301) (lf 3162443)) (node (lf 1369155862660497452) (lf 136903761928345) (lf 2056437) (lf 3473789)) (node (lf 16912982202) (lf 69825498701915) (lf 9445872513900345131196) (lf 139651399532616))) (node (node (lf 101715094446217) (lf 5436448837) (lf 66528037642313) (lf 3162395)) (node (lf 1318945) (lf 1794259) (lf 69826438291503) (lf 3178845)) (node (lf 93696104730989123407855654) (lf 120410684874907) (lf 8523800679) (lf 123155503644696)) (node (lf 140200551833775) (lf 14967070927) (lf 141304358887615) (lf 126458870415456)))) (node (node (node (node (lf 1671324) (lf 139654889193596) (lf 1671324) (lf 1671324)) (lf 116561924391109) (lf 141302345490593) (lf 141303956250849)) (node (lf 1286173) (lf 7449747535) (lf 61030076801067) (lf 3473717)) (node (lf 10920940896786848202760) (lf 14967005335) (lf 8855513644349823500462) (lf 3391851)) (node (lf 12416630936) (lf 68725987057693) (lf 136905641238745) (lf 109963645616186))) (node (node (lf 82814444134824463330082835) (lf 12101532530700077023240) (lf 1908933) (lf 3482023)) (node (lf 10805813397) (lf 1712209) (lf 68727060930637) (lf 3350935)) (node (lf 4228243499) (lf 15101272217) (lf 9445818464107210014896) (lf 3408249)) (node (lf 137451571470490) (lf 139103322218701) (lf 16846250171) (lf 1966192))) (node (node (lf 10671562903) (lf 12175256455500821782594) (lf 1108016365787996358) (lf 3326223)) (node (lf 6375596055) (lf 1008921229322191048) (lf 69826572574827) (lf 3178833)) (node (lf 483379) (lf 52233044189259) (lf 2056403) (lf 3383707)) (node (lf 34638576148511) (lf 69825364451407) (lf 9445872510601273245884) (lf 128657088397396))) (node (node (lf 7969822190145161576584) (lf 7315497029) (lf 16175145191) (lf 3490077)) (node (lf 1297089471455674396) (lf 1531274456545771588) (lf 132507192090831) (lf 3318163)) (node (lf 104465954168982) (lf 9224371956933029609626) (lf 16712130791) (lf 136349643374616)) (node (lf 4765294659) (lf 140202699612319) (lf 140203773386943) (lf 138553498501216)))) (node (node (node (lf 148439304618014) (lf 1468216364308684866) (lf 8302034753247350751392) (lf 1157564759124345056)) (node (lf 6241361947) (lf 7449731143) (lf 131407546245323) (lf 3408183)) (node (lf 1342130966160048171) (lf 1108007568621060294) (lf 62129856946257) (lf 3285391)) (node (lf 34638710399019) (lf 123709890978005) (lf 9445854497302812360920) (lf 126456320278586))) (node (node (lf 5704425491) (lf 114912455614601) (lf 134156258181316) (lf 3227913)) (node (lf 14832345237) (lf 62127843418185) (lf 139104396091627) (lf 3227973)) (node (lf 7449600047) (lf 123709622493385) (lf 9445818463007429755056) (lf 3506553)) (node (lf 4094124061) (lf 9298167940976811344076) (lf 68726792364093) (lf 116561655005256))) (node (node (lf 1253401) (lf 129207314800843) (lf 135255904018630) (lf 3277077)) (node (lf 12819112095) (lf 1728595) (lf 69826572574799) (lf 3391829)) (node (lf 1387141674337452052) (lf 12765570287955625001034) (lf 16712114389) (lf 3506559)) (node (lf 69823216672815) (lf 123710025195727) (lf 1720444884563640414) (lf 139652204838996))) (node (node (lf 50031738740763) (lf 14832738507) (lf 132506789404873) (lf 3309863)) (node (lf 123156108132508) (lf 1531274456545656852) (lf 132507192058031) (lf 3440993)) (node (lf 135252682399894) (lf 53332555817045) (lf 2089207) (lf 1490998)) (node (lf 5033746499) (lf 1843297) (lf 9445881521099197104318) (lf 136354877866086))))) (node (node (node (node (node (lf 4899151881) (lf 138554169589866) (lf 4899151881) (lf 4899151881)) (lf 46734412161093) (lf 1585320401457348640) (lf 141304359002337)) (node (lf 120407194837147) (lf 14832738501) (lf 136905372803273) (lf 3195179)) (node (lf 1324114369164197927) (lf 9002984002601856041108) (lf 131407411994799) (lf 3195235)) (node (lf 3825655833) (lf 68725718605909) (lf 2039929) (lf 126456051843126))) (node (node (lf 1543675923) (lf 126457663258823) (lf 7181492323) (lf 3195139)) (node (lf 6241361941) (lf 16040730831) (lf 137454927306954) (lf 3359035)) (node (lf 7315365933) (lf 1108007568218308758) (lf 13577312604388730732592) (lf 3482023)) (node (lf 11584825526706189451290) (lf 139103053766869) (lf 16980599019) (lf 139650460008506))) (node (node (lf 117108525703317) (lf 8560262138234951729288) (lf 65427854647335) (lf 3293453)) (node (lf 2214846487) (lf 12396716473473078771788) (lf 16980517101) (lf 3408201)) (node (lf 3288719405) (lf 136903762026649) (lf 679987) (lf 3391869)) (node (lf 8389107741) (lf 9298167940976408625308) (lf 141304224768221) (lf 131954818023496))) (node (node (lf 10330428900450345582600) (lf 5167996997) (lf 66527500755017) (lf 3424537)) (node (lf 12819095703) (lf 6107586579) (lf 69826438324303) (lf 3359067)) (node (lf 169328817668116) (lf 121510733439131) (lf 8523817079) (lf 109961363914776)) (node (lf 140200551866551) (lf 15101321375) (lf 141304358985919) (lf 136354072559706)))) (node (node (node (node (lf 368669) (lf 139654083887216) (lf 368669) (lf 368669)) (lf 13758963909) (lf 141302345490653) (lf 141304224751857)) (node (lf 119857371906203) (lf 1695823) (lf 61030211084331) (lf 3375413)) (node (lf 1333096279248781320) (lf 14564352199) (lf 140203773452463) (lf 3424615)) (node (lf 8120639513) (lf 68725987057749) (lf 1693419988264484920) (lf 138550679928886))) (node (node (lf 5570224147) (lf 57729796874309) (lf 15906709701) (lf 3350935)) (node (lf 10537361557) (lf 14966972615) (lf 62129722712109) (lf 3162431)) (node (lf 4228259887) (lf 14564368537) (lf 141303419314385) (lf 3506547)) (node (lf 137451705696443) (lf 123709890928845) (lf 17114816731) (lf 1835104))) (node (node (lf 1237015) (lf 58829979623499) (lf 108203214782563847118569510) (lf 3244303)) (node (lf 4228112411) (lf 132505178579145) (lf 1135039063399416012) (lf 3195211)) (node (lf 1450158) (lf 9150593986187708924056) (lf 2007251) (lf 3506557)) (node (lf 16912982172) (lf 53332690034719) (lf 9445872513900345000124) (lf 119860995244116))) (node (node (lf 6789122479188201341064) (lf 6241787981) (lf 8121098345) (lf 3195163)) (node (lf 53328528793625) (lf 1744981) (lf 110620845065368920025317422) (lf 3277149)) (node (lf 93696104730989123407855638) (lf 9224371956933029675210) (lf 8523800631) (lf 126454038577176)) (node (lf 140200551833759) (lf 17114587355) (lf 141304358756543) (lf 128657893703776)))) (node (node (node (lf 385055) (lf 1630279) (lf 141302345474265) (lf 9482770506747171700960)) (node (lf 2214830107) (lf 5302214727) (lf 13355938164705535475786) (lf 3506485)) (node (lf 1333122668064800776) (lf 14161600663) (lf 9372026984762365821102) (lf 3441003)) (node (lf 16644513974) (lf 68725718556749) (lf 141303956185305) (lf 116560715481146))) (node (node (lf 1220629) (lf 12101532530700077006856) (lf 2007277) (lf 3514795)) (node (lf 12684894365) (lf 53331750412361) (lf 68727060930605) (lf 3547567)) (node (lf 7449468971) (lf 16711885001) (lf 8892402629997261095088) (lf 3424633)) (node (lf 137451705688218) (lf 139103322218653) (lf 16846119099) (lf 2031736))) (node (node (lf 12282175639) (lf 12175328513094859710530) (lf 135255904026855) (lf 3522835)) (node (lf 6375858207) (lf 1080978823360118984) (lf 69826572574823) (lf 3211601)) (node (lf 417811) (lf 52233044189211) (lf 137455464251602) (lf 3408255)) (node (lf 69823216705591) (lf 69825364451359) (lf 2089087) (lf 131955623329876))) (node (node (lf 7969822190145161560200) (lf 7315628109) (lf 16712016103) (lf 3178785)) (node (lf 123705863954585) (lf 1531274456545771540) (lf 132507192090799) (lf 3342687)) (node (lf 135252682408119) (lf 9224362949183415074970) (lf 2040055) (lf 138548666662936)) (node (lf 5033730115) (lf 17114587343) (lf 9445881521099734106334) (lf 139653010145376)))) (node (node (node (lf 1433759) (lf 1468229558850871362) (lf 9445746397716005191840) (lf 1157564758855909600)) (node (lf 2214830101) (lf 7449862223) (lf 1126030764565946570) (lf 3424567)) (node (lf 4094009387) (lf 999917878626533526) (lf 13577312605488510992464) (lf 3309935)) (node (lf 34638710399003) (lf 123709890977997) (lf 9445854497302812360888) (lf 128655343566906))) (node (node (lf 1946361877) (lf 128107668906183) (lf 1892455) (lf 3178765)) (node (lf 14832607389) (lf 62128917192781) (lf 132507057873101) (lf 3342661)) (node (lf 16040468655) (lf 136904298930389) (lf 974931) (lf 3539321)) (node (lf 8389107771) (lf 8265136760400524181660) (lf 208915598770268) (lf 119860189937736))) (node (node (lf 13745439023113) (lf 119860593524939) (lf 1908841) (lf 3211543)) (node (lf 14966595743) (lf 6107603027) (lf 69826572574767) (lf 3424597)) (node (lf 169328817668146) (lf 12765570287955625000986) (lf 2072821) (lf 3539327)) (node (lf 69823216672799) (lf 140202833862875) (lf 1720444884563640382) (lf 123159932829786))) (node (node (lf 50031738707987) (lf 15906480331) (lf 136904835915977) (lf 3408169)) (node (lf 123156108132504) (lf 121510330671253) (lf 140203907735759) (lf 3473761)) (node (lf 1515577) (lf 53332555817037) (lf 17114783927) (lf 109963377180726)) (node (lf 6644392003) (lf 53332690051153) (lf 9445881518900173848766) (lf 138553901154406))))) (node (node (node (node (node (lf 145140366901257) (lf 139653681234026) (lf 145140366901257) (lf 145140366901257)) (lf 1459208065542299714) (lf 12986944728738600452128) (lf 141304358969585)) (node (lf 120409073885339) (lf 15906480325) (lf 1117024664621465800) (lf 3309867)) (node (lf 3825606695) (lf 9003002017000365523092) (lf 140203773485263) (lf 3342691)) (node (lf 8120639543) (lf 68725718605901) (lf 206716307161192) (lf 128655075131446))) (node (node (lf 1812111379) (lf 1646665) (lf 6913024067) (lf 3219847)) (node (lf 6241624093) (lf 13893198023) (lf 1941613) (lf 3391803)) (node (lf 11068532865974057410602) (lf 15101272277) (lf 141303419363565) (lf 3359091)) (node (lf 11584834533905444192282) (lf 121510733455517) (lf 16980599003) (lf 1638472))) (node (node (lf 10470228117) (lf 8560262142083443769480) (lf 108203214782563847118798918) (lf 3326221)) (node (lf 4228128799) (lf 114912858317001) (lf 16175177933) (lf 3424585)) (node (lf 7583703087) (lf 136904298930377) (lf 1666396739890462770) (lf 3416479)) (node (lf 139100906021021) (lf 1826911) (lf 141304224653501) (lf 136352864600136))) (node (node (lf 88520954929301) (lf 6241755211) (lf 8121032807) (lf 3490073)) (node (lf 14966579351) (lf 1745107) (lf 69826438324271) (lf 3391835)) (node (lf 1499191) (lf 122610245066955) (lf 8121147495) (lf 116558433779736)) (node (lf 140200551866543) (lf 140202833862863) (lf 141304358953151) (lf 138553095848026)))) (node (node (node (node (lf 147339658756124) (lf 138555109113976) (lf 147339658756124) (lf 147339658756124)) (lf 14295834821) (lf 123710025179345) (lf 141304224751841)) (node (lf 119859250954395) (lf 5436465227) (lf 59930565173323) (lf 3391797)) (node (lf 1333122668064800806) (lf 16577716441) (lf 9372026984762366017742) (lf 3457383)) (node (lf 8120639513) (lf 53332555767837) (lf 206716307046456) (lf 139650191573046))) (node (node (lf 3422773267) (lf 12101532530700077023300) (lf 1941737) (lf 3416479)) (node (lf 12684861595) (lf 16040714439) (lf 68726792478797) (lf 3211583)) (node (lf 7449485359) (lf 15101272265) (lf 141303419314353) (lf 3252619)) (node (lf 1126004373065261210) (lf 139103322218709) (lf 17114816699) (lf 1884262))) (node (node (lf 1252017190694215698) (lf 58829979639883) (lf 108203214782563297027211302) (lf 3260687)) (node (lf 6375596059) (lf 132506252353741) (lf 1957999) (lf 3260747)) (node (lf 1966257) (lf 1794139) (lf 2056439) (lf 3539325)) (node (lf 1564735) (lf 69825498701903) (lf 9445872513899808129212) (lf 123159530176596))) (node (node (lf 7969714099905612644488) (lf 7315529805) (lf 7584161865) (lf 3244315)) (node (lf 53328528777241) (lf 51132995624981) (lf 132507192090855) (lf 3211615)) (node (lf 93696104703966975552176150) (lf 8191345281055680184474) (lf 7986798647) (lf 128653061865496)) (node (lf 860289795624386718) (lf 14967070879) (lf 140204578824415) (lf 131956428636256)))) (node (node (node (lf 647199) (lf 56629748359235) (lf 141302345474257) (lf 1157564759124410608)) (node (lf 1946378261) (lf 7449731147) (lf 13355938164705535475754) (lf 3522869)) (node (lf 58827831877675) (lf 14966907031) (lf 9372026984762097385646) (lf 3309933)) (node (lf 16644513944) (lf 68725718556701) (lf 141303956185273) (lf 119859250413626))) (node (node (lf 1677893651) (lf 110514274869385) (lf 1941701) (lf 3547567)) (node (lf 14832378013) (lf 62128917192783) (lf 13429734148749316948012) (lf 3178821)) (node (lf 4228243495) (lf 14564270233) (lf 9445818464107209818288) (lf 3449251)) (node (lf 1548349) (lf 139103053717709) (lf 9372081034554964132026) (lf 2064508))) (node (node (lf 12282224791) (lf 120410416455883) (lf 130857454854342) (lf 3195157)) (node (lf 10805829787) (lf 1080987069898670284) (lf 62129856897103) (lf 3342673)) (node (lf 3959873587) (lf 51133398278219) (lf 16980582645) (lf 3441023)) (node (lf 69823216705583) (lf 12913153249393756454942) (lf 69826975227999) (lf 136353669906516))) (node (node (lf 1269787) (lf 14027432139) (lf 15638257865) (lf 3211553)) (node (lf 123705863938201) (lf 1531270608053633044) (lf 140203907735783) (lf 3375457)) (node (lf 1107989974287310998) (lf 9224371956382669815962) (lf 16712130743) (lf 139648178307096)) (node (lf 5570601027) (lf 17114587295) (lf 9445881521099734106302) (lf 128658296356966)))) (node (node (node (lf 1695903) (lf 13893181639) (lf 9445746397716005126304) (lf 1157563659344281824)) (node (lf 4093911069) (lf 14027448523) (lf 137454927315179) (lf 3473719)) (node (lf 7315234859) (lf 1108007568621060246) (lf 13577312605488510992432) (lf 3408241)) (node (lf 34638576115739) (lf 139103322218715) (lf 9445854497302812229816) (lf 131953878499386))) (node (node (lf 5704458261) (lf 119311039013061) (lf 61029942616163) (lf 3195149)) (node (lf 8117414157133615939732) (lf 62128917192777) (lf 16980484331) (lf 3162439)) (node (lf 16040583343) (lf 123709622493337) (lf 974899) (lf 3187075)) (node (lf 68723570860077) (lf 9298167940976811344028) (lf 208915598770236) (lf 123158724870216))) (node (node (lf 10330428900450345598996) (lf 128656686547147) (lf 66528037642343) (lf 3227927)) (node (lf 10671579287) (lf 5704933443) (lf 69826438324327) (lf 3473749)) (node (lf 1387141674337452052) (lf 12765570287955624935450) (lf 16980549845) (lf 100065759117336)) (node (lf 11732412989545260630046) (lf 123710025195679) (lf 1720444884563509310) (lf 126458467762266))) (node (node (lf 10404224882845128286226) (lf 14027432133) (lf 16712081641) (lf 3424553)) (node (lf 6912598055) (lf 9003002018649834406084) (lf 140203907735727) (lf 3490145)) (node (lf 466999) (lf 68725987057755) (lf 2023655) (lf 116560447045686)) (node (lf 1613893) (lf 53332690051105) (lf 9408965512754617893054) (lf 139653412798566))))))
set_option maxRecDepth 524288 in
private def p2313253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18042b88998938b16c437a49c38aee15524e0c57702f526fe2de890105e51b7639b86dc937b14042fa46658e6e19924d9c2eb0aea155c4d949af935e1d624ddc575121126e623f85a08d8f1cdc363497f865225fa4bdc1cf12f526de2b08554936b133c22d46a38d6a1a8a4d9c5a70aa926c62d38908935f1c3c22349ad88f611624d5c2eb10b126a62c18908934f133c24f497f8afe25fa4d2c587113322642ed49a392f60c7a477c57311dd268639a85da933f073c0ba499d88ea11524cdc2e710b126662d185f48e4b1d6429187238e4a1c8a4cbc5a51089265623589938b0e248417949918af60c6a4c7c2e706352636399858e931715ec2fa464d8c9a006a4c4c46b12fa17f646285868bf717ec2a785fc930f11cc21d49858b4a15524c1c4750b39252e262894a9303006c327871b0cf203c237fc7010dfd25fe173882492fb12a42de45c3918a170a4bdc04d02d925e62bd831e92ef25bc2e04975837a1702317c62f0e8a16f241bc003106e19d245ec5750ab622f24b9c4d50bb525c6384874292df1d3c31b815c92db246c2e0496b9236176a4b4c5b30aa9259e46186f892cb0644039496389a21094223494f842a253a443c6010abe15ec44348b980aa22e24b0c57b05ce15524afc5830aa925762bf855492b712fc25148798aea155210dc21b10f2006a318c46b12a618c42c34959844211f419a824692af00fc0b04955820211224a9c2bf080522ce0808547089222cc394495182d622163ab869d8e6e1a7239ac7570e1b1cdc38646db8aea221234bc2f50d2e1b6a318c6310e69253e2678446929b134c2ed494b8b46180c2e548938af6224a4a4c5a30c0617224a3c5a30b91251626f844692870afc28e4941857e149249fc4df089118963a08624907b20f400d493d82a205b2129c499092e09a4129493b807a057a31ec63d001d24e601f82f48c4706342c546218c46188249bc587007e1cec31a82f484a3006c27686510de61c7208bc11706ba0d6c03c807d04a2093441c46cb8e7e1b2a3a8c2e906e118e62e087430c721d444134935850609fc21d493385d60b9c1e1493189f61152497c3b5002524a61118928922b0a14109406583120014032468f922a1a3a45cc32d117124b602283b1061124ae2b285da8d931c94364492989f2114a493c4a7087501c603980710166012a492c41300e5248e10a845a9243227c399491982fa246248fc5590b4124762de891b912e1d0a48cc5590b3d245e317868f10e124563a3867c8d63006c0ef864f0e361ac237ac2e90aa90a4e14882928ca71bd4316c01b0c5a194a489c2bf08112446144801291cb0bac472490f8ad613a42ed490d8b621552485c15102c124261758554920f131c009467f8e6e19fa482c20f087513262648012920713dc22a481f903e1a42480c81f0db923fe2ad834111fb120c2d048d183ca234247dc3f511f3142c2fa48f78442114a47ac5db112e1bda479c58302f518c631886fa91e311fc2cd48ef88f2166a476c3cf08120a4e14985da91d7120c2cd48e98e8e1a3a473c32f063d23961ec831e91c70eb41d8801291c31cec333c7010ccd237e2ba886a90fb206c26a873510fa218246ec2e70ab61552105c3ad04160bfa46dc6310e6919ae39f866a91b30b9c44dc55f1135235e10782fe91ab153418f48d38bbe0a742ee48d18b5e06ba336c01b0102192c3a0866c919f22642ef48cd89b6176a465c7390e1e1122340c211002518ce3498111077318cc34043b7876e0ee400948ad8af622b2464c6390ea2176a463c5c1118b1ccc461c7470e89230644b868c917f0cac2d048bd8656167a45dc15302c122e61738320916f0cd42cd48b58b4e0dc2459c62f0e1522c61e585de915f0f1c18f48ad85ce0c9c455c3e3063d22a61f78324914f133c22a46978c5e1ccc2c546378c6e1a5a452c7330dc31d1c34781608c6b18d437048a382c2228637087010d29227e3a386da913b0c7c19083e10449226e10783af05fd226639888978ea61d4244ac7350e6e1c82449c3ed064922461bf85c0911f0864223488d8b5206ca445c1cf02f522260d086a58c721a9243bc22110ed221e195888588ea166a441c4bf0b4a172a440c57f10eb088443a487f8682166a43ec7370ead21ee110845890f31934360c72f0d8121de1738329064121d623b845882b7056c2c6885590aa1a3a439c57f044211f422c487182a606f40ae47098ea61c22437c0bd078209ec14484a290db15c430483490b3d217613d885c90d70b9c195831e90d31b2c39f86b690cf0abc42f48658a1a0abc01148638ae61552430c5650bb9217e09f802290bb09f42e4485b87520eac00948598aba155242bc4fd0c0617d242ac7470e65214e01f876a90a31a7c387c7250e1d213e08188239046000a426c03502c1212e080816a9093071c2614847893e20bc2524845897e127a421c58910831ccc41fc62f0d1e057241ec64b0c4f003c313863e9077134422446218c42000a41cc003001e188439f863c906f1cfc310483582d61cc434cc7530d3120ce26580129063079c0d6482f84fa004a416c0870025130e26180129057157c2e8482988be161a413c56d03aa1772412c2210635208e00d86250e82192a410c64b0035207e3188748903b0154190481b88be159c2c448198fa2117c3ea481783061dea40ac0ad0025) (q (ReplayFast.packedGroup 6 0x50c3dc8a8787961eaa542c02902c12a0e2148a8185c61ad253fc0f1081529f63878153084a1ad417282e314f21124271882294f303fc411414382861ee2534c0ed0c921ada0a1c1430f59226644c8588828729a40a187b694af229c2ed41438286295c3ab88db14f21ed253dc37d14d529e6233858694d70ae42014a578bb6137c52b87b08287050c533c75711b629043da41438286176c26787af0afe1152389c4c50a610b4e49a82d28287050c38987af08e611dc3d982e708ba054c3da85870e6623a4533818b1465299e1bc863114ae1f0a519c56114ce0c0a389c45d0f5e11cc272875711b6161c3da44e5929a1eca0bbc05502ed050e196832908ba0bb4535814308e613943f287e30e26161a272c2ed09ca1d5c3ac875b0d8e236c39186ff0b0e1dcc3e38809000a0afc269840314ea14741c0837d0d7a12b400744e582a60bb42ef85db0f6a25340ec81d709ca062c2c387c50ee2208432487330e721cec00286b911d21b2433386ff14ea0ae4519840501de189c53bc1b902b928ce32b84011466018a0a1c45d0ff61f7c3b684870f82062c2c389a5000a131439c87310e76133c27384e507721b2444b86ff0bbe076441086b914ea0acc29b8143022929d6201837d143129ae22e82ed0f5e11cc3d98a5710061f843e18a6b0ede161c4d28631000a1ce426d837d0d9208cc11a8a1903e6087435f86b694d31edc53487b90f5629ce1e587ac94e304043964a6f85ca0b8c03d882294d31ee40a98561065615d42cd847508fe29943ab8691076e29a2536c7a7057e1eca535c801057e1f0a534c32b0ac215d42cf817d0b360b9c4e78a6785fe00d4216815f036e174a532ca450bb5298e3bf8a618b02115252fc7d3129a1f521dec55d0b4a12fc24e85c90b9621741de48f589aa23d44a94a5d8aba169425f85c90b9610ec14283bd817a0ef252dc03f06f60bd252cc70703aa05fc52ac10114a9295e2b085a5097e0edc2e44a55910a24fa524ca490bbd294e2bb859a94a3020402186590cdd293e0ea816c949b109426f86b514971d542ed4a498eae291e34889ca948b1ebc521c4d50f6529060c5858a947f051c2914a3d83b2075c41e4a3b8aee28d2518c573146128e62bb859f03221d8a51bc577068a28d60c8859e9467054c1c0837d0c7a06e40b189cb004a06240214a3188fa166a178c2f102c528be10386210d6d197e32f864c945b03c431586788d9f03c412a86cf0cf128ae3b580950ed128a633a80f0812b0b741bd8403080a0a4c321867901e2025404e835d05ea1b7437448ed880a23b41c5883c927f055c0b548298fe20dfc3f2475385460ab41234747857a0adc41e4741830e063c3af473f81c6023239bc7f506fe1fa2397c78b0f421c1c40844bd897a127a396c4250ad624fa394c7290f211cae0ea877a8e531c1c3bd4727900e20343ff871b89a21252383c56d03aa177a382c2b107f20074073851708a20c82380c30501760bfa1d1c3a30e011c0e008808a8e030e9c00946f38ab60d04373c47d0b411b962b388288d6716040bd400f8d66003a00dc6f30035190e38d86428c571c6c31540038e36000a367c71b0d9d18a639786288cbf1cbc32f46598e5e196231dc72f0c7510ae3a0842a8d9b1d0436646858e821a1232bc7410cad193e39f864e8d5b1cfc35646838e7e1a0a32ac7370ca91ad63a387288d571d1c37346a78e8e1a9a328c7530ca11a263a986e4824f1ad409340338d6a00ca339c6b50d5519a635a866881531c0405445478e5a151a32ac72b0a8d1946393854688571c14215464f8e0610aa323c7070855049e3448126815319cc05440338caa00ca00dc6510035190e327801a801f191c00746418c82003a315c643001d000e31580028c5318a40014a278b661292423c5b3108d23b62b288ec934b15944d24a258b6606b2507c56d141d288e2b2858890af168c42b491f8906247a435c57510d5273e2ad89ce90ef15fc43b49df84f2097a4eec9df13b9288605e81cc943f088c22d4a1d84b61272509c533054a14ea3a2c7450b1524a62bf892891ef15fc47b47138e62225c4a646918e6e1a42325c7470e2518fe50b84e50036192c3a0863f142612c4257800e8e8b1d14399405f806e017a25ec4bd00251926324801a943715ec1f185f8943308cc11a81f30411285e1c98a15838a1702509c5bf0b7a07140e18391001d284609d813902d5283e0ee8a0d87a2177a01ec03d038a057a505c0a502bd191600786f30c89282625485be940f0dfc3e64a05809a05ba312c62500051aee39786ba94071b5435cc7410d712806056804a93ff0dfc2de47458e8e1d142df49fd8aa6153c18f49fb89be176a4d2c3cb13490c762a8831c923f15d419a891e93f315d448f49f787da17fa4fac8c30e3d211e0da81ad015e211a4f9c4a7093d1afe39f86be93e316c424f49ef904e1dea4f6c2e9074a17343a889eb86da27a6057885d002521ae07280e910d5279e3a486fb0726170404f8404925f160422c43b3876624ba4f2c575032201540bc49e38ae2181c2cd49e1857e134423084a90a39277e2d685b50f4927763f485af0f2d276e14182d28e531ca42a349d989fe079c2fb49d787ee008a4eac4c51291274e0f5802293a3054c0a88778939f0b9c19583028c931cfc32449cd8c3e17d24e5c15302b92726428816a938f) (ReplayFast.packedGroup 6 0x1d4256ac1d703b22b5246bc56111ad2b562c5873311d2228c3138821079e2b2a569c1531146057c31580270ce20202565c7570df619dc565882095a32974567c8550b152b363ab86fb0ce219ac3218675079e2b2e14980f108112aae55587b8958f031c2024aab82722aac56387ac801b054c3a487430d22195435281a30342124c08d800d1593020401d81629113228c08f88890d192b1e1c689750e86225c0de81530d4a06840d187490dba2aec2ef83cf07a2177409a8691069e054c3218671158d2a262bb82eb06722a22563c081158b01040b14abb85c200ec17a4aab82722aac55d87ac958700fc0b14abb946a062439587630ab2080a555caab0fe22ade0c5858b031606f455ac73311d2272a555c1d5146a05f4528c18b03121e2c3b981cf02e528d61c688ed92ea23ae3a488af8d2221c2452c3cf156d1a6e23d88f682731eb409c87b68cdf00ac028419b807e06240a988a50c45050e34d875502da177c02688ae8273066c0a181390f7118ee1a588ea840715d419c8a34825f160402a812e827329445558a76825f0cdc1108320821b2aec07888ec800f054c2c5873311d2058401f803b1146195c39888970e720ee435388610bbe0f441e78203025e04d409c810d034e043c04084710cde18ec00342038b161ccc44f820294a32aac55a83c70aba2942560c58b0e6623a44518657113e17740eb82038c921934410863d14be080c3148abf85c200ec34b420385be080c179465f82da284432f804e957b160c5444ab5956a054c2ef81d903ae1ed42c587330e7623a437f8657114623b455d895701e12aee33a86770c92297c55bc29308052ad63ab88db0b161ed2555caab02fe06242ab8ab10ef52aae2ab8aab078e2942555c557156e2aac3ab8ab4957313242618ab29557169c3488aaa956f155c2d381990b9617241d581c8956b12fc26284e589ca1ec2521ca9b08fe290a559c7b109a61eca45bc575116d2aae4e581b715552ac63b1833914712abe2d38aab90b61732531c34b146127ae19a82488e27147c28e81470e8d19ee39186de8caf054c0dd804102bd066e0a18a6313d61f644098561101e1f6455783c71556017640783cf07a20f1c0c5858b0e6623a452e87310d321ce436483b90d4e054c0cd85d900ba06ec082c15f012e068a02ec4cf11d2203c0c587d902c204143c6816d02d62844012810110421ff432b86270afe25fc22d80430f92085402e867a820b1f641748583156204143ec467b857208ca082c58315161dd40b384df09a6139c3fe8649003625fc345867b0f92052c08280050225066e407818b0b161ccc4748731112e054c0ae88270f1a160c3ec8a8b0eea17740eb8821101e23a452e864b03160ba40a981bb0336189c0b080370e262ac648688048e272ac421487129563125c1348498955f203c3ec818b0b161cc444b87070f1a176c39988e902a6133c1748161006a2abc40285b1094a127c12c843700260e9c1834aaf899e253426f880b0ffa11cc5304aad800a08d2555c46708e21ff44bf87c893d727ac3d44aa981e2101a53bc18b0f6927ae0cc855f0b4e0e942e685c905d207244f580af01720dd418382a9097e277a531c1430f6e132c3d44a5185d628ae42d89ea8cdb04d433649eb8b4e17344f5837093db009c52844cb8aae169c1d285cd0b920ba44f684bf0996004c05780b906ea0c1c15489de9107088449747138c4a1c4c410417380aa05ca389c1d709ce21821dec4ef08a5050e3d681430f7105162ae88828287054c0a1814503160ef41e583d1079e1f343f3858b0e661cc444f88e9112e28ac410864d0e261ad452e8a5f05e60bd40fc803b0c51297e1c7838b0c4d29760c588a382a629da389c7cd05be0b8431443bd8316228c2c587310e76225c37f85db14ba1f9c267855d077a1f844a684df0fc61f7c23988f712520b4c3894a5d8bbe075c0ec819d0129228e0c587d9091e1cc444b87070bb6133c1de87d314be137c3e8847314c5123e2c4845d08ce11c43e887bb0afe21ea0a2c7b702a6051445183cb07a20f3c3e687e50aae28ac41086490d7229743b48aa5091e00fc0c4815307fe0e3c1c5863d0372059434686950ca218d433382f700ca07e41034aa585be0b843124a5d8aea0ce42cd859f08ea11fc0c887df0fc613544f74a2b83ae177426784e71455228e45187aa94570ef43f048a38f6a176c26785df03ae07640a985750aae1ea416e837b033a2a9419c8a2b077a1bec37c876f0caa1aac248835a833b0dec16e8153031200fc49c86d90dc61a2431b835d033a057a247c189049b00fc4518938828b15743aa86ab0eae054c52e87d70fca0b741bd83cb0caa0d741ad807900fa01ec12581171006049e2d2895a822f07f43aa86ab0eba045c126824f091e1894310863d104206e40a2812694bb2a1c52e87aa954f0b7c1708620953b0e2c5354a5d8aea1d6c37f87570dba2a743d482dd06f624e45528339066a100c3b78765057e297423f8770954b166c51c8aa395362a8652c877a953f254c3b84a9d8eae1b743aa815315061d6c37f86ab0f520b741bd835d1272101403c807d00f620de41b80f0953711d43d74a9985ca18a254bc1f3043920762c1881c952b156c5484a93857e134c28e4a9186562a3e2ba859a951b08a4201414382861eb2545c2e7065a2a2602a831e8287))) (q (ReplayFast.packedGroup 6 0xf1c0a981990b4e0e940b5875100ee069c1e383a505d2169c3a8813506521e9c2af83cf07a2208415c862689db28dc0c6858b0e6623a439c86c907961eac0c6893b078e054c0cc816b06520f1c1d285a70ea20ba42af83cf0f4e28f415cc05b08e2001415c823503fe0c1c249c0ad008d0ff63a8866d06d905ae2af82e90b4e0e9417f83030ea20db401a80ad011609e40af801f036e097c261882a80570f3c1e883c7000e054c02f83fd0c2a1dd40c58a410a322b6c39987310f1a1a9c34c81d5104e284432f816d02d6006c016802b02021c7435a81a7092613b21feca3f06f20f2c0a9855f07fa1da4173832d031629041818733006a1b82336c2ff060609e440a43fd8316290439988e9091e1cc434c87390d921a9c51b83c706f2169c3a8807707fa0f3c1e88153120a17740d181a7036e04d441588210c9a1a1431386c104e2131433684d3023519b63368a0b127e197c238822f0202000410e448f82a6123a51fc3cf07a20f2c1e38153147e1da456d818b14821e04399873103aa2b044134a3f878e054c1748a3f0eea062c5208adb065a1cc43c6869903aa24fc0b68101009a1ff42bf831e947f0f1c1d285a70ea201dc0c58a410e661cec37f87310d321a9c51b83cf07a20f1c0a989050bba068c0d381b7037604d441588210c86189c33c80f1146a102c15c84c5141719b43e2893f12fe04043fc4905878e23de0ea87e58ef62b6c3b1466d8ec62b6c3c44007800e1eb2132c47711ed066e0a9815f0346068401d80cf0cd9001e0038a87147e1ea42ef819d03361f9204ac6cd05ba025437d86f90dba195435582f306b607e413282548e5f157425f85d0891f06ec505410d90421a1408d40078332241400387070e5e1dfc528810c800f29441e783d102a6001c3eb877f03160754413848f0e661cc4560c8e90d32197c0b68a7f804a0582003c34f0f6a1cac0034905920a294652887a89277054c0dd893a94a3066c3da4a4782a61b82482c905147f1ea408687b482ef16040bb410d8bbe075c0ec8a37147e290439d86ff021924163d48905148d293e1758abc949306ec5624a47869e1ed4003c18b000d28fe0c5858b10aa195a51bc18b15a128d63a38a7e920b24140be85d9079e0f4456087b4920b073c0b9876291ab06fc2df811f0341222626e8a3e906f07640eb882085370a4c14d82328e6f055c52746cf80ae1aca248c561120904be175812e827311cc22a405f8272017c24886cf0fb628dc0de8737148d1b3e39b89750e9a1bfc3a186890e921fa43fa8153146a0b740bf818b031219543c788110eee23541ad835d00f201f403d81fd106e1012248cae300be04e40bf818b0312124452487dd0f061fc43b5888911aa1f3c2ef83850d9d292655587810fca1da452888d5140e2922367c91b12e912463d68ae30312017c09c8491159a1b3a528c78111121da2367cae302fa05fc5284491940e25d43a487430e9a1a2444b86ff0f560f2c2ed87a907961b740ec815305ba19541ad835d052e12440fe807905e61014201826b0d9d23562bb83c704060ce402a88d4940f0e345034ae38f5a017c09c8acf90e218dc3a7897506fe1eaa514c8a5080a192404e8a2895570dfc1e58a4992ea246c2ef4a47948e25d251bc17f031606243c788110eee22262ad8a3680bf017c3dc46ed81a2031c031405f80be1eb2347c153037a25d42df82751112110c04d80a50346057c34886a888870e6431586ec822b228c091868f0229043e567815e80bf2aac09c805f0f5229240be817f0316062408785df0eae1d5434888c305d2054c0de897506f21ed42ad832b08852b860b180270085043e45e810e95a715d42cf410f8f16043c3b94a49820a2b4a38bc1bd14921c5c082c153037a0412569c1bd148e0d3c0de87171491041650b87490e861a44352810481970d3c0a981bd15c2177c3ab87550d221a7446186a702da25d40d180cb07222b4a570c34f02a61c5c56588c30ece0bac2ba8339028500f650b881f00792b2e1e783d102a606f438b87490e861a44352889702be068c0d085dd006e19b238bc3cf07a2054c0de89750b7e0e4444486270c8a208438b8acb0bba1d5c3aa86910d4e2b4c0d14acb89ce137425b488982a62222535c39114d5017e555813900be2b2c3d48189159b2b343954adf86f2110e221830295af176c3ab869102c52b362ad832b14712b2e09c8aab14ee017a337c677104203c415a8408888700d40b1410f878e2b6a02fcad7115e1aa43a4875710e21a54333810f12ea0e440de85bf142e0d3c02f87a90bb6156c5218a9087ff191438b84b68063075c0ec8643104219c4018405f83ae07540ec8153079e0ffc32188210ce21984313811f034a0204337805e821f0d3c438869307721a343a4897507220de40de85bf142e1d5c35481d703b22b3456f8acb0bb600c64ba8391037a16fc50b81d703b2054c313863f023e048c0d2808100620004328842b087e110c0874adf83ae07540ec8153037a0f1c1e7882115ba189c08f84b1034a01dc3a885b10f612b763bf8a890ecd2b5e0de8ad7148f291c3a44adb8b062a2a56bc1bd148e21c431b873d0eae1aa40de85bf12ea0e441bc8a1703ae07642c587d715ae176c31f88030eae176c2678ad9894e27c256bc1d703b2054c0de83c7079e2084313811f0962069440180770b62) (q (ReplayFast.packedGroup 6 0x1ec08b81270f6101761bd83cb02a6177c2ed894d03b2075c0ce84db012a2082021c04302861ecc3ab869d02a61ea43b1805d078e15d41758a8906720c7c395877b009a05fc0b6405d8ec61d6c37f87590e461d5c36386910b4e155c0a9817700ba05f40bf877b0aee030c10e87a7057e11bc4a985230a3a0de408484a70ba208d40db82f0843b05f410e40c38aee1d8c26a87af0186002c3d382bf081203ac02a833900e5030e1a586e680bb1d6c37f87590e461d5435387570d3a1a442ab81531146195c02e837d0f4e0afc23789530812148c28e837914be051c253866f0ba2030c0db81a286fb0df43bd8a5910e61eba02ec76309b6137402e840700161e9c15f840901d603140b6877b0cb7015419c8964880f13543d7857308fa229a0bbc763039e07640eb872b0aee06440bb8407057e08743d344078ec608743d3846f12a6148c1c78149080d05de3b184d502ee1eba203ca5f0cdd0df63b181910aee08761a588fc80bb20843218a5f0cf201720a1c7b3043a0f1c1e883cf02a61ea43b1857505d62a2419c872b13de1dec18f84dd02fe01343248821028605b433a88e90d42228c32b86ff14be28d210ec1990bbe176c39481cf09aa1d8c3d7819102ed010e2d3855702a606243d980430eae1a4408ac9570f51010e02181150bbe177446983d109ba13543d487a70c5a001415f846f0d860df434986c9155a08cc100821c86fb00fc0c488ba822b1ea43d382bf08de04541e785d9106e101c23782bf007e062437d87210a46052452f840b01de291c31386c506f9045623782bf000a06242ed84db106e0454203c6910d8e05cc1bec2051559045623782bf0df61c844a98a5f0292045429240438086177c2ee83c70aea13543d782eb066a2092021c72b0aee2422015c02b00861eda0b9c1891276228c3134043800e017c342817305da18343ab86910f661d6c37f87590e461a740a987ab0ec60f2c1a286b90e561dec0bf816d14b2228c02687af10ee002c3d382bf009a054c0b089cb006a00940dd806f008603ac32d840706fa18aa35cc34507961c34348855b0aee06442d0845d0e261d1c00587a7057e148c28e86b9094e00d40b08163020e06dc4a98379105616943d8872d15351d1e2ad871d8aee0d140c888fc8e27156c2bb834503221bce52185a08d7301d4075840882e7001c34281990f561d8c1e585df0e52073c0c881728d0b017c003860d00b61ae400487ab07961ecc0c487570d22228c49d82830f4e11bc34242838ab60d04241820f049210ec122828305420b5a35cc6f30d721caa379ca870bbd1ae62bb860d05da07640eb87ab0f660f2c2ed84cf09b6135441b87af0d720ff437987a7000a11bc38982bf0d261a5436486ff14e91c4e237800509aa1ebc26783cb031224ec45186270e8e29ec37d86c704660854521845287fb15dc2cb8454805700ac3db42638ab6218a015c71305d2001c2ad81530b4e0e9413185dd0eae1a440158763068a0c0c17f803507fa1dec0bf816087fb0d142ad8577032216840b181b7085a20aa015c55b02a60cac0c483a505d200aa131c3a50b4e017c003860d05d2156c0a9871d04c60ff43ab86910ec61dec1a2817f060600d4022815f157206dc41543fd85d2156c1d285a70bbe0f1c19583fc8e3b133c1d285a700be001c30682e900b61ecc426826309aa064c3d785730de61e9c00282bf0e3a1d5c363892304651c762ef83c70ea2124c4e7426384c61eca389c00700be1c743ab87590d221c8c47b87b703120764174855b02a618342d383a50e561d8c3d9884d068a0c0c01a8263120a058c0db81bb1056129c389490582a606e40b148f780be001c38e87590e461d5c36386910f6e075c0ec82e90ab6054c30683a50e561ecc47b8763068a00aa47bc2e9074a21342d388a302a6156c49d874704c61c4c253882b036e057c01a8303060e0d040ff8aad0f4d213623787a70682235a131c4d304c51c760cc884d0e3a0f1c2ec88b98ec62b6c4f7484d8332016c38e83c70bb21edc4f783a50aee0cac4c7872f85d2273c24980470ea20dbc00885b1054e097a38ec5db0f6e1ca430687b3129a098e26a87b104c61eba30cc4b90875001e02f80070b721862370c8af0ead1b0646289748c2b0afc30a466d8b0622e21c0c3810cd91a16176875b0dfe1d5c3638005057e29ec32086bb1431001e53380070f59014615d84ab0a3900de002806500c600dc028466d80f20d72003c0070f6918562378aac800f017c003861886bf133c09c429b8b021552131c5810b4a157c37a405d8e8e2aa2015c84d0605001e003802b0c2a098c33687ab0316177c0eb81d914821ccc39d88db11d21bfc02e8ad506fa1014452898084c7062c2ef81d70c4628dc39987390e7623a435586c90dfe24ec33687ab053620dc313837d0806098c1ad8a6f06bd0a6e2ed828d121e0fe4073829b0f4e21dc3d7429b88e2001414d466d85d21c1c3bd855f0b4e257a30ac02b0bbe001c47b87070bbe1dec02d81cf0b0613b60cb81748573169442c416b8b4a1cba02ec5df03ae07640a981bb091e28a40af402b8f6a0f2c1e3800705da00ac3f3816b0ffa25fc3e4847100b905ae1e587e705da119c02ec56100b900ae015818d0b161ccc39c86c90796001c51b84ed0bba05ac3d541a7800a08cc54b823482d70634474893b0d4e) (ReplayFast.packedGroup 6 0x225c2ed84d500be0754086c559021900ae02f81d703aa06f40a989750b7e06fc25984a900560e2431a86450c7a136c2ac86870bb604343ab87550d4e046c0d2835980fa0d6431084270ca900ae0ea81bd0b7e12a425981bf12ea017c0eb81d90cf20e5c321802b0c561914338868709b6176c3aa86a702a6046c56481a48cf3054c1fd8443014a156408684d515ad043608b817d1536168202fc8eb037a16fc25484b312ea06fc02f81d703b2054c247809b0d1a1a9444b81a50bb6136c086401b80361a1a0b9c173006d19ce1ea83d3037a054c4ba81bf06aa0e1c1c481a30c4e19cc410875d11ed042e28e810b0a4105ce0b987b5037a054c0c588410e2d12360d0848d0bb9195e1ec83708c870e5c1ca8a3c8c6b0e1c1c48a3c8a8f19cc3a74173956e2022050c6350a8d00de01b80cb0cae1edc19887b30c1e155c36d8199078e241441281730d1a225c47b86950cce18d41fd87ab0f5e0f4c1ea857509aa190c2cd89ef0cf2120c51d8a390f4e1bc43d482dd007e019405082f48de3183c1d788bf083a02cc02341738f560f541e9860f07f61bc43d482dd0aae1b6c3d7857509aa166c24187a702e628e4395877b14aa27ba0b9c4d502a62b0c0db81450f6210940b986550eae23da378c1530aae183c3788a90920b0e7c2d3841d0b9a02d40e4466f904220dc33740f385d20e6c18140a1814203ca329c65307ad20960be8ad28caf00dc06587b70662195a33dc41d08460a8c16a46578aae183c32b877b154629642cd85730f5d195e30785570cf6195c3aa86ab0eae1a44332875902a615dc2cd859f08ba05f44518a3915361e9c00286f10f522b0c01f81b700ca01845578145018a1eac3d88a8305ba29f412788248de30ebc1738a328cf728c4241859b0aee2a843d746578332176c3948a4314a5045645082f6806f032c08a803682e7208423788a30cae05cc378867b00a123f601f806491ef075c479c4dd0bb9236606280f291930b7441248bf8abe0ebc45dc2e70605045606581150f6d21ee2a4854d063521d621286b4904b0d8c1ad807d00f20e0c41c406382a62922021c733148100de53b80370f66010c3da83c702a60fec38b87330e62227c4748699112e228c41288d30bba1e9c3b184d509ba1ebc199857f00c61ea432b86f107aa034c3d5816d109b0bac55e877a8de3190c41086f107ae0b74313820507060bca031cadb05ce268c3bd40438f6629dc3da83fb08da1c5c39987390e621cec47487230d92225c33388a31276213446985dd09aa13743d387af0afe010c03187a8909b11b43d3800510ea213201bca7707f606643d987b50e2e00dc3988763112e177c2ed8729039e13543d7866180aa1aca15dc58108b500de38b87330e621cec3d388970cce177c38385db03b2075c26d86430cc219e401b4063807e019406486430cf203ca021c005078e0c9c173898f063e0854026823300c60aec064804290eb0a4c14c8232909b176451e82bb0a3a09cc556403791d2062c49d80f3006d045653b87b3022a209442685dd0eae236c38b87b4909b133c26a82650f5d20960e7872b0ec601544794115822a1eca40fc97f0f5d04560c481530f6a11b42c4873311d204543f2c32f11b11d1e17388d68e4b0cbc412471788da1622389c2a704491b9e2b984548cdf13740a3866e8dc30e4425985bc87270e4c0e085c08d77082435d8640837f06fc361c4b50b7d1ae62b9887a8d4311ec4414685894e124624084908ceb1604453466f8e4a177232cc57f10b1101e19b8abc87fb160c43a42bd85fe0114340413581be022a082c2bd04e61472065c0070f71010e0b98820807b04b40894007800e1eb2018c1d903ae19243698395072e28f40ce84b5029211bc1608520805706f43468637112e1d3c2ed89750b7e136c1ca8397096a28f2003c02b000e00c42038aab037a00f402183d1079e032c1c689750e86225c2ee800d82a61d0c35281a1026a006c32188210d0e19c4552800c819700f402183c715561f341fe817f020a032a021c1bd02a6177c3ab87550d22230c3538975142e068c46a8391071a190432c8ae0807b010c01e85de880f06f40a981d903ae1ea4395838d12ea1d243a1874d0d22225c37f8ac30ec6058c51483c707962a243d541f983f20bca1fecadd0f990e0640f815e80f70d2c03d405f947a136c37085da806300ac0de85b9000e054c02f82ed0c3600c41e383cb07a20e0401e83fd020a1c5c3a487430d221a940af89ed03450ff60bf87e4807b054c0c4803d07962b2a1c0c72b0f5615dc1958adb131e1d8c397818906f223b2018c55b037a054c01883811556177c3ab87550d22230c3b187ab12ea0d141748ade8703156c39587630aee0d140c889b886fb13a410c89af121d00c60c480311556177c3aa88c30e2d00c60c48031159d0bc610783048063062401882f10bb6010e021875685e31cac2bb855b148622fa018c8710d1a2324267834f0e561a4c346863707721a9444b874f0062243c1fe87ae843b009c482811a833b052425a851e82ef25d44b384028287054c04e8162822f15cc2bb8784821316c443c40c38656025623a89f880871a440c488708057001c02f802b00861eda03dc55911f9017615f84d50a39010e30680430f66054c3d487ab07960b741bd805d0eae1d5432a86ab07020d6c1ae824b00fa)))) (q (q (ReplayFast.packedGroup 6 0x972586c50d0bfd2c2e05980f89613152c24f4b07843e0c6a582c18b0b1127ce4f985bc960713f42fa4b018eaa209a57fc2d5083125ae2de856d12d500be017807e95fb0cc418d482d84b220b257dc8970d12177c2ed835b02760a5c1284af984f6097a379c6f30b792bde07281ee95eb0ddc1b680b101152bce01f8ace95c717e457185f4940f281c3e783850fb92bc614f827705ad2bbe029831e95db02e40e64ae783d62b9a575c3f515d3141c2fa4ae78a1217da572c13f0a2521ee10f887a95c703944334a4d83da274a4a2c057063d2136231884c86b30b741ac402b831a00aa288c56b1499010e2b080428a1f15ac4a243bf8a1e008428843bb877600441df40378baa00da15ac1c5056921362b7884c801b1754006471788ce1c5a1acc15306b1001e2ea80068087131c0214945884a251247dc57b11f529d626f8a7493db16c44f6463b8ab218ea4ecc5af13b126e62c189b88db7156436d48bf864e22fa432c86508b12b862c189b080f715dc0c8807a927f075449f4adf8b82101409280c9013d2b761e5837f08052b5e28e88950b1d2ade0968ab695ab16cc24f4ad18afa2b42319c0050c66255a569c55d0b9123362b283cf11992a4e2378a9295a307940ba4acf837a0772566c3cf121d1b9e0de85be8cff11d437341118cfe0442565c5570b91224e1758892959305440b74ac5871a16f2560c3cb0bb52ae62d4895e956f13742914aaf8b5e1552555c389070e189a1cbc3970b812aa61ca820505e52a8e0c885a0924f13740ed886089d713ac43049018eae1d5436e88c305e616f42e9c1ff124d0a76480898085230a4414e851c8b9f174c2a585ce82cb00fc0b24aa188d6288a54cc0ed08092a5e1ad848b0bb526fe25489be95230e142de4a8b871a25f24f0c9e1071a1c7c53ec8c312f929ee3bc87a514e21e7253ac56b0bb929be2d984a294cf142424f412d825a23ca52fc5bd0b8212cc0e0863c94b30b9c2ad832b05fd295614486a494a70b8c54c4a5181560232527c3b30d5b16a42e685c9038e132215ac1bd0386077c356863c813f29ac2018405056a027c41e49b5936a209a378c2e90de21d42524c1b702c9291e13c825c948702c40464a41830615a40a8884283430a440d04a3f8afe116a4a3c605128d248649082f6947316cc282849e946f037c0464a358abe1552519c3ef063d28c61cd83069453015c0bd4a0d899e27c2505c5a30c0617e24f6c50707e217fa064c0c70192177a4e2c5ff0a5217e24dcc055066623924d7c56b0195268e1c285c093030b741c282f491df184c4774967857e148a019c03b006525961c68974924713c430f49058532111a475c13f03e1232e2d485d081d703ac03748bb89a6177245cc1930b3d07761c085be81a715b40ee816d01a6177a361c1c30d8522ce1748306915f0e542de419b8336110a450c5710bed21562a885530be91c5e2b78101030e232c38b484d89a21094459484183b2283241dc605133120de19b831e904b06f43a2475d83b62844430474f89de1a6a379c6510e851bc615483748dab0c9c45d46d38982004a354c5cb0b921a9605e80128d2b0b7452d468f8972127a340c1b50cf302bc0e646738a9e06d2337c51d112a1622098c1310231193e2a1815c8c87037407c448d8b5e07940d6442b8c4e06921acc1bd070a057c45082f486ab15ec10ec3f50a1617fa0fcc0df00b1069614c81a181aa20820b9c16d026e05ba0a1c303060a02f4340411b884a20ea08bc3d3121d043605c804680f31ed455b8078821711c451140a98642026e156822480f3003406580370f6e0cc42ab86130e5615dc47840438422261a01bc00d01961ed401b8153031606dc41f8042806f1edc2ae84c5006d018e16e835c806f18441d985d28063154c30885cc805700fc311885502bd00562358586801b00dc0658173002a1ecc0158331006205f40bf8063037a054c03c87490e861b743528897034623dc2ee88d3019e134c26a800d10420d5416e865503f210aa03cc03102fe06241e386730ec621343d5406387f601e43aa85dd0ab2018a03cc1bd02a6230c35389750b7e06fc33981a30966026c221406389aa045c379403191d600c4031868d10e1018e4ba8397037e0e543228687037a16fc25481530d4a225c0d088f7023500c61fd88eb0ce61a3a015c331002a1ecc01581bd034a1d243488743112e1d2c391874d043a0fec01884b3096a12a4031810b07a628f4020814300f202a2085c21d03120f1c3b1872b149e1eaa031c385021900c634886dd0bb2075c0ec810b052620dc01886490da60d6416e848d058211bc0ce80630c4d123613582f286b307640eb8652843b23ac0d2c1bd12ea16fc1c284a9021b1cac3d887ab0ab215dc02fc2eb121900ae3d9801500be06242ec83c70f5200ac3a18897117102062bb89c480bf00543d988eb00571ea41e381bd07f625d42df81bf06f212cc01580930aea273c0238a8b0e5500ae22183d31479005e35487570919005619881bd02a60fec3d9802b0bbe1d5c3aa86dd0d221c3446186a712ea16fc0df81a1034612cc254809b0c561914313863d115e19c434386d500be0e1400b811b154e005426e81310caa0204000803b0c9e118c226866f058208a417b4017802e006410e808080bf05fc04d863d02a60fec0868359088500ae3d9802b0e86) (q (ReplayFast.packedGroup 6 0x2e340cc87b90f6a062c5828c1b0e661ce43d7864b0e1e2f9c2ec80d50f6210943d3850f0e5a126424a8219026e047c00d8118983311743dc8b8d183230760e787b518372f145824c19944206b260bc70f112e2fae5f58a74982b1fec3eb87c70f161dcc319c17f02a204043194bb1873a2ec2609c7fb0a1e200a608c72b0f7101b6005806c981f1f3c15f87ba96eb286c20a8b74981b15d457e4be797ce1ec25b8cb8b0ff21e240808b7098171e0c1c6877e97fb2ff43f64c098f462e640654b2f8af22cba5f4cbe90bb52f9e5f38898980f15c42fc4c058ae2181c4ec4c038aae1742600cbc90bb52fd65fa87d497ff192c24b4bfd871a1f4a5fdc70f14e125c64b8897c979b0ba45e685d313be007c5be4bf98a12008a5fbcbd90fa12fd6405838d0fdd2f665ec87fc97e70c6c10a850e97e3089418e4bef8b822fb60de8790978716f45e187b097970bac1ec836c97432e843c84bab801a1e4239acbab0e6a2f2a5e7c79d179e1e1a5f5c4df0a1e1cb42ed8137053203543294be98f622f9e26f87ae97cb12a428f4be38f3a1cb43cd479f801a1e7a5f0c00d0f3922a617588a897bf1e8c3cc838d0f292f5e5eb85da979f055c0c38bce8a3b16c412d83db06d9048e29181230a3901b60ca806c97bb15440bd4bdb924202944c94bd9871a1faa5ebcbd709aa1e24383879e97af1e6c383878497ab007428b45678af2159a5e9c54902f52f462b18898979f075441a4bcd86da0dd40718b7c97971e8c3fe88050f1a137c4134bc99792135426987f697931fe426f8800978f254c3d34bc58e62225c5cb4bc389521eca5e0c57f06352e063c7815117012efe0fc831c977b0fb45ba886713152dd61f68b74977703940114bb98f0e12a43c44bb78bce15525dac9750f412ece0c3883497630e840094b9f92ea2e7c2de4baf8f2a00343ed4bad8b6a26a25c9cba910222e4c2c4401794ea1e6c0a981bd002e1b9a5d5c8050f1a29c43fe454782a6151a53dca7b0f352ea62b18b8910212e9e3d0800d10212e963d1800d1025084e13c821297471e8c409880f1743158c0064b5f8e661cc446188970bba1e944038b5f1019068e3d0815303452e7e3ce84a90f3d2e7640384a910192e6e06587a49733204c2b587fc972f1ec453a87ae972b00840f74b9383061e3a5c8c10102352e3e40b87b4971b158c3fd856b102101d60fc8b7d00e92e2e5bf878f0ade1ffa5c4c5630ada1e2a5c3c1e703d2008a5c2c7410b112e0e09f849e970320440c587ff102220d43c74b7f8ad615b43c2437381d203841b7c36f0aa60dca5bec0ad01151cbe3978aaa96f7225c53a49219242161a5bcc42508912dde212871696eb0bac4c84b738b5a0fc41b94b71901a1fe4478880096df18742e44b6b8b7a1ea45b3c38d0f5923e62bc88f8964708fc13f8212926715fc190492b810e02e40d946f181ca2c8a2f8c7fd070a1f7a25ec5b30979162e2b1858a8bdf07440e988208bcb03fc27184488ba70ba437889df06e9043e2b18307006a043a2c7c4f309ea008a047c2eb016224cc047828904f629ba2b3c5010acd08be39186c90a3a174c117456980a6008a2b3c5ab0bfd158e2b485630ef5019e03380588acb1d2446d858e8ac7159c2b2856313a617942f78b670bf62cf40bd45ef8be217bc5b645e58aca158c2b389d30b0a17945b78b6b125605ec02a819696df15942b18b5696d7158c2b28a1f0acd274e5b589d30bda17a45b6c17b062e116a4e9c9d316d60fd428689d696d72d9c2ff8b69967a1aca5b3c1eb03da287a2a3c1bd0dce151c0d14b658112008a5b1c18b0b1d2d860f680228acf159c3d74b5f837a2822583c329160d2d761828701008d2d6e1f3883a96b300fc3c883590f6d2cf602b8b3c96af07b45144b5584462d4e0f081e3004515962b287b896a302ec0234b4f89f204e25a6c2b101d2217a27dc5050a06008a27cc4f909f6008a5a5c14d0a71287e011850b143d2d2605a80f893ef16b44fb4b478b56141c2ff4b458026084417f4b43802202cc16a841a9683230c4ff48e1831e00142c788e100c12cfe19f88e306052cf6285850d00452cee10f831c966707942d785fe92231584488432393b22ccc2fb431d863a0c8a59cc9cf14b202e41438012905b0ba43a8882d06d92cde0c88008955715d4195898e94bf168c3028a1a8c87108c32184189343155c2d48554925716040f5817491ef11b433748f189be268439646358c2623c20ecc475087506fe2b287330e62230c44b88f7155606fc26d83d3125506fe0ec81bf0c6a192452f4aab8e62225c47b8733118606fc2ef88d307aa19244108aab14bd2cd61c4883c966713f40114b3188da163a597c50d0bed0fa61f48022965b071c0094b2b8b9a17240e388329653154c42246ad8c061ab2527c611149d2c9e0d68b25836a02bc51b4b2381be06d210ec5530aa2087241ac56708ce040441a8588881b10341dd4b2185ce0cb41824b1f815e023258ec5b109391c261fb83f50045112e2b787090d32112c2a1816e963715444884b19883a108414082d4962f0f8c2d78a1b131607a443380590645274e2fb85f511f603a44e94b158dca1eba589c1eb02f527d64fa851c96230aac534c2eb06ee224c1b68a19816204d2204ca1914d21022455c3311155244610788d708761c04488444b820211a42254b0f854e) (ReplayFast.packedGroup 6 0x19420d8c4c504ae06c2136c4c5073e1844569403791b61b92015c02b051600da0d2c18b037a2ad42c4402b834a00ac14587a1171a003210dc29105321c84386850e834b0a2c0158b8d034a1174218821a847b0c9411e831e8437089c4d4879f13a2062c58287390e621c3c44b8699001a1e6c3bc84d50e2e040449380d30bb6109c226829904350696015848683372e3422e8ba306d2059c0068be10f3e12a45e4879b084a062c40d866f11321ccc39c8b5f11861c3c06a8a0912fa179413682b480570a2c015803790261e945c68153037a20440c5845d108500ae145819b097214640158037101d058e31686d7058900de3d08489171a01e401b8691141a1e840a981bd0bba1d5446186a702c62ed446a85bf014a09d41ff41a385d626e43b981891586057c3eb80350ac228c201bc757141a1772015c28b033612e4240845d171a00dc5c6834f034a0a4c3cd81bd02a6062c0658a2307f626e4399876d118623a401589750dce228c0d14293834a2e341498a0d0316288c398889705910a4e506818b14461cc444b87390d920ee43c98167113221841e382930f320bbc3b08adb17be0d92177c3cf01aa062c51187390772001401e86b0852703541a783fb13721d84002803d0ca60a4c10c8232807b03fc01e41a5971a2c14398889705de06943cd42ef971a2834164c07910c106964e8818b160a1ccc47487310d321ce43878779020220d40b781db141a2264224844d034a109c53f8624858b08c4119826b0589066e22e828b09022e341a7819b0ffe20443d28b9b1026201c0a981bd07f6062c0ad85890e66230c474887512ea1b9c52e82ef0347123c13a844283372e341a7819b0ffa203c014c8051812062c1fd80290b11066e1648b8d002e1fec40187a100f2032c0de8a7505d60f643aa83710d4e01dc0d140298e72305c3984017971a161c1b48b8d069e1ccc39888c311d21a9c44b8017019625d437383fb04ea06f403c8a5d031621842ef88d3091e066a00bc731112e1ce438787331186236c3c9879b0f3a2f8c0c584df002e143c44c82150532085c1e380d514f20bac2c18155064a21d40268055005223843b04369971a2c1439987390e62236c461870f112e29ec5c68369077e1fda1b4cb8d077e2f3a164c379171a0b2440887a5102617f44ba42c9971a0b2401bc0370f450b261bc8b8d05921fec4018bb50f421d0c03c8b7a85930b240b38379171a0d3c2c387330c5e2e3439987390e62236c461870f112e17041b487f70f360efe03c801686d306f43ce818b09be2fac21284af0bca29d444c83d105690d962fe8bee85930de416441d593a21fec401878b0f4205fc538810103aa2722164c2c90f4a204c3608b9285932e3439a82c9160a1fec401878b0f42137c0de863885931ccc39c88c30e1e17040de8a7a851710bc00d41a98c961252098c4310592006c09881a9039a021c0da85e7121106a614581e703522e1c0a68b7309fa0a7c29b428b86d206d2098c433026206b40d9852d0bce021c2aa801306d60a2a164c43105910c661f88b028593006c1648a21036606b41b28bb68593006c5108131836606b404381e7170e004c0a684fd059214da00dc01b0262216c0b581c70026096453742578a5227c20d8c85b15a504c63dc87b5003610cc2ae81b1077e2e3422e848710b62dbc2e881c70316053c009858905961cc4145889704ae04c40e78b968363006c2ae843308ba06c4408885b15a6174429685290a5e06dc0e38a4100261e3c145825716a604c20d8c7b50866006c2ae848100162e3422e885b15a6174429685290a5e071c009828b04ae04c40e781a903620f1c1b3885915c20c3c18c819505fe01c44678b8483630bac45a4131836a05045b2401b803604c4537825904b627c40098517010e2e0c0da413180362e340cc81b11022204c40387ff101a13442128b9d08ba13d4461864b12fa28243618727092e029c13386450d0e04c408d870f0e722c1227ac45d0e662c12279c91d0bb910061bc824b06d90da604381cc836311740d88b8d183906c634081ac8037006c0d8840109e6008c04481b5039e078c5c041b18362006c279840109460da401180e9036906c600d848108ba06c420084f3004602242518259002613d40da892b105a1bc40f180db00da305227ac013017a06ca0d8c01b171a06c2279c4f513e112665c181ac836311742c38731112e0bac20089f1099e13d443081cf004602241b88a210361102638983248803096c2798b1c80371ee400d83c709022e34219845d07b20fac1f784990ac210043fd880311e204045d6878a880312642b082eb08021ff43e087f70fd6008c0c581290b1a226439987311186225c31f85df0746034417f8307065a00d4470876c880312642b082ed05d6161c39987390e621cec46d88c30d92225c33386ff0bb6177c487813b09be20143e187ed13ce29ac1d182ff060e0cb401a876f11c2001403280d10812208420086270d17070c2e0449989321fec3eb87c7101e200c3f8838d09be176c3ab87550eb61b7438688c30dfe2aec6098ac5142e2a7410b84b1107112662c387330e621cec46188970dfe176c2ef813b0932137c3fe87d10fd618fc5ec8ac68933177c2ed813b100a1f0c3e987ed071a2b7c562414b8c921a2c0a5411f87461d4200dc48108ba0bac60c836d0496))) (q (q (ReplayFast.packedGroup 6 0xe042e040a1814224e211ec15104790fce2da83f294f70d9453d4a6b802213324b3c46112cd0da6283836893db13443d847c993da29aa3c6c78d00f61f22296c4a709521fb41b2852d14f52a162ac847f0c310fce1f98a7f83d217e253dcb8714d729ac0114a7983d229ae04484e294d3177c2ed8a61839e133c42349db890a0d2c2d0453993121dea299c53913b614ca52ec60709fe17da292c4d10fa5148625c8b82887f149421f8520871f01041c782f48c7f139c31f49d38afe274a4eec1eb13b92626231898894a3143453048b18ac622c249bc5ad126d00ce0aa80328e4f14643934a3194aa2ce2177c5ab05dd22ce2bd88b294572dfc00648438ad6210a50fc5b3036528762d789cc9433156445c437d8ad60df203ac0df00e928362b18b8482b7158c0ad49fb8abe0a6a4fbc563173527d62b18bda93bb14345b648e188e2238247bc56311ed24862b18920817702ec5a148f18ad623c24e4c57b162d112e080844a904b158c41247458ac61d12354c55d0d511a5e2b18696938b158c55f49958ac626524c9c563132513d61ef84f4864716bc19149558ade25524d4c5ad16e912662d9849885fb0bf45e649898ade2e424a4c5ad1779179621285e4927b15f450f40158ac6005249bc3ed14d121962bc886485c3054c567403385c200ca0a1c561028518c62b186309257158c4c4491d8ac624da136c56304d924362b589fa86cb14241b24727887a1c9a392c57f0e4923562da892a919f0b9c58348b58af62d5a459c5ab15d522ae2bc8b0c910b152458d48598aea22aa39bc56d0e6d188e2b186228b13158c2c441b1874a06c2271c5b30369035e06b8a5089af135c41043f189c6040c5bc43978c0615f41f88999072e282a416c18b0b151bd625f882c83af26cc2ba8559002e075c19885a102fa166c30982eb0dea216454485550b621fec4428bab0ad61eba442c7a502a6221242cc2eb0aea075c198831f009a156400b85a10dea24340be87b90f222e2c42c48858fb61e943bb8b9d15e52166395877b172e221439b41d78f6e21642ac857505d624340eb44f18aea13c20ebc7af0f7215ac00381d70f29226623484630f89217e2ac805e83af1ebc3d687b90ad60e345f787430e9a225c37f88a517d21ec41e8842509be1e4444b85dd04ae075c552882090b715642aa48598aea15642784857850a10ea421c4df10ea1d542ee48358aee0d24551482d8876200e10984a28f2716342ff471796ce2fba37ac2eb0aea0cc418f8afd0b5a1824571418183021d8a11ec17f0499005e11e85a7002e120c2ab857505d61a9c2ca8a2a8d83032c3c8466f81961e6a11ec017047a19bc2d6855b0de919be00b823d0ab60ba43c9879b0ffe10cc337800717162a241958b5c847b1c5c00b86c1090608f2360c7930ffa1f443cd87170ff2005c3ff8153037a20b436085b10fee2f2450487490e861a4444b88270f0a2b0c40146c1802e120c360482d8f261e6c3fe81bd02a61f4400b8bf712ea1d2434880cb15862e2c401ca890ed91bd62b886f48f271c5c00b8483047a1e4a3fdcb9917491e4e38b87910f721e2e2b5800c8ebf00343dc423d85d616b400b857104791d463cf880c8e6b007c5ea472797921344403466f85d20e6c19e82fe84ef106414f827705a908f63538595180e19bc4c5823d15d6217a38dc9f50b791c5e23f80168dcb0d2451d46a785d61a9c18f46c18aea0cc417588e50d4f0c6c38986448d0f1f4c26f87da8cdf16b42bd898b0bf210c4572464586da28641bb46398e1a1132317c7a912ae1d8a2fec2ab04bd179e2ae8833039217422c6c01f1729161e3bf89390ebd14de00f801d0a2514be199805889eb1b4c24d83a109e914b62d68507143913d6042836e886316b41578b10802f10c400b857b002e13c62d68908892b15842d6896086d3096c25242c5884a1c6a149c64b0f62125426887b282631ed400b82c5002e0a4c2d6842f02610a4e00b83ed002e0a4c162c55d098a0b12149c0170b5a0a4c2bd89c48117035c055808a8527005c1b4829283df036c0f7448f86e22be41bb43a389e21a3a1b4c7b70746158c00b860b08ba161c399818b06d2245c5ef43a3802e10cc2d685610746123a1b4c369118a2fba247c751116603845be44438af627da191c1e50afa0c8a204c57d16650fc642b857d0633007c01084fd03de17ea149c5ad05d60fb42bd82930632271427f823d00450efe0f585f6872f13fc5b0423d87da16b407280e106ee15ec11e840886d3158c22e8b0486cb079c42342ef8afa2b9a164c6e70f210b1642d8948852716b41f6898a8523151417a428b8566106a136c1831279095e0a9865083630ba40d841d582a61e620d8c55f05fd06962de86e717bd068e05d80128337032c3cc4079838a0e5a014c0d7015603e200dc2d1065e106200bc0170036169c4098811069e27745c6845d0349005e00d85b5002e1e842d385b10866117401487fb1006137c4078b8d019606f40a980790bba1d5c34881a280532e340ea4017802e006c2d385b50b62066a00bc4810036169c2da85b1171a11741a7801700521ff200dc7b90f6a006c1458ba080572e345d3401b805609b4262801b090211740d88b8d01961e843cd87930f3a1e640c58b0509be109439987390e622264474870f07a20f3c28785e51042085c3128155150a) (ReplayFast.packedGroup 6 0x54136c73311861b9a130c26d002e182c1f682430b5a0224011834d04c20a9c10f8bcb06f21e9c49587b2869b005c1ee85ad06990fce25988ae87db090c00b83dd0b5a0cdc1758a1b1316022c011886705562524218889306ee0ccc0f281f8878b07a4044867307e50d360f2840905560abc4d48bca866f005c30287b6848716b400b83dd04860bee50d813f13150a4e254801707ba16b4461864b12fa1004162424384861ed2136c57b05d6005c1ee85ad06e22e0420a831a84870bac00b83dd04861c0c00b824315a226e40cb4243802e181430582430f6e09b43d987b109521ebc2128293053f1ccc58a4293802e16b446182931786092c1bc8bca84db1edc1758021002e0f742d688ab039e123c03b87b30f6212a42a342438f62005c30587b3002e181400e8261042a1edc2b1826d08be258c121870a84db005c1ee85ad16661eba130c57b05d6005c1ee88930a5e0c6a121c8c3141206dc418413589fe0efa098c5710a02267200bc5ad002e01b62b88559121100ce45a8022802f1ed42bd82eb07da16b40368033026a0cdc00b8131112624dc02a829f0aaa144c21c824282630fb4175801f0b5a04c209ac3ed00da00cc09a4131854e2bd2019c495135601b42bd82eb0a420fb42d681310f920794204835509fa0aac157836d06ee224c18d837900ee021c0268055078a0d3413082270a5a00cc3b8803f0c46063434b8733138a0b7c44f82fa806714843e4882d092a14b4399873d113e230c3fe826d08be187c54580330ede247401f85348c3f1dd448e803f006614d616f82fb945e0bea296c7d90fa620643ea8b9d12f909b63f9852d0b7904c61f6857b0262224c02689ab00da16b413684430bf213f430f426d839e205c2c587310d3209b43bd4131935601b42bd82eb0a420fb42d682af054e088c1508a1d06ee04c40438907029a14d219bc01f05d61e4a09ac4310b1a110a036c57b0a42008c5ab806d066e0fb429082eb0af6008c4d58a790b5a248c07280e111260dc41128379026a2dbc39988c30a572fbc3db45138af612542d6834d0d4d0cde03683ed0a5504d6029883680db148401188b507da1484175857b004616b442288a9092a0fb429082eb0af6008c045806d0b5a110c28988450f52133c3ce8135063e0cdc5b787330f6e230c38b479d842a1ebc2b188170b161ce43ce870f0a821e9c2328446915304d4454451387da1484011808b00da16b4589408b85d616b407280e11702224a036c3ed0a4215ec2218a0b0a262da4290844307da15ec50585130b5a21141758023092a04d42478893063e022c0428221069a012c036484587da148401180890b5a2c6a295c5ad0a0215e42fa88450c3e14ac22a48458a0221125d6c25b0a0e16b425249238bfe248c2fc452b8a0214aa5b0cb610acd21162d688448f9315f40f287c8972300ec0b04b138af217fc2fc84f70c3d273627b8b128bfb1ad43998b628a430fb424a852103ae17f423a8b908bfb14841f682eb092a075c2d6801d0a1a2c1c2b888ab0bea008409a831f0b2a2c32290c7b50b5a17f428489cd0a42110a4e6c5ad07da17f428489ab0af627322fec5ad07da17f427f8b6d0ef617f45d68bb509fe110c0e787af0f222ede0ab8bb2976b17f427f8b138af604e2381c0210b5a04d458945fd93560fb40108bad0b5a00742bd89cd05d62bd424787030bf92eb60f38bad09fe110a5d6c9ab03ce0fb42d6857b0c3e17e24d5c5ad0af626aa3fec7eb0ff21ff454587f6900b11d422c47a3902e162a3cec7330e62230c3d787a30fda1e744b288048f4710943d18bad071a2fba1dfc57d077d095e12b8790975b095c3cc4b9d8e922e6646d8b62972b1ccc35a88e90c9d2e4e60787d496e72dcc3e0846b0ff12e4600e8579161a159a5c0cb8106ed2e164838490962715f45894b81854e123a5bec53701c217fa418c5ad106109c6138826b08051e8e12b87a2848700241214b6d8afa2db25bdc56112c12dd605c801296e7117c23287c496231d24535c8db0b1514ae29589f08f270fb42bc85ad16221e4a4efcb0313be10ec535882e96df1d042c546ad8e66162a2a3c7b70a8e1e42322c55f0d5904d6322825f091e004409a47938a161e4a588cb1115e92db60f585fe96cf120c4884b65806a0de418140fb81f602cc05b830296bf0d0448849e388fe278a43fc55b090621fa5a1c5570c1e166a59cc50509492cce0f388aa91f323e45c349319262008a4b6c96d0bb50ab615682b108a5104609e8454881f103c208859a963b088c6064b1b85d6123a58bc01103992c4615582a705752c3622c886708a9145609f8514960f075c582c2eb0b6a15644314b0385560a9c2294afd88aa0abc22c41d78ab2075a57cc2a1084126ee2ba83310c69075e27883d91376075a24bc425092d2bce2ef891b0b7d2bae1898bdc95cf2d4c5ee482f905e10ea570c03d05692b165e485dc89e315642788ac48d0f1a1c3e844cd851213324ddc5b513752b3e29d8531027a053216bc05700450916123824504fe0b5a562cac5159e1ee256fc055032201c2567c791135e1eba44cc8990ff211bc3e04ac78f4e27843d84ac58aea15642da890891e31ebc47887b0957f0fac1f78022956b1ebc48687b0954b1ebc3d8810111e12a8e0fc8376953b0bac18d871306d92a265c5896d14c925464a885dc8703)) (q (ReplayFast.packedGroup 6 0x153c2a98547063d05b62a584a7102e17540b48473087607fc25784b1005a1dec2b1858b0e661cc444f889705e61ea4021809f07a60f540b6886103b620843138093002505b62a788a6813f1cc444b87330d562a5a016c8170ef6158c01687910b5e16cc2d485b50f721ec43db87ab05ba1ea40b687a703820c9c2c587ad0e661cc439d83cb06fe230c44b86ff13fe170409d8a0f013d070640b802d0f2216d43d585af0f7216cc3d8816d0f4e11c40e0409f8962027a0e0c54f0aa6205c01687910b5e1ee42d987b10b6a1eac0b687a702d211cc0e0831f078e229c5e841c1902e00b43c885b50f5616bc3dc85b30f6205b43d381690ef611c402685450a9e158c2c48731112e1a64069817308aa133c5e883d314a619320b6c2dd0f5220140b687af103e21dc23d853a82db153c26f81d30a6100b62a288170ef6158c01687b9002e168c3d587b705ba1ea40b687a7100a07040e985890e661cc4461869903a21eb4456897b03ed074e2a9845d1221074634289fe838300b43dc816d0f4e005c3d585ab0f62168c3db881709fe178c18c87ad0b16294c39988c313fe0e4c14f416d805a1ee42d587b10b461edc00b87ab102e1dec0b681cf03a607440e087af09ee07dc3d6837f0b161ccc39d88c30dfe27fc1c98891096212bc04f8627079217ba0fbc60b07c617ea0e0c16d039e00b43dc80170f560b743d48541102e153c2a9856308ca162439c870f0382182c19383e30636253c2fd41c1902e11942c48733118600b43dc85a30f6e005c3d581990f5a0dfc5f7416d805a1ee42d187b70a5a005c3d582dd0f5216ac3d88545102e1dec2b1816d03ee01343d788ad08ca1eb42c48a5306fe1ccc13988c303820a7c4ff452d902e1a8c39e823188e216220fbc02d0a5a1ee2016c545102e1dec2a785530ac61cac3d187390e621b2444b869913de1c1c469873701a6133c50883c7009a00b432f864d064a0c7c02d82150d361e9c40c845508ba001431481f7046120662ea88188d37201434d87ab0b622e5a411c473126114b6239854f12051066296841886330b442d7854f0aa60cbc1f18319063e108406c802290271c943d6416990321ebc23287b90ef6158c5118731112e1a640b48b971162177c2d987ad078e1e441998737009a27f20b4c7af08ca1ee45118731112e1ce4387877b092a16cc3d88ab50e5a0f2c0b488130f5920663d784650e82208c40c87aa90471ee42d885b5092a2f1451148198ef6153c2a9854b10321ec44b48791092a2eda40cc4650f721dec26f8a23134a1ce439887ad0e1e225c396886102d2204e2328a230e66137c2a7856310ea14c416e83270f51061e5388851030d201616e83290f5104ee2ed813b0bbd1ff615f837f0e350bee01183e715d107be2ae82d70b46297c1f182fb0b1a07bc58c42d78b520b5c41983b5038e17323e4c609151d1e7625f85a515a610ec354c2850d5114961988b42856314943ea40fd8b1a17dc15885f88123024407e80be850f0a1c17f4793804207c23a9c1cf0bc11c66195822108fa25fc38bc75304891c0e1f182fa8dd712c40e185be872b0e542ecc4af0b790e6613882f282c700140b141878ac6061c080893e8533243c2748299089909d62a2854108ce25542ec8bb282cb1bac13a8165073109361bd82dd04991a9e11f88fe8c470cec44d461f8c361b6a2e1c305050a273a2d6c1930b4115a6110831c8acf1f6c1c688128a670534299454780a624c229dc57f062e116229ac009049114c616d8a2317a21ce41e3870f17e514be20c84210a5b02dc07c42d38b862d8a139c8c70b11028e461889f05ba268c2de82f3024a028c139863d001e1c640ac852d05a61ad2296c89f15761882079c33d01e514863638aac8a2706cc0d680e111d512de0e781ad092b30443c8448f8f6e0e143d444438ae6201221cc6130662166a218caed035d10a64f7879081530cac17385750151105600f80e70803089455543ed85ce156c5ae40a98152237a1eec3b30b990f160e781aa86d327dc4084219842e0864411434d940e1f9c3f9837b0fb10cde1f08b3a85af16a416b42fd8aae183c16bc3b30b910b4e21484b684bf2c0c12f42c988ee10ea153c2a50562108211fc4830682221209ec2430876008409e823f0a61090e21d8a130a7608fe11f82d283d715a418f40df8e52246c5f740c78a0e140411240c58b4e0bf2045c0c7018a05b2036ca6b0ead005e2d6806d0f6a022c2d683690116037c2d6801707ba07ac00b83dd0b5a0bac2bd8a1b05f6008c07280e111ca224c1bb832f0e2507ae2bc89bc81bf022c5d6808b01be16b400b83dd048607ac16b82a6848714245b641eb8ace07ac5b040df802e182c04582430f661dec00b860514f60a9c3db87910f5e055c22f80df0046142422181cf1765037e175801707ba16b402980df141a0dc43998379118625d2153c57b002e23944498261865e0892121c0170c161ecc045801714f60cdc1ee82eb0e4a14043d380150e66230c56c82c881171ed400b83dd0b5a0984153808b0862262a045c2610486005c1ee85ad1436022c01142a784c2090c00b83dd0b5a0f1414982eb1436262c011886712920aac449833315450a7e25784b10c810a4e2be81e50bf109863d882eb002e182c1f682610f660a9c3d78293053d0a9e254879105d6005c1ee87250f4e) (ReplayFast.packedGroup 6 0xb6c2ba830d047a0fd46038b470c021824050c34d0f5202843b142b18bce1fb211ec30d05ce0bac2a982db056208f460343f78f521d8c5ac87aa847b1824300834d0f521d8c11e877a85630c342a9854d0aea0c2c1fb802314ba22e41f182e706120bac3d783c705b618042f4834d08a617fc29687d50f9e1eec3e987cd0562118431bc4a90ff914b629687ac8bff202c3ba87f306be1f62296c7a701421dc44f0876e88a7154c296430d95d60c2417385530aea301c2ff86010c0e182445a87b7061a0d562838bf8861b1ebc3d487b3158e1eb2184c5530aea114c18483550c6e22ac01188b50aea064c23a8095061a116231bc3110bd2116a229c6370bd6114c382ca4d04460aea229c6370bd6114c2cac1930129114e2ba8595061a114a31bc55311f629342a685750326260a319c7690fbe1f343de86330f01179e31b87d285fb10bc17e85e68d8b0f2c1af45e785ce0bac23a813d0f5e1e9c3d487930f550aa62ba8557027a169425f873d08ea1b140eb86850c02165430787050552049c29d849f04ba145c008827b003a04fc04684e30bcd1c162d2871312b50aa618d832101ce1c141fc82a909391b162ba85570d891cf62ba855704861b1617389848487155c121467d87962432331c5a9165518de3b786950fc111163b687df14b61faa18cc5a90c020c62076c7b90ef615b44a6842907962c1c3d540658672155c2ba86010b46271c60380650f5e2a6c432859d03da064a032c32b0b46180460389c70e7a1b1433e866306621eb419c8763066a1e9c3d4813d0f66155c21e80650d0a2b92032c461087a005c3d586950dc618dc36c803f06f60b7415f828d11661ec405084250526095c3c88005155a062403288a30466081449d80ed0c7a1114324814702251e4e3d6837b0f661ee41e5874f8ad623d239ec89f06621eb419c87630f5226cc34a87aa8e6f1f7c16e87d08e571ef416e87ba8e5317dc07489988c1b054c3d2413d898a11fc306855708761aa42a7813d0b351aa63548ad2827b1ca42ab847f098a183409e47298aae11fc262843b0c1a0cf45918ace8e0f216430483e310aa114418e40b79632004405b8afe8d4b01dc0d5469b820225420f7c6010aea149419886a5090607ba342c6850d351bd62ba89f90b3a0cc430d4265866a120c4ac822104ca0a9412243e9879623d2121c5a50de905361d98946827b090c09e814c87cf0f9c1f446a58b4618242bb8a1b06620f8c0f6859f107605c4433831c8d37169425f81450d4a2b2a342c5a510ba256a290c5210df5197e2ad833d0c262a3a2fec43b0946291c155849e8beb28942f7c0af09c5036606d80d902f5178e00f87928a77154c298c49f0556128a296c2eb04fb127c252827d04b913fe2fa85f713b203a401144e78b6607840da447b808a02f418142ad8aea088c1568aaa857b0af418143938aae183c1a38a8e83e306cc0d680e103e10d7e49c889f0df22f1a18cc8fb170e0c2647d8c07165e275a050c7af0ef61ec42b7842502a20282180c0b100250a763ed87cf0f9a2e4c56e426d853a2a42118c5630bf907de2138a808283008c282814083a724cc29d8bc0837f238c5a2418787ca27f406c841a82db1efc1e587ca82d30d24477409f86021534184406d80da1c1a033c54f0aa62bba016c553005a1ecc04f87a700ce1e442d985a90b6a1ec43d5816900ce1e442da87ab0b6616bc3dc809f0f4e00b43d988170aa6158c3a4874311b6225c40d84e50f5e0f1c1e5881282d31edc254897d13fe0de40b4848e80cf00b43d9881702da1edc2d187b900ce2cc20b6c02d0f66205c59885b9013e1e9c01685530e66019c46187b9002e16ac3d58bc306f2123c1bf81698f5a048619d88d6813f00b43d9881708d6027c3dc85a30b5e16ac3db87910f6212a41368588813f00b43d9846b102e1dec2b18aa10e661ce4398806711861c8c44b87910b6616a42da87b1156613943db87ab0952014428f83d307aa249c2de85bf02422cd2033c72b005a1ecc2b18731112e22ec3d885a50b621edc0df87aa805b1dec2a7802d00ce1eac00b85b10b6a1ee43d88791092a055c42187af013e058e1af8428813f1dec40b80670f56005c2da84950f721e440ab85b10f6200b442187af02c61e9c3ab88db0215019e016877b0ac6019c3db85a50b52168c3d88791092a1ee40ab809f0f4e058c3d78b9710ea1d520b1c54f044226b204fc77b00ce1edc2d487910b461ee42d287b1013e1ebc2328186813f1dec03387b70b521e442d187b9102e027c26788270eae236c118409f902e08c43bd80670f6e16a43c881570b461ee424a85a50f62146440b854f0aa6158c39c87310d92225c34c842901a61ca44da88d311621cdc27383c7042a1eb4026831f066611543b1845d02c5019e40b854f00ce1ec42d5809f0f4e05a42778138813f019c3d8809f0e9e1eba04fc77b00ce1ec42d9879102ae16ac24a8bb280cf205c0338b11013d019e2dc855306f2123c1bf87ad064e019c46b87a680cf16e41bc848f06fe1eb42a586d500ce205c0b4854f08e624a40b683e5126105b623983270aa6152c36a80350a9e0c7c0e0804d11c21d8a033c3270c1622b41f1841d01b2019a04fc5c10b7a027c3dc85af17d9027e016877b0aa6158c0b687a70f461ccc04f83c707961eb439287af03a3054443a41c19252))))) (q (q (q (ReplayFast.packedGroup 6 0x177401bc0370ead01d65f680750b7d02ae2c28ba2810b0cb41d3402b810a005c25c811f03ae00aa042c11f0ac2005c25c802b05d2042203ac0370e91017e04280f31762047c2d880170da6130425f84b9094e0bac1ec851d06e22054055805f00ea152436a824304760acc20d832f0365090e199841b056608ee5c68ba3174e062c130407585d60f641b88017171a090c0fc8333153a0c6c20d82b3047601d40be8ba3174e09863a88261104a1e92130c00d0f36135447b4243863e0984192405f8b0610d402f41b3971a08f45d38baf13a222640c58b630e6623a44ab40f381e6126c2bf842f08a903ce2d88b39094a140c27a8022810b06cc2ac85b10da6130440a808501e6075c2b984750aaa0dac57e824283672ec40d9855105d2075c169836f09362672169c5b107be0f6c1b382439672008a0d9cbb10b62195a0a1c5591385047e08f8143160d047e08f83d90f6a050c0d98017097e12e408f83c70da6129c2b1824308a62bcc40687f50ace11b41694453810e114a121c6d3010e073c12181b3094e16fc187c74911b620b20a1c11f0da6021c2d88142836712fc3db41438ac20ba40d988d512d20c3c0a14453836e287a08fc6d3010e287c2d884bf023e2c1c0db84a714ee1edc3a287b4888729242e84337865e0cda214c04d15910e9e02283a7060510662d989c287eb0d741ad809703ea20e21f4c73d018903a60748b0c878711f444143b5921a143c1e3821515550c4e27c8456830306043bd431185d60ce40298a3285fb225c21442af8a2a116a038c191067201540058070836321cc0eb40c5818a075c2b985571361031615783a5036203144e741b189960ba42d38557036216442aa42af86560aba086c10d03550abe2d383a505d2155c17f85d3010e08444198b2d18050a9e47c8c06848706dc0d541ef876e198a0dac1e50bee14dc24681b5038e0232075c7210e461a7450280ea82d3155c30782d6815f054405740ed85ce1e9c3d485190aea153417582e701ae023c30080ed17161eac3dc87af06f60fa2075c6df0dfa0bd4205803501d503b61fd861b08ea116410a899d099e090c3d387b30f620afc076846f045e1d62047c08f0f5a0c4c3d940d78042002c188408f8042023c00583110ef5023e04781670a9a05a416d87ad0c1e1a1416b89d1015f21343d8408f82d21eb428c843d00420ce42a9854d0aea07bc2cf817d011e0f8c603898b01ae2b9415382af015d035e1f188b3018e2c64057c0690639023e2b7851905d60b6c0a887b909aa00343c88101109a25443d881cf09c6289406b80af011e1cfc20e41ef8c120b6c2b7851902a21ee426a800d0f2204040bf884d12a21ec40e784e30cf228920b4c7ad02d2153417e813d03dd0bf601085750a4a002c188860f027a153416b84750ffe2dfc17e41698f5a008400583110ef6008418981690f5e0b9c2ea856d001a05fc0a8802100160c4417585530aea1ea43d587b70f220ed40db896f13450ed6289899c82d31ebc0b487b8862715344dd431186720b9c56f41698a9a05a419c85530f920f8c304886d0e0e23ec0348b1880430b9c032831100420bac16d87b90f521d8c3d587b306f61b12010c0210f590c46010806505ce0bac2a982db0f5a04f43dc87b7150e04f41a687ab0a5a04f41a686d90dba1a243a4835d17de170403b81b703650bf6006879a80430cc417382eb0a9a15d4010831307c20bf429285a107ea0c2a17ec47f00420f841f280650aa60c4417e83b4862300841888442876b019422e8313078e0b9c175855305b615d418583c3076a0fd6573819287870bac2298b4d09c62c7c51243b5861605e43dc8ab50c661d5435583b5036e06cc03b848f06b90ed63db87b9091e2a22010c33100ca0b9c17585530a9a15d400f83b50326167c307830b07860c7411280210bc61a040f843c38de201621dac01f066215342ba84750b59007e00f847507690a9607c82a7054a106206dc0f901b62c621dac01f05020b9c17585750a4a24bc18a86b316aa0fda00fc01f0c26183c3b180650502059c3db82e70f520bac173889905b600fc3d987a70f561ebc3dc8a45091e15ac00282f50db21b7c37186dd112e0ee433487490bba0fcc4d186ed15c10c2e1fb828183121d8a11ec76d0eee1e2c3b0401f8662153400f831d00ae14ac11e40f9963202dc07c423d866215342ba859f02fa0b9c1758553050210740148b490b9a08f2184c7db0fa215ac5d74281866215342ba859f02fa166c03282e705d6154c18480f908420a0417e83c286130ed405880bd047b06bc1fb401f844a0a8400f852e80cb0b9c175855305b61534184823d0bd6019419883e30e06262c1858a4d055e14aa185c3e313922bdc2c68bf080cb153416d855305d60b9c184823d0bd602841858a4d07ea262c15780650a5715d418e81710b3d0c2e18480a105ce0bac16d8553047a17ac1858b8707ea262c0f48059055e019418e430b814208f42c6813d05b6154c17582e7061208f42f5857505522864572830b131513f61fa84fd1315028617582e7069a0b6c2a98309047a17ac05081e50bce1d2429540a185ce0bac1a682db0bd202843a488b30f6e2e1c5f745eb8c0218242f585ed069a17fc3a487b717de10244f980a08bff182430085e9869a179e36e852d8f520c3649c8762847b0c2417382eb0aa6) (q (ReplayFast.packedGroup 6 0x7c2ba833108ea1b94026859f02fa1dec0a887b903372e2c53287570d3a05bc08087ae81f31e445c5875e803f0fec2b88609066215641d387c90b3e120c00f808f10b201a41f1899115f22c6206dc64b06ae0b1200fc3310ab21f2424186090db615c41d3801f034a066c0d985ab004a16345c183e701b5007e19885590f92120c30486db0ae20e9c1f1849b003e129429b82a4803f0f8c19885590f92120c3048571074e007c22b8c0d01f20a84297449b8662182424d89c8896f136426b413f827e2eea252c5fb0b1a036a1dfc5a316b61ca41df8022893718242d781e514350b5649a82d4891b0e14051445b87c2233a22bc58307ca2512121c607180a16bc27e824287130cac0c883ec854f0e2450a42a38c0e15cc2d782a7054613fa220c57f088101ce07a807288a7153c514444b844615fc2a34441864e088c18d443f921e13a4482443796c6231403c443586662072069c18302a2034a217c5630eb910b627b899c882307fc2ac843a87e3156c19e88ee87b713e422a43bb899e19fa1d8c215089906ce2bb81b303350e9e2ac8634847f08fc43f4383865627e21b5c55b068a1682161c20714060b0a1b3c3d1019210121b2c3d11531028e44f80a313010d260aa8b90861f0b9c2bf8a3485fb01140df42fb86522442177c4a909a61ff2170cb530d650b4e16a82a107c2263a159c33315790a6630085a3114106d600b81b484c315ac14c424196fe2f5a114c56d12a1087e0718b7c840b15bc42541e78ade0fc208fc48f0f5503de01f8920818f119c2c440b785ba0e0c1028992813f0ec436a80b30cf5024602283b1041e027a032c0c70eed01761bf87b6804b1b4c012805d076210dc52c405d897212fc3698065004a186c08f4025897e1edc012805d0f5200ac253807b0ec61eac01f826c80bb1ea425c88990016024401284bf0056019436984a700ba02dc3d5838515221d2c3a18723112e03dc3d984d503cd03de3b680f70cb5079e0b3851f028e1ebc097c56b022e003427985db01d7035435840b7894e00ac0128559007e09b40c480d70832079a02ec34d0b7a1d243a586dd0e4602dc01f898100ba1f8a05bc34d0b7a1d3437f80b7018d01763ef805d0fb9031e3b2876b010a2a7a05bc55901270ce430d8a3a812301943dc405d80ba1ef203ac48305ce2d7a012c4bf00ca129c25c802b00ea00940488495039e28c4512409197161ee452287af0ef605440bf869a804b22643d980250f722e2c3db8a450f56123c2794025971600943db87b90f5e1eac26a87a90ef61e9c2478a9102021c6c3a482290c7100963db8b8b0f721ebc26a87ab0f521dec0f4848f1522118c0ed8151020205fc4b586f30e361d2421381a10dba1a7431282f9004a2b2203ac4b90f6612e425f80650da6129c015809100ea024c2d981cf0bde12da049c4a7097e00ac5c5812f0f7101d65c580750ea102461078559047e1a9c43f8341032624b430d40758f721edc5f6849517162ebc2df80750be21d0c26a82fc80cb156401584bf0ae202dc11d834d0122098406389d100ca16840be87b717da25da032c0c704c2024425f802b016e08ec2d586d3012612e4253848313a20d343db81e901d60192063c42f018d07a63d582dd0f5103ae3d687b309061ebc00587ab0f521dec3d389ff02fe04042b782bf0e921bcc075843f0dba109c0a48aa9157620e2032c5710ab20192063c261016e031c36984b9086e07a4283821f144e2bc412041e986ca008c5c381e8818f16ac2ac85710aaa0b6c25c809104c216843d9817d097e00ac05b823b069a1304253889906ca023c3d582b3161e031c51342b38f5e1edc3bd87a70e1215bc4ff81510ffa0c743a186f30882013422542618b5615c42ac8335067201960328554848715c40f6c70914fe008a048c23b016e00ac36984bf03da035c03d809103ca17d2048c0490776072c45a8090847716ac2ac896083db16ac2b8885a83d3020c27141e785c21e5a0eec045068a01ba05bc5710c12066c05b81b38b560bbc0f682fa816f06940cd85ab0c1215c401586d3098212e407e81b3069218ec05b85f304ba12920d9c6090ae20cc450c41a58b5615c4304819b03d2079c17d419b8c1216ac2b88c070bee14241f341778836166420f412f8f5e13542ee875511861edc3d58a910f51047e2ac832b05ce2a542168700810b1dac1e5876880eb2914279405f8ace1fd2015c017097e12e408f812f174600ac03a856105d2047c055801700be2ea40cd80750ac20ba43698085002e00ac03a856105d2047c0558ba90972017c3698093094e2e6c5d380cb0f3e1d043bc8b310e8a1ccc39881c31186225c2de8a0f119a249c1c8883c815716c414d4075897e047c2538075015604bc40787a10fae1dcc0de8153007e06240ee412f805615cc42f41098f321fcc0ea876b0f9e1b9c0de87490d222b0a055c0750056005c25f84b900be047c08480ab0fea1e643f880cb0ada27943c14109802e04242ac861b14c5042600b8ba7025e2ea2055c075002e12fc25c811f094e0424407880910221e845d387d70f8e0e340554109805615cc23a831115fa2c340118411028102ae23782bf0e36175c0bb4075802e12fc25c8585023e2e8c02f84bf023e129c18781a48057005c25f84b900be047c01585630ea2158c33780ab094e01d2079c4d50ac6) (ReplayFast.packedGroup 6 0x126061804901020cf4474887102fa02543c587ae81030204061c47f037a012447489cb02fa0e0a040c0c30102047c3f54081818602045bf800681031ecc0de88c3112201242ad8a09023e1f7c04087f6823f15ac00340c3809206f447489cb02fa030a024c11f0baa230c0de85c103ae23a44e5817d0092025208fc8c30b72047c4ba429d91c61b52148c5650b79099600b87b8848f05641484245856e0f2420141cb876e04be2d985c91092173207cc55d0cc5038606284830ab21ee407c8281123e064c0708883004a075c09782cf0b661e4418488ed001a15ac2f8412f8906156401281710ff5038606280f9123e064c3dc80e110e6075c3db81670f661ec43d587a9070a12a44be87490e861c3444b87af0ad6118c2f2812e83630b2c106824881f321cc06281cb00f6120c2ac802503ae03e40b8c43b0b660a72062c4830ab21ee40d8834b05de16a41b581710f66089c06287b082e3247c19a8559090616a41b580e1069600240c982650f5a09143ea87d30fa20dcc3868170848b1564241834b0b520dac0708335123e002413287ad03260e4c36e870d05621ecc0b88737088905c62d4856b084a118c22382150e2e0c74123824502e20b1c59681ac87271d5c3d7856b0bb60f2c3f083738eae19f43d5436b897e17f21acc4830ab222da177c79105de00241a587b9019615ac13287ae8697120c1c942ef89061ee4177839301950bbe03d84830d722dfa167c43b053b083411e402b8b6200ac40181d8851f1e440de838084bb0b3c12e427188fe197a11ac5b3083208f429d823484bb0eb4321423d893e128c155825c846b2c5c10441e98f5e07a4057420996a606b20e5c7b904120bb40e582350f660824176807b09061ae40eb8140846b089c3c687e70ada2c1c5d242098f520d2c24182e7122107560a8851083971edc1c2887300f601a43d940c5818a1eac0e5807b0f4d072e3d687b9039621cc3d341cb87962ad43ab870d0a721eba0d3c61b047d062638886a3140a02a2035c2830ab6120c107838300d62c820b6c009050503660c8836a8157133c055857301b211520a4c5570c02166a084c46f029212d44a040e187762f2206cc4750155017602e87aa81571ecc4f687ae810b1c9c3ff405f8f121e1c5bf89630f09000602480010fc6017c4be80850fc21bec06c405f866a00043de87e90fc6017c3a5874d0e461bfc06c87e109522a4a042c0010fc60cd43de846f00be0afc19c8769000a1b1c11a81ff066215643f48167009216f44be84a70fc2036421d86fd0dee11d439188970fbe22242b584d5159a23d406585dd07a21ac2000c05f00920cac1988339066a000407081ff01561ddc042877112a611bc37c855905de230c3b785bd094e10ec23a80d7083208f2055c7b306560cd419c83310092017c00080e10f720afc1e58add0df61be437b86dd0d8e230c35588970b8216f409284b3015614f417182dd0bb611bc10484d509b61adc35f81a681570d741ad809903ea1a5435d40018f8a1f2c39587bb0eca000405581090df500063dd872b0f8a26fc00040ab8156042636e869481571ba43a4897d0155000607087c502da1f2c39587bb0eca0bcc36c889f0dba225c34486f90e92279c031835b08060d942e085bd07e60a3c28d81250c7a178433586cb147a0954000807e81c303843b38b930faa0a74237852081c30b7417986df113e1b2437c806501c2185440640e18796254c3d940d980920ce4198833500ca156406b8419031202fe476879081570f2c1ad8add12a609c40fa828f040e21a412a405f86621fbc02f84a90fda156405f87dd09e20bac05540bf86621fbc02f84a90fda156419c876b06561f3c19a80d710a610640c483590f21017e198832b0f9e012419c85bd0e921a4405f805f0fb902fe3b587cf160e1e440ea8853037a06240af405f90a609b2024c5b906560cc419c8a07160e01245fa805f17fa12a41d8810880bf16e4198832b140e2c1c3c8805f06f20f742d882eb066213c42ba80bf08aa140c2828abf00460dc407086ce817f0bac19884f10b2602aa024c3310656281c27884790aea11542ac832b06620cd419c8a0709e211e427c8b070f220bac1bc85b90aea01242aa840d01b2114c07083730396084c05f882e881b16e402f83dd981615b406543b186560e343d443578ac6119c43a898c831f11c40c78588854b124c21842a18aba0f720d9c4db07a62f420d2c43b0a4e26720cdc37f0d15061e2ae8a4e82df032c5838790829f1d5c46d8a0c8283047c034c7af0f6225c429c404b8096238c19883fb011e0bf44e7404b82de15d419885a10f6620d40cd83fb011e074c11182d5034a166c292800b003e053c4ce85550366061c58681410b6e01a4209831700de012c50080b9035501a61988575063e01a40bb41b38aaa103448a831f00ce10ec09f814109990696198857507b223940348bb102ed066e2ba83310a4a0fec047801f01f2066c1ec85b5153a0e6c0eb419b91321edc4b487b90f5e1eac3d885390ef62a94057870b06a229f20b7c5750662002c1fd808f034a165c0d9804d00aa0fec047801f0f72007c22e84751716291454d877b020205fc0a8816f03361a7c1e3870f076230320d9c925063d069623a857506620fec047889d0aea0cc42cf83fb011e01a40d283c7163210841508c0c834b))) (q (ReplayFast.packedGroup 6 0x1fe4ee870880730004032801700fa102401c407d8a162cf452686b280730a0401c406580f6019400080170f561eb403e87b30ec607ec34a87b10dba1d24545407d8ab2000417685750b7201f403f80a112d101fe00b830a80fb01940558001002e1eac3d6889900fa1fe43e086370fed01f63d68065158e1eca032c5590002005c2ba860708fe1674101817d001e00e617685b907ed003e30380e7078100063dc80390ad61ebc3d6838d0f72003c17689e5050200041e587ab160e02fa000c00f000211e43d6838d0f72156401c853d05da15d41ed89291106007402b890100ca07fc17986d90dba1a243a485c117de06dc58381e30f561a941ae406588f203cc29986b3099e1d4a01cc2ed00fe1eb43dc838d05ba0f2c01c819900ca225c34485df0bb604ec420835b06ba0a5c03e819f104219440fe862480cb1eb41c6874317dd00e63d687b907960b740078167071a00e43d6838d0f721d0c2de82ed0b82049437b86d907960b742ac80010a32003c2ba86950a5a285c0c889db0f4e2aa405184050eaa03245164039912e1a242ef85db02760d6c1ae80cd052e1ac2000c559001e1eb41c682ed00021d243a686dd0dfe00e44f2887300ca2c1c3c880cb0a7a003c4f287ad071a0c3201cc0010e86225c3a486dd001e1eb43dc82ed03ae1eac3d982dd079600e4222856b12e500e62dc80928003003c2dc8001012600e2000c00f0f5a0e344398099000216e430f409985da2c1c0158b9e80730bb407082ed03ae1eac3d687b900721f143d687b905da075c3d583cb05ba0e3404c87b281bf0d94324409992a61bec36e874f088901963d5869500c9003e3d687b905da0e3406f800f0f5600ac04c856d0efa05bc3d980ab17720afc237871a82df02643dc856d0a7a0bb43d6800f0f562c1c3c881d7071a25943a486dd0622161a04cc2ed001e01fe0b787aa8057075c2ac802a801f15643d6838d05ba01fc00784751201003e3d6838d0f7201fc3aa88c30b7a0f2c16e86ab06b609a42e0812506ba02643ad86ff0eae1c340b881bd03ea003c35e820712a62a3456e87f9068a08b428741bd80fe1d5c36e87ad05ba0e34179417180fe1d5c36e875505ba1eb41c682f308fe0e3446185bd094e104203fc7ad0f720f2c16e80df071a05c403f82f303fe06f45428ab4837b1ee404bcb8b180229a4120407f8f5a037c0b887b9079615d423a81bd14ad009e013809700fd06f623a87ad0f720f2c16e855901be0e34176856d0efa0bcc0ff843b094e27fc3a686ff12a61e242c3833901e61b6a0b8c7b907960b741c686d9113e1b7434486f90e920d6c1ae85bd0b8201dc0db81710ada1df44a98345091606f42f083c50f2105c6092835d01320d6c13485df0bb604ec06682971079037e3d688730466121428c87b905da075c3d583cb071a156406f81d5156a00940b841d587960b743aa88c30d561dec3d781d5068908ce17680e083f7005c24185590b560b3a0cec55913c500e61c2851911320bb416e834f0b720f2c01c876d0f820afc4a980050df61be436381fb046500e61e5838505ba13542b588f50bb61d943ab87550eb21b7446186ab0e460bcc17a83f3033a00e41fa44178f8604443fb41698f6e05a43db813d0f22105c00f875e882f007c3dc85750ad62a6c292441587c221ea207c55b0aea1c644bf895908fa103a160c2c1001e1b5a13ec5e304f90c4623f89290aea0c44498438988660e22209c50d152a1c242288aaa881b080402044018ab215d455743ff898e215a162c4a90e2a1d2416283530b79010601d804110710f762ba89b6878316bc14941398afe04e21a5c4db10410d062ad82e70656296438083c08647076c47942fd85ce156414ac57512d10a0e2ba88dc80f7156403d800b01f601c2124c61301c2120c1a0820f0492105c52c42358ab2009411a406b827a01ac07040e783ca0c8c07389c084cb11cc13242678682154c5b3410d80460784249810c84ab1054054411d823a095210dc3f9080101ae09e834b050601ac004414385ce050a0d2c2e713f504763668820817702ec02341078f4e11bc3d940f38aea0692053c5ab094500de22f8037084a13542b5821b0bb61d5c3aa870d0c96111c14a82c4806f117c2b58037129a029c5cc8714814f117c17e80f301aa208426a82c5092e029c3a4874b0e1a236c391872d1446041c28f40a78b7e16f4053811d04ce189a17ec42509aa15ac1ee8759117604b409982fd17c90f7626a87230e1e147c095872c8793070c52043bd8ac20ba42da8878869b12c4257863c85fb2ffc38f42cf804a0b3a0fdc6ab11860d344be85bd0b820d741ad84b5096602640fd8295001e0bf2001c0030ce10eee515879082230404002818502210ec62d98a6f04f608f21d6c46d08ce1fe21c9c2dd06f61a5a1c1c3e107ca008a1b9c46b12850d661f082b2868b0dfc4ff85c106b60d74092826901320ffa184c55d0f390bf6368825485df117c2688ad68597217459642c785fa2cfa07dc2e7068a2b6c32d80dd01f50ade300835885630f2c60042798ae610b2132c4b909de0994584861884cb13bc24f89f10942153c13c8b0f0779082e1058012823f00fc34b4049922e012453b40678666019a061c017118606f42e080491052062c48b4081949a05d2024c049118606f42dc87b904ca170400f805d0f59) (q (ReplayFast.packedGroup 6 0x2c1c2d987ab07622b2c30087b914e60bf458387ab076216cc56586010f72003c3bd856d14de092c2ab85750aaa14ec24f82db027a29a43aa86ab0f660d8c03b84e317062d3409f851701da008419a856881db0ce418e822101d9035e144828680d3156c19585c280730d54475400f801e16d403480d6801f05cc01c85af001e079400f80d70aea0edc0c881411442234410f8a42832321bc5124173807205cc2d781e501ae2b440c882a5139d050601c85af03ca035c2ad86b310c608740a0417383ca035c3008299082607c201cc0390f6e16a406b8575133502b605680b1139d00e62dc803902e6035c0e681a700b907362dc803901ae073423f820f0d4e2cdc4f582cd0681073602e81738072035c23a81cd0aea035c23a82e70ab60a6c0b9845307b507362dc861b152906d64ff87ac82e711e40f181e102e6008a086c5b3053500e601c802481b307340d5403981ae0cf423a82e70aea03642ad84570072043414e40d78ab2035c02f87b681af16a458380d706d6120c15440d781ae0c640da40d780d6035c55c41fb85ba15ac1e588f506be1d920f8c5570c0204bc0dac5a9027a15d430081b48397157c0e541ed8932128c24f81f105560822087c55f021d075602a86b316aa0aea0dec0550afe0c945aa817a81470ca4051410f905606dc087419f82aa18a20cdc581169d060639987311186225c31f85da82fb04dc358417783b613aa0b9c223062505c62c18055066e2d4c0bd416f8a9a15244734141964a0822092c151085d03ae2b184670bca109421f8a7114ea03ac48641118afa0efa084c46516c503ee23b807a813f0044193809e81e72cbc1f340f18abe0edc4ea40e7876e191206fc57b09fa27640f640db91b22382068c15102e503362b08307006a110a064c481041e0cec16885348147158417840a18e761bfc398889706cd02661948746805700043d4805d0056121403dc2e705f501861c885d880bb00043d4832b0056067401285b90f5e1ee42b580070f221e9c00580610f561eb402e807b012716cc00082830f5101ee01287ad07961ebc2b5846900021ea42ad87b1154a23c433e842509be1dec07f87550eb60df44b688c30dfe07144ff80fb069a037c3b14061804a1ebc3dc856b000e1e443d3846900021ea42ad82e90b6a01844e1877a80d30ba41ee4061804a1ebc3dc856b000e1e4400087a900c2156c14a40618f5e04040bf87b90ad615d43d88aa514e20f1c388831f0d4610a2015c02500561ee43d6809300c200043d4806900f60fb2049c00106561ea2030c77b02fe00ac3dc80250f5a0184034c0170f561ecc3d780010f52083c3d3846104761ec4055863680c300043d482e70ef6054400b85b90f5a01742ad8305006a0e042008bec80571ecc2dc80010f52156c3d780250baa15ac30d82e706562a540038791005610cc17f837905fa01a2015c8bd07122a52012c05f0ab6009404980610f4e012c14082e70055018600f857511fe08fc59b82488057007c3dc87af0ad6024c02f833d004a16e40068791077a08d43d887b308c61eac030850f042a156c2ba822700960c843b1804d000a00aa030c56b0e1e1c343ac82c5180100ae2ad87b9076a1d5c3aa8665118601845b2802a812709c402f402580be09c43bd817f0f5e04040a8801f0f7215ac02f833d0aea16e4522800d04521e440e783bd0f56024c01285b3144a2c5c11e40938f6229143d987af011e12a42b58c010a2225ac06d8754811f10942b583c707aa0f4c162898f0e1a195410a844f05c60b94427405f80021ea202dc08f052900062ac800080730f8458e402b92fa1ec2000c039000215d419883a70096016c2ca8039000215d419883a700960fec047805b00561eac1c2801f0f722e2c1dd829501260f541e9805f0e921d5c4d185bd158a04940e28bb903b6192404c834d100102661f9883c80bf00041fd8039011e0cc42ba801f0f7216e4176802b0f56016c1d3804b07760a5404983c7181a085444c870d00be050444c87710f8a04443fc409391322e2c1c28c0116e21d5c3aa88c30b7a25f45dc84170edd016e049847f00561eac01c800107f60bb42ba85b9011e012c140805b07ed024e01587ab007200041fd808f0aea000421c801f106a1ee4049800d0f22016e4b48763007e016c3d940938aea000421c85b9003e1bd40be8835070a14fc3d98763007e0a3c4b4805b8f6212a4136402b85da075c23a80390002007c2ba85b9005610e402581930de900ae00082ed03ae11d42ba843905da075c23a85750b7200e401589df0002007c175883507b21bd458e82d517620dbc014817680730bb4000801f0aea0d1c1d380e0800300e4000801705da16e402d819d04860ce40c083f680b7028c0508001002e1eac3d680930192016c3d9809902fe0b741c680cd142e066c1f987a70c4e0afc33b80d105e6103417a40d18202054436c889f0d321be41028ac90816034407840cd82a20b741c687490e961b7432a8723084e1e9c554810900820bd2064c0390002005c3d587ad03021dec0a880bf849a1d8a049c0a3012600e400080170f560b743d981fb015e1dea051c0930f5d028604987af0ade026601c877a8127000404c81310125026600082790f65024e000887304f202ac00b87ab0f5a01963d884a90f4e041c3fe403993ca019400085750072) (ReplayFast.packedGroup 6 0x11242238103043107ae19981ea83430c8c2ed81a10bb9086e00c83d6841f13741a5420b81b21274076801283d70e0c0f54207802a22541b942058ac20b1a101c0ed02e5048609280e102410216042880c83fb198400040bf87c2011e2af86110b9e22fc05c8047017e0892023c8bf017210d402341fb8aa22f740f8c17500aa012a0c2c32708ae066a089c0bd08e60ffc0094005800a061408941ef83b619220f6c16d025f04bc09e801283d3037c0988ad283bb007c21d41d98d1a057204dc66d01362b6a0ebc07502da09ec12f41d392ba24bc18a86b2839b03744af414981ba03e42e581491659070631081a4837f038414d41a781c625720d2c4ad095618f20cec05517a5041e0a181070045065e23684710f8903ce302857901e617e20cac5010af22ca415c41938b5e2dea09ac2bf12260d4420540718c06168c03881350e11032621284e1111d024606480911709064652988748313147c1378522802f151400b4037895200da055c3e10155060e1a785b6811b0d3c046417f86ea1eaa0b9c36d0f5505b61b887aa82d30eac3d54087810e1eaa044c0890f5505861d287aa82930ea43d5414387de1eaa0a0c3df0f5504fe1ec87aa827b0e843d54131873e1eaa097c39d0f5504961cd87aa8223096c3d5410787d61eaa076c2590f55038e17587aa81c30ba43d540df8b4e1eaa06ec5b50f5503662d887aa81af16cc0f640cf83060492032c06509c903162af82bc8023004412e40c385a60b6205fc33b041502c613582c2815f16041ed40ad8ac206fa055c2e7088102461a18090815315740f740a385ce028a04ac55d1295023e2d780de81070cbc20a40818aba2752033c3e500cd01fe302811080fb157416b402d805a00aa03ac3770f5501c630185a305260e5a000c00109d901ae000836880cb00045c4405f80022ea202ec001171d016e0008b8c80af000453b404b8002065a017c0010c2d00ae00087b4804b000430e40218002065200fc001090d005e1ad8361019e00ba007c8c3002e1eac5f6889101861e62004c1e50afa05ec0f285af002e2c9a000c0090ef6007c0078791000215bc065855900b6000421e81d70f5600243bd802b00be1edc300868500421eca000c7af00ae00ac2ba80010672012c00b87ab08ea0524032400180b6015c3d480010f6e2a6c012405b80b61ebc01580570096005c3d5805d00cb1edc098806480bb012c02d88870f5d016e02b80090ef6007c0078791087a15bc02d80ca80af01d402580570f51012e004877b0f7215b40414009801200043db804b00d6012c004805780020adc3db404b80120174176805703ae1eac1bd87af00e202a40fd804b0f71015e4f28009078600043db8475004b0fa404a87aa80131ea42ba8009004a01fc03e8aab11be1c142fd822300ae24f4040859714a1009601287ae801302a401287af003e0cac015861f00562794004840f05ce0cac2ad8575011e02ac23a86db08b208540d285c5060600d402e82810056003c3c881530f4e041c536822f0d260582047c2e70ab6023a054c02b0f65009600f800f0f2200940548227087a012c02e40a980561e9c2ac801f0f521c740b64095801e1e440a98281017e0172041c01f010500ae0158279001e1e4400f80cb027a1edc00087a90f7215b43bd802b08f215d41ed80b10d9d00ae09e802b0f6d024e00b87aa80cb1ecc02e80ab00c9023e2d2829a8107003c360405d803e1eb2025c0170f56003c3c8815300ba1edc2ac85a30c02080c0a18ab1050209343d44025935e1ee200fc16900021ea41388025003e1eaa012c0250ab60e6c02583d90e5d007e012800f0f22007c3dc834f01061dec2b6800c81070b9c19e855b02d216e400f800f0aea115c02e89c30b6e13ec4ce402582d203ec012405b8476016a034c5ab0745016e02d87b7027a02ac3d8813d0c0215d41958919113204042b7800f0f22055c0c48b7880b70cac0ce87b300b61c2c4c487b080b7003c02cc0490f2100863d482dd015d003e0348059160e016c010800f0ef604f40f487b280d31edc02f805980b215d417385590aaa16d43d589a10f6e016c007840117161ee419580210ef6004c0df821100d2035c17f803508760de423f80ab0f66054404184a90fda05fc1e5816111823002041c09312d61fb404787ea80b315d417385590aaa16d402d800f0802099c041832b0152095402c847b008a0a7410d85e30355020e05682e70ab215d42aa85b5146e023407188de80b7020c2ad805b094e025423a81d904220b9c19580b1035620541808302816315d44358b0c812b016c25380830ab607641088b75165a28844e7405b801e1dec01080b10b5e1ee404a85a90f6e2c1402d80ab0f5615b404987ac8163020c173826280b7016c09e808301f6002c23a80950ab6003c2ba82e706562574156859503a6112c0e080e907f2037407181dd01b10256007808307e20cf42ad80fb012a012c0c9409387962d04525408381061ea400083190f6d020e007877b0f7215b43d480010f6e04f40b48b070f5600843d687b300ee0f2c272875b018a1bfc5e3405b88f213dc3038c0505462d2a010c2fd0042156400f83fb0106038402d40838ab226ea010c02101261eda03bc7a906f61eb2010c55705fa2c1c2d9800f004221242618a25143e02c4041812f0c0200e413e402185fa)))) (q (q (ReplayFast.packedGroup 6 0x2ad2033c2dd003613142ae8001000e261c0ff807705e500d63d88035084a00b43d7854101be006c262855d130e07fc0c5858b0e66227c47482f306f217440db864e806b00d42ae80df016500d63dc8563006a062c2c587330e721cc43878897156a1dec3d7815104ea1ad2031cbfb0e71011e00087ac805b001c3d4402786b6100c0fa824f045a02c2012c6ab05ea009c031401b805600b42d28001004a1ee42ae84bf028a0c242e4818b017a11744cb84cf0f5a08a400d81c8805b00ac41680010f7200b42b180250e62225c3d682b100361b02016c563005a00e63c88001019500b600080250f7216a42ae80f9005a05242e58b2d050a0b240cb8232805b000401280f9106605a43dc818b0ac6162c39888970f5a2acc560401b8aba03e40a48169106500060158001005a00040c38611098a07a400387a905ba006c01c87af0f621e440a9818b06ad00e60c384c50aba18440038473130e02bc0ff86a901be062c3d4879105ba054c03387630c5e00fc08a401b8056000400d802d8b4a12ec3088038803f13bc24f401b8f720004046801b010a125402f8007003e1dfc3c3878505ba109453a875713a2195200fc00100ba023400d808500be184400387a90f6200b43c887af05ba0a840ab842504ae06dc0ec401b8c22037c09880e3027e007c0b6822700361c4c2a48046811b021400087b90afe01742c58731112e058a042c1870001011e0288325066607e201cc3b315a50046044814102d90006015800117421ee2000c55d0b52000425f80ab132e1cd400880391706257c29d85168023011c51281c7011a138a000c18b002202141fe87b90b0600043d7887d039e07c40bd40019792160c2b187f9018e1cc444b85dd039e05c400040b381c6257a042c0b7010a02dc5e487b301661ec205bc88100210216406878f100e1ffc0428b7681671dec5bb87ae815712fc2ae80110592083459680d6813b03540be405181c604fc18d403b8312027200ac0e30e49004601587b91742004405581cf0aba169402880110f4e011c00387a90f66005439888970ac602cc2ed83d30156035416e87390e1e11ac3bd81db0c9a02dc3d78103017607fc01d8920817712fc2ae81dc816f00443d380ab000e1ea43d980150e62225c02385630166176c06a83d30ef6076c410862d078e11ac05b82dd039e12fc39c8723087a211c51c850302a2008c11880bb132a27d407b83790c4e1d8c091833301ea0a2a05dc4890402191a059ca61015712fc3d987a7002a1cc444b85a5134e2182054c58301c60ae204ec2c10a4501460fd895e808f12fc2ae804714de03b4596401180221ee2023c0df02621742008c011008b158c015401180222eaa01ac55d01be069a008c0110055007e09f813101c605ca008c7b10f72065c3d980070f521e9c2ae85630b52001c00a8731112e253445d83c7039e00440c58563002a1cc444b894d07a622ec06a87390e1e134c0cc801f02ce00d435887af026e2de200fc0150e66158c3988897129a0f4c45d80d50d3223a43bd8151019e2a0c32683490c51004603e855d0b5204c40718011119605cc0e382130cb2007c41740358afe257c01a8a3f099e21840e781fc806b088c18a82e0802316a441985c7010e06ba003c02b0316001c00880fb01e21ebc3d9881b006a011c3bd40358e6623a448580350145004600382e70af6004415c87b0802300443d687a7000e02a4049818b0b161cc43d780f10f660afc39d86ff0e6623a42b18425008a1e4412b82e505c604d417781c102a606ec04e815e808b02a43d780070022062c3d687a70b161ce438784650ac6032404982e70e761bfc391873311d2039c3d982bf09a2046c4b182ef12ce01440918215094e04ac02283790c62102c1e383cd13222084196862701de1d8a054c0070b460c3a022c5a30abe232c59682110199001e00885630f7201140038790808b00440548025098a011424887a6808b0044054802501561ebc3d687b9031611940848731112e011411488b10cfa133c0e788470f61011600880a9004a02ac3d787ad02121cc444b87390e1e119426285a90f72062c2af816101c2011446587b1172e2cb4566872d121a143c09b80d50422193410b819f021d02ae26280430b522cb41db882a808f15f42d1899a808b05842d4855f0396009425d88cb165a03b40bf8031843e02242c74011815600441d780b30c220b9c45f832708ae00c405d8b0b098a066c05f841c8063160c45f82e7075e1a84018845b008e011426440bb864e0b9c40e8359030a0892018c611075e157c19d803081670b9c1938205117e0ebc2af832705ce0bfc00884570b062c2c31180c308360ae41e383e1016600ac0cb87b903162f245e840b38b06012c0bc8175062e0aba008c0110157168c30282e70af60c9c1f1822e80cb0b9c1024011875e0044173833f018900c61688643084602cc05a8031060500463f280650c220ebc45f8327002213145ba85ce80cb00ac1d7855f00ca0b9c45f832705fe05ac1088b7480cb0ebc2af82e7117e0c9c17f821116ea22fc249888d092a22fc02f8197029e1ee41938ac500ca02ac1e380ba84672acc4d287ac818709fc061422f92f22b8c4c8422987962f42113c0df0b9a05cc4f4816c844304440b9421f810e12f210ec049160108662d78a668207040c21386288207) (q (ReplayFast.packedGroup 6 0x7c01180dd08e615fc09f80e31252208c044801103ae04f427784b90415001e01587b90f5e00ec0188027033200943d48007009e00a43d3404f8e721cc4027870f112e059c028c7a70f6211940648050800f001c019c4671445001e00f8025004e00c43d480dd0e661cc44618897009e059c01980b30f621704003839514ea243409480d50569013e39988c300f21dec3d88151072a1bac43a8aa70c7900c600f80270062037409f80e303d900a62328588804f00ac01d804f0b12119c3d740258056007c011809101c20c9c10280dd024a00a4193813f004d008e2c5804f0075007e022802b0f5a1ee401d8025003e10f428c80670b15007e3dc803b004a01842c5873300e2008c39988c316d6129c00f87b1010a1dea011c0e308e6008c0cd814300e9018601d87b9004a158413280e10b161ccc39888c3112e1b0406e829b0f62018403e877a80e3230c5f7838d00e101d62c080dd0112075a033c37f0e761bfc39888970796176c09d80a1114a0604128402d8ac2038406e895c804b00ac3dc87ad01021ea406580250075008e01880e301ba139c0338022804b00943c8402381ba139c016802300ea078c0d740258b161ccc461838d0b8206dc39888970e761bfc45280a1113e192c0cc82470f5e00943d88b97084a137c33e8082804b146424480250062287a038c07100921e52041c875010a018435882df0d9604cc1294081810600aa030ca1700c20202042c7330e62230c44b8a170115020e3dc87ad01961e442c582e70e62225c04a808300761cc444b8733118602740428ab50f621e9c04687331186018439888970e721c3c21284df14ea11942238b79142e1bac09b842a813b1cc444b873311860f2c1bf85db0f62028431f40958ac216cc34784cf0bb621841e581cf006219cc4b4408d942e1fdc3c2808b8dd6018403e863c810b0b9c2b081cc8107120403d40818dd618f2028ca75121a027439640298b060c9c173812501ba04fc02882b302e600a4389407f835606b4249854b0da9007e2d9801e80fb283c31f85db0bba0f3c0f740018002060a03bc001091d01d60008a20805f0004017407180021f62036c0e1024a03640b9406b94462f44148873306a606a2033c107022201d202fc4b3070e0a4202cc58b009f0164399403b80021eda008c0dd0021006600c812d007500ce1bc8385027e00cc0144047838a09cc052815a808306345b1873311d2227c21b8aa9123a03dc118820102aa067c3108641038605943a2402981c604fc19782d1083600a40b640398ac62d8c2468732802b04fc00a40078a9a0cbc0034035878e00ce0718406805b038c083822102da0224011402781c605cc0b68713177d001e22b80830045000e04f80ac800300ac0008093000e062c001802700d200b43bd87a90f5e1ec40a882dd06ad00b60388000804f000c000818b0ac6024c003802d07f6162c3998739113e23a435587230e1e1ea403b87af0f660b741c9838f138a0bcc22f80350ef600e43d884bf004e05740db80330f22029c0dc824b03ee01044648625020a0f3425b4027897e00042be81530572009c3c8403988be158c2688963020a07cc3108a2f034a081a01ac0070002062c01683fb0b161ccc44f80930f5201dc39d86ff0f6609144e2869500061ebc39886990ac6054402381f70c4a00e2019c1e51449009e10c8026805b000c000818b0ac6168c04980070f521eb43d787b305ba181403e82a108be1e440db858902a62e52013c53b0065000e2ae80010006009c04a40038002168c4e980070002024c0c580030b161ccc44f802d0e761bfc39886990ac61eb403b877b0f661a544e28151048a00d43d88a830c4a00e4023c3cd0116101201cc65d1042013c0684035832a0002001c55d0002168c30282a10006009e0898080800700042d180f30c0a01f415081b70af2000c07e89d1031615740a6883314aa02d441f87330b121174074841d083e0b5411c8458803707dc314400380fe168c079850b1499000601580010316000c01c801b004e12ec2d280070b161ccc44f80350fb61fd416e837b05e607fc2ae843b00d6049c4cb85310a520b2c1044035800e062c2c585630072006c01384890a32011c3d4802586f60f2c16e87330e621cec050889f0d56225c57d86ff006a0bcc1ad813b022e07d408e400380561ee402e805f0072009c244801b0a32000400387a90f5a01dc3bd82dd079627142c5815100da1ccc39880a10d6a009457d8427000500e601380a900ce017c01c40678036009c25d8085004e006c0188066810b03b45374067965a287a013c027005500d61c58398804f00d400d84c50aba00040038027010a1f6c40387f5105a0dec16e85630e66227c17981ff130e1ffc3068874804f1ee401a801b0a3202ac0338047004e1ec2012c2dd113e0092013c37b07960b7404687570eaa1d6c36e88db0d561bfc179802716c5023633e87ae80cf00d405582dd00ce16a400d84c50aba00042398987011a07fc0c5858b0e661cc444f889705ee214c05781cf03a502be2b185dd099e0752055c0350002001c3e7808d0d0e1f4423389a4811b00d41e580670ac6006c239818b0b161cc444b86750bb5019e3d8882d0e66227c01a8563000e02143ed878f05ba019c0e887fe810b00d44168731112e1ccc44f8001000e1ea403387ad0796) (ReplayFast.packedGroup 5 0x1601183270006017401d8023000200bc3d787b30ef6291401b845f17a21ec401083c7024a048413b806c80071ee401d818b0006008c02d803316621ebc000873311861b0c39888970e721c3c1dc8723001a059c1fd87a9000a01e400c800f003d001643e873311861cc444b80490f521d8c00c80050021000e0c585610046000401782e7064e00e401e8002804700ac01d80010f72062c01a87b316621ccc39888c3112e1b0c04b87ad142e0f4401189270ef500d601a87b90b061ebc025818b0066267c43e403d81322d4405140358f72015401a818b00022dcc2c48731112e160c01e888b10c100d600083ad03161eb401e8229006a2f4201ec001148900e656d83c70136000403d845d148a2f42019c0010f6500860a885630b12011c39987311186225c34c86c30646034c01040318ac616240d987330e62230c44b869900320c8c0698820805300fc06d88fc804f03742b081be804b1b0c50b8023919a20843708626804306cc02f883c803f038c09f82b2801704bc005401189aa00442ed400f8d5e003a00ec87d08be13545e880d510361ccc4618731112e1ce4387801d03b6194c0808260803b0064008400585ba001200dc583002715841738968801704fc06e80e302da021c005801280331b0c1f980790c4d004606a86af0dde086c0ef400f88be158c26a887d17a20f540ef8ab701fe006401e822b0899002e0718202800f158c1c289c50035000602b8045005600ec00080070c16023c02c40078002273401d8007000201a404987b10f5e119c5b18733118606d4153877b02a2064414f400780760004004800f0d5900060228000800b0e1408f40018056007c0028007000214642c58733001600ea000c473125215fc2b0804305ce0c9c008801d07ca07ac18f80e504ca1554471829d0026000405c807e800b00ac3dc87af000a001c01d851908ce288c399800b891a1ea2002c7af003e008c19382e708ae0094003851908ce00ec0108a230e62225c08b846714461cc434c88970e720ee400580c10f4e1dec1e4810102ee052c5648005009a01cc3b140258f5e00ec00f809109020b440118007065e0f9403b87a905ba047c3b180f500a6106c18e816f004a08dc21d8467094e0a42012c1b1034601ba011c7b90f5e00a40118007003e00ec0128199004e1d8c3d38031031e059c39c87310e1e225c02840258a3200943d487a708ca00e2018c7a70ef61ec42328063021500a63d7803b003e001c04880230f5200cc0cc87330e721cc4461870f112e2a4425380eb0f62163c56a40278b1e12e456a4023804600aa012c32700c9001e003802a802313e409c4007800e))) (q (q (ReplayFast.packedGroup 4 0x1243c880dd000e23a4002800301c6257431780e3037a06740f08106800f062c00085890e6601243c887b3000e00243bd802103261ee2004c18b0002162439980490f2200243dc81670f66001c02f8731112e1ce439188c30ac6006c55987b110c2176c5048be501aa051c15a40078316000c2c48733009200b43c8400580021ecc23681510ef6054c3c881550a8a150c00087b303161624399889f11861aac36180050f520fcc03c86410c5618a4338800700ee268c00b815903ea0be2003c18b0a86054c3c881510ef600143d48545000e056434b818b02a61e442a181510ef600143d485890e66230c0038545000616ec1c68b6b002a007c3d380410ec5001e00085890e66230c3d9827314120e343d8800b0f59001600180090ac2009c3dc800505ce0432002c0010f662acc3d884a900d5000e015800500ba000c049800100761ebc3d9877b08be206c0a8805f0e66011c46186c30c82003400387a8801b00ec3d780010f6600143bd845f00ba206c399864b0006012439c870f11861b0c0a880470126017c31e8683001e1ec40068790801f1344254849703ce0462006c57b002500160158003000200ec0c587b30f5e206c399804900121e42001c02b0f72000c01183fb00760014019805d00021ebc3bd8a450f52117c10e80310039) (ReplayFast.packedGroup 2 0x1c3d480190cee01243c8873b0cce1cc434c8897000a011c2b1800301261ee419180d3041e009441081a10f5a0a342bf80e3110223dc3d384a7095200a43d88763147207aa004c18b00021ecc2c487331186001c3d480490f22002403b89a30b7a25f40db84a70f6216cc00189d301ad00260c585890e66)) (q (ReplayFast.packedGroup 1 0x11b400087b30006062c2c48733118601243c8800700121dec0028077004216f44be87b9094e1ec42808ad4800b00243bd818b0002162439988c30f66) (ReplayFast.packedGroup 0 0xac01d80010f66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313253 : (runProg 6 (evenMask 217) (s2313253,get4 s2313253 0) p2313253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h61 h64 h81 h82 h96 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u26 := (R (R (R Z4050 u32 32) u90 90) u96 96)
  have good : Claims4 f s2313253 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4158,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1695,Z2450,Z3291⟩,⟨(R Z602 u5 5),(R u70 Z1946 70),(R u114 Z2685 114),Z3512⟩,⟨(R u20 Z907 20),Z2165,Z2843,Z3763⟩,⟨(R u26 Z1378 26),Z2333,(R u121 Z3040 121),Z4068⟩⟩,⟨⟨(R u71 Z313 71),(R u107 Z1780 107),Z2486,Z3317⟩,⟨(R u6 Z648 6),(R u71 Z1991 71),(R (R Z2749 u85 85) u113 113),Z3578⟩,⟨(R u6 Z1071 6),(R u107 Z2220 107),(R Z2883 u64 64),Z3828⟩,⟨(R Z1450 u61 61),Z2359,Z3102,Z4087⟩⟩,⟨⟨(R u26 Z440 26),Z1846,Z2606,Z3375⟩,⟨Z686,(R Z2033 u8 8),(R u114 Z2785 114),Z3645⟩,⟨(R (R Z1158 u83 83) u85 85),Z2263,(R u57 Z2926 57),Z3868⟩,⟨Z1491,Z2379,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4107⟩⟩,⟨⟨(R Z551 u44 44),Z1905,Z2653,Z3427⟩,⟨(R u71 Z726 71),(R u57 Z2074 57),Z2818,Z3713⟩,⟨(R (R u26 (R Z1293 u18 18) 26) u58 58),(R Z2301 u61 61),(R u121 (R u114 Z2980 114) 121),Z4018⟩,⟨Z1571,(R u107 Z2413 107),(R (R Z3235 u61 61) u64 64),Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4162,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1718 u2 2) u50 50),(R (R Z2460 u44 44) u64 64),Z3296⟩,⟨Z622,(R u70 Z1951 70),Z2700,Z3534⟩,⟨(R u20 Z968 20),Z2169,Z2847,Z3784⟩,⟨(R u26 (R u20 Z1389 20) 26),Z2339,(R (R Z3074 u58 58) u64 64),Z4073⟩⟩,⟨⟨(R u1 Z377 1),Z1800,(R u57 Z2505 57),Z3321⟩,⟨Z656,(R u71 Z1999 71),Z2755,Z3593⟩,⟨Z1110,(R u107 Z2251 107),Z2890,Z3835⟩,⟨Z1457,Z2363,(R u121 Z3138 121),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z1851,Z2616,Z3382⟩,⟨(R u7 Z695 7),Z2040,Z2793,Z3656⟩,⟨(R u20 Z1176 20),Z2268,(R u121 Z2930 121),Z3876⟩,⟨(R (R (R Z1528 u86 86) u90 90) u96 96),Z2384,Z3205,Z4111⟩⟩,⟨⟨Z559,(R u6 Z1915 6),(R u20 Z2657 20),Z3439⟩,⟨(R u71 Z732 71),(R u121 Z2096 121),Z2823,Z3737⟩,⟨Z1333,Z2317,(R u57 Z3003 57),Z4023⟩,⟨Z1576,Z2418,Z3245,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4166,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u114 Z1736 114),Z2469,Z3304⟩,⟨(R (R Z632 u69 69) u73 73),(R u7 Z1967 7),Z2712,Z3566⟩,⟨(R u20 (R Z975 u18 18) 20),(R u107 Z2207 107),Z2854,Z3792⟩,⟨Z1411,Z2343,Z3084,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z386 1),(R Z1823 u44 44),(R u114 (R u82 Z2582 82) 114),Z3333⟩,⟨(R u70 Z668 70),(R u71 Z2004 71),Z2762,Z3610⟩,⟨(R u7 Z1122 7),(R u107 Z2255 107),Z2906,Z3858⟩,⟨(R Z1478 u85 85),Z2368,(R u121 Z3148 121),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1869,Z2626,Z3388⟩,⟨(R u7 Z703 7),Z2054,Z2807,Z3670⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2277,(R u121 Z2937 121),Z3880⟩,⟨Z1545,Z2392,Z3209,Z4117⟩⟩,⟨⟨Z577,(R u6 Z1923 6),(R u20 Z2667 20),Z3446⟩,⟨(R (R Z760 u8 8) u32 32),Z2135,Z2834,Z3754⟩,⟨Z1354,Z2325,(R u121 Z3026 121),Z4028⟩,⟨(R Z1585 u96 96),Z2422,Z3253,Z4144⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),Z1752,Z2482,(R Z3313 u96 96)⟩,⟨(R u6 Z641 6),(R u7 Z1976 7),(R Z2726 u61 61),Z3572⟩,⟨(R (R Z1025 u5 5) u17 17),(R u107 Z2215 107),Z2859,Z3817⟩,⟨Z1428,Z2351,Z3097,Z4082⟩⟩,⟨⟨Z425,Z1830,(R u114 (R u82 Z2587 82) 114),Z3341⟩,⟨(R u70 Z676 70),Z2022,(R u114 Z2780 114),Z3633⟩,⟨(R u7 Z1129 7),(R u107 Z2259 107),Z2910,Z3862⟩,⟨(R u26 Z1486 26),Z2374,Z3158,(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z1886,(R (R Z2644 u83 83) u113 113),Z3415⟩,⟨(R u71 Z717 71),(R Z2063 u72 72),Z2813,Z3707⟩,⟨(R u26 Z1275 26),Z2283,(R u121 (R u114 Z2974 114) 121),Z3884⟩,⟨Z1550,(R u107 Z2409 107),Z3231,Z4121⟩⟩,⟨⟨Z590,(R u70 Z1938 70),Z2678,Z3472⟩,⟨(R (R Z786 u72 72) u96 96),(R Z2142 u58 58),Z2838,Z3759⟩,⟨(R (R Z1372 u83 83) u89 89),Z2329,(R u121 Z3036 121),Z4063⟩,⟨(R u1 Z1650 1),Z2432,Z3260,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z4159,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,Z1698,(R (R Z2456 u44 44) u64 64),Z3292⟩,⟨Z609,(R u70 Z1947 70),(R u114 Z2687 114),Z3517⟩,⟨Z916,Z2166,Z2844,Z3765⟩,⟨(R u26 Z1379 26),Z2334,(R u121 (R u107 Z3041 107) 121),Z4069⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u107 Z1789 107),Z2487,Z3318⟩,⟨(R u6 Z650 6),(R u71 Z1993 71),(R (R Z2751 u85 85) u113 113),Z3579⟩,⟨(R u6 Z1073 6),(R u107 Z2221 107),(R Z2884 u64 64),Z3829⟩,⟨(R Z1451 u61 61),Z2360,(R u121 Z3132 121),Z4088⟩⟩,⟨⟨(R Z443 u2 2),Z1848,Z2607,Z3376⟩,⟨(R u7 Z688 7),(R Z2034 u8 8),Z2787,Z3651⟩,⟨Z1163,Z2264,(R u57 Z2927 57),Z3873⟩,⟨(R u26 Z1499 26),Z2380,(R (R Z3184 u58 58) u64 64),Z4108⟩⟩,⟨⟨(R Z552 u44 44),(R u6 Z1909 6),(R u20 Z2654 20),Z3433⟩,⟨(R u71 Z727 71),(R u57 Z2081 57),Z2819,Z3715⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),(R Z2302 u61 61),Z2999,(R (R Z4019 u32 32) u96 96)⟩,⟨Z1572,(R u107 Z2414 107),Z3239,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4163,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1730,(R (R Z2461 u44 44) u64 64),Z3298⟩,⟨(R (R Z627 u69 69) u73 73),Z1952,Z2703,Z3545⟩,⟨(R u20 Z969 20),(R u107 Z2197 107),Z2849,Z3786⟩,⟨(R u26 (R u20 Z1390 20) 26),Z2340,(R (R (R Z3075 u44 44) u58 58) u64 64),Z4074⟩⟩,⟨⟨(R u1 Z379 1),Z1806,(R (R Z2511 u17 17) u50 50),Z3323⟩,⟨(R u70 Z661 70),(R u71 Z2000 71),Z2756,Z3596⟩,⟨(R u7 Z1116 7),(R u107 Z2252 107),Z2896,Z3837⟩,⟨(R (R Z1475 u85 85) u89 89),Z2365,(R u121 Z3142 121),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1852,Z2618,Z3384⟩,⟨(R u7 Z697 7),Z2048,(R u114 Z2796 114),Z3661⟩,⟨(R (R Z1187 u8 8) u32 32),Z2269,(R u121 Z2931 121),Z3877⟩,⟨(R (R (R Z1529 u86 86) u90 90) u96 96),Z2385,Z3206,Z4112⟩⟩,⟨⟨Z567,(R u6 Z1918 6),Z2664,Z3441⟩,⟨Z739,(R u121 (R u107 Z2102 107) 121),Z2824,Z3742⟩,⟨Z1344,Z2320,(R u57 Z3010 57),Z4024⟩,⟨Z1578,(R u107 Z2419 107),Z3246,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),Z4167,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86)⟩,(R (R Z1741 u66 66) u97 97),Z2471,Z3307⟩,⟨Z633,(R u7 Z1968 7),Z2713,Z3568⟩,⟨(R u20 Z976 20),(R u107 Z2209 107),Z2855,Z3803⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z2345,Z3092,Z4078⟩⟩,⟨⟨Z391,(R Z1824 u44 44),(R u114 (R u82 Z2583 82) 114),Z3335⟩,⟨(R u70 Z670 70),Z2011,Z2767,Z3613⟩,⟨(R u7 Z1124 7),(R u107 Z2256 107),Z2907,Z3859⟩,⟨(R (R Z1479 u85 85) u89 89),Z2369,(R u121 Z3149 121),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨(R u107 Z507 107),(R Z1874 u5 5),(R Z2641 u113 113),Z3390⟩,⟨(R u7 Z704 7),(R Z2059 u72 72),Z2808,Z3689⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2278,(R u121 Z2940 121),Z3881⟩,⟨Z1546,Z2396,Z3210,Z4118⟩⟩,⟨⟨Z578,(R u6 Z1924 6),(R u114 Z2674 114),Z3456⟩,⟨(R (R Z763 u8 8) u32 32),(R (R Z2138 u44 44) u58 58),Z2835,Z3756⟩,⟨(R (R Z1369 u83 83) u89 89),Z2326,(R u121 Z3027 121),Z4029⟩,⟨(R u1 Z1644 1),Z2424,Z3257,Z4145⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1768 u3 3) u43 43),Z2483,(R Z3314 u96 96)⟩,⟨(R u6 Z642 6),(R u7 Z1977 7),Z2729,Z3574⟩,⟨(R (R Z1027 u5 5) u17 17),(R u107 Z2217 107),Z2862,Z3823⟩,⟨Z1430,Z2356,Z3099,Z4084⟩⟩,⟨⟨(R u26 Z431 26),Z1832,(R u114 (R Z2588 u113 113) 114),Z3353⟩,⟨(R u70 Z677 70),Z2023,Z2781,Z3635⟩,⟨(R u7 Z1130 7),Z2260,Z2911,Z3863⟩,⟨(R u26 Z1487 26),Z2376,Z3178,Z4102⟩⟩,⟨⟨Z527,Z1892,(R (R Z2646 u83 83) u113 113),Z3417⟩,⟨(R u71 Z720 71),Z2064,Z2814,Z3708⟩,⟨(R u26 (R Z1290 u18 18) 26),(R Z2297 u61 61),(R u121 Z2975 121),Z3885⟩,⟨Z1552,Z2410,(R (R Z3232 u61 61) u64 64),Z4122⟩⟩,⟨⟨Z596,(R u70 Z1940 70),Z2679,Z3505⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z2143 u44 44) u58 58),Z2839,Z3760⟩,⟨(R (R Z1374 u83 83) u89 89),Z2330,(R u121 (R u107 Z3037 107) 121),(R (R Z4064 u32 32) u96 96)⟩,⟨(R u1 Z1653 1),Z2435,Z3261,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u20 Z161 20),Z4160,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1704,(R (R Z2458 u44 44) u64 64),Z3293⟩,⟨Z610,(R u70 Z1949 70),Z2690,Z3519⟩,⟨(R (R Z924 u3 3) u17 17),Z2167,Z2845,Z3767⟩,⟨(R u20 Z1383 20),Z2335,Z3052,Z4071⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1795 u67 67) u97 97),(R u57 Z2499 57),Z3319⟩,⟨(R u6 Z651 6),(R u71 Z1994 71),(R (R Z2752 u85 85) u113 113),Z3589⟩,⟨(R u6 Z1077 6),(R u107 Z2222 107),(R Z2885 u64 64),Z3830⟩,⟨(R Z1453 u61 61),Z2361,(R u121 Z3136 121),Z4089⟩⟩,⟨⟨Z460,Z1849,Z2614,Z3378⟩,⟨(R u7 Z691 7),(R Z2035 u8 8),(R u114 Z2790 114),Z3653⟩,⟨(R u20 Z1164 20),Z2265,(R u57 Z2928 57),Z3874⟩,⟨(R u26 Z1500 26),Z2381,Z3187,Z4109⟩⟩,⟨⟨(R Z553 u44 44),(R u6 Z1912 6),Z2655,Z3434⟩,⟨(R u71 Z729 71),(R u57 Z2083 57),Z2820,Z3733⟩,⟨(R (R u26 (R Z1295 u18 18) 26) u58 58),Z2309,(R u57 Z3000 57),Z4020⟩,⟨Z1573,(R u107 Z2415 107),Z3241,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4164,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u114 Z1731 114),Z2464,Z3301⟩,⟨(R (R Z628 u69 69) u73 73),Z1958,Z2704,Z3563⟩,⟨(R u20 (R Z972 u18 18) 20),(R u107 Z2198 107),Z2850,Z3787⟩,⟨(R u26 Z1391 26),Z2341,(R (R Z3076 u44 44) u58 58),Z4075⟩⟩,⟨⟨(R u1 Z383 1),Z1811,(R u114 Z2579 114),Z3328⟩,⟨(R u70 Z664 70),(R u71 Z2002 71),Z2757,Z3606⟩,⟨(R u7 Z1118 7),(R u107 Z2253 107),Z2902,Z3840⟩,⟨(R (R Z1476 u85 85) u89 89),Z2366,(R u121 Z3143 121),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨Z474,Z1860,Z2619,Z3385⟩,⟨(R u7 Z700 7),Z2049,(R Z2803 u86 86),Z3663⟩,⟨(R (R (R (R Z1210 u72 72) u84 84) u86 86) u96 96),Z2275,(R u121 Z2933 121),Z3878⟩,⟨(R (R (R Z1533 u86 86) u90 90) u96 96),Z2386,Z3207,Z4114⟩⟩,⟨⟨Z574,(R u6 Z1920 6),(R u20 Z2665 20),Z3443⟩,⟨Z746,Z2117,Z2829,Z3746⟩,⟨Z1345,Z2323,(R u57 Z3012 57),Z4026⟩,⟨Z1579,(R u107 Z2420 107),Z3247,Z4142⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1746,Z2473,Z3311⟩,⟨(R u6 Z635 6),(R u7 Z1971 7),(R Z2721 u61 61),Z3569⟩,⟨(R u20 (R Z977 u18 18) 20),(R u107 Z2211 107),Z2856,Z3805⟩,⟨(R (R (R Z1423 u84 84) u90 90) u96 96),Z2346,Z3095,Z4079⟩⟩,⟨⟨Z421,(R Z1825 u44 44),(R u114 (R u82 Z2585 82) 114),Z3337⟩,⟨(R u70 Z673 70),Z2016,Z2768,Z3620⟩,⟨(R u7 Z1126 7),(R u107 Z2257 107),Z2908,Z3860⟩,⟨(R (R Z1480 u85 85) u89 89),Z2371,(R u121 Z3150 121),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R u107 Z510 107),(R Z1875 u5 5),(R (R Z2642 u83 83) u113 113),Z3410⟩,⟨(R u7 Z706 7),(R Z2060 u72 72),Z2811,Z3690⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2280,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3882⟩,⟨Z1547,Z2398,Z3211,Z4119⟩⟩,⟨⟨Z579,(R u6 Z1925 6),(R u114 Z2675 114),Z3469⟩,⟨Z772,(R (R Z2140 u44 44) u58 58),Z2836,Z3757⟩,⟨(R (R Z1370 u83 83) u89 89),Z2327,(R u121 (R u107 Z3028 107) 121),Z4030⟩,⟨(R u1 Z1647 1),(R u107 Z2425 107),Z3258,Z4146⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1772 u3 3) u43 43),Z2484,(R Z3315 u96 96)⟩,⟨(R u6 Z644 6),(R u7 Z1978 7),(R Z2747 u113 113),Z3575⟩,⟨(R u6 Z1065 6),(R u107 Z2218 107),(R Z2880 u64 64),Z3824⟩,⟨Z1431,Z2357,Z3100,Z4085⟩⟩,⟨⟨(R u26 Z433 26),Z1833,Z2594,Z3372⟩,⟨(R u70 Z679 70),Z2025,Z2782,Z3641⟩,⟨(R u71 Z1146 71),Z2261,(R u57 Z2921 57),Z3864⟩,⟨(R u26 Z1488 26),Z2377,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4104⟩⟩,⟨⟨Z529,(R (R Z1900 u69 69) u97 97),Z2647,Z3424⟩,⟨(R u71 Z721 71),(R u57 Z2070 57),Z2815,Z3710⟩,⟨(R (R u26 (R Z1291 u18 18) 26) u58 58),(R Z2299 u61 61),(R u121 (R u114 Z2977 114) 121),Z3886⟩,⟨Z1553,Z2411,(R (R Z3233 u61 61) u64 64),Z4132⟩⟩,⟨⟨Z599,(R u70 Z1941 70),Z2681,Z3509⟩,⟨(R (R Z790 u72 72) u96 96),Z2161,Z2840,Z3761⟩,⟨Z1375,Z2331,(R u121 Z3038 121),Z4065⟩,⟨(R u1 Z1659 1),Z2437,Z3262,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4161,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1716 u2 2) u50 50),(R Z2459 u64 64),Z3295⟩,⟨Z616,(R u70 Z1950 70),(R Z2698 u84 84),Z3524⟩,⟨(R u20 Z956 20),Z2168,Z2846,Z3774⟩,⟨(R u20 Z1384 20),Z2337,(R (R (R Z3073 u44 44) u58 58) u64 64),Z4072⟩⟩,⟨⟨(R u1 Z373 1),Z1799,(R u57 Z2502 57),Z3320⟩,⟨(R u6 Z653 6),(R u71 Z1997 71),Z2753,Z3591⟩,⟨(R Z1079 u18 18),(R u107 Z2250 107),Z2887,Z3833⟩,⟨(R Z1454 u61 61),Z2362,(R u121 Z3137 121),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1850,Z2615,Z3380⟩,⟨(R u7 Z694 7),Z2038,(R u114 Z2791 114),Z3654⟩,⟨(R u20 Z1170 20),Z2266,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3875⟩,⟨Z1517,Z2382,Z3199,Z4110⟩⟩,⟨⟨Z554,(R u6 Z1914 6),(R u20 Z2656 20),Z3437⟩,⟨(R u71 Z730 71),(R u121 (R u107 Z2093 107) 121),Z2821,Z3735⟩,⟨Z1322,Z2313,(R u57 Z3001 57),Z4021⟩,⟨Z1575,Z2416,Z3244,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4165,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u114 Z1733 114),Z2466,Z3302⟩,⟨(R (R Z631 u69 69) u73 73),(R u7 Z1962 7),Z2706,Z3564⟩,⟨(R u20 (R Z973 u18 18) 20),(R u107 Z2202 107),Z2853,Z3789⟩,⟨(R u20 Z1395 20),Z2342,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4076⟩⟩,⟨⟨(R u1 Z385 1),(R Z1820 u44 44),(R u114 (R u82 Z2580 82) 114),Z3331⟩,⟨(R u70 Z667 70),(R u71 Z2003 71),Z2761,Z3608⟩,⟨(R u7 Z1120 7),(R u107 Z2254 107),Z2903,Z3854⟩,⟨(R Z1477 u89 89),Z2367,(R u121 Z3144 121),(R (R Z4096 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1866,Z2620,Z3386⟩,⟨(R u7 Z701 7),Z2051,Z2806,Z3666⟩,⟨(R (R (R (R Z1215 u72 72) u84 84) u86 86) u96 96),Z2276,(R u121 Z2935 121),Z3879⟩,⟨Z1534,Z2390,Z3208,Z4115⟩⟩,⟨⟨Z575,(R u6 Z1921 6),(R u20 Z2666 20),Z3445⟩,⟨Z752,Z2124,Z2833,Z3752⟩,⟨Z1346,Z2324,(R u57 Z3014 57),Z4027⟩,⟨(R Z1581 u96 96),(R u107 Z2421 107),Z3251,Z4143⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1749,Z2475,(R Z3312 u96 96)⟩,⟨(R u6 Z638 6),(R u7 Z1974 7),(R Z2722 u61 61),Z3570⟩,⟨Z1013,(R u107 Z2214 107),Z2857,Z3816⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),Z2348,Z3096,Z4081⟩⟩,⟨⟨(R u26 Z424 26),Z1829,(R u114 (R u82 Z2586 82) 114),Z3339⟩,⟨(R u70 Z674 70),Z2019,(R Z2776 u50 50),Z3632⟩,⟨(R u7 Z1127 7),(R u107 Z2258 107),Z2909,Z3861⟩,⟨Z1481,Z2372,Z3155,(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R u107 Z519 107),Z1880,(R (R Z2643 u83 83) u113 113),Z3413⟩,⟨(R u71 Z714 71),(R Z2061 u72 72),Z2812,Z3696⟩,⟨(R u57 Z1229 57),Z2281,(R u121 Z2973 121),Z3883⟩,⟨Z1549,(R Z2404 u43 43),Z3228,Z4120⟩⟩,⟨⟨Z580,(R u70 Z1935 70),(R u114 Z2676 114),Z3470⟩,⟨Z778,(R (R Z2141 u44 44) u58 58),Z2837,Z3758⟩,⟨(R Z1371 u89 89),Z2328,(R u121 Z3029 121),Z4031⟩,⟨(R u1 Z1649 1),(R u107 Z2427 107),Z3259,Z4153⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u107 Z1777 107),Z2485,(R Z3316 u96 96)⟩,⟨(R u6 Z647 6),(R u71 Z1988 71),(R (R Z2748 u85 85) u113 113),Z3577⟩,⟨(R u6 Z1067 6),(R u107 Z2219 107),(R Z2881 u64 64),Z3827⟩,⟨Z1440,Z2358,Z3101,Z4086⟩⟩,⟨⟨(R u26 Z437 26),Z1836,Z2595,Z3373⟩,⟨Z682,Z2028,(R u114 Z2784 114),Z3642⟩,⟨(R u71 Z1156 71),Z2262,(R u57 Z2922 57),Z3866⟩,⟨Z1490,Z2378,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4105⟩⟩,⟨⟨(R Z550 u44 44),(R (R Z1901 u69 69) u97 97),Z2652,Z3425⟩,⟨(R u71 Z723 71),(R u57 Z2072 57),Z2817,Z3712⟩,⟨(R (R u26 Z1292 26) u58 58),(R Z2300 u61 61),(R u121 Z2978 121),Z4017⟩,⟨(R Z1555 u32 32),Z2412,(R (R Z3234 u61 61) u64 64),Z4134⟩⟩,⟨⟨(R Z601 u5 5),(R u70 Z1944 70),(R u114 Z2684 114),Z3510⟩,⟨(R u20 Z905 20),Z2164,Z2841,Z3762⟩,⟨(R u26 (R u20 Z1377 20) 26),Z2332,(R u121 (R u107 Z3039 107) 121),Z4066⟩,⟨Z1693,Z2439,Z3263,Z4157⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313253 ok2313253)
