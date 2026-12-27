import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 59930430971973) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 3162371) (lf 15100813471) (lf 15100813471)) (node (lf 105015642742935) (lf 15301640199) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439)) (node (node (lf 1433745) (lf 16712081641) (lf 1433745) (lf 1433745)) (node (lf 127004935774371) (lf 3309863) (lf 127004935774371) (lf 127004935774371)) (node (lf 12685107373) (lf 116559507521576) (lf 12685107373) (lf 12685107373)) (lf 52232641470535)) (node (node (lf 30238247673875) (lf 62129856929839) (lf 30238247673875) (lf 30238247673875)) (node (lf 129205167022243) (lf 3375445) (lf 129205167022243) (lf 129205167022243)) (node (lf 5570617411) (lf 16913186902) (lf 5570617411) (lf 5570617411)) (lf 999920078253867210)) (node (node (lf 10404368998033204142098) (lf 958547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11879686313) (lf 3473791) (lf 11879686313) (lf 11879686313)) (lf 1044953874094915720) (lf 122610245099727))) (node (node (node (lf 172037) (lf 130307766132901) (lf 172037) (lf 172037)) (node (lf 12013838499) (lf 3211529) (lf 12013838499) (lf 12013838499)) (node (lf 12416639145) (lf 11274616849) (lf 12416639145) (lf 12416639145)) (lf 8855446076609906966672)) (node (node (lf 1450129) (lf 109412288176132714901618730) (lf 1450129) (lf 1450129)) (node (lf 57727112241189) (lf 3178801) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (lf 972895731106496662)) (node (node (lf 118209782161559) (lf 132507192090831) (lf 118209782161559) (lf 118209782161559)) (node (lf 7315365933) (lf 3342685) (lf 7315365933) (lf 7315365933)) (node (lf 55531042086981) (lf 139653010145376) (lf 55531042086981) (lf 55531042086981)) (lf 123709890977997)) (node (node (lf 2214830107) (lf 15168323762) (lf 2214830107) (lf 2214830107)) (node (lf 12148170915) (lf 12214255621) (lf 12148170915) (lf 12148170915)) (lf 120410416439491) (lf 53332690051105))) (node (node (node (lf 1122313) (lf 128108608643271) (lf 1122313) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 3522835) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1531963) (lf 15301640209) (lf 1531963) (lf 1531963)) (lf 14430134467)) (node (node (lf 12013723795) (lf 62129722712141) (lf 12013723795) (lf 12013723795)) (node (lf 128104447402149) (lf 3211577) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (lf 136903762043033)) (node (node (lf 18143619751945) (lf 8855513644349823500462) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228259887) (lf 3408231) (lf 4228259887) (lf 4228259887)) (node (lf 56630687948871) (lf 16644964464) (lf 56630687948871) (lf 56630687948871)) (lf 8265136760400524181660)) (node (node (lf 14832607389) (lf 8523833451) (lf 14832607389) (lf 14832607389)) (node (lf 93091568025196665124454420) (lf 15704342533) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315497029) (lf 123710025113761))) (node (node (node (lf 1286277) (lf 132506789404901) (lf 1286277) (lf 1286277)) (node (lf 8412526040113757855876) (lf 3195163) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399583387) (lf 100065759117336) (lf 103916399583387) (lf 103916399583387)) (lf 102762974708232082422267924)) (node (node (lf 86321931657363) (lf 139104396091621) (lf 86321931657363) (lf 86321931657363)) (node (lf 32438613270563) (lf 3342661) (lf 32438613270563) (lf 32438613270563)) (node (lf 12819243169) (lf 119860995244116) (lf 12819243169) (lf 12819243169)) (lf 52232909840411)) (node (node (lf 119309428007061) (lf 111225898279995991730552880) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819226791) (lf 3482023) (lf 12819226791) (lf 12819226791)) (lf 14564253893) (lf 69825364451415)) (node (node (lf 12819112095) (lf 69827243532351) (lf 12819112095) (lf 12819112095)) (node (lf 846777897163456660) (lf 11274616839) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 6913024035)))) (node (node (node (node (lf 1204357) (lf 64328208785445) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 3227907) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855785096552431766) (lf 15704342535) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192783)) (node (node (lf 1695879) (lf 9150666052579048063144) (lf 1695879) (lf 1695879)) (node (lf 100617059360931) (lf 3457321) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665309) (lf 125355600674856) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038939215151174)) (node (node (lf 47832447000599) (lf 69826572574799) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053944578930204834) (lf 3490133) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (lf 999919527894007962)) (node (node (lf 102814874558611) (lf 974931) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466419) (lf 1105925) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 140202699612319))) (node (node (node (lf 1220741) (lf 1062977070778040484) (lf 1220741) (lf 1220741)) (node (lf 15235080355) (lf 3244301) (lf 15235080355) (lf 15235080355)) (node (lf 136901614297257) (lf 12214255633) (lf 136901614297257) (lf 136901614297257)) (lf 5704933443)) (node (node (lf 1812111379) (lf 130307900334251) (lf 1812111379) (lf 1812111379)) (node (lf 26940786647049) (lf 3375413) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705583) (lf 131953475846196) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348821)) (node (node (lf 6715326495144419672198) (lf 132507192058031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992683) (lf 3408225) (lf 12684992683) (lf 12684992683)) (node (lf 14295802051) (lf 16644866148) (lf 14295802051) (lf 14295802051)) (lf 139103053766869)) (node (node (lf 4093878293) (lf 8523800679) (lf 4093878293) (lf 4093878293)) (node (lf 12282388627) (lf 14227767301) (lf 12282388627) (lf 12282388627)) (lf 981897982156300482) (lf 53332689952801))) (node (node (node (lf 6198790635083801870468) (lf 127008828350631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905424130211) (lf 3326229) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576115755) (lf 15704342545) (lf 34638576115755) (lf 34638576115755)) (lf 8043744303020015894674)) (node (node (lf 7748434236364146507923) (lf 62129722662989) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128104984289445) (lf 3440955) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (lf 16711885013)) (node (node (lf 84628054252196339615170568) (lf 1974385) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7449468971) (lf 3539303) (lf 7449468971) (lf 7449468971)) (node (lf 13893165251) (lf 17047683198) (lf 13893165251) (lf 13893165251)) (lf 9298167940976408625308)) (node (node (lf 2214846487) (lf 8255266875) (lf 2214846487) (lf 2214846487)) (node (lf 101716973740181) (lf 2031621) (lf 101716973740181) (lf 101716973740181)) (lf 15906480331) (lf 8302034753247350751392))) (node (node (node (lf 1679517) (lf 136905372803303) (lf 1679517) (lf 1679517)) (node (lf 56627600613411) (lf 3375389) (lf 56627600613411) (lf 56627600613411)) (node (lf 102816351084699) (lf 119856968712216) (lf 102816351084699) (lf 102816351084699)) (lf 119311307530389)) (node (node (lf 117108525670547) (lf 139104396091565) (lf 117108525670547) (lf 117108525670547)) (node (lf 58827831894059) (lf 3342663) (lf 58827831894059) (lf 58827831894059)) (node (lf 855787295642878112) (lf 128657088397396) (lf 855787295642878112) (lf 855787295642878112)) (lf 104576584816600607743361050)) (node (node (lf 7969822186296669536392) (lf 132507192107185) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1450033) (lf 3473779) (lf 1450033) (lf 1450033)) (lf 15638077639) (lf 69825364418639)) (node (node (lf 14966579355) (lf 115457138711704186634616894) (lf 14966579355) (lf 14966579355)) (node (lf 65424767508503) (lf 12214255623) (lf 65424767508503) (lf 65424767508503)) (lf 6375989319) (lf 15772459235)))) (node (node (node (node (lf 1335431) (lf 107598678058756990325784612) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 3350935) (lf 6644080675) (lf 6644080675)) (node (lf 31339772813337) (lf 2031623) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525)) (node (node (lf 927837191354318982) (lf 59930565173323) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6715398561535624495238) (lf 3244331) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058221) (lf 16644374568) (lf 12685058221) (lf 12685058221)) (lf 103367511432038939215052822)) (node (node (lf 84022336846697872777953286) (lf 61030076833839) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3020251173) (lf 3424599) (lf 3020251173) (lf 3020251173)) (node (lf 14161600707) (lf 16913219674) (lf 14161600707) (lf 14161600707)) (lf 53332555816989)) (node (node (lf 120407194820755) (lf 1007667) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557187603) (lf 1089553) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 8265145767599913156766))) (node (node (node (lf 73735) (lf 1892455) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 3162383) (lf 1351717) (lf 1351717)) (node (lf 16711622837) (lf 14227767313) (lf 16711622837) (lf 16711622837)) (lf 5839151123)) (node (node (lf 3422740499) (lf 129207851638955) (lf 3422740499) (lf 3422740499)) (node (lf 89464347826477860678582308) (lf 3506485) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11732412989545260630046) (lf 102266795671606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709622509781)) (node (node (lf 7896026205551422750854) (lf 131407411994831) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15906250925) (lf 3514795) (lf 15906250925) (lf 15906250925)) (node (lf 125908377182403) (lf 131956831289446) (lf 125908377182403) (lf 125908377182403)) (lf 123709890928845)) (node (node (lf 10537361557) (lf 7986798647) (lf 10537361557) (lf 10537361557)) (node (lf 1482805) (lf 14630469637) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 106389051217826615441096736))) (node (node (node (lf 368645) (lf 1044962122311188646) (lf 368645) (lf 368645)) (node (lf 99517413531813) (lf 3277079) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558541550665754) (lf 2031633) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995625029)) (node (node (lf 46731190509587) (lf 139104396091627) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560118009301034123428) (lf 3277117) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200551833775) (lf 125356808634426) (lf 140200551833775) (lf 140200551833775)) (lf 15101272217)) (node (node (lf 101715094462613) (lf 70926084202545) (lf 101715094462613) (lf 101715094462613)) (node (lf 91277957943850287122169894) (lf 3457387) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15503843527) (lf 69825498701915)) (node (node (lf 4228112411) (lf 16980476092) (lf 4228112411) (lf 4228112411)) (node (lf 103916265447589) (lf 17046683653) (lf 103916265447589) (lf 103916265447589)) (lf 14832738501) (lf 1013430876934635680))) (node (node (node (lf 385041) (lf 136904835915945) (lf 385041) (lf 385041)) (node (lf 56628003266595) (lf 3277089) (lf 56628003266595) (lf 56628003266595)) (node (lf 846779546229620890) (lf 128653061865496) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307415701)) (node (node (lf 117110136316053) (lf 9298240007368016167084) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816082665643) (lf 3260747) (lf 102816082665643) (lf 102816082665643)) (node (lf 104465954111648) (lf 139652204838996) (lf 104465954111648) (lf 104465954111648)) (lf 122610379350171)) (node (node (lf 32437673631771) (lf 1085498367919587504) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 3449251) (lf 62125695672361) (lf 62125695672361)) (lf 14564335813) (lf 123710025195727)) (node (node (lf 8191210140627843104918) (lf 140203773386943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 93696104730989123407855638) (lf 14227767303) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14027448523) (lf 15504007363)))) (node (node (node (node (lf 1597603) (lf 128108474425541) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 3514795) (lf 3422904355) (lf 3422904355)) (node (lf 12416639157) (lf 17046683655) (lf 12416639157) (lf 12416639157)) (lf 15101206733)) (node (node (lf 401425) (lf 58830516477995) (lf 401425) (lf 401425)) (node (lf 8486322024707295297670) (lf 3408175) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091037) (lf 102266661453876) (lf 16980091037) (lf 16980091037)) (lf 118211661586583)) (node (node (lf 100615582834835) (lf 69826438291503) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094042157) (lf 3359067) (lf 4094042157) (lf 4094042157)) (node (lf 8338874188302428700867) (lf 128657893703776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332555767837)) (node (node (lf 981871590655615122) (lf 111830139851395718072385586) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840803) (lf 11274616837) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 9371950412022486253726))) (node (node (node (lf 1122439) (lf 108203214755541699262988326) (lf 1122439) (lf 1122439)) (node (lf 29140078370853) (lf 3293455) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416524441) (lf 14630469649) (lf 12416524441) (lf 12416524441)) (lf 14698586323)) (node (node (lf 10403094675) (lf 1062978719843958954) (lf 10403094675) (lf 10403094675)) (node (lf 89464347826477860678565896) (lf 3424567) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325087) (lf 123157516910646) (lf 12819325087) (lf 12819325087)) (lf 15101272279)) (node (node (lf 48929945346069) (lf 140203773452495) (lf 48929945346069) (lf 48929945346069)) (node (lf 8707709976289488486564) (lf 3457381) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 131957099724906) (lf 125908377247941) (lf 125908377247941)) (lf 139103322218653)) (node (node (lf 12684894365) (lf 16712007864) (lf 12684894365) (lf 12684894365)) (node (lf 93089501971846011145191444) (lf 15301640197) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 123710025212121))) (node (node (node (lf 9887797121271134814212) (lf 62129454243941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6641602578041397330052) (lf 3473689) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559979) (lf 17046683665) (lf 105016045559979) (lf 105016045559979)) (lf 51132995510293)) (node (node (lf 46732801155093) (lf 130307900350669) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560118009301034107016) (lf 3350935) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819341489) (lf 16644522042) (lf 12819341489) (lf 12819341489)) (lf 1794139)) (node (node (lf 101715631349909) (lf 111225898279995991999184976) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040468655) (lf 3375473) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 53332690001951)) (node (node (lf 6375858207) (lf 139104060407996) (lf 6375858207) (lf 6375858207)) (node (lf 846777897163571364) (lf 1105937) (lf 846777897163571364) (lf 846777897163571364)) (lf 1695823) (lf 6778806339))) (node (node (node (lf 647199) (lf 132506789388457) (lf 647199) (lf 647199)) (node (lf 88859811084653856798556166) (lf 3178789) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064504349) (lf 139648178307096) (lf 33539064504349) (lf 33539064504349)) (lf 972894631594852500)) (node (node (lf 7822230218758660702340) (lf 9298240007367613317292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 129205167038635) (lf 3178833) (lf 129205167038635) (lf 129205167038635)) (node (lf 5033730115) (lf 126458199326806) (lf 5033730115) (lf 5033730115)) (lf 122610245066955)) (node (node (lf 50031738724379) (lf 1085497268139327664) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879702701) (lf 3359103) (lf 11879702701) (lf 11879702701)) (lf 15638143185) (lf 140202833862871)) (node (node (lf 10625473221738958618640) (lf 140203706269886) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015777091763) (lf 14630469639) (lf 105015777091763) (lf 105015777091763)) (lf 13893198023) (lf 8634112179769926238370))))) (node (node (node (node (node (lf 548883) (lf 59930430971941) (lf 548883) (lf 548883)) (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (node (lf 855785096552530086) (lf 15301927012) (lf 855785096552530086) (lf 855785096552530086)) (lf 16040845519)) (node (node (lf 1695889) (lf 136905372803241) (lf 1695889) (lf 1695889)) (node (lf 100617059377319) (lf 3375401) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685107357) (lf 117659019165736) (lf 12685107357) (lf 12685107357)) (lf 52232641470487)) (node (node (lf 47830433718291) (lf 69826572574823) (lf 47830433718291) (lf 47830433718291)) (node (lf 837765199746654370) (lf 3391829) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6644359235) (lf 139652339056726) (lf 6644359235) (lf 6644359235)) (lf 999920078253867162)) (node (node (lf 10404369013426501156891) (lf 958515) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16174686381) (lf 3506559) (lf 16174686381) (lf 16174686381)) (lf 1044953874766020744) (lf 140202699612375))) (node (node (node (lf 303109) (lf 128108474179749) (lf 303109) (lf 303109)) (node (lf 15235063971) (lf 3227913) (lf 15235063971) (lf 15235063971)) (node (lf 12416639129) (lf 11275477032) (lf 12416639129) (lf 12416639129)) (lf 1728595)) (node (node (lf 1712273) (lf 131407546245347) (lf 1712273) (lf 1712273)) (node (lf 31339370061863) (lf 3211569) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 125356405981236) (lf 34638576148527) (lf 34638576148527)) (lf 999917878962077846)) (node (node (lf 118208171532435) (lf 132507192090799) (lf 118208171532435) (lf 118208171532435)) (node (lf 90673421238059478307651620) (lf 3318163) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953868503918561476612) (lf 126459138850916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 139103322218715)) (node (node (lf 1946378261) (lf 7852564565) (lf 1946378261) (lf 1946378261)) (node (lf 12148170899) (lf 12214902838) (lf 12148170899) (lf 12148170899)) (lf 129206509461699) (lf 53332690018385))) (node (node (node (lf 9739988966106397196292) (lf 128108608643239) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88255274378863047984037892) (lf 3178773) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638710399019) (lf 15302008932) (lf 34638710399019) (lf 34638710399019)) (lf 14430134419)) (node (node (lf 14161207443) (lf 62129722712109) (lf 14161207443) (lf 14161207443)) (node (lf 101716168335497) (lf 3227961) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325167) (lf 16644489270) (lf 17114325167) (lf 17114325167)) (lf 15101272277)) (node (node (lf 31338296188949) (lf 9372026984762365821102) (lf 31338296188949) (lf 31338296188949)) (node (lf 7449485359) (lf 3424615) (lf 7449485359) (lf 7449485359)) (node (lf 12027664488512300269574) (lf 16913399920) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298167940976811344028)) (node (node (lf 8117414157133615939732) (lf 8523833435) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93091568025198314593222676) (lf 15704563818) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14027432139) (lf 123709890961569))) (node (node (node (lf 1417349) (lf 136904835916005) (lf 1417349) (lf 1417349)) (node (lf 1368103) (lf 3244315) (lf 1368103) (lf 1368103)) (node (lf 105015911276715) (lf 102264782405656) (lf 105015911276715) (lf 105015911276715)) (lf 102762974726246480931749908)) (node (node (lf 99516071190675) (lf 132507057823949) (lf 99516071190675) (lf 99516071190675)) (node (lf 58826892337187) (lf 3162439) (lf 58826892337187) (lf 58826892337187)) (node (lf 12685090993) (lf 123159530176596) (lf 12685090993) (lf 12685090993)) (lf 104576584825608357357961290)) (node (node (lf 6789122479188201341064) (lf 111225898279994892218925104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040452263) (lf 3359091) (lf 16040452263) (lf 16040452263)) (lf 15637995717) (lf 52232909938719)) (node (node (lf 14966595743) (lf 69826438225983) (lf 14966595743) (lf 14966595743)) (node (lf 1499191) (lf 11275395112) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 7181459523)))) (node (node (node (node (lf 1335429) (lf 107598678076773038304280644) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 3260675) (lf 1335331) (lf 1335331)) (node (lf 855784546461073558) (lf 15704580202) (lf 855784546461073558) (lf 855784546461073558)) (lf 62128917192781)) (node (node (lf 1433759) (lf 1925227) (lf 1433759) (lf 1433759)) (node (lf 127005338427555) (lf 3522857) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100906021045) (lf 126455112319016) (lf 139100906021045) (lf 139100906021045)) (lf 103366625961301253300994070)) (node (node (lf 47830836371475) (lf 69826572574767) (lf 47830836371475) (lf 47830836371475)) (node (lf 1053944579064422562) (lf 3539285) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14161584323) (lf 128657491050586) (lf 14161584323) (lf 14161584323)) (lf 1810525)) (node (node (lf 120407060603027) (lf 974899) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421747) (lf 1089543) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 140202699579599))) (node (node (node (lf 1351813) (lf 1044961022799544484) (lf 1351813) (lf 1351813)) (node (lf 12013887651) (lf 3260685) (lf 12013887651) (lf 12013887651)) (node (lf 136901614297241) (lf 12215001142) (lf 136901614297241) (lf 136901614297241)) (lf 5704933395)) (node (node (lf 3422724115) (lf 130307900137643) (lf 3422724115) (lf 3422724115)) (node (lf 57727649128485) (lf 3391797) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705567) (lf 16644472884) (lf 69823216705567) (lf 69823216705567)) (lf 48934106603545)) (node (node (lf 7895918115861830975622) (lf 140203907735759) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15906218155) (lf 3440993) (lf 15906218155) (lf 15906218155)) (node (lf 15369543875) (lf 16913301604) (lf 15369543875) (lf 15369543875)) (lf 121510733455517)) (node (node (lf 6241624093) (lf 8523800663) (lf 6241624093) (lf 6241624093)) (node (lf 12550824099) (lf 14228168788) (lf 12550824099) (lf 12550824099)) (lf 1053955576194228418) (lf 70925010313297))) (node (node (node (lf 237585) (lf 131407143297191) (lf 237585) (lf 237585)) (node (lf 99517413499043) (lf 3162391) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576115739) (lf 15704662122) (lf 34638576115739) (lf 34638576115739)) (lf 1744981)) (node (node (lf 1220629) (lf 62129722662957) (lf 1220629) (lf 1220629)) (node (lf 101716168319113) (lf 3506491) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551866551) (lf 117660227125306) (lf 140200551866551) (lf 140200551866551)) (lf 14564368537)) (node (node (lf 84628054252200188107210760) (lf 70926084202605) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243495) (lf 3359083) (lf 4228243495) (lf 4228243495)) (node (lf 14430036163) (lf 17047715966) (lf 14430036163) (lf 14430036163)) (lf 1826911)) (node (node (lf 4228128799) (lf 8255135803) (lf 4228128799) (lf 4228128799)) (node (lf 103915996995749) (lf 2031749) (lf 103915996995749) (lf 103915996995749)) (lf 14027432133) (lf 1013431976714764448))) (node (node (node (lf 1679533) (lf 16175145191) (lf 1679533) (lf 1679533)) (node (lf 30239724216359) (lf 3522847) (lf 30239724216359) (lf 30239724216359)) (node (lf 855787295844221098) (lf 123155503644696) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330785941)) (node (node (lf 117110136283283) (lf 139104127590605) (lf 117110136283283) (lf 117110136283283)) (node (lf 58827831861283) (lf 3162443) (lf 58827831861283) (lf 58827831861283)) (node (lf 104466222612656) (lf 131955623329876) (lf 104466222612656) (lf 104466222612656)) (lf 104576584825607806998102042)) (node (node (lf 7969822190145161576584) (lf 132507192074449) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 26941189365801) (lf 3506547) (lf 26941189365801) (lf 26941189365801)) (lf 14027382921) (lf 69825364418591)) (node (node (lf 12819095703) (lf 115457138711704186097745982) (lf 12819095703) (lf 12819095703)) (node (lf 34638307680279) (lf 12214919222) (lf 34638307680279) (lf 34638307680279)) (lf 7449731143) (lf 15369789635)))) (node (node (node (node (lf 1597575) (lf 107598678076771388835266596) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (node (lf 31339772715033) (lf 2031751) (lf 31339772715033) (lf 31339772715033)) (lf 15101206735)) (node (node (lf 1187857) (lf 59930564976683) (lf 1187857) (lf 1187857)) (node (lf 8486285992611741450374) (lf 3309867) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058205) (lf 16912810024) (lf 12685058205) (lf 12685058205)) (lf 103367511432038389123694614)) (node (node (lf 84023517438318590189256710) (lf 69826438324303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009387) (lf 3473751) (lf 4094009387) (lf 4094009387)) (node (lf 15235342531) (lf 139652607492186) (lf 15235342531) (lf 15235342531)) (lf 51133398294605)) (node (node (lf 120409073901723) (lf 811091) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959873587) (lf 1187973) (lf 3959873587) (lf 3959873587)) (lf 12175328519691929477186) (lf 9371954918371161194654))) (node (node (node (lf 188423) (lf 61029808365639) (lf 188423) (lf 188423)) (node (lf 29139809902627) (lf 3211535) (lf 29139809902627) (lf 29139809902627)) (node (lf 101716973658265) (lf 14228267092) (lf 101716973658265) (lf 101716973658265)) (lf 6107586627)) (node (node (lf 3422773267) (lf 1071986469458690250) (lf 3422773267) (lf 3422773267)) (node (lf 89464347790445215167578120) (lf 3522869) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 11732696719070832476190) (lf 116560447045686) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 14564384981)) (node (node (lf 1253401) (lf 131407411994799) (lf 1253401) (lf 1253401)) (node (lf 12684992677) (lf 3375461) (lf 12684992677) (lf 12684992677)) (node (lf 14295867589) (lf 16644882534) (lf 14295867589) (lf 14295867589)) (lf 139103322218709)) (node (node (lf 12684861595) (lf 7986667575) (lf 12684861595) (lf 12684861595)) (node (lf 31339638579237) (lf 14630821978) (lf 31339638579237) (lf 31339638579237)) (lf 5436448843) (lf 106390194929471084095537184))) (node (node (node (lf 368669) (lf 1071984270166769830) (lf 368669) (lf 368669)) (node (lf 125905692598437) (lf 3375385) (lf 125905692598437) (lf 125905692598437)) (node (lf 94905178115550791936065562) (lf 2031761) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995624981)) (node (node (lf 46732801122323) (lf 132507057873101) (lf 46732801122323) (lf 46732801122323)) (node (lf 8560081976655523119240) (lf 3309885) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551833759) (lf 126456320278586) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930329)) (node (node (lf 119307280507029) (lf 62129856716849) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879702699) (lf 3342701) (lf 11879702699) (lf 11879702699)) (lf 15503909063) (lf 53332690034719)) (node (node (lf 6375596059) (lf 16980345020) (lf 6375596059) (lf 6375596059)) (node (lf 103916265447573) (lf 17046741118) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 1859683))) (node (node (node (lf 647185) (lf 15638257833) (lf 647185) (lf 647185)) (node (lf 56628540137507) (lf 3391779) (lf 56628540137507) (lf 56628540137507)) (node (lf 855786745484361882) (lf 131951596797976) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330671253)) (node (node (lf 117110136348821) (lf 8855504637150434525356) (lf 117110136348821) (lf 117110136348821)) (node (lf 129204361732267) (lf 3293515) (lf 129204361732267) (lf 129204361732267)) (node (lf 103366442483872) (lf 119861129461846) (lf 103366442483872) (lf 103366442483872)) (lf 121510733439179)) (node (node (lf 50029859676187) (lf 8892402629997261095088) (lf 50029859676187) (lf 50029859676187)) (node (lf 11215841098488869093392) (lf 3187075) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15638077637) (lf 140202833862875)) (node (node (lf 1318945) (lf 17114710238) (lf 1318945) (lf 1318945)) (node (lf 93696104703966975552176150) (lf 14228185172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027448519) (lf 15504007331)))) (node (node (node (node (lf 873787397950718084) (lf 130307497681093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87650737709102135901454371) (lf 3547567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 101717107974313) (lf 17046757502) (lf 101717107974313) (lf 101717107974313)) (lf 16174948557)) (node (node (lf 663569) (lf 109412288176133265261609034) (lf 663569) (lf 663569)) (node (lf 1384489) (lf 3440943) (lf 1384489) (lf 1384489)) (node (lf 139100905971885) (lf 116560312827956) (lf 139100905971885) (lf 139100905971885)) (lf 122609976533143)) (node (node (lf 118207768879251) (lf 110620845065368920025317422) (lf 118207768879251) (lf 118207768879251)) (node (lf 7315267629) (lf 3391835) (lf 7315267629) (lf 7315267629)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (lf 12839366271999406604316)) (node (node (lf 981886983952629915) (lf 1859795) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840787) (lf 11275378728) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 1843297))) (node (node (node (lf 1237127) (lf 108203214782563847118569510) (lf 1237127) (lf 1237127)) (node (lf 55528357437477) (lf 3326223) (lf 55528357437477) (lf 55528357437477)) (node (lf 16711622825) (lf 14630920282) (lf 16711622825) (lf 16711622825)) (lf 14295916739)) (node (node (lf 12013707411) (lf 1071985919098699946) (lf 12013707411) (lf 12013707411)) (node (lf 97318121824421) (lf 3473719) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325179) (lf 125356540198966) (lf 17114325179) (lf 17114325179)) (lf 136904298930391)) (node (node (lf 18143619768329) (lf 140203773452463) (lf 18143619768329) (lf 18143619768329)) (node (lf 1433647) (lf 3506533) (lf 1433647) (lf 1433647)) (node (lf 8412670172895966150788) (lf 16644915306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139103053717709)) (node (node (lf 14832378013) (lf 16711876792) (lf 14832378013) (lf 14832378013)) (node (lf 93091568025198314593337380) (lf 15301910628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5436448837) (lf 123710025212113))) (node (node (node (lf 1286289) (lf 57731273498665) (lf 1286289) (lf 1286289)) (node (lf 8412490009117514285188) (lf 3490073) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105016045559963) (lf 17046839422) (lf 105016045559963) (lf 105016045559963)) (lf 102762974726248130400632900)) (node (node (lf 46732801187861) (lf 130307900350637) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400875) (lf 3547567) (lf 1400875) (lf 1400875)) (node (lf 12819341473) (lf 16912957498) (lf 12819341473) (lf 12819341473)) (lf 52233044189259)) (node (node (lf 119307817394325) (lf 111225898279995991999184944) (lf 119307817394325) (lf 119307817394325)) (node (lf 11745452199) (lf 3408241) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 69825498701903)) (node (node (lf 86441664369572614550798358) (lf 2089087) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 846777897163571348) (lf 1187975) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436465227) (lf 6778806307))) (node (node (node (lf 647215) (lf 16712016101) (lf 647215) (lf 647215)) (node (lf 88859811120685952352403462) (lf 3227941) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1423171021246398492) (lf 98967321215016) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 990909030104334484)) (node (node (lf 7822230220957683957892) (lf 1957999) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816082649251) (lf 3211601) (lf 102816082649251) (lf 102816082649251)) (node (lf 5570601027) (lf 128657222615126) (lf 5570601027) (lf 5570601027)) (lf 122610245066907)) (node (node (lf 50031738740763) (lf 974965) (lf 50031738740763) (lf 50031738740763)) (node (lf 11879702697) (lf 3383707) (lf 11879702697) (lf 11879702697)) (lf 1044953874766020804) (lf 123710025162911)) (node (node (lf 10805829789) (lf 140203706269886) (lf 10805829789) (lf 10805829789)) (node (lf 105015777091751) (lf 14630838362) (lf 105015777091751) (lf 105015777091751)) (lf 14966972619) (lf 1876069))))) (node (node (node (node (node (lf 548899) (lf 57731139018789) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 3195139) (lf 15100813469) (lf 15100813469)) (node (lf 855785096552530070) (lf 15435874311) (lf 855785096552530070) (lf 855785096552530070)) (lf 8781650092566125297862)) (node (node (lf 1302663) (lf 16175145129) (lf 1302663) (lf 1302663)) (node (lf 127005338443943) (lf 3408169) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091067) (lf 119858042454056) (lf 16980091067) (lf 16980091067)) (lf 47834326425623)) (node (node (lf 30238650343447) (lf 62129856897103) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053937981860438178) (lf 3424597) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6644392003) (lf 123159932829786) (lf 6644392003) (lf 6644392003)) (lf 999920078253801626)) (node (node (lf 102815008792731) (lf 1007735) (lf 102815008792731) (lf 102815008792731)) (node (lf 16174686377) (lf 3539327) (lf 16174686377) (lf 16174686377)) (lf 1044953874766004360) (lf 122610245099679))) (node (node (node (lf 565253) (lf 130307497435301) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 3178765) (lf 11476983971) (lf 11476983971)) (node (lf 16711622839) (lf 12080021521) (lf 16711622839) (lf 16711622839)) (lf 5839167571)) (node (node (lf 1204243) (lf 131407546245323) (lf 1204243) (lf 1204243)) (node (lf 26940786663433) (lf 3244337) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 126455917625396) (lf 34638576148511) (lf 34638576148511)) (lf 999917328870719638)) (node (node (lf 118209782145171) (lf 140203907735783) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879686315) (lf 3342687) (lf 11879686315) (lf 11879686315)) (node (lf 11953940561512599404548) (lf 128658162139236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123709890977949)) (node (node (lf 4093878299) (lf 7852564533) (lf 4093878299) (lf 4093878299)) (node (lf 12550856883) (lf 12482723845) (lf 12550856883) (lf 12550856883)) (lf 129207314800843) (lf 70925010329689))) (node (node (node (lf 9740061023700435124228) (lf 131407277777063) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119098552483) (lf 3227925) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638710399003) (lf 15435874321) (lf 34638710399003) (lf 34638710399003)) (lf 14698569923)) (node (node (lf 12013756563) (lf 59930565189709) (lf 12013756563) (lf 12013756563)) (node (lf 128105521160359) (lf 3359035) (lf 128105521160359) (lf 128105521160359)) (node (lf 17114325151) (lf 16912924726) (lf 17114325151) (lf 17114325151)) (lf 136904298930389)) (node (node (lf 84628054144109948558278664) (lf 9372026984762097385646) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3154468903) (lf 3457383) (lf 3154468903) (lf 3154468903)) (node (lf 12027736546106338197510) (lf 139654083887216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9298167940976811278492)) (node (node (lf 1302559) (lf 8523833403) (lf 1302559) (lf 1302559)) (node (lf 103916265447603) (lf 16107044869) (lf 103916265447603) (lf 103916265447603)) (lf 13758980293) (lf 123709890896033))) (node (node (node (lf 1679493) (lf 15638257893) (lf 1679493) (lf 1679493)) (node (lf 25841275035683) (lf 3277083) (lf 25841275035683) (lf 25841275035683)) (node (lf 105015911276699) (lf 116558433779736) (lf 105015911276699) (lf 105015911276699)) (lf 102762974726248130400518164)) (node (node (lf 117108257235091) (lf 132507057823917) (lf 117108257235091) (lf 117108257235091)) (node (lf 58827831877675) (lf 3211591) (lf 58827831877675) (lf 58827831877675)) (node (lf 12685090977) (lf 125358553464916) (lf 12685090977) (lf 12685090977)) (lf 104576584825608357357961242)) (node (node (lf 7969714099905612644488) (lf 132507192107241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16040583343) (lf 3391859) (lf 16040583343) (lf 16040583343)) (lf 13356277897) (lf 69825364451407)) (node (node (lf 10671579287) (lf 115457138711704186634747998) (lf 10671579287) (lf 10671579287)) (node (lf 34638441930775) (lf 12080021511) (lf 34638441930775) (lf 34638441930775)) (lf 6375989323) (lf 7181459491)))) (node (node (node (node (lf 1597573) (lf 107598678076773038304280612) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 3293443) (lf 2617548835) (lf 2617548835)) (node (lf 1515577) (lf 16107044871) (lf 1515577) (lf 1515577)) (lf 12396644407632502292496)) (node (node (lf 1695903) (lf 61030211084363) (lf 1695903) (lf 1695903)) (node (lf 127005875298467) (lf 3162411) (lf 127005875298467) (lf 127005875298467)) (node (lf 139100906021037) (lf 128654135607336) (lf 139100906021037) (lf 139100906021037)) (lf 103367511432038939215151126)) (node (node (lf 47832446984211) (lf 69826438324327) (lf 47832446984211) (lf 47832446984211)) (node (lf 1417261) (lf 3359063) (lf 1417261) (lf 1417261)) (node (lf 15235326147) (lf 131956025983066) (lf 15235326147) (lf 15235326147)) (lf 53332555817045)) (node (node (lf 120409073885339) (lf 1007715) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959857203) (lf 1106053) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 140202699579551))) (node (node (node (lf 1613957) (lf 1062975421309026468) (lf 1613957) (lf 1613957)) (node (lf 15235113123) (lf 3293453) (lf 15235113123) (lf 15235113123)) (node (lf 12416622761) (lf 12482723857) (lf 12416622761) (lf 12416622761)) (lf 6107619411)) (node (node (lf 5570207763) (lf 131407411962059) (lf 5570207763) (lf 5570207763)) (node (lf 57728185999397) (lf 3424565) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216672815) (lf 16912908340) (lf 69823216672815) (lf 69823216672815)) (lf 53332287348761)) (node (node (lf 7896026202252887867526) (lf 140203907735727) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686309) (lf 3473761) (lf 11879686309) (lf 11879686309)) (node (lf 117111747289283) (lf 139653278580836) (lf 117111747289283) (lf 117111747289283)) (lf 139103053766861)) (node (node (lf 85837127663781805736280084) (lf 8523800631) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12550824083) (lf 14362001413) (lf 12550824083) (lf 12550824083)) (lf 1053962173398221003) (lf 70925010313249))) (node (node (node (lf 368657) (lf 1071984270166999238) (lf 368657) (lf 368657)) (node (lf 125905692565667) (lf 3211543) (lf 125905692565667) (lf 125905692565667)) (node (lf 32439015923739) (lf 16107044881) (lf 32439015923739) (lf 32439015923739)) (lf 48933972369477)) (node (node (lf 29138736029715) (lf 13429734148749316948012) (lf 29138736029715) (lf 29138736029715)) (node (lf 128105521160357) (lf 3522875) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551866543) (lf 119859250413626) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026649)) (node (node (lf 84628054252200188107194376) (lf 62129856946257) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7449468967) (lf 3391851) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 53332690034775)) (node (node (lf 6375612447) (lf 139104127525053) (lf 6375612447) (lf 6375612447)) (node (lf 103915996995733) (lf 2064389) (lf 103915996995733) (lf 103915996995733)) (lf 14832771277) (lf 1013431976714698912))) (node (node (node (lf 918828892453732484) (lf 132506789404841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 56628003282983) (lf 3178785) (lf 56628003282983) (lf 56628003282983)) (node (lf 855787295844221082) (lf 125354526933016) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237829)) (node (node (lf 99516339658901) (lf 139104127590573) (lf 99516339658901) (lf 99516339658901)) (node (lf 10994520702001000833058) (lf 3195211) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 104466222612640) (lf 16644735060) (lf 104466222612640) (lf 104466222612640)) (lf 122610379350227)) (node (node (lf 7969822190145161560200) (lf 132507057856689) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62125695688749) (lf 3539315) (lf 62125695688749) (lf 62125695688749)) (lf 15638143175) (lf 105784551419033653416149022)) (node (node (lf 14966579351) (lf 115457138711701987074490430) (lf 14966579351) (lf 14966579351)) (node (lf 34638307581975) (lf 12482723847) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 15369789603)))) (node (node (node (node (lf 1335443) (lf 107598678076773038304034852) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (node (lf 31339638497305) (lf 2064391) (lf 31339638497305) (lf 31339638497305)) (lf 16174948559)) (node (node (lf 139273) (lf 61030076801099) (lf 139273) (lf 139273)) (node (lf 8486322021408760414342) (lf 3457325) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091061) (lf 139649252048936) (lf 16980091061) (lf 16980091061)) (lf 122610110881991)) (node (node (lf 84023517546408279781031942) (lf 69826438324271) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7315234859) (lf 3490135) (lf 7315234859) (lf 7315234859)) (node (lf 14161633475) (lf 125359358771296) (lf 14161633475) (lf 14161633475)) (lf 51133398294557)) (node (node (lf 120409073868947) (lf 811059) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405347) (lf 10200743941) (lf 3691405347) (lf 3691405347)) (lf 113813212455107) (lf 9371954918371161129118))) (node (node (node (lf 319495) (lf 108203214782563847118798918) (lf 319495) (lf 319495)) (node (lf 55528088969251) (lf 3244303) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614280873) (lf 14362001425) (lf 136901614280873) (lf 136901614280873)) (lf 6107586579)) (node (node (lf 82814444134824463330082835) (lf 1071986469458690218) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 89464347826474012186542088) (lf 3359031) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819325111) (lf 117659958689846) (lf 12819325111) (lf 12819325111)) (lf 136903762043093)) (node (node (lf 18143619768341) (lf 140203773485263) (lf 18143619768341) (lf 18143619768341)) (node (lf 15906218149) (lf 3391845) (lf 15906218149) (lf 15906218149)) (node (lf 15369609413) (lf 16913317990) (lf 15369609413) (lf 15369609413)) (lf 123709890928797)) (node (node (lf 14832345243) (lf 136904835801273) (lf 14832345243) (lf 14832345243)) (node (lf 33538930286629) (lf 15033171973) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 106390194929471084095471648))) (node (node (node (lf 630813) (lf 1071983720075411622) (lf 630813) (lf 630813)) (node (lf 125906229469349) (lf 3408153) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124557991190806554) (lf 2064401) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 46734814781461)) (node (node (lf 29139004497941) (lf 132507057873069) (lf 29139004497941) (lf 29139004497941)) (node (lf 8560118005452542083208) (lf 3277119) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371806279240076607646) (lf 128655343566906) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16711884953)) (node (node (lf 119307817394327) (lf 70926084186161) (lf 119307817394327) (lf 119307817394327)) (node (lf 11879702695) (lf 3285391) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 53332690001999)) (node (node (lf 4228112407) (lf 139104060407996) (lf 4228112407) (lf 4228112407)) (node (lf 101716973625493) (lf 139271) (lf 101716973625493) (lf 101716973625493)) (lf 15906611405) (lf 6913040483))) (node (node (node (lf 253959) (lf 136905372803301) (lf 253959) (lf 253959)) (node (lf 56628540203047) (lf 3457315) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548349) (lf 16644243480) (lf 1548349) (lf 1548349)) (lf 990910679573217476)) (node (node (lf 6641530511650192507012) (lf 9298240007368015970476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102815948431523) (lf 3342667) (lf 102815948431523) (lf 102815948431523)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (lf 121510733439131)) (node (node (lf 32437539397651) (lf 1085498367919390896) (lf 32437539397651) (lf 32437539397651)) (node (lf 11216124826914795126800) (lf 3219847) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15638143173) (lf 123710025195679)) (node (node (lf 53328528793625) (lf 17114710206) (lf 53328528793625) (lf 53328528793625)) (node (lf 93696104730989123407757334) (lf 14362001415) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14966989007) (lf 15772442819)))) (node (node (node (node (lf 1089541) (lf 130307497681061) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (node (lf 101717107974297) (lf 10200743953) (lf 101717107974297) (lf 101717107974297)) (lf 132506252353741)) (node (node (lf 1187977) (lf 109412288176133265261609002) (lf 1187977) (lf 1187977)) (node (lf 26940786663461) (lf 3457327) (lf 26940786663461) (lf 26940786663461)) (node (lf 139100905971869) (lf 117659824472116) (lf 139100905971869) (lf 139100905971869)) (lf 999917878962176198)) (node (node (lf 100615985504407) (lf 132507192090855) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009381) (lf 3440987) (lf 4094009381) (lf 4094009381)) (node (lf 46734412128323) (lf 16644833376) (lf 46734412128323) (lf 46734412128323)) (lf 12839352759550854397980)) (node (node (lf 981886983952621714) (lf 1859763) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12282405043) (lf 12080021509) (lf 12282405043) (lf 12282405043)) (lf 129206375243971) (lf 53332690051153))) (node (node (node (lf 1368199) (lf 108203214782563297027211302) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 3391763) (lf 55528894308389) (lf 55528894308389)) (node (lf 16711622809) (lf 15033171985) (lf 16711622809) (lf 16711622809)) (lf 14295916691)) (node (node (lf 14161191059) (lf 1941613) (lf 14161191059) (lf 14161191059)) (node (lf 101716168335525) (lf 3506487) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292335) (lf 126456051843126) (lf 12819292335) (lf 12819292335)) (lf 16711885015)) (node (node (lf 48930482233367) (lf 9372026984762366017742) (lf 48930482233367) (lf 48930482233367)) (node (lf 3288719403) (lf 3539301) (lf 3288719403) (lf 3288719403)) (node (lf 1630279) (lf 16913350762) (lf 1630279) (lf 1630279)) (lf 139103053717661)) (node (node (lf 12684861589) (lf 136904768684216) (lf 12684861589) (lf 12684861589)) (node (lf 93091568025198314593337364) (lf 15435874309) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241787981) (lf 123710025212065))) (node (node (node (lf 1417361) (lf 62129454243881) (lf 1417361) (lf 1417361)) (node (lf 8412526037914533249156) (lf 3522841) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399648939) (lf 92369177608216) (lf 103916399648939) (lf 103916399648939)) (lf 102762089264516544363790356)) (node (node (lf 83417800140907063963435012) (lf 139104127639757) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32438747504683) (lf 3178821) (lf 32438747504683) (lf 32438747504683)) (node (lf 12819308721) (lf 139650460008506) (lf 12819308721) (lf 12819308721)) (lf 52233044189211)) (node (node (lf 101715094446217) (lf 111225344864161882050265136) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226795) (lf 3441009) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 69825498701855)) (node (node (lf 10805829787) (lf 70927023792239) (lf 10805829787) (lf 10805829787)) (node (lf 828761849185206420) (lf 10200743943) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465223) (lf 7181492323))) (node (node (node (lf 9961593105864873607174) (lf 136904835899561) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218610196643) (lf 3211559) (lf 96218610196643) (lf 96218610196643)) (node (lf 1423171020843745308) (lf 100066832859176) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 990910679573102740)) (node (node (lf 7822230220957885309060) (lf 62129856929895) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 129204361715875) (lf 3260753) (lf 129204361715875) (lf 129204361715875)) (node (lf 6644342851) (lf 131955757547606) (lf 6644342851) (lf 6644342851)) (lf 122610245001371)) (node (node (lf 50031738707987) (lf 1007733) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849705) (lf 3408255) (lf 132503030849705) (lf 132503030849705)) (lf 972891882010476680) (lf 140202833862863)) (node (node (lf 123705863954589) (lf 70927023743073) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015777091735) (lf 15033171975) (lf 105015777091735) (lf 105015777091735)) (lf 16040714443) (lf 57731139264581))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 59930162274341) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813465) (lf 3219847) (lf 15100813465) (lf 15100813465)) (node (lf 828762948696850582) (lf 15436144742) (lf 828762948696850582) (lf 828762948696850582)) (lf 1712209)) (node (node (lf 1433735) (lf 16712016041) (lf 1433735) (lf 1433735)) (node (lf 127005875314855) (lf 3424553) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399665325) (lf 123156577386536) (lf 103916399665325) (lf 103916399665325)) (lf 52232641372183)) (node (node (lf 47830836387863) (lf 62129856897071) (lf 47830836387863) (lf 47830836387863)) (node (lf 1053944579064430763) (lf 3473749) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (lf 990912328639266970)) (node (node (lf 120407194837147) (lf 974947) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855234388183685070992) (lf 3211649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 140202699612367))) (node (node (node (lf 1122437) (lf 1062977070778040516) (lf 1122437) (lf 1122437)) (node (lf 12013854883) (lf 3195149) (lf 12013854883) (lf 12013854883)) (node (lf 101717107875993) (lf 12080783412) (lf 101717107875993) (lf 101717107875993)) (lf 6107603027)) (node (node (lf 1543675923) (lf 131407546245291) (lf 1543675923) (lf 1543675923)) (node (lf 31339370061861) (lf 3309873) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705591) (lf 128654940913716) (lf 69823216705591) (lf 69823216705591)) (lf 1777753)) (node (node (lf 118209782210711) (lf 132507192058063) (lf 118209782210711) (lf 118209782210711)) (node (lf 11611234469) (lf 3375457) (lf 11611234469) (lf 11611234469)) (node (lf 13758931139) (lf 131956697071716) (lf 13758931139) (lf 13758931139)) (lf 121510733455565)) (node (node (lf 2214830101) (lf 7852433461) (lf 2214830101) (lf 2214830101)) (node (lf 12282388643) (lf 12483338298) (lf 12282388643) (lf 12282388643)) (lf 129207314768067) (lf 53332690018337))) (node (node (node (lf 11342651529) (lf 131407143526599) (lf 11342651529) (lf 11342651529)) (node (lf 99517145063587) (lf 3277077) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064487963) (lf 15436226662) (lf 33539064487963) (lf 33539064487963)) (lf 14698569875)) (node (node (lf 14161240211) (lf 59930565189677) (lf 14161240211) (lf 14161240211)) (node (lf 97318121808009) (lf 3391803) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309487) (lf 139650191573046) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493337)) (node (node (lf 84628054252200188107210772) (lf 9372022478413690945710) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243499) (lf 3506535) (lf 4228243499) (lf 4228243499)) (node (lf 12027736550504384708614) (lf 2064632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9298154428528259072156)) (node (node (lf 2214846491) (lf 8255266907) (lf 2214846491) (lf 2214846491)) (node (lf 101716973740197) (lf 16107217008) (lf 101716973740197) (lf 101716973740197)) (lf 14832738507) (lf 1013431976714764496))) (node (node (node (lf 1417373) (lf 128108608659625) (lf 1417373) (lf 1417373)) (node (lf 30239321546787) (lf 3326235) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911211163) (lf 117657945423896) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237843)) (node (node (lf 99516339626131) (lf 139104396091597) (lf 99516339626131) (lf 99516339626131)) (node (lf 58827026554915) (lf 3227975) (lf 58827026554915) (lf 58827026554915)) (node (lf 12685025441) (lf 126458065109076) (lf 12685025441) (lf 12685025441)) (lf 104576584825608357357895706)) (node (node (lf 7969822190145161576596) (lf 132507192107217) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8781505959783715651750) (lf 3424627) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564335815) (lf 69825364451359)) (node (node (lf 12819095707) (lf 115457138711704186634747966) (lf 12819095707) (lf 12819095707)) (node (lf 31339772698647) (lf 12080701492) (lf 31339772698647) (lf 31339772698647)) (lf 7449731147) (lf 15504023779)))) (node (node (node (node (lf 1204359) (lf 107598382910851810972958756) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 3326211) (lf 2885984291) (lf 2885984291)) (node (lf 31339772813353) (lf 16107233392) (lf 31339772813353) (lf 31339772813353)) (lf 12396716465226540220432)) (node (node (lf 1695919) (lf 61030211084331) (lf 1695919) (lf 1695919)) (node (lf 127005875364007) (lf 3195179) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100906021021) (lf 131952670539816) (lf 139100906021021) (lf 139100906021021)) (lf 103367511405016791359471638)) (node (node (lf 47832447049751) (lf 61030076833871) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703019) (lf 3408215) (lf 3288703019) (lf 3288703019)) (node (lf 13624729795) (lf 16644784218) (lf 13624729795) (lf 13624729795)) (lf 53332555817037)) (node (node (lf 102815008776339) (lf 1007699) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187619) (lf 1187845) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 9371954918371161194702))) (node (node (node (lf 1105927) (lf 1062977070777794724) (lf 1105927) (lf 1105927)) (node (lf 8338730055520019054755) (lf 3326221) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12416622745) (lf 12483436602) (lf 12416622745) (lf 12416622745)) (lf 5839151171)) (node (node (lf 1812127763) (lf 131407411765419) (lf 1812127763) (lf 1812127763)) (node (lf 57728186064937) (lf 3473717) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672799) (lf 139650057355316) (lf 69823216672799) (lf 69823216672799)) (lf 53332287332377)) (node (node (lf 7896026205551489900678) (lf 140203773485287) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685025453) (lf 3490145) (lf 12685025453) (lf 12685025453)) (node (lf 125907840311491) (lf 128658296356966) (lf 125907840311491) (lf 125907840311491)) (lf 139103053766813)) (node (node (lf 10805813403) (lf 7986798679) (lf 10805813403) (lf 10805813403)) (node (lf 6863008549520194945170) (lf 14362386518) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053962173263995074) (lf 106390194929471084095537232))) (node (node (node (lf 630801) (lf 1071984270166999206) (lf 630801) (lf 630801)) (node (lf 125906229436579) (lf 3227927) (lf 125906229436579) (lf 125906229436579)) (node (lf 94905178124558541550665770) (lf 16107315312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 48933972369429)) (node (node (lf 46730922074131) (lf 132507057873125) (lf 46730922074131) (lf 46730922074131)) (node (lf 6789194545579406164104) (lf 3178813) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (lf 16711950553)) (node (node (lf 88520954929301) (lf 62129856946225) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449600047) (lf 3441003) (lf 7449600047) (lf 7449600047)) (lf 14430101703) (lf 53332690034767)) (node (node (lf 2080595991) (lf 16980476124) (lf 2080595991) (lf 2080595991)) (node (lf 99517816152213) (lf 2064517) (lf 99517816152213) (lf 99517816152213)) (lf 15906513101) (lf 1013431976446263456))) (node (node (node (lf 253969) (lf 16712016103) (lf 253969) (lf 253969)) (node (lf 56628540153895) (lf 3211553) (lf 56628540153895) (lf 56628540153895)) (node (lf 855787295844155546) (lf 126454038577176) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781)) (node (node (lf 117108525703317) (lf 9298240007368016167116) (lf 117108525703317) (lf 117108525703317)) (node (lf 10994736874783114616866) (lf 3244363) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 104466222547104) (lf 16913170516) (lf 104466222547104) (lf 104466222547104)) (lf 122610379350219)) (node (node (lf 1269787) (lf 1085498367919587536) (lf 1269787) (lf 1269787)) (node (lf 62125695688745) (lf 3252619) (lf 62125695688745) (lf 62125695688745)) (lf 15637995657) (lf 123710025195735)) (node (node (lf 14966841503) (lf 115457101795695841518534718) (lf 14966841503) (lf 14966841503)) (node (lf 93696104730989123407855654) (lf 12483354682) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 100949364644900102929465414) (lf 15772475619)))) (node (node (node (node (lf 1597587) (lf 130307766132963) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 3482023) (lf 6644097059) (lf 6644097059)) (node (lf 1405154423445192728) (lf 2064519) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 132506252353743)) (node (node (lf 270353) (lf 61030076801067) (lf 270353) (lf 270353)) (node (lf 8486322024707362447494) (lf 3522861) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16980091053) (lf 100067638165556) (lf 16980091053) (lf 16980091053)) (lf 122610110881943)) (node (node (lf 87421443301523) (lf 69826438291535) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703013) (lf 3539287) (lf 3288703013) (lf 3288703013)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (lf 53332555767885)) (node (node (lf 837756402579759250) (lf 679987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405331) (lf 10201636888) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 9371954918370892693662))) (node (node (node (lf 581639) (lf 108203214782563847118798886) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 3260687) (lf 55528894275619) (lf 55528894275619)) (node (lf 136901614280857) (lf 14362484822) (lf 136901614280857) (lf 136901614280857)) (lf 14430150867)) (node (node (lf 10134659219) (lf 1071986469458493610) (lf 10134659219) (lf 10134659219)) (node (lf 89464347826477860678582280) (lf 3408183) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819325103) (lf 119858981978166) (lf 12819325103) (lf 12819325103)) (lf 119311441764505)) (node (node (lf 13745439023113) (lf 140203773485231) (lf 13745439023113) (lf 13745439023113)) (node (lf 15906349229) (lf 3424613) (lf 15906349229) (lf 15906349229)) (node (lf 15369674949) (lf 139653412798566) (lf 15369674949) (lf 15369674949)) (lf 139103322218701)) (node (node (lf 10805813397) (lf 16712007896) (lf 10805813397) (lf 10805813397)) (node (lf 31339638464533) (lf 15033475168) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 106390194929471083827036192))) (node (node (node (lf 630829) (lf 1908841) (lf 630829) (lf 630829)) (node (lf 125906229502117) (lf 3424537) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559987) (lf 2064529) (lf 105016045559987) (lf 105016045559987)) (lf 48933972254741)) (node (node (lf 46731190542357) (lf 139104127639781) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560118009301034123400) (lf 3309887) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819341497) (lf 131953878499386) (lf 12819341497) (lf 12819341497)) (lf 9150593986187843240088)) (node (node (lf 101715094462601) (lf 70926084153425) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819243183) (lf 3309935) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 69825498701911)) (node (node (lf 6375596055) (lf 139104060407996) (lf 6375596055) (lf 6375596055)) (node (lf 103915996881045) (lf 1187847) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 7181475939))) (node (node (node (lf 385055) (lf 16175145189) (lf 385055) (lf 385055)) (node (lf 88858040197222780681601030) (lf 3522851) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504365) (lf 16912678936) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573217428)) (node (node (lf 7822122132367603810436) (lf 9298226494919463764140) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 129204227498147) (lf 3539279) (lf 129204227498147) (lf 129204227498147)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (lf 121510733373595)) (node (node (lf 50029725442067) (lf 1085498367650955440) (lf 50029725442067) (lf 50029725442067)) (node (lf 11216124826914660876304) (lf 3416479) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15637979273) (lf 123710025162959)) (node (node (lf 53328528777241) (lf 17114579134) (lf 53328528777241) (lf 53328528777241)) (node (lf 93696104730988573316399126) (lf 14362402902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16040730831) (lf 15772442787)))) (node (node (node (node (lf 73733) (lf 130307766132933) (lf 73733) (lf 73733)) (node (lf 11476967587) (lf 3178761) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297269) (lf 10201735192) (lf 136901614297269) (lf 136901614297269)) (lf 16175079633)) (node (node (lf 1319057) (lf 109412288167125515646877738) (lf 1319057) (lf 1319057)) (node (lf 22542605918217) (lf 3522863) (lf 22542605918217) (lf 22542605918217)) (node (lf 9298010295745849426076) (lf 119858847760436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999917878962176150)) (node (node (lf 118208171548823) (lf 140203907735787) (lf 118208171548823) (lf 118208171548823)) (node (lf 7315234853) (lf 3490139) (lf 7315234853) (lf 7315234853)) (node (lf 55531042021443) (lf 16913268832) (lf 55531042021443) (lf 55531042021443)) (lf 123709890978005)) (node (node (lf 1286173) (lf 1728691) (lf 1286173) (lf 1286173)) (node (lf 12550840499) (lf 12080685108) (lf 12550840499) (lf 12550840499)) (lf 129207314784459) (lf 70925010329693))) (node (node (node (lf 1630343) (lf 131407277777123) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 3490067) (lf 55528894341157) (lf 55528894341157)) (node (lf 136901614182553) (lf 15033573472) (lf 136901614182553) (lf 136901614182553)) (lf 14698602707)) (node (node (lf 10403111059) (lf 62129722712165) (lf 10403111059) (lf 10403111059)) (node (lf 92919941079177) (lf 3522871) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292319) (lf 128655075131446) (lf 12819292319) (lf 12819292319)) (lf 14564384921)) (node (node (lf 48932092846103) (lf 9372026984762366017710) (lf 48932092846103) (lf 48932092846103)) (node (lf 3288719399) (lf 3359079) (lf 3288719399) (lf 3288719399)) (node (lf 56630687883331) (lf 139653681234026) (lf 56630687883331) (lf 56630687883331)) (lf 9298167940976811344076)) (node (node (lf 14832345237) (lf 136904768684216) (lf 14832345237) (lf 14832345237)) (node (lf 93091568007182266614972436) (lf 15436128358) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241755205) (lf 123710025179297))) (node (node (node (lf 1679505) (lf 62129454227497) (lf 1679505) (lf 1679505)) (node (lf 8412526040113556504708) (lf 3162395) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399648923) (lf 98966247473176) (lf 103916399648923) (lf 103916399648923)) (lf 102762974726248130400632852)) (node (node (lf 83418980732527781374738436) (lf 139104127639725) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 58827026571307) (lf 3195205) (lf 58827026571307) (lf 58827026571307)) (node (lf 12819308705) (lf 117661971955796) (lf 12819308705) (lf 12819308705)) (lf 52232909905995)) (node (node (lf 119307280490633) (lf 111225898279995991998988336) (lf 119307280490633) (lf 119307280490633)) (node (lf 16040452267) (lf 3457393) (lf 16040452267) (lf 16040452267)) (lf 14027382981) (lf 52232909938767)) (node (node (lf 10805829783) (lf 70927023595583) (lf 10805829783) (lf 10805829783)) (node (lf 846776247694688404) (lf 10201653272) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 6913024067))) (node (node (node (lf 1302673) (lf 15638241449) (lf 1302673) (lf 1302673)) (node (lf 100616656707747) (lf 3227943) (lf 100616656707747) (lf 100616656707747)) (node (lf 12685107381) (lf 102265856147496) (lf 12685107381) (lf 12685107381)) (lf 1761367)) (node (node (lf 1237015) (lf 69826572574827) (lf 1237015) (lf 1237015)) (node (lf 129205167055019) (lf 3342673) (lf 129205167055019) (lf 129205167055019)) (node (lf 5033746499) (lf 16644751446) (lf 5033746499) (lf 5033746499)) (lf 120410684874907)) (node (node (lf 10404224882845128286226) (lf 958563) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16174686383) (lf 3441023) (lf 16174686383) (lf 16174686383)) (lf 1044949476048404616) (lf 140202833862815)) (node (node (lf 10805829785) (lf 211114890608752) (lf 10805829785) (lf 10805829785)) (node (lf 100617327796375) (lf 15033491552) (lf 100617327796375) (lf 100617327796375)) (lf 14966972615) (lf 55531981545509))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c4e8873b0e7a3a2e476806c9d13152c3504e8790e238d2742c43b1c953a0e49289f49d031cec4e74e7f8fce218c4264e7d9c522aa273dc6b5137939e620f89ba9bef00940108df69cef1ad44db4e7590ae26e2739c7790aa61a8a738c6371cdf154c3504e6d8c6e1a82735c8711ccd39a66b88aa89ccf10d44dc4e658876398e4438e308f5b1eb43d089e89cc312ec6b64e5f966a20dc72eca13168138be4438e2e9cb7221c4db4e598e961a7a72bc39d0832101272ac7790d3d394e1c284f29c9318e47244e518852392a727c5a70e1139362a68d6a9c97221c4dc4e498e3e1c0a559ca1b1565391e21d838505ad391624b806c9c8728645844e418d6a26ea71fc6611c7b2ce45b08b069c770efc71ccb091c6f2cc45584e35887626e2719cb77160538c635e89bc9c5f10d44de4e2d9b5a2aba715c6bb136d38a65bd8b789c4f1e0c3524e258faa2042711c6c5136d38861d483a7003529fe5b78a7e9c3f10944dc4e1d90ae38321e1c9a7077d0ee61dc89830785386e2278ac5943a2b1270cc6b51c2f10944dd4e158aa637d2709c863136d384646b89d09c1f1b244db4e0d8d7a26da705c5410d1217b441a4e098d1227bc703cb1116e22dfa702c4311371380e2a988509c0328d4573cb6f15cd37fe3648dfd90f626da6fdc9af0c5a1d7c2a086889bf310646f84df78c4e19826fac6370d661a826f9c92512ed37c624a84f29bdf0e7420f84069bdb21a44db4deb892a2f326f4c49513a1379e2a9886f0d7a21444cd86a09bcb0e2c207826f077e20e46f1caa91bc32dec59f4ddf8ba201b26eec7d51019376e36989ba9b77171c6dd4dd98c6e1ad434f4dd7867a0bb26eacaeb16e62b726e4c6011b91374e49d86010121374618088ba9b9f1f5c45f889c9b9b0a0443888509b972dec5a54dc986ca02426e3c7d71141371647e8d169b87172438348af9a3e22bc6e0c48513a536f62058403085604aa6ddc5c9139d36864cf845f0e0522be4578d191382348468f89c71a0a30fc5ff8bb70e5a1cbc036848d1b7636f44fb8da10de236fe178846e9b7b133c26680909b7736ec1d68bff176e0eac00d899f115e34644e38d05138234843c385a10e1211944fb4dbb915e346468f89c71a0a1cb461f8bb70e5e01b42468dbb08d60cac4e84dbb915e34644e084bb1a4136e63f989a09b6f1fb44d04db5925627ca6d9c10f021a362a6d8c3ef106e368e55d8d8d96c22d126c5c27304ea357e6af80069b03032c32f48af9b0222bc6904d819a3e36346c082ff06020be461f8bff176e270c6c58d050b4e16942cf8d87003602440368195075a1cbc6d14daf81960efa457cd811b1a22bc17f8c3f17fe36bc26780910bf627ca6d7cd811b1a22bc4fa4da388da07bc3814d91832a1c0a6c6cd8106022ffc5db8da31b1a267c6c38d05138634846c884bb08d936b650b8b389b5704241f84da784de0fba6d2cd99161936465db8bff1b020c046c68d871a3e266c6d288b3187e35bc6d180c7030a36426c6cd1f1b46274c6c68c3f176e06d46b78da313a136966c08da31b52347a6c6cda31b020c0417c8d8d1a0a270c6908d1f1b4e36946d4c8a713a1369e45489d09b4b27d423189a09b1b30fc5ff8bb70e0e347c6c6872f00d9368e2428d1e9b431e243c380909b3f1fbc4d04d9d940a001a6ccca1d1601363e42b89b69ae7001c11f8d729b1b1cb43838d878c8e191400d4d81987e2edc6c08d8d133626742388d8f1b0e34844e18d1f1a0a123c24687071b2f1cb40364d879b1e36046c6899d08e211cc61f8bff176e133c6c38d9d116d363e6c08d8d133a11c42398c3f17fe2edc6c58d21099e133404885991b2d36366c08c3f17fe2edc6c68d211b32361c45d8d9f08e211bc1d583ad1b1e006a6cfcbff187e36346908d991b0e22d45db8d9c9b3336346908d81187e2ffc5db84cf08de11cc1d583ad0036366445c8d9d9a3e366e2478d6e9b3330fc5db859d1b2f347c247848d00d936366c08c3f17fe2edc4e18d1f1a0a36342d38d8b08e236561d583ad0035362e68f848f1b15363645c8d6f091e1cbc238899f0e0d362645a88bb066e17240364d819b1206cc61f8bb71b0236326c4cc3f176e36240c48d1f1b2735bc4e84d89976e2ffc6c483ab08ca006c6c98d051b22270c0f489f71a41364e61f8bb7031a36046bc4d89976e2ffc6bb8c3f08d6079c6c488b5117617246c7801b1b2206342d2806d01220cd41b0822e9b2306640da89d31a3d363e61f8bff0b4e168c6828091138613346904d8983ce30fc5ff8bb706ca024449a85fd1a4236244e18d1f1a0a06346b74d8d9a3e362461f8bb70366123403685c7139e347a6c5cc3f176e270c68f8d05091a167c0364d89987e2ffc5db88b9116e1fd43fb801b032a063c68289c31a42361e49b8935012136165198d8380b2289e5038a269b0335bc68f4d7f91fa20da6beca0301a635ee50080069af31fd42d388b89aef1fd43fb801a9aeb001c6b9c05914022dcc5124d7196f62ad26b7c8df11ba01b26b6c39f08fe11b26b5c99d1aa935a64d684a713cd359e2a9869c9acb26bc41a4d638a9235862d085189abf01f45028b7514653576519807c9ab7143428488b29ab30a044284d5782421a826aac28710a1354e07886789aa334a469988591a81353e6768cff0d5234726a6c029017206c40cb807f00d9) (ReplayFast.packedGroup 6 0x171429d4f6b8c721c0a740cf691c8a239c7404f6993a6274439e8ef89ecf0efc1e0840d08ea13ca77dc61d1df53d9606081289ec70a1c16b4e45893239127b0c5cf0b96209a7afc28b10a13d76494828b109d3d6e21084029eb325242a98d509eab3d54750c7371d413d567458f549eaf081439c87ca9eab273c4e887391c893d4e6dd85a89ea327cc4fb84c51b913c7e2ad8f1e91ef1754036873911ed3d3e00c8559109a214449482909e9b1af43678cf49e97174429d4f49925225da7a3ccf710b233e279fcf3b11d623b479f4f45989e27f462d4f438fce20aa7a0cf3b11d2239c79fcd9700da3cf624c89d29e77273c4e884971b2d3ce668186b519e13cde0ef81eb09dd365e3978d96969728745a58b6311361b7c4cc4f35925618544bb4f33898227da798c439040e05aa797c49507b53cb62a8884c9e57266c33c4e6d8d6e39b2794c86b109d3b260dd85d51d913c9e1c284ea9e4b14ac4154f23848e09f613e82d49e4309fc2034f1f924e213278ec28d080d3c6e2538eee9e330ccc0364f178fa6098c4274f1594322cea789c7ef10993c465998903143a2de44f74f0f8daa0fb2786c40d13713c2e36a89bc9de31b044de4ee1979204f45ca8ed5887a39ca769c91f13e53b3e43d89bc9d9b2dec5994ec78daa394a75dce070d113ace5b88b109d6336943444eaf96f62c32739c6d51375394e21b89ba964b3784599413d827a2f2256ac07d09622aae51b8b5515a92a263f489a094b3292c5b98a6c8bc3177c2f04a55885a394a51dc37b09d128461cf847f07b1205659283c380fa284451d413d81fe0f0c0848ba1102a04f2160cf0913c904f609e80ff078604245d08e7305822e7475884251d562e941c6802300420efc5588a1916123aba160c3c302122e8407f813d1ce6109400f80211d562e9452a814d03e6395c25e82c117992956011802114aa29645098a1715562a247788b9d071a3aca753c62d0e9a1b92739ce171741252e4ce88b4878703fc5d683c30f5a252a738c1950e1137ae31f8e7292971af44c8897d1d9e2abc50b8e7087872eb41e187ad8d7a0fb620689ba87872eb435e8bad027a03fc01180211da2385c5ce8ba107161eb45e889ad07860fb44a58ba9134e0efc5558a13150a3b4a4a5ce171d9a2e823d6ced1173a385c5d0838b004a008c01087ad1752269c1df8ab114322c246fb86611762188c3c1869e8f5b3b445ce8e1717420e2c5c78b890042007c6ec8e710f161e3450b809114b22abc261814d1d9e07cc6f543c39da22e7470b8ba107160094010801f135a3b1c4a583c317522aa45558ab1134e28745098a1916f22954584814d1d7619743d68bb49ce326dc5448e171d4e39c45d04ebf9352245c4f24ebb804a008475d413d9dc204f2746c19508e504f609e8bc89517238c0364a1b892a274a1f4ca1b151504fe4678972827b2eb409f86a7004600847688b9d1c2e2e841c5813d07da3b545428a1315560ee47678475134e26945e68ba91d1a2ee209ec6a701fe04fc09e83e91d7e3b1a543cb71150d3c267148b329e0f2ccc4084f058d7a3b42781c6a7136d3c0601280231c493bfe29b88269dfb239c4bc4efb91c625e277cc8e71d913bde4818ef58faa20d2772c7d5107120562068133102a3b945ce4815873a37bc74e8e79097a26e44438ef510de2ef2407c80f12fe205277acb89003a20c41498015043a0f641ee84930d9203da755c4b51d553bce143884e9de337bc20f82631d4e26e2777c757135627a2770c1091dc22e82776cecb15093bae3c58ee9927227ca773c55310993b9620a8e4b17313b8e7148b269dc33b6c5e44edf86c2024276ec6bd1cf136666cc8b789db71a9c70b4ed990ea26da76bc53d106917862f089e4959f2b3c23d4ed58d4e3b4e4db8ea78046007c42b88871d4d3b4621889ba9d9f008c01083bf137610c45ce4ecd804600846fa89b7137614f42a98857110e21ec2188bbd17322ee45ce89a50faa379275ecb7715553aee3308df70c462ec4739c76f0d3d0f0e0118021129626ec5d4843107862e72738c6bd1d79252e0128023004237643a589bb136e10c421d88571d762e745cc8bc504de2ef44318bb9134a0efc5548aaf143a285c5bc8b3913d227bc4a5881487d303fc01280230042007c4bd8989131626c41f489ad177a2f245e88e71029a29545098aab16060efc3308b9d175210c47204e718d4e39cc3538e709d972ddc59a4ec991d201b2763c023003e26ec4db84310876215c5ce8b9907160ad41f78d711505296e5988a5a9ce72ea43578e7317693b1644089b69d87243441e4ec18a6619d275fcbc90d4e3af64db82631bce3af252fcb7314bd3aee43488831d762ef275ecbbd110e3aee1378b989d7327a42f689e69d6f1c2c332c47513a5197632e89810cc928ce03e8181146629865ba8a609d6b0e94242846c9d5f3a9475789ba9d670efc758c9a71d5f1b245d442c1884a26e45c7801d092a0e746f783d909e60874160832d070e21d412d4ead892a10642764eab874a1012754c3d710593a9e15a8b989d4b00940108e9e9d471b3c4dd4ea191d6273a74fc6250cc13a761ce841f08093a6e50b8a889d3326645548b7b16c53a5e3c08e958b4a1c22749c77913ed37ae6f58b9d134a269c5dc8ba91d231ad46fe4e8f8a5a19d26f5c4311bd613b2746cb8f003a)) (q (ReplayFast.packedGroup 6 0x18944028c4b0fae1fec35380a30142027402f805d140620345998b39143a285c59f8b071f5e1984385851b18ae15fc29e89cf11e63e8c6f98977188e3f7647d88349f9f1b5460f880510ae3df47ee8fcf0e963f8c6f989b913ee311c20684a110b6308c21484351856309c0848fe09fc7215c7be8fdd1f9e1d2c36a8c1f100a313c42f88591846311c7b18c2b021226e44fb840d086a12846138fe187160efc7efce6907e13d8e050809d1ec53f7642b80a1013a26cc7d189af1856313c623885f18463d8e2148f629f9f215c7be86c91866189436a8c1f100a1a9c7e78c4f1be626e4623840d10b6308c21484351856309c084838b077e1a347edceaf15513f3e35386c918661b5460f880518961f5c3fd805f00ba252442f885911e6308c6238fcf1322272462b8c2f13a2273c24584750e16309c7d78e3907813f3e3128fcf143a2c047eccfaf0e163e527bec6cf187e1b2461986a71896316c4e089ab0eae3dfc7be8c4f1e8a3f5e47f89e49efb1b3c61f8c5b0eae26ac3648c330c4a201462587d70d4e028c04e8a031fae2c045838a1d142e2c3459c86891efa204a7ebc6a70d9230cc3678c3f0cfe020c03f87970c4a028c050809d0102017c02d8faf0cc21c2c386851b18ae30ec2bf897713a6251c2a685ab0e021c142428fd58c8e065a7bfc625014602745bc8b7f143a28545808b111efd3f4e394870085831f5c45f88ff13fa0b0440643eb93821d5c4cc89ef0d1a0fac7e8c42518553f3e5868b630d1a266407f8109071230ac1438fcd8852101a337c66f1f97307c36a8c529f9311d44eb466f8cde315a7ddc75718b53ebe312865e901307d43db466f9f5e04cc3fd880918a6017c02e805b172627444e988f30cde03f407b8015002e02f41d189a11f421fe2404cfaf1f7a20247dd89d29f8f0a3442a4fc5851a21427e1c0a3013a3f0642b857e9f77017c02d8fba901304cc7d78fbd010601fc02f805b1726274c33780f7002e02f405c85ab0e1220243cb4fbf8e46274a7dec6cf18a53eee33787409f7316ac3844faf98a604cc3fd8c4b0146028402d8b9318ae3ebc45e88bf189e25e44e788690cde03f407b83cd002a005c05e8fb38ff226827d7cfaf13463e4a7d7c133100a312c3eb8fb310ae20345998a1d167e26d442b808117b6016c5c986c91f5e221c440886f01fa03dc6118c4f188e0f3400a80b711fa20dc149826f080e30aa7d9c05b17263eca7dbc90d10693ece36480fd07a626e27d8c6d5183d284e3678c3e90131af4629480598a6201421d8431184608f46134805989608c43eb880514262d0462988091f62308c11e8c270142027c7d984f29f6b042460f4fb18142027416782d904c6215c4418871189e35fc623480998a608c4050809f013a2024613823d184610ec16c887109e2311c4d489b118b61304615480988623ec461b86c10d6a20247d9c49518ad3ec6050809f136626ac6158c5b098213c27d7c6bd10de30dc4d78c469f5b12842538fab89de12146174fa9921a20da7d3c62f1af520164028c529f4b22f44eb4f9f8c5218ac6ba4a2587420e8c00d4a018fae2314290880a9013016c5c983d907c20e8c07b4805900a308c11e8c2716ca2c0c11888091402289435e8c36944b1a9c6258a251f253dee43489b8944b1f5c4d186251f36198406583dc9403107c61586c90d7a30cc61b86251401280e05180a1117a22fc7bd4a019366312c3eb86a7134619847cd80cb1f3e0f7a404c805184608f4613823504762d94581823118961f5c3538bd7171e024c02d8b9310121af461b86c90d9e1b546198c3f183e148428f86251f4a197c38c8c5700b228945018a01000e029407b8f9b07ba0f7c20f848b185630bc4d98397139226627cdc39d1f3626cc6154fa597ae2e3c04980cf01ae35d27d1c9ab135e316c6238fa190d237ca7cfcc57091630bc7cec9c9072626627cdc389073e26644e48c2e9f2b273c62b48058462028404e8805188e314c43882d305b2098c143840d086a10fc6158c27183e0e2c7ca851b0d7a30dc7cd86251f253e6e60f86a70146027408489b307e62af450c8b150d1e3e6629e857e9f2b269458186a70d921af46198e9f186d28165ba8a049b3b07dc0a34a07940e147c6ce4d859b0a01f259ac10907e5201662587d7100a313c45f8b351346314c7c9c6c918652cd642c8b350462202c629851b1062028c050809d010602045ed86bd110e0b4c16c857f08523e4a402c2311f2a20127cbc8a1113a16e42c74f95814202744d28c53184e220c21a82d8900b2c0c05180a1100a3e5445e89791106314a06ac0d50779201611886a70142027442b880505b2314c21a86c90d7a1b546138c33186e307c74fc0d91d3d3e5659a823118961f5c405851b1062028c050809d010602045ed888505a615fc16c8c5308521af47c9c299003215726f9c0a3014237ca7c8c87310993e3e3a587029f1b289402c4f8b8e961f327c1c74b0ea23e0a7c4c6a70d7a1b5461b8c1f1f0f18947c2c0d90cbd3e0e3808c3a9f0312842354e3f9c7e202a7bfc6890cc23df629e851b0afd35ee5018d7a9ef725e46274f7981b20ef274bc63f1d2d3dde4d085151ea61bcc4e74f7585ca0bac37286e302f205f42c685891ae93dce4c3897b047a3dbc7b8ce2d10193dbe4c5897b01b208f420a83be95d72dcc5754f6d8a12) (ReplayFast.packedGroup 6 0x1af42c1501793fa26b448189e516fe28545a18c532026383280ac0d9077d404e42b887b110e310c61187d5202309bc41b500b98b602f461987b90ede30ec31389c318a626ec4db8df91da2309c43d900b201f221c611500ba0163f82806c38b01b230ac2158c1ea017311c62187d5134e26a442b8903084a30ac1c58e5d84de266441b8e5d16c940261f7900796fe40165b88ab8a00321ec6214fff96fe3fbe5b88b429bf321bc4db4a1991a2251a3ccc7ef11651d1e050809f1bf1030e05e805f00b61d243b78746817b020c03f879900be016c05e87490ee61d1a05ec07f010628643c886ef018602f43a58fef18a630cc61b8c3f0d521894385809f013a01fc5ed805b1726400c800801507420e9c07d8c27185604c44d381631ffe307a800c9b9133a30dc354870b17b62e4c2b686d50aea146460f90010035400e36a8c33186e30fc3548c1f200610c461350038c4a269c7c48b01143a2c347bb8fd0a00318941d183a9184e30ac4d38fff9fce3e227f7cc331fde269c4d18c53184e310c7fcc4311fe13fde58a8b3115793fc643d89b89fdf02f44d087d300fe020c50c87910de2030c5ed8b931fe2311c7f787eb0fda1fa400d8c4b18a630dc4d78c330c4a01fc5ed805b17263fdc21e8431084a04bc07e80c89fef028404f84f109e626e425084c10976125443e8c2b185e309c611826f081e0e347ce83ef16ca2ddc55b4fef986e030c050809f18863fbc629866f136a13c427989f1139a145a7fac015002e1fe27f8c9a1186e367c3f38c431fe219bc6294ff3961e2ddc5b24ff1988630cc61b805f00ba37cc47989d1092a309c6298f7d1372036421e8c1e8cdf215c3374fef814602747f58fed8a2614342bf4feb814602740418bdb00be2e4c2ae853b0afd3f9642b885910b626e46278c231fc610fc21a8f7d183e03646134a198f72030e62980c313751e663cb8799107f1c8c62b40c3818630dc619874b0e16027c04e805b172620fc50c8c1f02ca03ec00b89b7014602740418bdb00be2e4c43d853b10de15742be4eb19d623eba50cc83f184e269c31286ab01b23ebc5808b071612287450b8a19161a2ce45588f77185610a461189b71fca1a244d78f6f188e218c6214fe9847a0ee27f2ce2510de311a712c8570a7a028c04e887b0afa310c28d823d1c493dde4d98ff2907f189473c8ffd086e10d46158c1f18460424355868d161a2c4c50e8a1716022d144db88570146027443d886f1886311c4d187d504de196c41c851b058b14f42be40c398a630cc385874b0186309c4d380ff017a30dc312807f17b60b1460f812f02561aac06c83a91f5e2c0450e8b0d0d1a26ac4d78c5b188e26dc4d089bb107e0ff44fa42c5813e027402d8b93058a046421580fb02d90b1604f809d00fe2f6c09880b7087a05b2061c09f013a01fc5ed80c318a639e4097843702d9030e03f8bdb016e3fe409840bd986e1c2c041807f17b6017c02d86ed0e8e1e643a08f770f723fdc16280bd018604c47f88feb013e02747f48fed02d902f64e880bd1866027c04e8fe50d563fba05ec99f1866016c5c989a71346314c6138c43136e394c41083df017a03da7f2c09f013a3f947f7cc1f02ca3fac7f44fe59866267c7fa89d10142027c7f78faf0196036461383df09de3ff420689d1133e1d2c040805d09423f9458a8a19157a3fe4615810907e23ffc1c9830508e230ba7ffc05d1726235c12d843518a53fbe7fa8b01143a2c343a58fe513663f446294fe598661894051809d00be2e4c344853d0afa160c40f850b0a750b163768ff700be016c3a087b90e8e01fc04187991eee267c6198c370e961c2c7f28fef183e3fc47fa86ab058a2c3450e8b01092a309c7fdc9a71f0d0b1635589f508ea18941628c271ff63ff64d98c53083e30aa7fdc68d021230ac7fcce7918a50b163558625134e03647d78e3905893fde03f805b018e06627fac9bb18a53fce084868c858b028c04e808117b6017420683bd13160e2c1c68689185630bc29e840b08e60c144978293058a160a7f8c07f17b6030c0954fef813e027403f8bdb1fd63fa40b2816d018604c47f6c42b18a53fae7298c529fd3016c5c980bd01f53f967f28c529fcf2c044d98109143a2c343464fdb9fb60ef27bbc019002a1bb402f805b0e821de432445178106020402e89f513e627444e7851708b20c0c115822d1eee22ca28bc08300be22dc45a86ef0a2e16a27f2c4d713753f8e05180a1123e23444ba4f9b98961f5c402866f140620345998a1d16c62cfc1f58f7d0ff6028c050809d00be2e4c7d18df312ee311c47d88350a7a1b2436a857f1866307c29d850b0c4a03642868c271f3626821f5ca1318b626ac62589c10cde20143eb86a7014602843ab82c1189e280c4068b33143a2c345b18b7912ee23ec36489b9186618941f5466f900a312c3378c5b138226ac3678c3f0eae0b047f0466f98ae201462587d70cde203445f8fe19102313a337c8810cde284a7ecc6250cb519be02e87fb00be23cc4e7879b1f261c2c59c8a17160e2ccc50e8b63136a19bc62587d70ff6020c040805f00ba016c5c9864b0c4a1d0443788871f12250461389f31f360f74376825b1f9f088c4d04f7d900a312c3eb87fb0d4e017c02e86c918663f3c7be8881189e23cc45f880d1672285c5838fd89efb3df47e786c91866))) (q (q (ReplayFast.packedGroup 6 0x3dc55a8b0d2095403638580bd1f722ae43948c330cde423462189b9081a1a9c0408083184e403436a8c1f01b23e245848b311562423c415856110a221344a189f709420fec8298c2aa11f2ae45c98bdb04620efc1c4838d134230bc6c386f5043e11c2806c40d1f722ae43948c330c4a1c2c23a89cd104e20a428d82310cb62c245988ab1077240341dd508d93463df46f88c2701b23ec2337c8631886268c3374fb9986e314c35e8c5318ae2ae461b863f017a01fc5ed808300be1a7c7dc89f713e642344dd4fb998a6385c7dc4a5796e2295a7dccc5b185602f455c8c370c7e314c62b872918661a7c34e853d135a30ac03f8bdb0106017c6f889bb136e309c21e843b10ae269c60f81291eca308c06c8fb913421f4c3f487ef1886311c11e8de4a11b0ff421e84d702523d944e88fb91146268281fc6b3207d2afe56d8abea0c7268445988b50b4e08ac8314fb9802e02fc7dc508b9382279a844c8b108e5421e48188ff188e1fbc62550858942420e05e89f6a10301fc02d907f818a065a710cb9317b6388283ec7e720f141ee49789f2a0f30e744d0507797262f6c51289a09f7b10e42744ab9817a028c04f805b00be3ef455c87cf0e812ae655c8c52a0d324944f9502f8d1220d480bcd8d1625404e051809d17b6020c2c185850a521572766c0a3014223ec486897511a2312a55ccc5720d23ef405e8ab918b627dc4db886f188e26dc42b89bb1886221c6118431184e40e48178ecc9fa326c48094ab998ae1ccc61f8fbd017a2ae47628c4e9433028c05080810106405c50c89789f5b028404f84a11f5a3f4427850758146028447d897520162344623890d18952ae661d8751138627f46f88c27137610342128c2b135a0e2c7d689e916fe2dc455c83f11f6a03fc6ec8c369f5b028404f8faca0e721644d48ef71ffe27a2838cfff13c941be43789bc82cb03fc0b28c1ea0db218c427506790f6419a834cc5310f641a2835cb8112c22d7e5b08b5ea0d33ef44db50678a6e028c04e8584a0cb0e7c4d050639b2a0c0a830c08101061fa43f38940a0bf0e8c4d0505d91c2028c050887512f1416e31b869ca08b1f9c12a8867105538de5848e3707793ef67de9044a0b322fc82650578822414a6f8c0a1013e10c46f85055802a00643245053821226cc06c838b1f5e0fc4828cd711601413e23a89d0a09b1f5c406504b80ba017c34783f507e214f4131838907160e4c6138c2f091627441ef88f310422074428504990ce209a7bfc3f11b660fba51aca3500f91d1e05180a1013e25e480b89cd11f613bc25089ef16fe3dfc5b880d91622309c7bb87471855411e4308826a08b016c02f87410d92314a821c9b509e1410647089d09dc73b8c3d94b2f96622cba81fc6371acd40f600b81951f7140ee45f880c88d3267c2d38d7908d21c227dac9b3081a10f47da83f0a073028404f84c10e8b109427840bd98ae1d1405e808300fe1ca450bc7330f211d163a28a1718ad40de48189e4a06b01fc5ed8151016e04a2816c959203b2de45bd8b58a01f25144595001873e11b27eec09f013a0484215816a942f02f4041807f0e521ccc3ca4745817a1d1450b8c2b1c32314a50bc9b120391d16816805b00be1de43c18745017a40e450b8c52967f23f43ee8834942f1ad44db900f0d6a26dc80d9001188e26dc42b89bb189e285c7688c27047a2cfc4fa8ecd8faa103421284d718562744137838b117a40d47669026967f309c20680a1013e27c421284ef185611d41c583ba967311d450ec8bd13a1285e42b9037155e285c59c8aa9143a2cfc3ea80a3013a08f48138811117a22fc28d8c4b0afa145c29e8fdca057032c8155039817a314c35a89b710f6310c4d290379da2309a81acab5167e0fbc41b84a1206723ec4fa503181d60f7a736c1211cd940be4d88c2aa05b02f462986b51d8940ae28d8678a0533fd44d05027934a08f46ee4d779d9a2ad2061c51b0af902f602f805b017a030c3bc87830e81030e05e80c31aee313a7d5c0a1013e27b44f284a1138a3eaa812c6c11ca5408e46880a3014225e2810c9a9203b40746295017814602844bb500b8146028443489769aef314c50ac8811c19030e02f805b20161d0437886ef017a18fc61f80c30e1635dc6158a1518a53f5e4e08fd6968723ec4f24a1598b627f44a48c330e96028c04e808301022f6c02f8b930d7a406c62389451352240c8108c4b202e310c42c87d5204614ec2be853d0d3620d45a18a1516fe27944f689c5094230bc1d289a1080a102c3fb84290525408e040805d00321fd445d89a1074a0c0a810c903135227f44e087dd13ca2de45bf8a1d142a2d645a1902110ae21ec44388371886308c4d188bf05820a744ad5021814602742c189bd0a7a10a441a885d1845405e040805d11ae1fa445c89a1074a0e9c1814d7798b61d2c80b8c5318b6271461789c11896263c4c6897d135a2524619809f013a020c04086bd2036311c4a289031aee1abc60f90210d3610f40b550218146027402f8b930afa160c28d8857202621ec59f8c430a7628746ad8b33203f22f44054d77a036311c35e80a3013a35dc2be85830a36404c80f865a9aef2f6c5c9853d0d36152c6ca89a11aee1fa40648c430196216432f8835203f37845804e019c0201f280bcc53202e4076623901b8146027480cc55310de) (ReplayFast.packedGroup 6 0x1d343168f770daa3192893c3a5213d4496023816aa247169438051218b4a22e288fc6110af944762ad8854a23723444e85119840613ca88bc6030bea25da88ac9710bee25e2889ce8519d944462d287ef126222ca887c5a50c09443631f869c96a32d845a8510b83761d02884ce2913c9441e023816ca20b22ac3834aad96e22ab25a6cb771699440e0d784eca2031d5c86f50ff8a56146287ec535105d43ee46c88b30b8a209a87cc1b508d943de0ee846c9d9307a423648d593a23b244e948d391a6235403650f585f211aa518ca3100f943ce1958304a1e30d3c1a683eea1df12bc876c75d13d143ae10f846a945b01645918a2ca1d31d84873c62d0d1143964c9880aa1c725c42e78976a1c3078c27850df871626cc084841107e63fdc34850dd84c603fc1f950db8faa3392502ca05000d289e1b98059144e2a8a4a5c94b08d543662a98f12a1af0bfc23550d595f62b7e5ba8adea1a712144e850d1910e3c2a867c0b9036203ea866c04702c5432e113822508d5432629e884ca03b40744ad50c7808e1b540b550c582123192861ce071eed2aae4d882730fc220da259c905120e01f455584b2a18308c416c50bf921a279285ec30108d542ee3a589e4a173173c2be50b784aa284285ac54b0d3942ce31f89a0a16307740d78208a15f08040c981f0a15b21f44dc50ab8b461462854c62d19c1429e30f8976a14b14d441350a384c62a2e07f840891e311cc23581b31b1123964728a8a91df23bc03588f0a053031c8144ae396e62b8a850c7d51352240c41b509f850e100a84ec393094e114284dd09b135a26cc681509b996a26ac6635099996226cc66550979a6e26ac67c5095851a102a849c06900ce23ca848c6390e52274c7b5908f8e020cdc0d98dbb00d942362a88850a10b07ac0f78dd8a05b40b46b44fc58fe63f12841c73d0e7601b283bc7370e7201b2833c42b1375418e3548fd8a0af0f741ec81bd01ed414e25f811d0809412e016882a96cb2d944cc502f849220a276fc03d1dbd408e49684cd13e94036014802d0cf1400e43a882e9ffb0e341c58cb09fe7269c4d28ce49fcb18dc35a86769fc717344e74fbb89a61e344fb4fb9847a3e248134fb1982602427d5c7030e0a14542d54f9d8faa1f5c6974f9b93663e747f98f7694632dcc5184f899c5a0eea78ac5090b5538963648d0e968b20d4592880a961300a40de8ef8960b26647f98688960700a4016867a943304fc629483f80fa044451b8b5514a11d1e1c683ba858b196c71e881082cb132c205413f9572315c3948c330e8e310c4d18a19189e04fc6238747160a3ee455c8c570e521c8c61f80bd0e16361c62188590faa30cc31286a9135e027c04e807f00b62e4c02f8b0918b627dc41f8e25058a20d45a08b4516ee2d845818b130cbe1a3c06580d902c9389629d8f6d002e14343228709134211940cb4b0990b21f5431286a9014602743ab89031c4214f416285830a36221c32d8c2316123c547124e21935e40ba6ded0170d111d1e5828fb9027e19fc051809d17b6020c3a34b059f722ae462b872918661c8c61f86a9017a1c2c58289f7094237c481c8c271856269c82b8fb09b2b368c1f74b05827e311c50c8c4f18b6240c55c8c570e4630fc7dc87571e8a1c2c3948c33135e36546f88fab184e2dfc5b88b051f1136564d38d879be2309a50ccab918ae1ca4619813f188e3ee482e8c43134628647f18ec516f33f947cd4a1998ae04fc4408a1896230e2c6d54b0d9102404a162c0a3013a0b12512c859101520fe47d890313e6316a3a3c87b0b0a160c295855c878f1bcc4d0413f878e02f483d83c715721fbc62b8747133e2e4c5ed8d870de61bd45128c2f027e1ca402f86450a76191c41f8c3f1f7230cc354862510de19fc03f8c5b13561d5c8118f45138a2c3478d89e9185612841468dbc961b028c04e8b7f16e22c447cc8688944b0c0445c89cd08e11d1e55c8c570e5204fc41f8c3f10de0f1c3f78fb90cfe02f438589a10e8e169c384908108ca420c4db89b91f76400a3a3cc431866268c3548b9300be14ec7108c2b0e8e309c4d98625014602742c2857f0daa3e2429e8c1f160204245bd8b0d0d1d1d1e5c98bdb144904fe09f883f10de0f1c3f78ab900b62e4c5ed805f1f4630cc3a489a711ae309c4138829049e14ac6c39076827f0f1c437813f107e30fc3f78ab91f72020402e8b9317b61c2c62b872911ae30cc41388290c4a1aa428d865b16022dec5868b790e8e23ec4978c5b1e8a26ac3ab868913ca14ac29e89c510a230bc10e8d9520951d1e3f7884f0e8e418a09fc0a30142247409f4fa38d92419a41fc83f15712cde5b88b04878f21bc1e389b6956b0e944d04747843a361a1e3cfb915720f1c3f38c4318ae1ca48468c32878f0f1c62b466f96e22cda1e3cc4b1f722ae43948c330cde0f1c6f98fa318b6270455c8723187e3ee43ab87291866417462189a30c4a1a9c36a8747183d0f1e7dc8ab90e5230cc337805b17262f6c4dc908d18862ad44d38c27086e0f1c41588290a56273483b899f0c8e03dc1ef4ab59f722ae43948c330cde423462189b9081a2e4c5ed900d083e10dc7fe8c2b156a20ac1e3c3c7049e412e6c389a0956b307c7dc810915721ca461986250d4e020402d8b9301061c2c28d85610a56196c42690771602250c3238b7b210a)) (q (ReplayFast.packedGroup 6 0x2cac5948aad158e45fc3a3518793d212a4255838d0f5e1ecc2f081f31aba13b456d84751c8a1d1c2d88aa9153a29d437187d90fae16428c2ce7d13d1460e5308d5ca30318b4346517f888a1b928bec9c5138633328bdd17b22fa34143b08cf4a2fb1d443ab8cf2a2f73484681874d1a2545e61c983eea2ef0bcc45b51758f161e3400951738bea17fc2c148f1860223c28b8c60b0c1236128b7c0f309260f6a8b6c1090d21455e8ab8c78a2d7078c10451698a7220b28b3c35f06c608ba8b2c28b10a9458e6618cd9229235228b0c08f0bf6457e45d8bcf06054576435884ca2b717fc2fd8518a2b300fc01d86a0a2af318c8a48c60a2ab17fc2ae4fa98fba26a47d45153a29233047eb8cbea2a323f444d514f83d2065a8a6c08300fe1e5a8a5c7d71015412e015904aa29326b425389e8a28f180c4a2914581161e5a8a1c02b00520f728a0c7f70f270e844d0478f8f2602343c7513f811202143cb513d8c761fd44d0513b83da04aa89cc98f13221a347fb83f2a26f14cc2be513583da04c2899c7f1109937166e28d189f73217c6944f4f87b60f841d0825a9def15dc0b64abb84362aea761c1970e0d3ad65e58c5300d9306e004800b075d305e33c81bf0ce9304e1d1863d1341303e092840498170e1c198832511692f9e00a83a317cd301e68e8cff0d5a31d2601c3af007600f42044bff80d2065a5fdc02b00520f825fbc03f007a2152342c68507e52fce4598bcf11f12e3610f8b8c97df317c2158c9697d721646454be781d62f8e1ee83db0666096a5efc6c920dd2f6e2d3851897b31b247674bcf91660cac45d4b8d864e09625c4c23b1bb92dee42d8fb896ef1fc47a74b7590b23bda5b9c9a91d85006e5e3801a96df2ebc5b74b6d97562db25b5cba316d52da65e78b6896cf2edc5b34b6597962d925b1cbd316c52d865e18b6096ab2e7c5aa4b31972e2cc2591cbbf16452c7e5dd8b1e96372e6c58d4b19974e2c6258acbb316292dc625a8eb481232e4c0484afd97262bf257bcb9115ed00e60138038805f2e2c0174ad9803a2b62024c0270091010e04a8042808b025402240438062010a022c031008902465c680908027004c048401180220242007c00f0121006e607801a96df2fdc00d4b6d97e6006a5b5cbeb00352da660b801a96cf2ffc00d4b659826006a5b1cc1b00352d86605801a96ab2f9c00d4b3197be006a591cc0700352c7e601801a96372f8c00d4b1997de006a58acbfb00352bf65ed801a95ef2f6400d4087810e006a042c085003500fe01f801a807b00f400d40398072006a017c02f00352b665c4801a8113022400d403b8076006a02ccad900b1001e56c800694932b645244a6795b2299a03ecb2300f928365918a0c95e72c8c5794a2b96aa28aa507cb55141d282e5aa8a0a95e32d5457e4aed96aa2bc2504cb6f14112b0e5b78ac294f72dbc53d4a4f96de293a522cb6f1489288e5b78a2295b72dd45764a8f96ea2a3a546cb731519292e5b98a4a94ef2dc453b4acd96ee2d9251ecb77147902d65bb80b4958f2ddc58d4a9f96ee2b1a53acb7b14e92a765bd8b1894d72b6c535432395b60c8a51ccadb1471076e56d81da946f2b6c51b4a9b95b62b3252ecadb14b928be5988a2e95332cc458f4a9796622c521a8cb6106a128fe5b08a3e84372d8410d499996da266254acb6b133129de5b3899894eb2d8c4cc4a7396d226622f7caf70bdd0d4654e835094d72a7c1a84a6995320d42520ca9b06a10c8e54b8322947f2a54191421b94ea086a51eca73043528e653b821a83b729ac0ed41ad94d206b205aca3d016928de52080b4945f28fc05a407d947201f2515ca3700f901665178058945328a402c4a0f94560162003ca0f000d283650680069417282c0034a099412001a6e8c7f71ba13dfe4d88f7e9eeb27247ba42c193820b026f2c9b11bc912ce48184b29f7326947dc42c593460b125a2c7d516893d3e0098f4e9c1726bc7054db3806636ca6c5c0351b15235604f88d4a0530314814503d8c8e40f27a8c03f1ea143be4d690eea1f71fa487d4ef793523bda586c6c916193c6e4e28f1a9d871f747615131887e4342850c859214144be43e8e34a12b0e9c84a50c7887e431a829c42320a5409e42d90269ebb1fcc7ae4f5f8fe63d7a500c9a31401374e01f8dd2822700cc089437581320dd21bbc09906ed07e604b81f881bf008406f4d69938a35a21b9c09906e5090601182408487008c121411580660452088c033022109e601a827884ef00d413b427b806a09ea2a1c0370a85151e01b85468a8b00dc2a24525804a1492291c0250a45183604d860c9b9b1fcc6e64043803e010a307c09b0c1d011600f804481bb008406e4e3190f638c2896c431142142de21690b69fbb1b047ee4f6390e23d8a7a5c02d1e953d9601d8f648abb00fc2ae46218146188207ac02901e903e601480f881ef00a407b40fb805203ea1c3c0a1070d012601c80489baf0c3c6eb4209813e08226e4c03f1b9104a601d8128825700ec095412f807604ba096c03b02590a5e01e8296852300f41484131807604c207ec02901f909860158260852b00f414a4299807a0a62149c03d052514ee016853a84bf00ac12f425b8056096a12ec02b04b909660158258a163027c85850cf8052433a78ac5c51e293db60168f6ca25721f44de51298d4e) (ReplayFast.packedGroup 6 0x2e0c59b8eb3158e2cbc32d8faf0d121a3437187b30a42147c0d380a723b946268c489e91a4246d464a5189871a18945bf8b7d166e3acc53b8ac71bee1a248c1870d0dc6178c8de51839a3e321c11e91c0827746244fb813a83972a746e58f75113904ee8bd813b199e332466e8ba517da30b46688c99199a332c386917d0c4e26ac35491d51c662b1c32d8faf0dca1b8c28f80db01a6478454b8eaf17062c9c4f489e50f66072c2f3834f230605fa8f0c6890d1a476c0e78acd02fe0e3c5048a62a3ab332466786a913563334313917d0e1a30b45f68b0f16522df4344868d0f5e1ecc4f489e50bba07241a783c314562ba457f8a6503421b9458e8b370cb6112c29089030c1d06860e480af034205fa225ccc9199a189c667870d0cb6147c2a2413ba2f6178409d91d523c2478c2258caf135632728f1ccf11356337a225c44b0d4e478c68189a91bf2425a8f1c9ab0d5234828f0cd13135633ca8eacd2d135633da225d09b131247546818c8319ea26a4386909708962c2c5598f6f18ce477e2128e728897197c06c844b18cd47561f18989135626bc6908bd11832316464a8d370e1a08f48ea8b01160e2c2c54e8ab30dca1b8c7b784251c6629660bc817b161e2ca43d787b303e616cc2ed81f914b229b4537868b09da13c45758a311b0613fc23a83690b220ba451fc8c7147d47567d780d918f2112e437842b137104ee2f0917b027632bc64d8c7b1942328c5ce8be5184a327c64e870d0c4e1aa48ea8e33158e196c37286e30a42147c0bd817902fa47743448a97170627a44f284a90896179c6ae8acd0fb628128eececb0bc6476c5668399141246cc5778a2910b616444638b88a3b71f543ed91b2a3ab326c6508c9d0d52189c3868b0f16522df434687b3229203fc0f991d5192d17864e289cb1a2504ee1c6917b027633c46728ce319be33bc2f091d98d4e45fe35691cb18c91786670862d17e230c45d48bab186617845638acd0faa1f643ed87d719d2442c38586e50dc605ec0be8a0523661a2454b8b8313d2279425485e71ab9442e4e789d3093235ba2f0cce10c5a2eac6198b0f16fa1a2434691490a7a03fc8858cb282770e348bd917f177232246008c411a2a34b467b8d070e1a18b4354813b1c662b1c566865b1f5e1b9437184fd01b2034c0bd85b50bc21a248ebc5e3234f149456e8ae31af61f842a245e1952e3abc5c18b2713d212a42f042b7949e28d209dc6a90c5a1c346208c01150a2c3c5948b7d0d1a1ecc4f4914901fe07cc0e484a91976178421284f1082a04ec4dc840906d2215c13182b6a2ff0e348bd91a70c4e45fc6438c9518422e645f08c830e1a1aa48eb8e33159a196c3ea87ff191646fc8d251d7990e320c354870d0c4e2c3c5948b7d0d1a1ecc8a480ff03e631f48eac42509e226e4204840506aa21bc8e9c3a7052545fe8bf86a7239a474667a91cf8d5e472c63351cd8d4e1aac3548c6b239710f44dd51c98faa471e8a491c5959a2df28bfc23d0c4e45ec8bf91b51a42347c5db8c3f23822c3c5be86890d1a452429e80ff1972442e2128405133a267c1d383a91806470c72289d3221613b28e1cdbb0a32174c2e889cea38330f45da8bfd071a38cc75e8acd0faa1f643ed8d17234246fe20691aaa37722f44e751a1871a0efc3a380db01a611d423b8a0913a628a438591a0a36b189c1c6870d236a2c3c59486890d1a1ebc3d985dd1dc207248dd840f082a29643728b1d166e46f453b4a59839205e40be81f914b204428ddc09b0bba00dc11e862723761f643ed91bd16022c2c54e8ab30dca1b8c3a3817902fa16cc8c751bd8fb61f643ea80371f5e034c8d851bb813608f4313838d14ee2a544cc8b1d1c862acc37286e31f5e1d1c0bc85b301b211dc8dcc1f9236f283c53851b58e1a189c1c68e33158e2b346fb865b1f5e1b9437187d50fb21f6c3eb852101b60364069817b23661a247578b270f5e1ecc2ed81f90b222bb453851b3806e178c8d8c545235f001c574517f847a189c5d78d031a0230dc61a8bf519ea1c348d68b2916fa45244f48cb5095612a421285e1082a45fa8d6cbf5186a2eb41c68acd234a1f542068cf9235721bc4dc51a7a2f6344c6828c851a2233cc8d391a9881a10547398c68a34f189411e86a918762ecc61c8bf9176246945428b0f16522df4344868d229227a44f280ff196e12ac25485eb084a0f0c4dc840915fe215c13182b106d213c427581f31c8a1edc2d889530c1d46961c68e331d7a2b341df87470fb21f6c06d80d308ee35ec7c691a38e2e4686290865aa31327dc8c4519f8b2246765048aeea33732848cccc9f0e9a32728cbcce319c21d3466f51958faa1f5c8c6874d2327345c4978d18a31b33ec4978cf8a313353c8bd8d4922fa33b45e48d1d192230446948d0f19b2351c67f8cab0e1a189c4d5838d23122dfc5be8b83166e29dc5638b2f231a3eba8c4ccd9071a1c3411e8c511822314c5e58bc922c64624206842318ea03641df8e391f5d46465ee8c1d18d61784634518f88ee35d28c6c7d90fb6462e37287b30152068c06c8d7b02f629b40fc518993560e34313870d047a27a44f284ab095245fc20a85e116562ca459b8eb314ee2b1c32f86890fb21f6c37280a90bd6357a2f0c6270e1a1ebc3d985e1145629c40fc81a1034e1b9432f9187966e2c728bfc9e9230e)))) (q (q (q (ReplayFast.packedGroup 6 0x8f41c6862d0dca1b8c3d9844507821d1c09a840d081e2962522cee1047a0e34316870b0e221c3c7008cc7081e3ddc0868747077e037c23b8a451451380621289b910ae46ec4064a7183aa29a401b84a913ca17ac5158a31148e29c48ca86e50f6605e47005195871a1c443878f8d08ee0f043a380a7082a037a6fbc7d51bee352c69a84a7198a464e2128bdea31307cc2784df78fae37dc769cbd318b60b7c69f4df78fae111c2538df7197d380622281f9082a1d1a6fbcba318560b7a5f7c6c91bf12bc601b84a913ca17ac576ce010a8929a604d80970f6d112e6908d1f176e30fc650838d05be34643eb8acd16fa111c8a48cb8888f10941b6c6c913750b7e885873d0e76069e6b781a19c8a274209dc13b094237dc0d38c7f19a2326466d8cd9199a333c665874d19921aa4313823d0e1a12844f988fb06ca111c0d08991138e3354769892f126a335c669885f05be3b2c7198ebd204e197c45e80d913a2318c23a86d507da0eea16fce210a7e15046168bed174a30bc5878b2916821a343d98837039209b413782691aba32c450284d3014a004c0088b18834327cc2238ccf1992332c3548ccd0c4e1c340d08e33159a197c7fe80d923be318a0d0c9f3088e23ec6668ccf19961d3466486a90c4e1c345878b290d121a343d787b303423ccc7fe41a1839217746648ccd0c4e333c3868c2d17da2e9453a8a9516022a6432d865f0dca1b8c290851f01b6036406981a114c629945278ae714122bb45788a0f1456044422582730b22183c16f836d14d1111e3ea87d719a624bc66a41a7834e465c5f784471a1e34743a68cfe888f47342234bef9a2a33dc3a68d06888f466c1c684a12342111c6418cf319ea27cc11e86270e1a46548d68a75156e2c045f74447871a128431291890e9a2ec45fc8c39190a344411e8446a3130e342508bfd1a3e2ed461e8c87230627cc11e8ab7231229d45998b011552464c32d84c10a3e46a20d3c1a7239b272c4e48d0b13e60d9449a84c522ff30ec009800f00222c520d3c1a722fe34a28dacb2f0d12469e89487aea2ff353c6768cff1a3a32ac68791b51921069e25081a722fe339468a86a919ed45fe35391a119c645fc66f51a18d4e474435386250d521aac6438ca118d627cc1c689bb136e4624206842b10de2b3465c8d17156e369a0d3c1a719ca2ee46448c011a2a328c67b8d0713e61c341c68625239a38cc5638acd0cbe196c371850501a616d48d086891d5e2c9c3d785db23ae469c69151d798022ee44978d250fca475629291cf800e2b828d0c70d0cb616d432f80d30a0a30045dc85e323414736312838d0e1a31046008bb9161e2ca4344868d0f5e1ecc2ee81c9239a29d454a8a7316022a6432f865b0dc6036406984f70b76149456e8a4b15d628c46bd81110b2209ac11982e70435473638687af0bba30045dc850322522c0454e86e50dc605f42d991a1a342469e3f087dd233d46862818bb91a4624bc69287e5236544a628185dd0cbe196c06985bb234d069e0d38ce319c2337c64d862d071a27cc8c68a95152e13046598f7718ca10f489489baa31b1f543eb8ce7125e33a20d3c4a1034e320c6798c9d19ea27cc11e8627071a1c348d68ab717de2c0453a87d50fae46325f7c65f01b2319c36a89bb136e1034215886f196a369c67c41a7894218940d38bb117f230e46428c9f1a2208f41c6844793e6111c53a899916662c0455491930cb6130428f8cb7081e46841338a3f957e0fba223c7d50fae34244978d0a834f189425091cd239e31ec4f988fb17de069c56683931e66325a0d3cc2517ca2e743868625161e2ca45a086890d1a1ebc3d985dd0392069c5808b071c862a7437286e302f205f427f85b3152a0e64223844d140a28246ae8aef145216441b5823b147d2fbe3ea87d7194a24bc65341a797ca2e7432f865b014e04d40d3851f18be037436a8a43137626dc5718d7b17de215c5558544a39f1c34312838d236a27cc8ea8acd152a2c1455b8b291c861ebc2ee91cea3ab1f543eb8c8b125e32328e7cbe117323084312865f0cb6036428f8c5d0daa26ec4db840d085621bc63e8f7f1915473631284a117fa347c5da8c3d190e32844f9823d071a460c55b8b0f0d12462454a8a731332390c54c8dad1566464c37184c109fe46a665c840f07de099c8d051938e16273c4e988bd08ea204c32c83c0a3131f543eb91929bef45ec8d485e12312353c6a489e916fe2df45c18b371d662cbc68e8d0f1a5233fc31686890d1a33b45638df70e1a197c371865b0f5e1ecc0d380a709fe16d404d803723ba476c63d91c1871a2b328d4d17b199e332466e8ba517da334464c8ccd19961c34354917d13d247543138b7f1c662b1c75990631f5e1b94371851f01b6034c8f05189a2f617848c48c3319e22eac6728ba919c6338466f8c9b19de27a4316838d16fe2df47598a77158e1f543ec87db0fae33a4885870b0dca1b8c0be91b323b21a228c4c5e122f6462467b8d03190633cc64e8cf513d208f43138b7d235a1a9c8e751898bc218948c48d131a0a341c5d88bf91872321464f89e90d5208f45be91a92349462631291891772300468a8ca31a5a1c34354838d13d22dfc5be8b371d6629dc563865b1f5e1a2428186e30b6a034c8eb5189a39a18948c48caf18f632845ce8be5184a27a43868b7f16fa) (ReplayFast.packedGroup 6 0x33846738ce90c5a46c2132c38d23c645ec2f082650c5a463c6718bfd176a30f468c89b9081a479c5bf8b37155a3acc53b868d0fc61f9421e8c6b01b2040c7d783bd1af61c5438984771f19479e8a48e1f197109961c68ce11a1618948d88d091372103421e8c6901b209945bf8b37155a19841df851b04623d0a8c7c38d23c645ec2f0862d231e46c464691d71c3e32fa8f1c7e911ae273c4e888270ba247760e08740a31f18b43fd917b0bc211048ee8df90daa463c5878a971c662e0c8a48e1f22ae478c659518f8ff647743f3862d071a1a24346853d1dc239fc42888fb06c627945bf8a770a06463c70f8290a31f0d8c01b87e720960064105821d231e20a450288d711c22b944a185d90a8947763168bbd23ce3aec01b838d19ce1c348ee91e7a292387c65e51e59c0e27928f1c0d923c31c3432f51dd96fe2e0c59b8a77165e469a09dc0df1bfe04ea8ecccc523af4524253840f04de47468039178a39b1a9c6fe51c9887a26fa8e2c4a707e146c63ee890d235b2b348d0cb7d13c9464e7bb8cc0a31f02940868103007a0a346304a7194b2240c69c8c4f178e0b7a52ccbbf188e0b7c697413b81be351c6558d4919fe32448bd8a5914e204ea833ca8d1af61f8c1774a7198a62f2c4c987d302221f743f187e51a6629c43538c070a6e21947a1882711d60cd475a908301de19f2538cd3316fe3acc802838d0d121a3407f906710ca14f4699885104c629c47e28cc3081e0fba538c53d1a66214442683631796314c16f8c11179229c44a185d90bfa2ec45b280a52361419e29e8bcb18a60b7c6288c111792128425584a70952330c84a886510a221341478a71128617642fe8a35141202945b28bb18c7614c428c4a7191c23bfa09dc5e1027529661c685e114b22b343168d0e94b32df409dc9e502223f5c4868d411a66238443081398fce3bfa06fd17b0f1e1784220813b01be34ac68a8ca31a5a33dc683838d0c5a34a409c8b7f1d6629dc5dd8c4305be34943ee8d231bee31b43568f77232632ea522c36f12c104e65dd8c432292279465d842505be26e46928fd7121a349c4348d2281bf1e3c220813b01be351c67f8cab22f6178409c8a451a1d291e25584a91b0929166a4838d0c5a2b345be8c53179604447eb8a439d02350209cc7d702232f2c62982df1a75037e325917b0bc204445d78d031a02320c5d68c37186a2fd46798c9d19ea08f41c682df19f61f5c2258b7f17062ab48028a77165e18d43198447196a129c20783ef07e21d1c1df826708f211dc5048d7b1452290c38780df026a04e43d9444ba29227947eb8cb5121a33f42128f7b19f1044632585e10222344c5d88bf91766321461d8c9f1a2208f41c682df1a161f5c1328b7f155a401453b862f0c62112c65b84a7081e0fbc1f88747077e099c084847901be282c523444b884a38944dd4265a29227947eb8cb7121a34342128f7b1a1104462f0862d02221a9c1328cad1a960e3470b8df9198a472469a42658d4e18b41328ca10d5a317c6fc8ca50faa419c2f08c9708960e4c8e242658d4e18b42f082650d5a0e342f08e1708962dfc5388a76889717842208df722ad09961c68d21176e30fc16f8d190fae2b345be89e51fae243468d8ded1a2d044631685e1089604442508265195a305462a8bcd1926352c1c6823d1dde2dfc5568eb314ee1a343ec87db148a1c44387918f1bee31da132c4a10c5a09946578eef23422dfc53b8393088e325a132c4a10c5a0e3452c8a75152a2b345398b0516662c9c5548a9715322df401b8a690d1a27a47708bd318b6325411e8ed3235a1c2c84186e30f661b947ba830d0b1613fc2c481c902f205f46c18a2914123574132821aa35b08f46fb8c79082a3ddc3a38cc708ea10944ec89b9117a215c4064a5994b21f5c769823d0fb61f64250862d1dde2dfc5c18a45155a3acc59787110e1e1a243468a69006e3b848c78a718fae37dc53841118c5a17840888caf195a46848d68eef16fe3acc53b868d07120e4c07f8c97084a10128d6cc27173e129c64b842505be26e465391a916fe3acc53b868d071203fc20251a993ca3f5c4868ca910d232928d0cc27173e1f5c8cdc2df194d46560be8d74822318b42f0838d022232546498c23173629645668b7d05be32347408fd7191d29665cd8c230fae290616f8c8c82230e3431685e114b204445208d4b1dde2dfc5228a7694830e34316919514ea2a545668a77160a2c9c54b8a99156e2df4564803714d21ebc3d9868d0dca1b8c4f485dd0b6607cc0e48ee102f205f427f8ed31eea113c23a847709da13bc7c6840d084a0da45188d7b198e43c41328a40a32b1f5c52289e91da529163ed87d90faa18b45bf8b7d1d662b1c344868d0dca1b8c770817d236504461c6862d0c96044453a8a95159a2ccc5938aa9152e2df4534868d13d22912088c70f0e221c2c11e862d0fb21f6c0888c1518aa2f346a58eef16fe37dc5568eb318ee1a348c7c4150206463c3a34e0188ee28a2088c7d71da61f6c3ec823d071a18b47778b7f16fa2ab47598a9f0d121a3401b8ee113a611d41e0874708a2029c207841502f6281452681109bef1b348e54a7198e2307c5cb82de94b308f41c6862d0c9617846fb8a75152a2b345398b0516662c9c5548a9715322df401b8a690d1a3b845388a59148b29146a54a5994d2)) (q (ReplayFast.packedGroup 6 0x5f40bd85870b6634a41b58d3b04ca235c4e889cf11720704194835f0e820c0c2e8821f10590dae2828b7d158e2e147ba87e50b12162c4488a051af63e346ae847704720dac19145b38a0a1f5c3ed8a05000e29bc57a81f90f6a16cc2ed8590987731143a88c3a988b311461dcce1187647be68391d98d7a37f2769c6290c5635ea61dcc3b17662dfc59b838d1da6264c3eb8d0b22161c2c70c91a998d23e1636091ca9da708f45bf8b7d159a1af4556866f136e26ec42b840d102219541df4c4596fe2cdc6228ed31f0a189c3868e190d7a466e4db89bb1c2e10f46368c6110c6475c6374f8599ca33a443d91e29da72dfc59b86bd071a26dc4dd8ed30c4e1c348d88e19087a31b44318c6e9da73394431842519ce475c6594c458f5a3112720c6bd1375311611e8b7f155a1d1c23a8e411c3a3112720c6bd0faa2dfc556838d077e26ec72080d9087a37e46374e419bf2339a622cb7f0cde28744064b5399262d4c64841678242059a5a9cc850ea23204386862717c22e64610838d16a632346228b01153a38a453a86e50dc627a44f2817d02f6141425488fb0bce099451a8c890fb62822622cc45137610f462e8e198d5e3e12622c6a70d82197c06c8c5c96a72f845cc8c21071a46c46458b5316fe2df453b8a9f158e47f43f28f750dca1b8c0bc817d02f616242c58a09145228d423b84a9089d2d4e7eb9149191e31f451ec8691c3d02b605385e123de02b468f8d151942347461f8bb70d6a26ec73b8a3d05be346251ec857081a1ad41c68c87047a348431b87d720562adc5be84251972452425383f10e9603fc6ec40ad814e178476980ad173e309c6568c9f233631ec51e8caa948318d45044a3d8ea218dc35a89bb1cee46a42068b7f200a109464b8393094e0fc48bc80ff04de1a842a98ca4815b3b4c8f780a7015a28f45204a59902235742e08d82919b233402c8b52947b28f46958c4317760b7c6924a3d9c32296442b885f188a39dc51e4e198ea22ecc61d8d1105be342a52cc5e101be29646a38e191a6929660888a591c331ad46fc40dfa3ae037c6a38e191989037e08887d5106208f41c686370d6a39dc4dd840d20562df444080de948302b46498c2317362902056ced323de029c2f080ad1912321472088571cee3242720c75119221ad44dd8e411bf2322a720c40d0d6a1f5c1c68637121a27945bf90051fde20d429e86a101fe47142128c7c815b3b4c8f780a70bc202b46888d2b0ea2290e5218857188b39dc6a34a43847a0b046a18d470d6a37b44dd8d35084a4762056c38d0c6e02b43a587511a0e343c3eb823d0d6a39dc34e89bb10ae14f4206902b16823edc81f8d08815b02b442b8e771f7228f2056c5e1240608f416080ad16fa279448686b3147a37e450a8d30947b18dc359900d148513ee6228c051b0902b62f09203047a0b043eb838d1d963af4566881109f639041df80ad147939062068e41240b2f2c521cc53148528f611e87d71d962044012880d118e231445e8ebd11160e3431b844120561d1c35a86b708ea11e45e58c53182231446a089d914521cf48418a090706082c1758a3d04ba099c19c8cc30616022c25e820909dd480e69486b5136e26ec4378d2323ae109465d4ed3a3de029c6578d4b192a34b46a48ed30d6a26ec20689b710ae0e3411e86370fae40ac5a0888110de351469b88fd106e09bc2128cc6a0573b2c75e881120560efa900c6370d6e47fe090869ea3fb1f8c3198acca3f709b41348d5ea3f31adc33a51efa3de029c6a38c53179618dc29b86b30cea1cec8418e4523ef23b44e851f59056209c19a8258827704ec33b51f3824210128f8cae315b947be74880a6a3d7235c8f59083139d47b61378fa8a3d723b43f489d106660ca441688b5117214c42fe8f5294e3008401183be827719d4065881f1f920ef206fc9e514e23f5c4868d30814f17848bd80df0ff604ec0538cef1a22347c6568c15179a34046a5870d071a46d48a48cc51a8e47a643d8e1ea36b1aa43128b7f17062cdc75991b514ed469e8a4918b9c3e3312053c0a71a92029c67f80a7195617848bd80a71a9e462c8f18d0f1a3a0e343fd85e10c5a469c8f491b11a7547a62f0844113ca23ec69d8fd71a661f9c8b18d4111c225c4427882907060a3412c518b9956343c68e838d0ff618b48d389e5231623ec8d882651a75469e3168b7f17062cdc7598a77165e1a2434680371dc233b438691a6a317279447d82651a6621845e8cd41149323fc69d42658fd2235c45989cf13a236ec8ee40a7a2f617840538d211a0633c46898caf0d521c34312838d10f6478c69f82650fba2c145668a750a7a2c3c5948b010d1a1ebc3d9865f0cb6181c09a851b0af61b5463c4265871a340c67886251a421c343548bd1137210f463c80d91f5e2c047578a9d14ea1a2434686e30fc61f9408191b281bb2b2458e8f75089d029e8bd85e1014e337c5d68bf519e6327467a8627071a1c3443d91e319f626dc353844b16fe2df45c18b3714ee2b1c597865f0fc61f948c540a78ff645ec2f0887b23c609946538c9b1942327c31286a90e1a47a45bf8b7d17062cdc7598ac7165e197c32d86890d1a1b8c37287b3014e13dc2c48179026a149406e8a4915c147a68a4918f9c3e325a132d1e322f617841c682650d4e37e48c786250d5234648d88d16a31f) (ReplayFast.packedGroup 6 0x189453b51a78d4e1af47d78c82a3072e6c61191831e7e3d046448c8f0582467e0d38c8ca3071b744f24f8f93ca2dfc5568b9b18461ffc36e874708ea274c4e8872f1ade3be479f8c8d191e0b0464447ff871a11e406d83bc8dbb2e045af8b7f071a2cdc5f08b9b1732308c6108f3f1e823224647823714b23e345148ed314ee1f643eb87ff14123234069910b0e16198a056c0a7088202b44e28c5b1a9633c48488d48815b029c05686dd1a8d3bde0f184ee9d23004c007803c9a9b1fa446d882c95371f9c43088288dbb352436e8cec94b3232430589588e3b08f43ea90271232296236ec6390e522c0c6488c530222423c79f8f410e9634a46a0823d1f720b022dec23d101d037e24c8e451b76174c38386dd0cf502b605386d9015a33bc6498d4b0c7216f406f874b0eba1d6c3ab8d010d6a39dc6ec89bb01fe1c746a68d2b10ea218c6a18d35120635a454d4d4d90ae26ec2de8bcd18aa30541c6823d1bee109463b8cc5094e35a41f88ab71d7a40ac1df87d90fb61f540668a051a6a3574434890b1a851c761c68b7f200a10948e28cc481bf33bc64985bd01be34ac38e8a4393ca469c43a88631a86240c69a471d99de0e345bf90051d22340443d8e1f198a129c1f88df7021231da06fccef1926037c2dec40f082a331463b86cd1c2d037e6498cef01be34042de8f1b088e33122decc9319de290c11e838d16fe2e0c5438aad200a2cbc3a383bf08ea11e423b85bd03e61c7425084a709da2a6e2128cc494871a9c3dbce17198a37e48eb8d348e3b032c64981f3148631dc366843d0cf23bdc4df45bd979a31543d987b70b7a0164590871c94870e340f98141026a0fc46628e1f084a215c27983690571037e35a8e771486215c06f8df91a6902b622080ad18b6424467840ad815a30cc5d58c8115361d5c66f91831f1e3532519c3491465460e206841513761b046324f8f98662eac54d874b0eae337c31f908f1b2e1cbc3968f8f16fe460c19b8d6f1df20cc46748ceb11fe279c6b484a11966461621284eaa3072eac61981a0a11f274c4e7908f0e053e3e11e8bab186619bc556874708ea27444e98f41117a1cbc6758d6f10be41346744a9b975630cc54d8d4d9e7e339254dcbab186608f47a08ceb10be0b0467481a7a2161cb439781a6815b0e3422086390e52274c4e783372122017c54d8fe5015a35347c7514d8bf63c5254dc72913a611d461b914d1ed63eb40b78eef15361142848c72913a6273c19b86391606424413281bd00da36ec38386dd8172453a132c6390e521b2433b40ad866e11d458186b51fca19d44dd80cb037a174c206806d077a3eb48c240a78bc2029c0568265195e1b746554e7d93a20ccc12c46dd9942326c73e8c9b1942327c36e91d9194539f635386af137610f462f46dd8dba0e4c73e46dd8ea22f945ce86dd229239f65378c968dbb1c343138b7f16fa2e0c59b8a77158e2cbc32d87d90fb61f5c37286e30f5e14840be85db233d099613286dd1a392d4e48e884c8dbb02b41328ce31a0a189c6438d1f1a420e34053867f0bc239f45a991831a2a3e1463580d9239a1b745548ab114ea390c32f870b23fa34643ee8d1710c63d344db46dd8c4e0e341df83bd046211d47088d190dba197c5808e2914ea1f4c3ee8d1710c620a470f88e11972346c5dac8ff1ad11b761c683bd08f21d9c3b287130dba30f45da8bfd071a0efc1de823908ea360c7088d5d1a3212a4174891508aa279c54dca9b1709460e643838d23ce2aa45588a751c861f543eb8d171a3247f4385918301b2197c901c6a71bf147f661f8bb72215479e11e8e7d071a0efc06c91839f0a31aa73ec40d082a26ec3608c6a96a7347c643838d16a634548c18c6b01b2479c5bf8b37155a473432f870b1cf9479e8f389e510c621d468b89031a35460e36089b71376218c2158d1723ae32e273ec66507792d4e643838d047a2d4c35389bb087a10946358cb901b2452473e83be96a719fc8c18b7d229232e42128f4d1375099605680a704ca344c5a98d48a3df08f48d24b5399e21c343138c9516a647646964b53871a08f48ab8f8518f1099605680a70bc209945a94e3b8e321c5c6c1436b877e264c32a881084cb17841328cef1a22351c3a8836b13d245248fe8cc518ee16ce21286c113750dae3a8870d0c4e2f3460a838d16fe2df45c18b3714ee2b1c5978e190dc61b9463b817902fa05ec36085b3233509962f0836b04ca1d446708d0f1c7647ba8d4c9031ad1464627e85249c7738ec3a891a9047a0e3420a80d9077e2aa453a87d50d7a37e46844e3b8ea21d2c1c68623235208f420a80d9077e2abc6c686bd1bf2285434e8d091a1a14f45ba4c3b9c5a0efa132c5e1229209946878a6f196d09962f089e9094211041328ced1796458c8fe8c750242108c2028409133e0e9c1d4803d0d7e1a8434f85590aaa1e54045829284cb17844f288fb13d212a4255838d088230ec313870d1c7647f48cd86a70d8231b48c8826516562ca46388a77158e225437151fd8e1a189c1c6841501b238645808b0b153a2acc3728445077938ee11e86bd1c75455e20a8c449c7726ec2068c451c2e10f48ab4c4581b238ec70c4c3ba29232cc537c4251c810dae5c18b2f16fa2b1c5bf8b37071a110461d8ced179230446288d0f0c4e1c343a88a771c321b9437187d302f2))) (q (q (ReplayFast.packedGroup 6 0x2abc6d69027147a46145d184251c3e486c4dd5185939a27a425092151b2e35bc198918522a528f67a08bbf147a2e8a8d2c8bd242a0e345bf8b7d170619bc5568b2f14e20efc06c920f101a203c4c987d70cae29a48d28b8b1ade3022916c9d1139e11d424b870b027e1d1c6cb8aaf15522ac474d8eaf1c522cbc4f4914909422e8c2128e1f1376215c35387b303e613c41b482b104c6102407f8f8f1e1948ae35e8df8a45308c411e921913a2273c24b813f1b2e00b45dd882f2006218c5e38903177d48860318c73233e33f290cd21d2432310c83a88d7189e23fc625521d9776235c4708bc311fe2f1a90cd2151e7e3d046b792179a4e23fc6924e1d8d1200dc8da40758dba0e3403a874b0eba1d6c3ab92171c3a279c6b484a109523eb49109207084a387c4dd921d13a2273c90c84970056365a910c38d1e1a22f490f8aaf15522ac46d68a5b204e4884913cba3177e48964378e1ea4433c3490a8d6f2442423c311863f14ea488e3eb8cfaa4431c2c4e68d97066213ac277842520ce07cc5f48c290d5e03648ab8147145618ac5288114a43f0e343a383bf08ea03644e9906709d60cc46cb8baf174616cc5cb5067887a10946304f0d93a2273c24b8d97175e29bc5d14e1d871a2dfc5c08aad16be29c43ff91fd0e8e11d44e989d1027e1cbc8338e1d1e19419e5bf8aad0e8e11d44e888bd13a604fc337872f071a0efc06c91fd0ffe29c45c08b5f16fa483c40687d7243e2e2c5c89066a43f22f47a08d6f1a7230246248ac2a42f01d43ab874b0dba0e34118823d242e279c6b484a11f5a481c2128e1f1376486490ed21b243a21ec5dd521d9e7e423c31f8cf6a413482479f8baf0d822e5a90dd215139a13b4275833112da0e1c6cb808b175e1b0410452199c3e215c21289d1139e484424b8aaf1b2e36340168bbb105a218c4ce87e9177e100c5e182631f51485e36e8239047a008c03a87570eba1d2c1c68b7f16fa2e045568a9f16be1ffc9088e1d242a3c3409f8c3713a618fc23a870302de3eb422852158e5e3cf270ec8bd17162e445dd8baf11c22f1c70e8ac29e1b3cfc7868e1d19ed48464e889cf08ea125c09f83bd1b2e46e606c919b975e3e145cb40778c7e423a03ac6dd071a27945bf8b7d0cde2ab453891fd237201bc03a80770e8e0efc23a80d913a62744385813f117a419c8da92091e7e2ebc5cb86c1233548266368f8519ed419e06c920f101a203c4c98657234901de25589e500ee01d40378b7f155a47f43ff838d14e22e0c5978b7d153e4014118823d0466484490489d308ea0ef4228844f01a6071c0e783f120ce1ecc3538e171856481a833c7170ca63e348338a76a41308f41c689e516fe2ab45388b8116be3fbc802870b027e1cbc8da9209234f22f490a8f3f11c2009c01691a6a42b22f45dd8cf71e8235bc6938d2512b60a7435e8fa9242737e46915211939e04fc908520b839e0fc28fec47704721d1a8dcc6dd13ca2dfc55687ff071a29c490584a71f5a47f43a383bf08ea03644e989d10e161cbc8dc8857241e387c90351fd93ca2dfc5568a7117062cbc5c08b5f046208f41199211240e109470f89bb10ae1a9c534921313a611d424c83bd23fa3c3406987170ca62e2c5dd8f8d14ee235c6bd87e31785484e385872f23f948464e889cf092e365c0168bbb10f620ba905c6d90dba27945bf8b7d153e2ab43ff838d14e2484c23a8747077a114411e823301a603640c08a6314ca125c24c920b17ae04fc6218a09139e1eb446b8c4aa41708f45bf8aad0ffe0e345388b8116be482c9089214a41708cc11e823116fe2ab43ff838d14e200b45c58b911776282450786290e2e29dc90587d3105948567868d97139d484e36e89e516fe2ab43ff838d14e2274c4e8870b027e1cbc90583bf01b246e442b8e1f241e4844015802d17762e8c7a191d7177d484642b8f3f18da3c2e21e8f0aa41f217c42d920f1e822e5c5df86d51bd9483e6398d31241b1b546fc51b981b222f45c18b2f16fe19bc8fe880f0cae148453491b90f65482e5bf8aad0ffe0e345389005047a47f4904c8570542387c8bc920799762e8c79f51fd917a2e045af8f0d004e00b45c58bbb236a23848d3cbaf178e2564303887b0d7a1612786c8bd1df23cfc6008c411a4e2b0e4ad895906de45c23d6c6290fc629da36ecac30eae320c3d68f0d0db9467e31f86c10d3e1a7408f811b032e1c242fc850f0b5645646b791838fee0bdc45a46dd98462e6c561874b0eae320c31f908f1b2e1cb472289d106621b744f38d690942461463e46dd9736308c561874b0eae320c31f908f1b2e0c3479f8c890e5a39144e888df191a1f5c45e8b7f230619bc556880d0ffe1b72561cac31e1b2e6c6118f41191e23fc8cf4ac39736308c1c689e516fa2a7c56184ab1e1a0c3423b8d97089e0b948858c8c9f1f18943464ac393ca2e045af8b7d153e2dfc5568b9b18460e3436c8f0d00a60c3423b8d97139e3e3c3a383c1081a034c06c8c5d1586469c42b8f0a9587114c2278181094e298c5618416a34f22f418782e512b632344688c8e9f1f2e6c611823f1e7e3222786c9e51f1e215c786918390ae2dfc8028b9b18460e3479f8f411c3e32246478c7d10b2129c1f883ef191603fc1318df91bce1b54641810918b93e3e4f28b7f166e3e3c20691830e32036c8d389baa39b) (ReplayFast.packedGroup 6 0x34ec57685dd0f5e1956385910a8ca73fbc7868c531796048451e840508121e143c083a704c63a447a0828f1a824284699464f98a62f2c3a5875719fe18fc84790811e750ade03a82b719210b8604a809905710ade325844117960adc25084ab094e12a466182e10d4e353c357863f18ea108c1a6c121080a1a841d383a90a96300a170cc53179638747ee865513ca0b844848f411a810b8670e8fdd0caa27946298bcb1e7e3c346288c1117920e3436c8a3100fa28d46ae8a8116ae0d345578aa915623a6c7578e4314b62cbc17086250d1229d43ed87d9237a282471d80d30db90b865628c5118223574530807d16ae2a045188a6d146a2f241c686530c9e014c23b86dd0c5218ac0c08a0905c2114a36ec66114ea1f5c3ed87d50ffa09ec48d83710561193e5188af9143e357471d8af10c9e1ebc02a80430c1e3ee44a982b88ca7314c5e580db01b207e43d9870b0ca629d488587d71a750d361a68cc28cab330c7868c511822314c5e58bc9071a1d2c3ad8757146201f467f8a810c7e0d345578aa9156236b474d8ac51c86296c51e8c750c9e0c3423b8d970e061c040b78453061e0b9417083151a76409c2cf827b1c8a0ac44ea885f20e9193e06c8a35149e357471d8af122ae07dc3158115028d0d366288c5317962f241c687ff23fa1d1c1df8f8d08ea03642d88c75084613b427582031d6a0cc479d42b79e1a3874325838d0db20d343538d4f0d521abc31f8c750c9e27a44f3874b0eba1d6c34f869d024214f42a98cc31a6628cc42d87d508f211dc6f28c5118222f2434e82b70aa62adc6998ecb10b61c72327c6a716fe2df45569005077e193c56687d51a66154c35080ff02420fc4661434d9c3a3f744f489e71dde1d2c3ad875d19fe18fc6298bcb071a461432a8aa9158a0d3418684771b2e11440b78702869b3c3432a8aaf1b5a2ac47218a5b15522b146b88cff0c7e31446088bc9071a1b6436e88bd204e34cc2a982b70d3a1a9432f86bf01fe264c314862b18ea36741a646dd98a62f2c79d434d95e20d241a6821b14150ade67f8c511822034c06c82b718e9195667f863f18a230441c683bf01a6036463a8655156e0ade15b86dd19850d0e1a1834d056119567868c511822314c5e58bc91d9619548f7518598a230445e4838d0e161c6438b870302de46145548ac508a2115423b83491b0946163858c5118222f248fe87471c7611d46ae89d5122a242c69d907591a235027eecf0d18a230446298bcb17920e345bf8b7d0cde2ab48f783bf0cab264c32a8813117a3cea70ec23d1e19282e5058a0914ca28d40c08e1c9e1b2f2c6298f3f1a5138761a4845495e328c46ae8f8d1c76148432e451d8c52147432d4a33871a30446288a33155235c456283f1056e02bc2284a33871a1ffc1de80d31822314415b8a33156d0ade1f890f1056e044a519ca9f08a228cc2274a5199fe28f631f86dd8242112e35f869e80eb0e3422086dd00ea103c20a9215147a112c3a587571fba466c70e90751e823cec6b78f0d230a421c8478b330fae188c53a444b8dba1054207844b1856477c60f444b871a1b7451e8415081e41d45289219230a2ccc59d8eaf1c522cbc4f484ab08961aa4312868914d229d4419850315e1112e90a919b1e8235bc84388ff08963e146394a5193a2273c24b8a50a0eb10542078231047a0edc90c8e1d13a2273c3548625092e1c2c6cb8faf005a2eec580882d0fa629d251ed215082a103c2069075147a1d2c3ab8fdd1c3a08f48c28b331c52279c250919b1ade421c3eb8a750c46423c840c9cd1b2e0cc42754fdd9856307c7ee8c369c3b481c9048e16947b103c20a9075117a10344f28b7f17022e0c3378aad1d662d7c5978e1d13a611d484083c1019628f404e809f1856307c0b1816d1fba03fc3538f8f186d28f68c292071c2e28f479f91a58daa31b2840c415081e008c11e82ad04720a9c1db895b2102310c82e8c4ea1033acc59b92071c2e1a9c9048a691f5e189434487190e2e29dc330850300b22b842924e1d93ca2e045af8b7f1fde3acc59b866f081e105483a870b027e42048c292071c2e1a9c90486251d4a38728c2c8bd242a483c40687d7147a35bc65f92251f39421e67d8f8518e1420609f870b242a08f415683b7234e1aa47d7507593a2273c24b813f14a3365c51ecba323be2e5a03ac6dd088201d49148a3d0e961d743ad875713c629448c2813f20ea30dc627863f210e1c0c84089a0a30b0e34220918513a611d43a38aa9158a11440b787030e0a18fc6dd8baf1c89461690c88bd0e1646145d78f85172e03648ab83bf13262abc6d6880d10be467e50a8bc6a30b1c2c90c88bd242a3d0478680d922ae0efc4c98aaf1b5a409c406885f19fa48ac6984f0d9ade365c39688fb244223fc67d872d1b2e35bc8cf8c7094a30e344e889cf242211d424b870b027e2aa46cb8d71158a00745c58b9108a2113c1a48a2b146a294478683f107de02bc0898267141218a48ab4a3d8dba48b490c8a3d027e3eb44e989e908ea2dfc5568746947b1b7491688bd071a46948a4918513a611d43a38b7b155e28f46d6921f244e442a90fd1531c3e215c406886f1f39461636e922d234a27a42509149071a1c2c4e691850d5218948ab906709da13ac0f983310f66365c594801d17162e448f7518593d212848a488bd243e)) (q (ReplayFast.packedGroup 6 0x34ec3eb8d2883931ecc3d781c903f2182c8db522d874e48a63fb89a0a44f05e4372522183d21c1a90fc28f10a9486e1448402a43306c405c80f4a42325644b0831b06e5483e4328ee6a4131c34687520791ae275a8f7c8d7105903561c6847901a929164858a44a3cf12ac2548d5ca38b0e4c8e251d18c7e0d328decc27001e004c0088b54a34f18dc33c5189884647ca5eac59115ea01645ea8006a30b179c2828d5ea2af073c0578180a1471f5442d8810a103004458d507580222d927efcee114e23f7c5d04fdd90ea387a787c90d1a653aee29b882e9d6b2ac452d81489ceb14dc33a4e6f846635d272cc631015e1a3270ec5310ce9386e10b827a9c03034c1e04af99c362aa2536c0db0781147631f86c123fd140e31580d30cbd0b0685082a99b1a29ca153c7691d763afa053ca310a3a357203ac441014e01d46578c27195a0a9c64d90911955037e39489cf13a618e406f908e854f32b44e28ca118f632ac1608a5119460aa42068e75184e2e7c79d8f41034e22f46548ca711fe279c5bf8b810cde2d7c28182a712b50aa64e28a6d055227a45bf8b810cde40147f78b5f15f136763f7885496af1f5c6534af9984e2e7c79d8f41034e140c45e8ca9194e23fc4ad829d22f2428464b922519490aa64e282a895db32a44818ca48f53329c47f8ca88553309c5cf874b0eae327431f908f1b2e0c343ae8c2517ca2e7479d8f41034e3e1445e8ca9194e317c47f86af13ce2dfc5c0866f14ae2d7c28189591586256c15487a901ae0532536cc27173e217c7a08ca894a3309c5cf8f3e949f274c4e888ed1b2d0b064e28c2517ca309c5ce8b9f194231ec25084ab094e325c2128e1f1e7e3cec7a081a71376215c65188bd1952329c35388ff149e27941608b81170608ec5af8b2f1586256c38c836923121eca527cb9f184e3cec650874b0eae327490d8076948721ac773451d9f1a14745024a0795b63572419c7a114ea20441cc8a068f431f6c3ec8a048a07309c5cf8f3f19463cec0d388bd209a329a1a4c7571f1d01d6053844100ea347c61f834919c6424468e43499a42321c4e28c3f176e0e3479f8d15047a34747a08f3b034e346c45e8d1910be1f5c4068b33167a29d4559862523ce33d2056cd1b11fe346203ac0a7015a01d46498d4b0a0631dc6a380d9082a27145e68c55182a0e3441983bd15522ac45628e291c861e8411e8233047234ac521875d0eb628f46ae84a9089e0d244f34a3d9c763864505c6290c5628123d0c0d9071a105436c8d4710660ef45588a5b155238a456286af138a315460a8a0b08a2113c77789e913ce074c1a48d010e961d6c31f8d5d14c21e840a380ff0d7a1a7a3d0c1d303ee1e840c0862b22ad282e4e284a7198a109470f89bb0d7a21bc4408d011a6a350c3ab90369067105435789c5106608f46958a0b23d2331451e8d010eae18948618eee947b08f46958a3d1c1929263f48828947b271443a88631a8634d4519c90304de47444f34a0b894e47a46624833882a03641c683bf1562296c7218aa91c5235c45578e9b08ee11e423a86af138a2f3462a8c1510663bbc4f489e71a021d743ad8a6f198a0fc41f790f10202099c5188d5d146a28247c68e3b0a3920ce25084a7198a109470f84eb09da215c1b481f30562428c0a34653844a0c0a281c5031e1e351a281cc931a8e10f4281823d1fe234aa281c5030ca61d1a281cd47155238a475789c518aa30541c68f851a021d5c35486251dde1a244f28a75095612a428185eb10662bb2329cc930ca6351a48dcab716fa0fc44f480ff1cb1194e23b847908ea27145e68c55182a0e347c28d010eae1aa4312865313d22dfc5be90051d6629dc8f7868d0d1234ac8da850310f61c5c70f8f8d198a0fbc133810d1af5194e7c28d010c4a1aa421e89c5179a315460a84a1094e13ac2768cc506d2385c70f815510ae21ec2048d2b04c647bc54282b080eb02b40538075138a272469f8c5b17a6069a15bc043056901d61c68075192a352415b84150ca631e236ec6d51bf9194e0998f850ca619563128d02856f32546a4838d056e340c312865518f2036462d8bd31e7e485479d8d2d1ade08f469f83bf0fae3a6232acc951a920adc6818625071a04cc329cc9518b62f4c79f92151e7634b445e8d6f047a483c69f87d70c9f29d4599880c856f0e3462d8bd31e7e48547c28f411e7634b463c8d45117a35bc11e80d910be34fc1df87d71ee101d603a82b719210d360908952856f0adc20680750c96110420784151986314c63a864f0ca61a9c6a7834d0c7e048425e84bf0d3e1a843c0854b002228ca329ccc318ea246c4f48b7f0ca633fc36e8a0a8ca727a45be8a9f16fe3acc59b8f0d18a230446298bcb17920e34312868d14ee1a243eb87db0fb234ec32a865300f2073c08591bd08a2282438c87171c01195603d86552379194e7868b7f14ee1f643ea8c511822314c661865315da12f425f85d91f6128ce0078b6494173fbc786863f02421afc4a986a11a6614f442d8ef492a71afc737491b8e961d5c528471d851a156c748464f98ea330c1c68441094212ac254864f069a194c4f286dd98a62f2c90a8f411e7635046b78a48869b2f2c32586a71a9e18fc1a6465397062cbc5bf8eb316fa330c63a864f1e1a31446088c531796194c67f86250d122b343eb87d50fb2) (q (ReplayFast.packedGroup 6 0x217c5d984750e8e2abc5548e9b1ae20b8474583f124f73574341810d0f4229d25d9cbb31f7e342a5d9c35113a61c8c5d9527997760d44692526f817a2e8c65b87231e76274c3e385cf1c89494e3678bc7189e0d4469c8e171982103c9298d27047a1f5c70b8cc1094e27141c68441137610f4639927915523af453a862324de246c67e5279871a0efc3a380d908ea0abc67552538e963d5c5e38c4f1ea9475e39c89d282771ccc31b813a8f6f01ec03a925323ae1b3c4e287b6a4ef385c6928cbf19f6421c11e840f077e032c06c860d19d1416611e9058a4e30bbc46b813f139d475e4e286cf1bf202f49358e1724ee08f442f927906a249c47ce8b7f0cde203445f8d2f23ae32fa93cc9c5177e475c5d15277938a348c8eb8cbaa4e327947eb89031a5d49ae3678dfca4a727143678df91a62475c70b8cc080f701ec6484351a2161ce41a851919e123f5a8b1c6070f9d3d9e11e838d23fa1ffc1df8d8301a6386c3d08f0d9b5a29ca745c031006a3004700c23d0569362604d809912c135f64e284a915ff242c4f349d591d63a2a44cc2e1047a3102222c2ef1a162f0c79f42ef888a1fa446b802b005a20b205ec0bd05dd2246014802d17561ccc33e40bd813e028c05e87d08c1b1ccc2dbc6370ced01ee4e2838d00ea110403d874b1a822f2c6298d470b6e33fc35c8f570c1a34a47dc823d00ee343c4488ced0c4e0d4469d87d7117e193a448c6b90e66044493587c711fe22fc765860716b6256203bc72300ed183667f86b91eae314c5e58f548b6f314c5e5874b0ec2343c39180df1e1a33b411e86250b6e1b4463a841501b20efc5548a750fae069c69d45b7847a314c5e58f570f961f1c103861918ea391420a80d913aa0efc6b78aa91a761f5c53a4351a216364c24b907685df027c05187ce85673d5c0048bb30e4618fc15687030402065a157c73313a50aae01b80330d1d0a863ee8acc80f735046a389c5071a01d422082ef1796314c63a82070da20aac5bf8b7d170219bc5438aad05422d7c67f926b19da0ab4687862714ee1f4c03d84451a7646c4699920f0aa62194428836312861ddc30987ce855b1c8c3b787ca8557314c5e589e913ca3f5c8b184a111f6240c69d842309da34cc3f784f1093236241a98c0a854301d4220838d138a16dc676862518ea1b446288c1118a62f2c5e4879b1d963af45638acd1c022dfc5c08b85150e3acc5af807b0ff611147868d3b1a1e23fc3d691b10fca0acc19188910b12162c44c82a112b625641b7860d24a62bec06d871523210a865af82a1055e0ab44af8a6d0c1a016457f42a18c4a1ffc6be8a4724a60aac150835086471bac371817d02f21c4c6ba42b388ee08e41b882e511860c8a03dcc75040e31446088c5317962f244e2838d0f3634a47dc823d0fb21f543ed8e1b1afa10342078a6d24e2360c7c68a2114fa2bec6bd804301a63d9c1e0836908ea0acc276827b094201ec306906aa4e30c341b888cb20ee258c30387d094db0e3423c8a6ca4a7360c7c68ae51aba35ec2a2810b0d2535f61c691fd0ffe0efc6be8f8c9c37148446485bc9c0301d41038c5118222f244e2838d088227a44f28fd722c6128425584a911f6240c4848d3b0846357469984ed246211d47008d288b6f044470d8b7d1fad111670884991ea90bbe4e2838d00ea1104099841518a6012417789e916fe2df43378b37155a3acc8fe80d524e233fc35c926b19da03647bc83bf08ea08f46948f0d1c22343c69d8627159a46c43e98d33241e154c43288510b060d8c309894285df31446088bc9082a27141c6844105de27945bf8b7d0cde2cdc5568eb3158e47f406a927119fe49ac67680d91ef20efc23a8445088608f46948f0d1c22343c69d862724a61b942db858b148d49ae399926b24b204446948fb924eb146c939c7d7117e202a938cc5118222f2420a8e1b19da03643558f870c4a3e3c1df8661159a040c11984fd0b7e35d270dcc5317961ccc08880df1a1e18b456691b10fae34cc694813911d639144e942ef894e12a42558c5118222f2420a89c5071a23ec47f89031212044469d8d3323ce28d467687ef24622a3c53f80d91a523ee411e83bf155e2aa46d68e9b158a386c9388cff0aa6215413182b1129e16f440685210fb61e8452382ef02ea11e422952719d5e1aac3128f8f020620ca907c7e7241d49be5e38c4f0c4a18b467580df1a1949b6389865aa4d71ae439986371ce949a606c86609acf1ae46b3506b92160dbc835521b874e486a933ceb3166e3e3c09a8faea0d741ac4f3526590c620a2931c26f22f149863f08269106d386e1b888cb04760ac470d880ca4631fbc46b8865246222d209cc86502713cae364887b0a6e3cac415525f944628a292ec5370cf5496e30585c112b1496631b86b30ce9495e1188daea4ab18e43948676a4a72d3456386eb13262282700c23d1c021e82928c6d51d9d493e2e28706a49b21ec4144f79882a3de28c8cb3715be282c53b91910cc5492e3178688a2e3026c8b850738a7a41ca924c6250d11491e43d882aa48b21bc773524395ca150a837c6d520dd490635e8d66a47f17cc310523da29e1c1a91dc6c91ce948e62b18678a46f17e42d55221a4421c0291ac8cf104d48ce4168b8d117148c65c68828a45f191c1d489a0a44f21843f388e1105146de388922683f3) (ReplayFast.packedGroup 6 0x117c50e529b975e2edc004800b001a2da495c8b030e164a6c1cf83a516aa2e8c95b92bf1756269c95492c3887a2e5a95fc99f25794ade94d8b030012002c0068b69256e26ec364806100ca1d043c387890de2024426689f5090a0d7c237529f925e27d294dcb030012002c0068b69256e267c0308065253627d4301929f12764afc048529f8012002c0068b6916064adc4cf806100ca4a7c95fc789257d4ac61378b1aa53f2ebc006800900162c8c4d78b0316d24adc8aa929b13ea180c5d38bb725720e24016802700ca02443c8892d126e0d8c394862117862eac4e487dd0c4a1aa4958839d16aa269c5668b0f1f1e03fc2bf857d136a102294dcbaf16060024005800d16d24adc5db92b90712018c25081ef258602443c884d10e522e8c60d929f17563b1c94d86a91662103495052c3933e01840328787257d4b06437884ea57f1d0495ec6c920194aee4fb89f306ca2674031802d00ca00ac2678457012227444958935248e23ca95cc74b0eae2f4c95bc9f709761304958cc1b253e4ac295ac4bb13ed2c0e006800b00122c0c5b452b38a42147c6ba52b188622fea954c6a90c4a3ddc6d28e1896074a9c4cf8b031756002c004800d073a2d544d383a5174e2ebc9548bd313562edc70f8881110e006c957c9fd00e94ab64988f66a55717ec38352a9939e4a9c79984250982387c70b89f512ca180c95492ab023a0554048835909e14aae01480270812058c1b181ff01214aa6212806300c2002489d916b081213c44438363070d4a9e95289d2a53f306c1e2929ea54b002c0048495090a0eba951c99f0d6a4032950cb93001a002c00489b302120fc455e8a971eee3e3c3168b6d21222c5294fcc1b092a2fea94ec6bd16dd2f1e4408bc6a5372fec4e9813f1b2d359647e8d648b6f1ac42db504d847e413294cc8db11b201b294bc0f107b54a564d7868f202e20e2949c8810b094a4628885f30ab94a3e29f85411abd4a3624d849d00d9377e4e889cf093612746ef4f1993a2273c41481c11e314a2e55f8998a513424439489d3139e123424785d300d949a631286ab24d14a1e30f8582a50b141c2ae52838c3e1f42940c32b08e149fe236832908e5397e4d8826f1cbd49f6800847106ba43ca93dc25510512d2e3e9899b1696202a82ccecb16b53c364d287d71e1a4162341c733139e274c19b868300da173c27287d08d0706e40de8682a4f3132c23545238b6a148a93bc8af1396333a93acf0d10152d9e61f8011001e2d9a6b9c2371ae52d4e3f78b52a4df1f6c1c78acca4a7107c20152399ea21a7271cc3bd1c72197a909c42f1421466e0f28128a2c71fc43f98b60a2bf17a4843c1d91ab941ae1f8834b07e53f7e43f80470b0135fe3ee8d7e9ecf26748af4f578022004c01d4ee1840e05b275cc38304b13ad63628e169697146c33a4ab98e661cdc3918ab917563912538c6270dc9246e05b80f490670e0c4ba40778ede01da188c31104852056010801f1dc229c475a8b948ed3052c0ebca5d162d059e19783868277108c0b3407b80ea01ec0eb8c93191e04ec36787688f6f390c54a47699736308c4e2838d06a2385c6468c7d11fe129c4f38b7f200a1da470b8c7d1736308c1a88c8d0e963d5c07f87b719061a7c7aa862319121f5c53b47b78e961d840848c8518ba1c8c10387ca827704ec64746838e6619f43e88573136d04ee5cd8c23138a0e341a88c8d1fae2dfc759813b0d4e1b4c36286bb18ba3204641862523623ddc53b8c8b18fa1f5c3db8e1e82772e6c6118351191a3f5c5bf9005155a19bc4e2838d1c2e31f42538683190638ac4dd8857081a0fc407f8deb190a04ec6408627236229dc64587d70f6f218c644413b93761034399813b0c6e19d493a8c888d07385c63e8b9b18460d446468fd716fe4014341876987da0fc2341ce1718fa04248e58c5c83af01ec03a81d70f6d04ee09d8e7683af1a0c6a186cf102a34ac11e885f0ed234046958bcd18aa30543a589c5071a385c7158f851376331463b840d094e2d2c1df8aaf15523af46d68d711c52246c1f88d7d1d72188c31b81d7020235744198cee9697032c06c8cef0c6e48e482d47698ec234443b4876b0d9e20546958bcd18aa30543a589c5071a385c66284a7081e2d2c5548d711c520fc46be927a9697217c11e8bcd18aa30544e2838d077e032c5198cef0c4a03647b38c771aba081c8b1906a946718e438f8676902b271470b8e13198a34d4253840f14651a0e92986cf0d051db659984431b96373a341c9c5071a385c9358b4b081e0e344e28e1724d62d2c25386830eda2dfc3378aad200a20548bc826f24262ece42f90588edb0e3470b89c524d62d2c2538fdf0d0602f43a58d7d1ad23ae447f9279047a217c3b68767102a2abc5548dad1d3635c41708e8b07e2357407f8bb306a233ec843869f1bb20404311883319d12ece448919b0c4e04044194815817a49e411e9277077e0d448dc88908edb49e411e838d0f362ecc5578aa91d3635c41708e8b07e2075c40a876c969702f43a58ba3197649bc1a8885f197e23fc3eb88bf20b22d2c5994683817a1d2c4e2838d0ed61da43b0926f094e3f7c93e8b7f155a40141f8917900661a0c086826b04ce29dc5d987d70fc631046af4bb3a4f22ecc11e84750e8d49f625387610ed21dac4e2838d1afa35a447f9279047a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285e50b89f52572002450b8a1d226a2e8c9658bcb0016003496b8b5508222e5c7e08b9f17363a1c20680270056130c14c84e1059d4b2e5d18a17257228740049135001a002c5b2800b0012003496b8b55071628745d7874b00c201944fa84a10976130c26280910f0e1df45db92bd172e37dc7e0874109b6274a95ec6ad25414ae650b89f2a473137c3e54f2b887a376a55cc10f0d19285e5d1800d0016002450b8ab916ca1314045800d001600244fb874b0efe1e340f681e3176e2ebc7e08b310d5a3ddc58b8abf021226cc013800d001600240158f2b16aa0e2c20883f304c64b340058009001a3cac5aa838b00c600b4015826f177e2494497801b17860c1496792bd1e862eec786c85f1e193f060148027087a058a795c2c1005200ac96a4ab9942e2ae46d8c4c513ed2ae6006800b00121e243c692d2942f2e8c6d8808f125a0d7c261893712760d641b19239142e0034004800b16ca00a4006800b001200ac4fb8fc11e562db250bcbc3259e4b2c006800900162c8c4d8801b05822e4c031802d0052009c032802b2572266c4fb8ab911ea205c96d92d705a62d5458d885d258e269c5e58b6d1cee19ec8488a1695734b3c965800d0012002c59189b100360b045c9802d005620bc42b8bcb225e2c6c9638b6925b6274496b89cf16aa269c5b68ab9201a424435a8790a5730034004800b16462f0c96792cb003623ec5b489b10fba0b04016800d0016002401592d7134220ac5aa8857179644bc58d826f173e4b1c41b89a716922db455f86371bee0fcc5d78109166148e65d18db1126e2f0c0068009001624ec591892d003601941b1806317761fe4479923925724b445b252b9974636c4496835f12760d8c0068937011e2f0c00587f924724b3c96592b8a59f0b04006800b001227245b492db16314ae65dd800d0012002c591801b17464b3c95c8b6d0c7218dc3c88bcb0d8a22445b452b9801a002c00489a325714b3e16089a0a5734b3c5b252398582188c4d04fc1801a002c00486270c4a4ae26d8cba300c6002c04886030c0217dc49c8935060a48e47e08bc3259636c27e0c02d004e3f026d8c00d0012002c59187dd13ee23ec006800b001212846d88b9b225e2d926d8c9b104de2e7c6d852db89764b66242846aa5af0b04014802b228712541ef4b9f858210342079143173d4b5621883dca5970034005800907264b2c25d8b18a5a72c543168baea473024449a8bc3001624e414c800d00122c8c495801b0bfa18043018ba300c601840328bbb11e62f2c96889f7247212ec0cb52d1801a002c00489f709762e9c1c989c9259e26945b48de9173d4b3e42c89b1004e00ac96392cd973610ec44382d4a5970b04006800b00120e4c1c58b19173e4b2623f846aa473188c5c9800d001600243848b150c5a189c5b78b6d24721a9435b812885830034005800905822d92963c8fd0fba3972961c359070d43b64e284ab21d906ae0d581a91f5d4afe21c916aa577117418152b996de1e0c58a52b78ee627da953c283097a1022952c8ab08dd4a8e17f88b4a5370efc403865ca37307bc0f4846e9acb1df46da4bfb925a24ac04842c185822e7c6b28bfb001a002c004849516d13f6e35d8ed09acb0b042188b9e965b1f643ed8d7a85830b045968e0c983710fc4dd4b2d8012002c0068b6905821af443d888710de26ec5dd8b1b164608f45968b3d204e22f44e8842525492cb620682c125462eac4d3867f07122acc8dc83be943b27d43c6878b09860242160c00d001600241608b6883af075c0a442c1943a0b047514b038fba35923afcdf9177d0f164d386250d5603647ed8f76858310949538a1d175e003400580090e161ccc3918bab162a18945818b2d17761b3c4db8df910ae22044438b2300362c6c3ea875f0582147c60d83c485830b0460dc6ab25851d7e0168027001a1eec1fcd1550af90b063ea89af13461894006800b00120fe416083a508562e9c59889cb257d0b063ea89af07122e8c137875f17a6270c160475f974610341c489f72576128460d92a1086e2e5a1fcc9af081a0e245c88b8b003a1d7c3b08bd313ee4aec25083f9174e2e8c4e5928b1efd491e4d98daa878b268c32d8b071b5a202c16288bd047a27441e28b9e965b2674016802b248d2c0e7518a1d943a26ec50e8baf25362f4c004800b001a2da4581870b00c201943648741258a2cb48d58bbe965b2edc006800b00122eac35389ab25721b545988b2d10f62eec4d187d5256e4afc4e28ba6a58b22044dc52bd801a002c004885710c621a44388bbb00363c3458d4a1d975e4a6c5e98009001600345b48b03133e4af450e504b8b0248fc2c24a1d976e2eac312806500c21d0420692b90e160e244ce800d0016002421e8b31143a26d48258bbb13464adc2188b55075e3114214823d16354afe3128389001a002c0048acd152a2c3c7218f771f0e2dac1ce8b9ea56f00340058009073e0e945aa92a917452cb64ce904b17761f544d18bb70d5218944cf8061005a009c006800b00ca002400d890313fa2164710853d0afe181c31085f10f5e02342fa8b2b0e122cdc0cb8f87073e2e7a50ecbb717561aa431292b9133e01840168027001a002c0328009136e215c43d8bbb110221bc00d8b23120627f43ea8e210a7a15f430386210be21ebc04685f5165a2d7c3848959032e) (ReplayFast.packedGroup 6 0x2c8c4d887d510b22b345a0857f106e221c95852eb87b60f7c21a825aa33f06fc4e951278c4215f27e0c00915fa35bc004849d010a00f401d808716ca37bc21889d3037606fc27683db073e13521a8c00906a139be3ab87ae97f7148428f8d72805b0d2c01643218faa2edc190834317f52e2634785e90d190c866ee8b8906412fee8fd8d5d05620c6c6c1434384da0d0c41b41cd820e1a340e6814697a71a347378146976f08ec190c2351ae906ae3128661047a007428f83bf077226541c881ab101a28241908a288123108425a912680c7002401e803b07120e2c1c68b6b02ca2c6200ec237071e0efa006c4c10017108420440098012002c0068b6501222f4c031801d001a002c0048e171c3e1b3c4408bb713fa006a5e5c88121e10246006800b00122d940489225003919263678df8812300740488bcb05831b3c70b4091801a002c0048b65176e0074006800b00124bac160801b084a0242160c01d233e19fc7e082c1001a002c0048881123e2fec4db87f909a61b244d089f70f121922975cf8b0039024603189fd01222f4a8cfc009001a002c5b2800b001200345b7919f25d62edc00e806313fa2f2c5e9842501214bae00e8bcb25d31aec70b52e7910626fa972c4c11d254b8e3f7893325454b860f2812aa5bb1d847eb52d78d9e37b28afc77313e52eee1c68b7a80c7457c006800b00122da403189b916c9018e0488bd31f822eec0058009001a4b5c5aa89a5003a2f2c440886f110e2c8c4dd89a90d7a1b5403d92dd1632018c7554091803a0b042608f33012207b420252df86aa13c2048c01d05821304799840313ea0d8c04852d38c5a4b4a031c01d00c6002c004812b0802022c0ef829309e221a41c352dd803a0b0400492d58806101c25f812aa5a71d8434652d190de15fa967c0ff09421012966c6c513754b2e4e1876113d14ae6316874d0d1902463018090a54314f43678580a53b1d2c4fb434993560d22938c701243b180c45951ef926a1e1c4fd51a7884604847555185811604aa7e0cbcb1f8226e48afcbcb084a0072806c9a900e93f9e1b082929f8321ec5e5420184021f227c5c4c113e93dc63f491ee9dc30e5c3158acc9cdf07cc7c54e3789160f7a5dfc6ab1eed2ebe0698a3697571adc8d34ba785fe11ca5d1c69b0af92e4e2f48834942f29fc13c489185fe1334239475f847239ba159c8ff211501963a589f280c3147c504402d940a457a015c35f08e5009e06c86ab1c6e3e1a00ecba30582003400580090056285c5e989ad003a2f2c8968b5507162da424290d313a622f438580271f8222447df8ee1134e2c5459889c30c4e03640148b6f0d7626ec3af8bbf087629dc53a84a116362c745a78b7f155211b41df816f047a29c44ef8ba68053189c4d386ab1f0e1d847f34027803a0024005800d16d212145e589d30e16434c015912d16aa285c5e98ba3005a00a45db8b93004e2cc403086790c6e2ebc35682b280c310445db870b117a0e2c1608061001a002c032800917561d044d380d9201a2dbc31f89bb136e268421d8857102e1f4c58d8bbb047a3dc41df4b93976e002c004800d253a1a9c24289d30e16002c004800d005644b45aa92a105671d5c1c589ad058200340058009082204248068b6d17262c544e1862d0d1a2c3c58b8abf07e22b1c159500d934e4032878c6cf136d40363ab92a89dc31b4c7704f81910226fa5e3c291109d2f0e1488854974f2eec1608e1113a22f0c90e89c1113a422c16d8f80973702a40bf4b97935a12bc08283f0972700b40148b918e522e2e31c867a88f71d444e189e905671b94250816f08d9084623d8a0f15a10076006800b00122d94004800b001a2da45d38a1717a62e8c96b8b5505662edc5c98b9708224ae45b7801d16da1ad431b900c803b10443a889c5094e0e4c4d68b91171600744d3870d0c4e38646228b011c5235c454e8a7513de0fc4371821121e204140809184972f2e5c36a802697272e8c004800b001a2da496b8b55172610442078b9722622e6a5c9c009001600345b48ba3142e2f4c1598b93162a42445d592d716aa2e9c5e3927101b24a8295ec7d516092f1e0058009001a2da496b8b55172642445d589a71746285c5e982b3176e2e9c4d689b7137610ec03a89fd178d4ae65d384a707261d5c95e40278052009c004843d1f0a05b40b481ff026149c65db8bd324e24a8636a8b96a4e3002c004800d25ae2d544d38b15138a129c1c989ad058249c41de847513a61c2c9508e19160235c453a83f10fa604248598b6ea543003400580090c4a4a72938c00b001200342538393135a2aa46b883f102124a72159c00b0012003496b8b55174e27142538393135a3f0444882b3134e2efc35d86d325422ebc5988b15021203647df83f108ea44d25dfc00b0012003496b8b551122269c7e089ad1dc22cc43af8acd156e0fc41f780ff0212098c5b789bb08762c6c6f3826f16451d7e0058009001a2efc5b0927117761f543af4bbf8fae1f745dd8e13177d4a865d384a70726003400580090d4e1aec3698baf16621d849504ee1887a3b82159c891001a002c00486250c4e2dbc58a86bb0ede0aca448c00d001600245b686c5112144d673483bc9dc300a40138ee09f8300a4013840d08222e5c5e586d31dc1285e006800b0012285c5b44b9f89f2163a50ecabf07e5)) (q (ReplayFast.packedGroup 6 0x3fac289857e8127024c6c343b991e63e52049c8170fa626940498afd0fde1af41dc4afd9896201481d43b981261fd462387fb102e04fc3648feb110e308c81388bd1f29024e4d287fb102e1a9c09f8bd701262e3c59d8b3d1c862acc3648c330d7a1b543678c37183e30fc3128f8701b21c643308f7d18ae1fbc3fb87f515fa3fac052888717f6308c4e9841508ea0ee25a5c50d0a75284e4cd8f82914706543834817827e26dc45188171f29228e4dd840d136e215c09f899b010201fc0418c4318ae274c4e78475117a10c48de89a5114630cc33b8b4b01962cf44438ab31fd2308a451cc430106020403f89b713763b14627813f18ae273c45e88a318b6017402f88f30fde10c48de8c470fea028c04e864b0a76221c2be8c230a7a409c5928b74914726dc7f08c57027e274c4dd89cf00ba252402f89b7102e23cc4518b7892cb315c629813f13a6273c4b288d11146284c4dd80bd187e2de47a24a1392ca1fa46218c5718a604fc4e788d10fde311c45187f7117a274c23a80a1013a020403f805d0106284c4fa8df12072121426b91bd04be30ac14c8ffd059e308c2078b7a92cb315c629813f139e017402f896511e6205c4db8f9314273d145094f9392ca017402f8c5718a604fc4e788f3102e26e483089d316f3135c4fa496598ae314c09f89cf26c2316c9af8965136e3e4c7d08c47142a30dc82e8c4313462de29afcc53014602849af536198ae314c82e80a3013a017c9b087f11bda402c43488470d9214ec2bf536198a6276c05180a10102020c4a3935f910225da6d5cacd156e36aa9aec0a1013a098c1378c230876220c16b535ba1960a42535c4ad121627b21b7c4ad12160dbc1358a6aa6b305b40b580b702614d5e0788676a6ab20444ca83bea50b160c9428584a6a7236429788b30c0214629a8c4b5269e06c46b6534f88320f6a9a6c38512e14d2e24c8d6ea69310a44dc5347917e226a342c9b3132e1a129a2c4071fce10129a1c9a921154d0600b80f6a67f0c0445c533787ba0f640de9336a67b0e7c1ec933b890e1224036533987421fb41ee83d9105220ac0de85d3266f0cdc036533587560eb45b55333926e27ea1a0c34115fd4cc621a843700914cbe241818d03854cb6024857ea65710c48338c971ff71aac7fd532995322e0a992c63726494c9e3f6882ca64b1ad433a53238baa07040364a418c662902515cac71346270c3718a7113d2179c0e880a903460d3c5158a351aba299450487a102fe0e645665321a63a1ce483b8ef9263f12344e8531d93a6273c2478ef8a63735bc24e89d2a63325fc4be88c10b12226a98bc2e911414c56142884e83f74c5427681fb00d94c561c184eaa627153442853119dd64c3c986878d1b614c3e49d84c313e9072e4e381caa61b30ac008800f00262daa985d03f1c2a07b40945309870a25e297bc3a107464bda983c3a30fde0e845fb839d073e3d9c2e485090a1e213442a8291208a21b447c5305804a008c4075303909e21342a6828d007d4aae31c92ab1ed52cc660f80110026003c59852bd871626cc4d292bca603182c38b8e6ea5ab267c96a52918b0a4a442c052fb837a03d2931c8fd194d492e92589b307de0fc4137810918dd492e67c8ccb1362498a6efc4f7249500260048ddea5130024944528d80124a327abc0091ead275600489d4a533002494c4d938012364a16fc00905bd01de00480769e33002478c468380121a0a847c009211d293e0048a4e834f00240d34f3b80123cea38ec0090e393a460048e9081bf002406f510b8012442a8f5c00923d523c600488f0810f0024043513f801244fa042c009010900ee004803a9807002460140898012022201ec009007945660049158807f002401f4bf780122fda46ac00911a9420e004908291cb00244725077801241da469c00911a5415e00490569ed300247b448f7801223da77cc0091df13a060048e809e7f002479f4f5580123d52722c0091c893d060048f409b2f00246cb406d801201b26b7c0091add366e0048d9a879b07040da846e834306843648b648343002498092fb03422bf49818ef91ade0f344e95303933e4bec33b81bd13a54c0697d899f24762d9297fc9c30ec2279297ec5c90b550f3619b899f11e6424c29986750cf61b2c1e680f4a5f72d9400481a115fa27347b4801b0e5200ec01f8df5162a2dbc316873d1b262d844e3908311da2c7c1c486c9136e37e44438b23163626bc786919f16a906864e7873b15fa068297bc009133e4bda0d0c00903414be62e285a8a5770ca495d52f78d6a4562977c1b3032d4bb619383029f8300247e0519fa5de0024976919f092a021c57e8a1b13a23d4c19885d5070e01b447981bf04aa0f82976c49513a6002424a92ef09e62bf497b8d93233e02144e889d50baa23cc19a83e125da082439980f6a5ef125497a92ef09e54bd624a81bb13a54bce0db84eea5e306ec104519fa33e4bbe2188b64a56306d40cc519f95fa125495883850706467c4e852ed82b63b445b2519f80123be4470919f1e9d4ac6004849511aa13ca843c5df210d3d4e7a98b649f8323ec4818bf716453d4e0048afd1ade1274468801b11ae2c7c46e88df007a00ec01f8087007202246f78b6b1f82274c39e90771b2e06fc5b6853b0c422c547a989a30c4e4bac1c4839f1ece2c6447d892f1396) (ReplayFast.packedGroup 6 0x26cc8b64fb78fba3eda84ec90d2685421e4d592caa0bb26ac969401d934a00727e1c09b210d140e4d385028fff269c3ff4fa38fe645927a2c9c522913cb64e2909c9dbf1fdc99f4e91925e36726f8c421254d1836358860c8a4713e42914c57874a49e25d8c7eb1761194e1ad865298a708ac95d4c47843e4bb2621c0bf233530fe3f79162986f016c008800f00262c8a619cf2d185530be05f92e09857016c007801300222fda60fcc91050e34ca09fc05b1dbd02f60088e90813b33bc6a583491a01020e12c882c81032974585407f8856494202dc083010201fc6f891bd00b6310c629887b013a02f460f84111c3e30aa05ec09d081a016c621925118a5027662b8083010201fc6f891bd18a63f0c2128c2b0716311c21e8c1f013a016c6218fa31866269c43d813f20ba3704617936308ea135c05e89f7136e1d2c35e83c5186d02f66f880bd187e3d1403a536398a604fc4e94fc380b6310c7f88c52813b016c6218c5310f6387c629843b1d0e0272050c98d13c9027602d8c4310fe028404e808105ae3f0c14c4df19be2314a7e8c4a722f1311e4d88fd1188d494e43d9252a6bf0eac4d050e58c6e268281cc3cf1341406e3ab8fd6a0270e9426584028d231a447038eee9f970e74090841d080d3e8600a80f492cb0e7482b8965002a4d127bec8751c093d8e06c841107793ca63ad8ebe9daf089c14846858d0a3dda716c38b00bb28745a4405b80b6314c02e8c1f1ca601747e5405b98a6017460f8df7087a1b5402d4e279c5a1d1a62dc21f04b5313e24589d6984f3b5c2be4c238d9619da50cc30111691a3e31f8e2680bf38cc765805e8a2f09fc20140a3802a03ea04fc4330d9603c4883405d98ae314c04f8c5b1432273c4e980a308ea22f402e8c47010201fc0418495090a40e48de8ffd16f63a1461143b9897627d2049c0150125028e040807f010640e424a8c2b082246f202ec05d18a5024e10e905680bf439432d405d989e404c049886f26c61fec051809d0102017c02e884b052215fc00c853a81274d8c619901b186e18944378517184e02f461f86af0772027c62d8093109a3df46158fd102121a3c54b8f29157a3d8c1f94f7d90de494a7b1c98b10de024c4268c33203630dc31280bd187e1abc61581090d1e2c5c55f89f509420fd2627c5171cd6309a28bc0bd187e4d8c61986af0772027c62d80931efa24bc629901b10de30dc42686250a2e308c7b18c2b1fa23ca4084838b07e63fdc3474517813e316c7be892f0126314c437884d0a7a3e84627901b186e145c9b18c331346105411e885f1ee64d7c1c5903918554d7e31280d9017a30fc35783bf15523abc03286889efb4d8c61980d918a630cc4d187fb0146027402f901b10de30dc7be935f0b094d8e5f78c52a6c30e2c1f9535d958e1b8a8e9c7db041a203228bc09f18b622f428b8c56a06b13047ad501398a6027c81c8c5a8d1f14f42a9868f186d3ca62098c231d0e314a1dcc26318a60176049809f18b63ca43fd8a1900ba017c437884f125e0ee27e8c9b323a630da794c9251e51027e04f8c529be337c462b4fb58cee3eb66fb8ed101e9378e00b80f4961b385c7c28128813f027c619813f13b602f461f86c91bc6311c5868c4f1e8a240c62b8fad1c2e30ac7da8e771fca4c944dd90350ac637d27dacc4713521b2405e8c3f186e404c3ab8fd11d9b3ffc4f64b0d942a2c326f1c09f17de30ca04fcc57013e311c7438c230106020403f8df1237a3eb48d5823d13461034212843d1856307c1c590151552406c6b88fb5186d027e4d1808100fe020c4d48ecd18ae37c48de935d189e216404f840d084a10ec21e8c2b1846307c137838b047a378a04fd35d13b602f461f8f450106020403f8c571be246f44d489a30142027c2798485185e26e4443807aa6bb020c040807f18ae37c48de8fad1d9a26a4962840d084a10ec6158c2326ba0e2c42d8d9520c1378e80a8de320c14d7e2c185070a75494e20f89b8a3a7406c62950618faa20da81dc39d24a50d263548348a043087412d500b934a01d27f5c3a521653fa64658f8c9fc32dfc7598f8e9d9b315c4818ecd189d3f0e050809d05b2087416b4f9585b20b5c10e825e9f2723444e74f87928a22d27c1c9e91be70754346405b813e027402d816d02d602dc07d4db7880a474c2044d9190c626e26c3c64513413556083876b0d19312e210909e97af191c6c84b8f849e0f7a5bcc51b104d17b65bf89e48bbf177c2f6895895fb08c46ee4afb8b4e1c0205ec0bd18a5284e4338d54817b1b3c05e4a03a0aa36da285c50b1341024e0498c5292cb0f7405b9056908f07d43d9481b8a26157240bc19508e105860b080fc900b2674210840487d72bec30740938126310c3f3887b014602743f58083102e1af42ae857f103604fc7ca4093902e1b241f58093189e1fec40b80a3013a017c5a586bd11022bf21f5c8470126313c40b813f12ca1f4c041805f0fde1fc44348c4b100a37cc80585ab14061b2462d88fb186627044d183eb101a30dc59986bb1c5230fc509902113c9211e40b86c910ae1fec40b80a3013a017c5a588470d7a2bf2423c093189e402c4238fc281271fec40b80a30142027402f809310ae216442f8c4718461fbc80d86d50d9230dc60f8c331696268c2bf8f7d1092036416b8435184d024e0498c5695fb))) (q (q (ReplayFast.packedGroup 6 0x4c83a4fb180b61e1c3c48fb0a2eb016c8ba878d0f16003a8bac05b0f1a1e2c008917516c94f9e4fa926f08154f9602d908311e94f8e2e985d50cf54f8602d825524f620ac2e99336a7bf32e41378d16a7bb26c459f8da307e14f6e34e86a327b3190c094533b80b64cea9ebc337066a0f829eac0ed085e3d3a9e9c05b10de15fc2bd86d500914f4602d8d6f11694f3e34e86a50d7e04a29e5c05b091e123422d806d1b2e167c382508180b6004c84052a980b6101c42892a9109d4f262fe863f0e121a3c3808ec9836a4dc2567c0b7025117ae0f78ec88633103c13789b110b61f544d2823d10222ccc59e8de11ae20fa4559906110720fbc1f9834305620eec1df85eb03aa0c640d48a31159d4f1e4ce8851226639561b182908e6b1aec72a473180b61cc439a806ca77f26a44f693bb9ffe4182766c9a912063b3485053b7859a191c7a9c64516d10b366a589c31a210af602d931b277237a446b89cd1ade237c0da81bf27760e7c9db900108e20f7c20688a9114e0d74180823104b64bac20d8433057a0b347a98d0f138635227a9c4a111a2235c45e84cf1ea64efc4278d50a77f26344be933f277e20346944f5380b6003c0098f52a77f2ccc6b88991198633fc9238c74a777016c9df931b277245f466e8de911a24eec46b8cd11ade1cf40df89cd0baa22f44c6898512fa4f1c00c87f7074245041ef90550462087c123933f18fe16a442f88bb101a23ec49b892f16664f146698de12796134c41b826f19614f1e02d93bf263637a46b7873911a24ee48be8cdd278e24dc4fa808b011e27cc3c888df27821754310873d11ae06fc4e68cd925d6267445d8f6d27664f2435e93310af94f1e02d93bf263637a46b793b922fa337446b81bf11be27349e389f513e607bc9e285fb1ece4bac66c53c780b64efc98d8de91ade1cf46648739199e4ee48be8cdd11a24eec46b8ccd037606fc46f89cd0e1623ec49a892f278a4f1c665878d13ee07ac66c92eb0d7a267c34f53c99e9e398c66c53c799a2334c42c81c527922e94616874d279e134c0f593c6a79f33446698859038a4f245d28c2d13ee07b49e893c799624f3c63193c7219a3d3a9e8c39d08160f7c1ed82bd05254f3e4c6898f1c4214fc2a0898512fa3ddc5878b131c66363432f8837019e362a9e6c8b911660d7c18141f1825a07c29e5c9f722821e3482a53c98d4e1abc66c8e5318c54f1e21b8cd8a78b016c008800f00262c629e1c8b3278622da9dfc495277d4f0e3fb93c186ba0c0a9dfc05b13964c6c9dc8d9313a206fc70888df1a1e4ef62188e4b1e9d4eee66b89cb1a194ee602d872d0e5e4a346c9531b80b64c6c4e753b780b6122c6c989d3037e0f6a0d3c05b034d4ed602d88e1214a3c6273ac05b0a6e39d4413882b182e175419a806ca5cf10ec97353b38bf2143c2d453b18032168c18253af80b6167c0368725030e1c0a51bc871109d05d66c18a0501a205d451b4e0390e6380a9d6c12508154eae1249166a753005c09553a7927627ea9b8c1e526e14e96432884ea747063423853a18a9e1a729cfc885251d2e6e10387ce83a71ba437181d317354e764428978a737011c2be5399898a130c8de5397870613ca9cac12301094e4e0f580c8a72310fc883538f894e0e4c1fb537f8faa10ec63d885f26fd4e361418f5a97ab068c5ea538b85b622729c4c28105a94e1e35d869ca70b129c9c1cacd16fa27ba9c0c42508054dfe4d78625084a10f421d8c9718be31ec13786ab1eee405c41b529380b6220430f86cf1f021f1c21e843b00924a4c2c185071e954df664c8393192d4dee2e385aaa6f31aa43a687aea6ef334411e8c7ea6eb1c2438081b5032d4dce0338748a6e302fc0cb536f80b627dc95489f29eaf016c0078f56a6d71f549b5536d8faa2892931cca924c632929b5c83510b6216464745658aca15ac2eb53698462098c1b482d0a6cf4d943848701036a17343a453658be2170c31053639eda1c2438081b50ba21d229aac9c705530aa459f53538506100a9a3c6250d522c144cc85410a7e2afc7bf534389a24b8299fc78b25db24d44f952e1926e27d2969c36512812f4e8988c7694b70e2c312810901b21aac2089247156e2af47198a5b152e197c3858bd2a26b44d492352cb80b60044009800f16d14b1e2ae92bb8b02160c2e5853aa55307ac6e452a7847a311294dc04705b14a3e02382d6a4df0d8c05e51db824e1a7a05ec05b01790c8e4e58322a253264c89451b190ba49ba03dc29b00f541364ed91daa03726a48d845958fea16521e2c38b07893ede4fe901a962310445884c0f918e41325d9c9a5176529a64d48fb6927f0ea4607493d80b606c40364743927a023c49f473f8e7e01a43a143238c4e0c8a0e4ca69039144a64bf9128a05726948155279934a4a6a937c9b1258d01ee4ed807a976f26949aa402380462eda5fdc02317f5499e01b928ea3f71aac93351db876201ea622c9a7188946c64e091b0a36f00d48fd5153938a454a2cac59526a5017e4d1805e804f269c01351b3934e4aa21e2c411078944e64d9913889f72ef427d501b9356406a535c9ad14d5466e3eb93469aab26ac6aa5015934e4052588c9b31621386e42f8e1aa09b2694826516d934a49ba70cc9a71c3145964e591b69ef3269c7bc516389fe46ca282c50523b545863019160a293) (ReplayFast.packedGroup 6 0x14ec7b6806900d621ac4428fcf1336502437d829704c2087c23f8470852f0eac220808f002a0a5c4eb94d5096a539214bc3ab08b208bc25a82969f9f1c1c22d83ab088200544eb84b529ca3f3ca6ac3df242603da270c3ab299e535431c92ab08b60634233801529ce1e042ba85770a6619dc270806ca9cf0eaca6794d50c724aac22d818d08ce005438085970bf201b4a1285750aee19dc270cfcf09c153966958c1518aa34d46498cc5195a0c661c58318a9c7352c68087571a3d538668b875719f1537e6a28cfd0eae346a270c08d0672137427084b5225a4d6407a54d5a99e21eca6a54dd852e08baa6ad4cf0976006428d88570a763db42e58edf0ac621bca6a87810ee253644e794daa12f26a484b54db9a86352c6808d3d1a5633bc68f88bf1346202c784cf091f6d53667ce8d250fba348aa6bc9af212d535676f87430c09534e67f87571a395336a6692aaa9a33c2440554cf939e351aa04d4091a8d533622d94c8a9970f641ef843301ed53264ec8d46a98f531ca648c650d5a338aa64c6a90d5631aaa63ccf519be1abc63354c5a98a26cc4d88cf8a98b32d44d78cbca8133f042cb94089f831c1422d89d6987f330c4d98cfe96473f0448188ff187e2c8aa61cd8b07dd41d60079074a983175445953a3a6764e8aa5fc1e5017e04c29c7c9ad271d52f63eb9274a97701a4035849e95f7191457d44a3894612946ae51d784aa10b41f04f55a3ae3d52a5cc77b0eee2d8e0088b6285531f7415454b786f612f427854b5870a21b416b54b39b2e125c397872316e212d40c994b189d613bc2118208a95f126c47489d09c6f0e7c71b4e3f934638fa342cb0f156e1a12a56c63925563c5438354ab8e5218e452789cf11ae27540d981bd25561c1c78a867aa9533f6432d862719e5529e293857f0b861462a52c06d286250d2a51c247271152862e38edea93f1744a18549d8d86521aa4dc9a107420e8c01f5499933a0f72a4bc7e7109a21544338290a92b09441f0549381e22eaaa48c7e710ce213a8cac1792329511e2a99446a91f0d84148548d9eda15faa45c78d0f1602f2a05c7e7281552264c3897b047a2032a43c7e710ca39d2a42c9cf2907274c24c89d4a9031c3470c547f8242108c204547d925a27d29d0c6b3274151ee33c8c1701e951e614184089c9b21cc72653f792724fdaa3bc4d3023a1022a3ac559007d51ce937885094271f9c50954558ab612fc25e9454a8e3156442a546f884250caa36c4b508d951ae70a9469824a512aa33d2a91895519645f8f72a8c70d5c4ba4b63801e004c5b15461824a190c352545f897e04fc1ce8419097a3d5c203545580225152a2ec93312623d5aa2dc92712523d5a53dca7b145151662d393cca8af0e7420d909ea8ab15642ad9453801e00fa5b7c013001e00445b75451873a106ca19471d851e1c743524fa58e163e92a27c1bf01ed513603685390ce9512e3f987f10075512682b80f700ce096a196c32d070d511e4398852a88b24e449d8f56a887153c35153af8eea4eba108d1b3202a0f1438c8717047e0842a20c62513562c12a1fc355070d50f62ea943d09de13ac0dd843d00da0cac237846b216207741d68723033150f62ea833100da06d41e6846d06a60eac1c388d1060950ee21d84eb09da0e040dd806ca87322dc459822d060550de26289f4a86b03b41ed5433850e101aa18c493092201b27f2cfe5264a06f4a17c5d300d950aea158702a85b18e47b5942b8e0206342cf806c9eff401453b87df1efd50a64cd88bb179e194aa13c6450c8e2c8aa12c6b520b543d624690f4a84727244e38ccca8373da4a0d941ea8431b24762541f93a2273c39d928ca0e309244154fa9921a41c47d4541d93a6273ca0dc8e725195066024857c85fb0bf4008541793e627d40f7877d09860042a0ac79113f5504e4cf824b09360f7aa08c93b13e945a6a08849b093a45a2a08c99f07be503c33589d513ad503e4cf80f307bd5036241848100d9502e4328c32a813275ca03c48f280b1234036540393a6273c24789d4a80316246c25169933601b44ea9168a7ff12d420153fd85ea11aa9a5c9f513ee0d7c301800e984703946115209a412347202dc05b269507ee02d81faa647016c991533180b64cc299bc05b266d4cf602d933ca65b016c996532180b64c8298ec05b26394ce602d933886a3016c1a8400980b60022944c05b25114a3602d928c93ab016c4ea444580b6111294cc05b2531364e02d8d9285bf016c16f42ef80b60bba03bc05b00ed3c6602d8f188d07016c341508f80b6423a527c05b149d424602d90909e77016c79d471d80b61c7206fc05b01bd442e02d910aa3d7016c8f548f180b623c2008c05b0021003e02d800e8027016c009508380b6420a472c05b11c941de02d907691a7016c4694b0980b62c227b4c05b1ed123de02d88f69df3016c77c4e8180b63a0279fc05b1e7d3d5602d8f549ea3016c7a84e4580b639127a0c05b1e81365e02d8d969ba7016c6e9404980b601226e4c05b1b9101b602d806c9adf016c6b74d9b80b6366a958c47108d6079c95853fb8c5218ac6c553f990d6249c9fbc55110a54fd602d80bd001e004c008803f10a54fce02d872b0e4e01b29f8c99f0c7618f41ee824700754fbe199825ea7db1fac3f68b64a7d7016c94689d127d30cd41ef507580b6)) (q (ReplayFast.packedGroup 6 0x4b2aa8dcbff1ea60a5c7b695071146554cad195a50c06004c5b4951b117211644eb55a7910221bc4a255a5916622dc4cd84670e0d568e1b28d5b010d554e38087051336119c45c4bff9ea62ffc40c9513052e554c0f79161139e4b2aad0c63f2a65554e7a98bff1032544c14b8afb10f653f45b291238c8e448c00754fd83ce0214323870297ff273caa982971ea62ffca9786392b42003ca7e92aaab430a5c7a98bff2b3f14a45b4559d8c7253f43815553852e3d4c5ff952f0c72023c1b2835d06ae45dc6ad859f010e15d42b185730cee540c07580b701d23dac6fa806d09861e5ca67888704ba554c19c4bff9eda541c8bb8bff2ab21c048b08603169601ac9e14bff9eda2ffc00987070a76266c03593cca2ef0d948bb93c2ab3714d40365599832a2da2acbcfff213955ce5eb95730e01565600785fb1147191c4515593a86240c61d190309f8354d47e0559193d2563e5bf8fef2b1b34f46628d3523da324aac5ccdd1a7e33c46a28c95195e34dc6818cc7071a54faac4ccef134e32b2ac2d5852b0f550464e55859ffa413466a94e91962334c63f91b119ad55066548c99192e329c64d8c7b2a823292ac1c6a50d3a1b046215581aa523522abfc9431855544666c8d492a223242abdd57b19b555f666d8d4b2af7413465647a98f5232baabcd43107bd55de3c392caaacf3364655838d08a13d4ea8b8f52aabf54d4a908cdb19de32b4a9bc9a700e954866a589a91a693d4e14b8f530c7254bca9094ad032a116c23289d72ae61c0425b84bb2abe559ca9b913eaaeb24344f755739e2a14240445571a8ea1a82ab7c39d07b94dde9bb8c98aadb352c4d58d00aad734f46628cad1a0234d463b890d162255a680389eeaacf1dc496555639a562694656555f8f024b2aa99c7810026003c8ac54fdaa0653f2a90cf53295a079ca81863929f93d4e4e78f52a99b456489f4f53aabe54847b695070ac60a5c250851b10ae558ca048d472a7a3d4c3a59567299a004c28687810ee2180c84d95352a662f0e4388bc2a99b110428d853b00d621bc443825b2999559eab18d471ea63db4a83851b10ae559c00987810ee25552ab3c86f0ff22ad43238b68aacb11944d04f539eda2f5c7a98700aac73db4a83955b259555861378d7eaabf54847b682972a721c1c0ca8465010e54de28689a0aa430a5ca9089cf2a6d555e1ce8f2eaa6f3db4a83851b10ae555c26a953717fe5564380955d8f021dc46a388812aa954de2b98f6d0e0e1c144cf86450c7e191c01d913f007a15d4a9b8406aaaf3db4aad8bff2aad556e3c387012ab319143238088aaaf13849654bff8026003c5ff853aaaab34ac69e87d729b5554e26d87d0aaa34bbc4eb5521939e5482aa7c9a31a515536aa689c513823352aa6ccdd139234faaa3d5471a91550e69989a91a9154860458f6d052e54e438395030aea1c043a585730942146c42b95092a7a5514aa184bd1a8e21bc44395312a4254d43e8876f09b608140cb8017018a14ec03592eb2a97336c6958d3d19de350c6628c931a0232b41c995498c4a3c32a81c0b92a05551e4d58cfeaa87551426887831a8e21bc4439542aa8b336c4e48d3caa87542466d8d3d19de34d46a18cc519263404aa0c3932a7f18948d8553d9102351aa9dc0bf1886540c0b655398c8a191c043553789be1f42a9acd4b1a8627f468f5533a9b254246a589e92a472dfc337951faa3e34aa91ec08b011e54b434b87969f8301d466d4297a47a0a5c7e0952f2a4554c6a878cc7136234da91ec2971f8254bc91e8010aa5f07bc0f38f6aaa5b0ff44dd552b934a2042a8ed51d1a5554a64d68cc2a47b48f43fb9512a47b022c7e08639002a52b4a8194fc9f830a5c91e8fc10fda208ca9295290022064c0f787051e2a0c0445a886510ee2512a94c3ab06c2549e17d822eaa4b133426780109f8348f414b80190a3614ec7b685cb0aea158c7e081ef2a4712dc008550da81254346a15521a81253646a5951913d22dfc337951f9016547669e88bf1a85546e4cd89d708b61c1a7e0cedf10ae3f043828701032618fc0088365099a3e8ca6c8d4711021f1ca6d55199912348c6928cbb213a53567ff91eca47b006400a94d51336206429d8f6d00d248f438054d5a9aa545e43d94ceaa2b271466d54e193d2279ca6f890329c1544e1b2835d1169544603d8caaa9ab0a5c2ba80190a763db403494d500d6533c4438ed104c15026a048d4aaa1b5434a87c9a9135a32f2a86c98b1312325469b8d3f2362331aa85c8871a8d542669589a319dd5356a6a950783de079c38254d5802a004409f819706ba1c1c4cf822e852f0a5ca6a8575011a18e400a92ab2a0619da805ccdb1a56402c6565505874e53b4079824b00d9540e0d88196aa031fb41d389a0a9ff352c69e8fa91a6953f62ba8676a9f7215411389a0a9ab53543f68823249a533aa7cc16902d606dc07d54f78fba20daa7ad4d719fd53ce675862519f953c667487dd19cd4f7e9ef8c86a9df39144eb54eda86253ae20c83d8a9d3332c3128cc8a9cf15d42b1869ca9af26bc69954d5852e023c0468019002a14ec7b680690aea065c27084d51c2e533a270c7870e090a5e2708881052d533689694e4a12f535c84b8d02a813270469e4fcf885e4a5a14bd4cd052d3c3e7878d3a852f138444084e110ee13841d580190a36) (ReplayFast.packedGroup 6 0x2fdaaf7c0b700750f7621683dcabdb22cc1af88b8abd757ac4818cc11e8a335aaf5ccd31e8a32f274fcd0119de32b474f8c768323022c4a28190abb71c042d286772b3a576c0458944abd309441ec55e786f613aaaf2cd29134a32aaaf1d4d31a91578627784eb085e4bc2aefc6a1016e4562aecc7f705ee22e20c8c1870322576403655dd8e02575438355db8e06567449e80b92bb3460c042537d9ffa4df2aebc4a7196557560f49502aba73ffc4f74b439c522d0aae8c7810f0a1a8449f8f5724364562ae2cd1d18ea1abc676559199b6129c66255658aea15cc3e3551f99b634d469e8cc5121a35a2a70c23d195944366a38f11939e39c63948f4a9ab70dfc4ba44c98f124b2a22bc71f1e950a5e42b82970ba23c44ae984c90c8a14242868d5b2a3e4434411853110ea218c43e8ab51ce2538403384570026434c3a487712ac954cea99890311fe34baa99cd31121a34e222bc35708ad5386a9886450942365c0369409031a1c943848d4b2a6a1d2cac8510d899214a478884c91ab61914a8f850d0a12574c28d8881110e21bc42b86451ce22ad486995092219443e3b88604a21b352ca6c8f5316825632738c6452ba25592264d5d329c2443414b85d12ba6220478884410a36158c29d86390e524fcc2b9888710de0be488795c5133a1fdc73885a50dee11c499d94e50992131c9654e71916e0d94ad386031ce20222887c4cd099e443a886d5d3221a538640c88232499115e22b89a0a21b0a5c2e895d3110215d478884410a36215c2b1853b0c721c7c339872927e6221c43794e1221a132ca7254e1873e546c1258fb2a21b54d4a0494d908821284ab18f5316fa5394263910d212e53846a55121873e54ca6adc50d0a12191445c95131ab6119c38481ef2241574e14b8f111a8e49ce98f8d96a49f33b4aa7924f1a5234ec9398d40aba313343c38012aacb559438455cf85f222e2ae6d03f1c2a1e047ab551f83de547aae5c9a1075a0eac8ac5223a44633daa99c3ab04b94436264910d0f020044a9955c99a0232b46628b1118ed443e9658787126a443aae3c7832219546e1cf951aab8b544c17c88b5117216944a255c383d63d5a22bc46308ae0ce2ae0c6ef1166180c4a255bfaa2a352aadec3d907c20e8c07b55bb87462d92a9bccdd19e254dc65755b99a9235044fe8d1cab6f1c9403655b58f020042ad8ccef0c4a3402ad7c3a107464562ad5ccc919e2413464d55a587be0f6420e80f6ab4706fc0e083deab270234ad2557799960424631555da862475a788cf112aa7208c40c953da49a54b679f8d46a9db137c3e754db873a53b297bc22f010d48f66568a5b18ed45de1c991b0a01733b467f8cc31956296c63a4f11852e3c4497b81ef0dde45dc8058d5b2243180c009500b9e220a5c97b86ef22ee07bca6d93f322421ca4339871f0de21bb491e85d10aee54f4a96879709aa44fca9a91110c06568c84b88b70192311c19283fd0802564c167900aaa5b1ca40f79576a9b717447a58b4b0032458400952f7a47a3c4414b85630aea15cc97b86390e3e1cac339872927e614a4a6d95af2a6a54b484d95a9110e554c046808b03d6079cad39183010a03241d1900aaaa74fcc31c84d506ca460c6fb955caa5b56ac6a3888710de54b41b295a722421694ad184251fce1c249b88406aa5b443c8c192cb2a2645dc043952d2aa556ae91695aaa2430bdc00887f7224156be44095a8aabb557426a55ab83d6079c04283a90191536e14b8f1125ee1ca42b98563098a130ca6d555daa2645dc043812f2aa7267437b80c8a9b7536c49a92caa9b7443c96552f79eda3d2c00b86452aa548f678882970ba2158c91e81ef0dde1e048bb80131eae37d429d523d8c7e539a788c2971e221c7c336955d2b5e07bcad594db2b5656bc0f782972aba3c44394866d0ce61c7c31c85d10ac61e043508f572b6254d491e8529110e21bca98900b25ee10c4ad9d43107b556c644095aaa8c70d94a3155afaaba0a5c78893f30e5219b4339871f0c7217442b1869d2b5614a4440888710de54d484b900b086250c45f395ad87c2092c5b455ab852e3c44ad4c7291a8d569604784d4aabb0a5c78887292aba07bc3c384c32595557678886392a3e0a5c394872b2a1a55746a3886f13e617f43849029032d568e1d383a901115576a8f8f15001e554e5ff8708aa3f02340f38f150e1154361b289f29e233cec78854db8f2e023c70b84d4a49f2cec7218ced1fb233fa788c2971e963db428d8857249e536c0f78f112aba004a788c74b2a8a542425088571a8e2204443886f1a965364a868d432a3e3c4469a550d897a5432a6dc51b052e3db42b185731e9615d4927864510ae1a74aa98d47110221bca6c87430c0a536c00981e10f9d554e14b8f4b0ba2158c7b6851b1696493ca84885706ca0d8442a94d91a8e22044438d4b2a3e2ccc6f084bd2b19493e00b8bff0c8a1c240f787870986004a7a9cecb2a3d2ffe0da81e7032d0a5e7a98bff249e206414b9207091a123c22c806d0b8a22e214bcf53249e2064a898bff052e554c0f795950a562da2aa9cbff1ea60a5c57d952f97ae2da2a8dd33b07bd493e5ff951b0c7254bc4eb848d091e116c927806caa5f546ca978bff2aa6568caca82972b3d568e25b8bfeaaa7546ca978bff1ea60a5c57d8bd71ed6021c044845b13ae)))) (q (q (q (ReplayFast.packedGroup 6 0x591e6758cfd19820f1463954bda812143455a909b297958ee1cf847f08625822a5ec52f2a125474286851b10ae26841c494bd1a7a33bc6498d011a56552465654bd9a7253cca5e8d26ac5f425cb2045bd8b7a452c653562790e254ba2ded14b0b7a3232b04c46b06a613aa297c8230a5e1186a06846100d93ed600b86c51f69554666d952100e95016881914ea7fb0e949c052f7910246427d6d2f31f5946460a885090c8a005c8c88d470e0e4884aa84b3599662cd4632519182a2149c8c85271993608f464046fb9a7634a46a088bf0df546460a885090c8a1c1c0c68d47280a275a85ec10926c1368699d846a90331184890846a8df734ec6948d412322452a2e2c48108c30bc4b04422d8c8a488493895ed00250546a6786fb03221104b1782970a3642f411692f717ae1c0438195730b8a368478a84611b721234199808f10323db42ba88870cee4ff497d822902a1206640c887d27f94bde4e78191045a1bec85e914d0e0e117ca67962f25ee36e4a8f84410a3615d44438e1729c905460a894e4aa5f5024a6c8d4b2a66548ca9089e4aa2f32fc67d83c518e153fea0494fea7fb2ad4a6e422da17a1bec0c8829713ae08b4ab985c507564ff2116d2f7075611ac11689a0a5ef4534b2450bda99e1bec0c882972a5e42f45eb87010e0650acb1d8da103260ccc97b962713f54bde44085a503222da43fb951725ed42f64e78297032242f4b25952f2c8e0a5c0c890bd2c920a5c0c890bd299e1bec2fd908910de11744d0564b9102533aa97c191052e3e1c4eb964b2a5d591eb238b68ac970a5c0c88f872c921bf423683ad16d159264518b68a17b3b7c37e9610a113267437e90889f0f0eac85e445d875a11740438f86ac230eacb0856478f120eb40ca88912b2959163fb8b68ac87189480d5641aa662792b1fc92d1ab5171638087030b8a0634036563d832611cab1dc6fb032250acb1cc48d13ad58c61d689a0a03b3f5c47f901caba317fc3018854aa4f1fcc9af55178fe6549c1458010a84f2684887c3ab2c311bee0c884412c5e0a5c28d899b133e18e432394cf10de545c7b688870df63b7caf68b55007a00ec58f802f15ee022404294271636102c88746fb939e1beaab2c38b19822ecc63e510f86324c3237dc63f0c72533cb1895171102146c42b95552c62191ca8b8639299e21bc4408b690e86158c7b68573133e064414b95d1221e4b2c17d84730df65592b18d4cf0c72545c44388810a7601ac437962f052e273c1308647133e266cb188b68ac6f351464a8cc72c6b0e2c8d8563193ee27d43c3916712815386a708c92ac470e2c7865619810e0224042957eac230c0423955db8df611caae8c1930eea1c12a93d5270021443676f80891e2322ccaf689448323588c788910d10de0642ad6c9ad198948f6b08812a832344344408190a28b129c65c4be7811e4512179c6392bba19da0c8c191247a18e4b1190df221a0a5c2ba8563110e0bccab18fc1212e54c4a7384252ba10bce91e8533221a221cb11843128622f9c17986732b5a4fca179d23d0aea18e433b962b247a14cc2ba86390cee03cc03680eb0ac6064486f95db05e64504aef42f3a27e451c8c14191a21a21bc0c84201851e100a0c8d10d1102443491e86c51466588c22b863921be0a5c42b8573110e14cc0c896191d6a080484b95650fa21d2c3b88205040e4b2c03680f506f2005414a8d4b2a2a58c49be82f306ce23ec6568d351a56324c66295910faa08f420789ef20562df20c8d10d247a1b1451980eb0c72588c22b853321be58ac0c896032282021c965523dac46437c88695091102221c437962f247a58cea908fc0a47b58bc886962310de15d42b98f4b2a12437cb0c90970fa2081c70b8d4b19de3314ac8923d1a0158c6ac8956aaa3332ec2539518ac5f44342ba8ed0ac5b31ec8088c96ac5718e4aee94ad1e2a58a60469502a01f57b4938900eaa3f20644d054bbaa6a547c6a550dfa21a52ec43790dea977443484889cf13a23d2c6cb83331032493286fc297221a4adc42b94bb0c72588c2ba8563110e571c4dd8df7081a10c421289f726fa1d2c6958d1f1a6a324c6808cad198a31dc3ea823d04de1ab486f902b0d09589e45689a0aadf0e7420f956f1342088c5f154bb852e443495b96230a7601a403585751102221c76889f713ea52ec3c492c309d613bc21e8208ac4b33bc68f8d2b1a6a324c6808cad0faa08f431286a90589588e43d910cac430f7c1ec843701ed41fe4cf8707244241fa886d52d2219587e211916b1e65563608e8f56aa3f56347ff951eac3b0e748f9896482a3100c0a8840aac371b1c9ab560f817a3d5c2045153a2a6583c66a56198c7e1dbca73561799ae4134654561599aa41346535613817e00eab08c1ed03ca1c1232ac65519e158363ba960d0e0957aeaf589e4ac1f3f5c66b560d83ba1f32938c5a524e1582e179960986f20ce297bc2fd25ed581e01d803d001548762d2921cac0b0e7420d83d88323580c3ba81910e05580e2d287710e014bde45a926f25ee2512100c775040158069378408abff1c0c38387871e2957f667c8f7718dd57ee67d8f7718e157e68d88c5cabef258418d8958abeb33fc67686ab18e9440e0d99102abe7267c8b39538a5e706f49794a7b89d613bc21c90b0848329ec12055f18726330a7d1cc2b1f46) (ReplayFast.packedGroup 6 0x59f672284211e4d145e1d38516acf70e9425a9679a81a59827cfc65d0cb6036c7cf567785f2205c1228b64a8b300643fa9458848b091417b8338aadb10e410384f2a7270eb4ab69393001d4e8e1cf93a300d959d64cd86f32b9d59ce94689d2ace318fc0ca83ad2ada3a5c239878505fe003a478c7f7075623c2b37cedf1f0e167ca06566d875a55b2b35c9170a8220d2b34c4b7097241d2acfc7f50b4e567a840c00f2101599e2ee8834accb4a344eb566188da11ac0c6966097b71fd45ed566384da2464830555580da0814aaa566185f201b280fc8bd101920e601b80351071400631c86c32001316e42b851b203e054256bc32718b51a062f28b9e896317a401b81d900fa28d456b8ae7096214042a18a7309fe112445045018bd21a042808542acbf12144ec565d97161b2c90c565ba8be1012b2cd65904ae365c90356598666235c3f4824f251a167c9e656578e5a273ab2ad5332ca735a46614fab811a1dd47d5565196a22e02b27c709036a4a626a9c6cb1aa5593608c803aac971f7c41a4d538c72354a2efc5df0bd22d747f78a68ac931a942b6869ea0bf191c82f562f998a56446d35627903e0542b12d40d28d95876a158705133e22ac238561789020cac235546d874a51b2acad59517ad57fe3c38db4ab6f11942d08708902f0eb440b4c4f989e095c6cb55a98b4e146445986011e2156967f7852eab3f152c28c55998c8a1c0c380818d0b3601b2ab6c19517ae49fc236870927e64dcc0e085c70e9155569b985789ac7358c04445798f9a15e43e554a5885e5292aa9c6450c8e0212a9fc99f08e554be1e68748a66b0e9499a52a392464a8a86bd51321ad4dce39095b6a5ef169449088b2a0031c7c33a4f538b42004a6d0c06b26e51c96800847106ba0c12297cd3314d234ea194c43117c50a5e0a8886f25ed0646322801303261c220a8cf3b02a217440c895530a76191419482970a5e4adc9b1452f8a5e06440a885d12aa614ec32280170aea15cc7b6832926c61c24392819703ba1f3a297c19102a21744aa98d47110e220429d86450ae62d2c7b6856306520a5c9b187090e4a064c03695cf0e861814009963b0a5d1f1694695a48f73320c67c8cfb196a09bca7b472b9a6626c4661466d99c6321c68c953f1971117699d839f2c4108b63e284ee835f32041378cb283230ca40c8829713ed06460d78529032106be116832902a217443958563284a1c7c33686ef0e524fcc33982970a36215c22e9563035e5364a048d4b1ea62df4a71962e835f4fcc0d782f91af11cae43d822c8cdb2204116445daa360e7c1938da0835f1ca49f981af133a1fdcacc927e835f573c17c86f70b4a06bc93f845d08dd115e01f803b0d450ca697b886f02a2174497b866d11020a5c19492b7110e3cec3a4806703760704a5d432982a2174497b866d1102115c14b86ef2b522d2c29d888706511bbe79d95348653006437787b90e4a1dc43de94bd00da3c443a183288cdb054438f93f30e564bdc37885d1052e37dc8b585290322437ca06832509dd115e97b81510dde1d2c2e8851b10ae555422b87830f0219b443d886f16963c4479d95092a5d1bb66758ca9134e585a336c4570f061dbc0a886f10dda0a5c33693f30a52064493f81af075a533286fd40d08dd115e79d84570f121e1c14b92f7256e55540a886ef0ba21c2c28d885721be1d2403381bf038256a45a595090a76221c43780132bda34aca6c951d10162cec72196251e9e10dc6778d01298e3f6286fc45702a24fcc14b86f12ada14a486f556da4fe06bc1d6959e88af3cec22b55239fe6326c4d18ca288af555497b81510ba256a422b8be72a4614ec5a5886f2b82589aaafcd4b1926336c656956d00f5548e22b815127e614a40a886f1052e557a22bd5a92aaa4bdc0a886ef0e96146c42b84570e3e1434a5e95092bda21bc6a594d92812548cb1755a990f64bdaaafc191035e49fc1d6913e86530de470b84ef052a0ca41b3555591024bde79d8d46a57f0d7c1ad8854a47b391427792bf09d546467a08d469b7f12346df514f873a56927dad54f19d908b6ad48150835f0eac17a847282a3054400b86450a12143411681af0e01208e215923c845b275c38392211342117c97741afa5ee0544284850d045a46443228017052e3ed441195ff0f12453c9778067035e221ca5dc4ef280b4b0c4fa48239f6a4bdc3a581510a1214341169191052e146c42b9555011e022c29494052a6a1e5c411950910de54ba411c8571046218c43e955f2976107cb0e555f90c621f4aaf54058a12191400b8573280a1c1aaa5d5452a95563e21883d8a80b453ca0281af136a1f42aaac51b10ae52f4294958f2aa9589e42b851b2aab14acaaa558f8f021e14009551f8c06250aa5ec7710eea004a7dad2f702a214248c88645052e1c1c910818d1f6a52f4a8f9534a97b054428486450e0e06349109191052e52f4a8fc787002658ec443852f8a5e006412e958ea97b3ed40a885090c8a1c1c0c6922125ee1d2c286822d2322146c42b94bd2a3e14bca8496270a5e14344d091212b1f149c230551f8e96191400986030f02221c28d88572b1e0e94a8f9554ab1f143428380191786352ca0488572b1e58baa5ec52902a13ed60a885090c8a1c1c0c6922125ee14341169191052e4adc3b8876f0026221cb1d8fb52979)) (q (ReplayFast.packedGroup 6 0x2c047148de114ea279c29790a1071e0e44016418b9a7622fc4e08d3312061f546088bc90e46400467689d91c8a121430c85d719b2161c1c6919b169e2d445a6866f14ee1eb45c08b5b1bba18ac6be89e513ce256411b8a051f8502d669991911a82240c3ea818318ea44146558c5118222f246a3954310ae39bc68e9279117a35bc46f819f0e5e016c05a8ced031633644e2857729a633fc8d089e50c6218bc5bf8b810cde2d7c6ee8a591ae515de31c89030d66496433b857724324e8c85d8f6a831718e4397942d031a354cb4c87070756169c0d040b5833e22f448187d518a2304405a8cd9138a3a5c314862b10162ccc71489e50e962bec311818a90171f54405418b98a230445e4874b0eb61d7438087030b4a061c0c5907516ca0cec1058d5e9d2f0e344e291a1238229d45ad8b0112b21e7470c40b58d5e03640cf88bd0faa31446088bc90db20634b0e946d0e96330c74b8cff0c4a38fc7bb80b5161d3a5e31f8e970e0e59a495256779ade1cbcb3acd9b13a549e66a39279299f1ca44e7480b9bba2fec4055279a99e060c63a8e6f1a3a33b435782971a6646446a089030faa44146558d472a5a2224aa1872d1b2e1cbc93c96751c8a0e0407e8cd9048a5aac1c689c50e16314460888570c7e567cb3b8b65198602942088d6916fe2df4556836b00be03545fd5279830631d47378d1d19da1abc14b8d332322350448187d5220a32ac6a3952d1112550c385872d1b2e1cbc07e8e45070259d41228cd924f2330cb3b96aba9a633fcb54c625234159de31f959f2cee2d9293cc38d01b210446b48b7f166e2ab493c56778c7e0ea409296490de20322737c3511a8d309e56d8fc295fb1b0c5199001243252b20c1cd472a5a4644444954310ae011c21c82ad1a66350448181831a76270445f8afd0e96578c31f86bf23fe4e8c661909d1ad2128466c848517461c042c3936523362d3c3378fef184d2e8e6cb838109d52bf645f89c12c823ea480e8b7f04c60da43378afd059d060e69991911a82240c3ea9105195631446088bc92a5a22246a382ad1a3a550c42b86d91746534c67f8e6f117a23746b7819f0e5e080cb3b86a70d9633b43128e21234214fc2a08cd9031a4cbcb1280cb198638fc05a8b0f16823e3c6d990a0816b14841c587d50c4a46847658ddd047e2fec507810d016a29941a481831d660744b53cb7f13d959de6a39105195634cc3ea8ba31cde35bc101872f11be016c45e8cff2a5a464444482ad29a635044818439008e550c42b93a302da05ac4f280cb01de06c44c789c519da353c7108cd91c7e14f4b0e851b0afa17d40f687969cdf33fca9691911112351c15694d31a66350448180472a86215c14b8e6f0d9633b431291a119b2273cb3ac4851b2e0e04b3a96770fea56a2737cd332a8639bc4e751a1938a47048d04e6f99fe534c6a089031a3a1c2c394872d1b2e33b46a786251c4214f42be860726ca188473785f7165222dc8e082f919b12e8ea9691911112351c1568439008e18fc35f8ba32a5a464435f863f1a6622246a382ad0872011c88282972d525a9c4eb56a98c7e567c35f8d41120610e402387290e5a365c7228381048a59dc5b28cd9023605a40b590cf03fe3a5c00786211be215f4661853d1ad23ffc5ba4ba391ba35bc397820302da05ac07781b11d2e2e8ab53c4851c8a12642cf87072bba4dc40b44ba38c421c1c3818f6d17455a960ca8088a38327148e042ad8872011c39182070da23cc42bc82ad0ee21dd49ac94b71ead4e8e42b93a2ab5f27446a353a396fe2e043378fef16be4e8a9dcc0ef14654e8e4ac8607184f215c3ea890318b6309a882cd472a5a464444488571a6635043ea89032772125421695951f7e275c8828d3b21262704b538a112c0a0f6466c8cc320fe5aa46b45105885a1254ad7849513ae22f42168231048e20345998e29220a1914323919ea20b12544eb88df1ade23749d191052aae594eb298cd8acab274c6a353b99a6646446a089031a8e54b444488570866011c24a93b92d4a3efc4eb8d3b21262704b5392132c0a0f6466c907f2caa5aa62c38b7d169a466ab53cd3b138222f469987d52a8608c4128880d00da2ccc2e48e292c821d2caf1863f0e015a9621684950e5a365c12883812d0e536c1ec83a1053256f61b084eaab5f0f644cf849507b20f841d093a3892a275c46e8d6f11be441407395dd0b4e467a882c18d220a4e8aacac42d092a1ca46cb872f04a256f2a4fc63f073a47fc7e591f30f021e1409f53b9a7724c6a6a9c3ad032a205c236835d05f212e49f9959482a318e4b4e80f11aa605449f94b218d7e524c59085292b5d2c86a49969d293e3f3a38dc05916421c6ab51c1b703720f6ab50c6b90c7e1f1c2b4869ca16b42d4ad7569f8e4218643e3569d8d964d5a0a8d3d702a15a6e1d58470ad33063438385fb2d313bde0f78ef6ad3359a42365697871627043ea823d081e47b41b58b40ad2b0d742365693871a29d27eac7011faa1c12b48ce3d204d2c263948f691f26273c77c8b09036652b45c554198f7e081ca0c568f9b962ccab46c62519652d9e0098b66ad17503425b84ee86d73b2c75e836b15995a2600a80f6ad0f10b412882cead0b3fd4b1856838c7219d285fc9c1217d59f625084a72cfa330ab40cccb071a3272b3fcccf071a3282280cae90a01) (ReplayFast.packedGroup 6 0x53746f58f3716195376ab191839a5633bc6a58c771a023dac3ea95150c4a1eda5f9d5632a623f049be95d923061694ad3808b2c1632b409484751bd633bc63b80271a010bde4cf864517e62da4af982f729b95b0644484251d472224751963392ca558c51e96328f271fb43c9496592ca2224b5cc6c91da1449e01f8089224d5acea9988fd1a7d575e3648e78ab2f18e438f86c50ce92596444887b12c94dae6f78e9d04c61284acb8d7e92cb22244438d2b0faa28f46a196b32d82352c4818cdb2a4218fc444950910ae324cb5c86bd2c92547434e80ff0a7a4dac5a08b491d962afc406823112ca575c6624965883e2592b60c63f11125afe35e96492d7b4dbc34e56bbabde2f8ab5cc63f11121af434e854b216a59248a095ef06515aceb5988892d6f1b3c76856b3aa1228f4444885719b6350c6958cef1a0218944438c932d6e5accaa28d3d1e6645dc66256b79a5628f4444885719265accb5ac9f713e624d493c56b39a0226bc3ea8d1f1a8654d46a594e32a2a240c4f28b7f1d663fbc04e90a1202203fc1318def19892bf60078afcad632a5c54a56af843a00f2aebc26f271d55be20f9141073a55bc4d093450fea57ba4b2c51d12c94a9600b8128a323575c6644a3d91022226952888882eb0e4c3ea862514e6266493a8d8d0a42147c41a88371556150413a8db302ea3572444cd472d5e28f48c88f3f11115abe31c8729211d28f66a3802d10ae1b64442887f2c9e5aaca6c8fb5147a53d45e48c1118a233646998d3b19da33fc6948d411a3a272431288bf1e66330c1c98a73159a0aa493a8d8d16a22c3c2a0853f0a4235fc8a882751b662e7c3468af50eb20f0ab55c9f32d5627dab2bc8eb2cad14be9fd852ead5b103c65556aba7924b4a764c7011d921c22b4cc38d134e0aa2b49cfef10754a960d38d468de7365c37988df2bb101de06d807697e7266c37992a517e559b626184c520e94736a7a91cd19fd0936476824d105959762fe85aa9d533aa44eb565399f6491c638564f8e4627cc9fd96530c8e3efc4fb92ef2c9e4b4ab29c723211d593e2fe8704ac3b023400b85a1032e1c220d9c1b300d956ce45289ceab4b5974b41559d997232cc64b8e1918c1530665187d5194951661289604a85b18042fe851901114fee046808b12814f2630093c8a747169c57d964f28b145463ee9150a73707840f5816aa63b10b412383e0a5ef10b4ad952a58b3e530293cc4c3098a4b2a8d7c38109d12e2eace8b8aa20b1a9c9cd95f4a177336c6778d01198a18941c98a749f8701a42ea8fd49ed733bc6808ffb19592c265848d469d2f24b426189f89cdf133c0428e3f8c8e59b26b9c7e925ed354e2e3870897173daca818b8a984f4c746cb88e9263d2f6e4e4969295fb00440098b1e94f713444fa4a3d8d4e353cae3863f0f06281e9b7869e8df708143e64687887213c22edc4cd11e2021a2bbc78313e514be262878913f112c63228bda8767046c01d402d805a352219fcd8d16be241c830833f12b50ab60e48f8e80ef034c5fd402daa5a34a40168d472a5a464444495431a6635044fe8d1d0e46062c156807719fe1f544818723143632ac4d283511a7622fc4e08c7518a2304442b86d919da0364afa86251c7e14841a58cd9071a470453b82a9161e2d045a785411aaa42848cd8dcf173e0d14503434b8e4637020c5cdc101bd00b6a968d291a8e54b40168fb5134a051c65541838766163a0a3c7290c72274c4e7848b251a174c2e480b5abba2e2a016d52d1a52351ca96919111120a6caa18857220a060c6998d41195631d448180b51a76270445f818b028e00b41a58ced0c7215dca6986fb217e146c5be8b8b169a48648cd85870e0d00b668e8d3b117e2704699890318222f2414d870b0e52365c676830d01b21abc6a9875b0eae00b4314862b09622dfc3378fef1bba14bc11b8579a35e150a258cd9706560cc44e689e709422e8c53d842108de594a0a3c0b5030644146a3872315fa46446a080b51a7622fc4e08d3312064414655952d11120a6caa188570db233b40a386fb1f5242fc80e852116fe2df45c0833f0cde2d345af8c0f233625641b985db173e0ece5798aa6828f351c0c18c75220a32ac67680d90e4646446a080b51a7622fc4e08d3312061f54608954310ae1b643a585df0af207cc2588cff2bea189471f8521028e2d3c5ae8b7f2336373c4ad895913ce2e7c19e8c26828f34ec4e08d330faa19bc52b8fef14ee377429783b30d0e051a258c7230c7e423a0c5d1911a8202d40c18c75220a32ac6a3952d1112550c42b82970316347425889ce8697347445f89c118a230445e4834b1f5242fc80e8b7f067e19bc59b8c0f23a60dcc51e8aa28697347445f89c1120631446088bc90e96578c31f87010b0e466c5a78b51169a19bc59b8fef17022d6c6ee8c0f2142279c4ac8237069628f47e144b19a7634cc6088bc905361c2c394872d1b2e33b4722830d070203643578d530eae12c26a9c8bf13823ea485f901d16fe0cfc1b9866f166e2a848e98ed31c3112c669d88bf138234cc48187d518a22f243ad875d005a354c4068b331b5a38a46f08dcb13ce14bc85093fb069612c26a9c6291a762704699890318222f2411882370672282c16d8ae51b9e150cad28b4e805b34ec45f89c11a66240c3ea8c5118222f2471f865f0a3e))) (q (q (ReplayFast.packedGroup 6 0x16fc79f80c11e1616fc5c5870b147a4ce42df80c11c923834aa85371a6e233aaaa8ce712a4654c4aa6958b2aa256144fe8cd69c93365c79d8331066a1cb4722843b174639241685551aa4654c4aa6958b1ce2561c03a89fd19d633f46398cc129be46ca738d5232a6256ac68b4bff949e23844e78d97136e0cbc19989790ae2400a51ec5bf034e16fc0609339137227dc4f992d327f63cfc79d843b087a3d4426b85f70bfa3f0c02489d30afe28f45ff8e710c8a1c2299ccf410b7d4b561de8bdb155144d652f8180a18b431466f51239a965484abd45bf818238342df50518e3609547d3c2d905aa0dec14c47cd8c623e9a38dc24f267116fe0608e050182387cac487cd01821b64a62937d20a21e6c85d8cdb1a6a2f3462a8cef1a0232b46628c770c4a1aac2088109226a352cac891c522462adc23b84791c663fec74f85bf0e3544d696a956b1a85448e06c8411226941469be94c52b121f343fd8cdb1a6a2f3460a8c5519de347c6808cad198a189435490511a8655aca9a8d4b29c60a54aa88ea31e36406ca8a959108761f845bf91b51a7a4014759870b162202743448c7701fe043c08692670daa011c863833b29f207fc891556bad6a44bcaa28d3d2362324a828cd0119de347c3548cc5195a56243e680c125aa352ca7195152b2255ac3f488cf104e3c2c28d8c771d3e4144588556bab225314785956aa7231b549c85633ac663352b24d2e7070a59162b88978ac671d5c80d562dabda311c45c560b8fd241e28e4c43f24a11f363e680c121e142ee36991c8911314f4303857a8f9b542406088892c163ccc4fb89f3094223ec66d8d3519de34acb5a8d43198a1f5442c89b9136e1b54aa296ab13620e4c2068431087631dc85d87cd29c22aa480a561d8daa31bab05c88925ab27dcaff9278a0af10c421d84252a623f02751cd4b1a02538cb5449b5873a191c32292d52d5e415a444c0c111123a8c21d84252a6234d468f8e0d1369576605c81b101ed36061c489971b020f6aad5cd1519c634846508c871a3232e442d96969bd717546f54ea3818226e26f5c5cd12f126d6a848cef1a963404ac8937d179a305462a8d2b1a96331464994e3195a1f54a8a840f268d222670280c191120304848888910f603047648889110e26d251ed02929cd26d651e8deb018222244fb89f31e763d4490a81a7098a4b4c2fe85f71d46365c4e683312a9626d421e80490afa3d2c322961caa9726ec27995498daa0822a73c0170c8e59743844ea393ee273c8498ea2a8c31cb46cb928d066a27426f5c88910f637aa97ec125268940065279657251937ae0608deb1d931c8c4e78fbf0e4648547228dbb0b9e58347ea4e4989e6564c0f0813e9bd737ac31f88890182592435e8ec90d3a143c2fc8f3b034e4bf26f5c889110e37aca988e49018222244409461200234c26f5c889110e37aa8c1cd970e5e1cb42148e4507022e8c27984bf041137ae8c18e49111203046f582c129b937ae31f96490d7a0494764869d0a1e17e401f83a721661fdc6f554dda12e5186a6e8f6b28c24abe6698d37255e345aa6ec94919a2328c6968d151fe627f48265461834e4e1e7b593712a9a4e1c1e38cdd195e325432a8d3f071a3c321e3c9fd078d4e1eb3f8c87194233d4aa48d18878f25241e380752c2a332c63f8ccf1e133c245d95371929233c467189fd2b55460e44488871112460c4408d30a30722245379000a01b1edc32d50019c92030444490971102335c6a28ceb1a4e32a464794f3138a268c3ea838d14ea2ccc81388bd1e753dae4d289a319353a8ea838fd49c9322245c580c09bd716ac034872d26e21c0a5c5cf3b0862485424a8a1b1b2e3b1c456c33527ae22b41ec49659e76286c2ea9337066a365a458c26f277d03060608d34915b02ec07b40c1911221ec0604573881e1054630451d9eae003ca7c43c79932403465740c1911203042b98dd9284a4dbc44480c10ae6376435a863912ca558c51e888729ce0f1c33c8fc1016e54c428e947a8ae72224060863912ca28f442b86c9110e0f1c2b98cdb1a8634ac6498d01195a53843ea89af071a3ccc662840f2d6a40ac69e8b412ac11f36a62937d18f6325cb168da3249515ceab190971f810f1e38f90010ae61f3472481dd1715030644480c1078e2594456937d018228f444494c5110e350c6958cef1926340465686252d6a55147868d3c915b3ccc06043c78c7e5afa060c889110e03041e346ed8d4a518401d43c792ca558c51e88572d8254c47e096a119b634ac6778c931a9634046628cad052a1f54312826f23822d0483043798dda3512060c88901820de439083c7110e259451e88890d9e22b431f93871bd6153c2a585ab1d9122b6a98954a878f0de4160888886f32224443963285ef0d8414c42959a86240c6a5425d9a4e240c69640c19112221c06042239ed631da091c5d511f1030638589652ac628f44448ea3081a26d4b6095311f8210f49b980c105ee097419a822304420f1caec40c1911228f44b2843d2ac654c47e089b5081a00543238295018226848c193871bd6153c2b481231d92003ca7688ad11620de41b35183aa624df46498d4b18ee3dac828962e8183558ca988fc126fa03046f5918285ef0bdc5f9c7f52c890bde51e89650e16558ca988fc126e64df444482f713420ebc5f98331066e) (ReplayFast.packedGroup 6 0x3a8e1c68625134e425c1d894c71d463cfc0d38f3b2a9a22f45668a73161e36b47c780ff228a135472894dd1a4e5b668138c8eadaf3fccb66909717ce5b243a581ef03da078c8a2843d2daa3cec2788331218e0e1ab6ac9a7076254d49b4d0c700e945161c68625134e425ca638ea3034e553453b8acd16fe2c3c9b49193275a5b2c8d089ef13fa45129b4c4251ca236da751d535052a3a8a7f9d6cd212e5b243a58cef19e233ac4818cc9138a338c4fe89e516fe3fbc33783b11e7e069c79d8ff319ca33a445e937110b22034850901d110e10ec9b456cd8f0e1e24b6694c5135e10942608e1716de27d493783590806102427883a902aa44eab66c7890f0e5b349e28ed50762336c977921504115b36b6487870f125b3476a8a8aa5c3130c9704a8b8f121e1c3a583b11516069c90a916b25de2d9c4a089f509825b4c5b752ef9e76069c79f84c313ea0d6427884ef0876391424b932304c21724af990298e0e40a497756d396623adc9864a8ba98e34041c689a70c4a4b2c93c8c7713ea49bc49b95451a7a2b347cd8b0f198a3e3c2128a8aad9b3324b5f838d098627d41ac8cef1e7e3cec90a8ce5117a5b3476a8208ad9b13c4277840d087611d45bd8c80ad933d0466d96331e821d2cb648cef2d9a5b464408e1ead9f3fec63c56cd876256246808d1f071a2f3462a8c151a9631dcac88cc5138a10449a356cb98f23ddc66356c98f0e1e24b6196c4ad8f1304b0756c59e824b2ab61c4c328f95afe00780132d7d431e36a8047110e45cc3cb81ed03c6431ab60cb0f1f1d3ade1e28eb723655afe0088b6cacd723f46744bff90ea2ffab19c8811e150ebe00b8019075d58ae2e78620ab1718bc29f8b04888b1f543ee8d29088a351a7b1c38104a64a6a764c9a71ec51e7e3cf85bf1d92351a705cb5114e51e7e2df8d330f3e2c0e3ea952d1a511e7e2df8d4f1a3a33fc6768625134e336469994f518a22f24ac5962b129227f46a38d491e6658ccb358f3f034e330c5998b01161e2d046a88d3b2d6a382c5818d7f2b0a14fc6d985030f3e1a3277ec61b1df95ad64d380db0e32197aac5cd1d19fe18944d38d3329ea31445e48d472c662ccc580962b129259ac5a08f3f1aa234a4b55958aad673524af1890323415aae4d391a3047e360c71d96a181b6197ab35c38d159a57f64e495fcab1718946088c51161e2df4ac58e0b2cd6357211fc8cb047e3772b35cd7d120e352441b8f3304ea330ab15cd471e8235020bac9a302e928ae3138a2a8357269c0d555a1934e59aa52dc9a714b5460e39191828f8b0e743e242a7935e0a9a97ec01525f9443e1d6910ea7ab1e14ad04fa993823ea24e6c9cd21a54ed643b93b48927124c9ea530193fa4c02a7ec9a92c554ece42e94fca4d3269c9344baf87222eba9d6c9492d413f969918fe4a6a30ea49d6448989124d422bbc92f0aee1fbc94f8eeb13e61e349d95697a95e41dca0e4ea19eaa3a847225513925e27cc3b987ef0efa27d40f793b3827e2154615835d1176544c2e493b2a98726bc1f8810f021a530a190c85b064105d64d981749457008451541ab9d4a06aa156c6a9055908462088210a68f26cc9a34f7f93663dfa8dac9a723692b0e6c48ac281bb271c06e4ea3934e3a8a7cfc9a71f3d402e61f900a90172694405436b934a0daa9bfc43126fd59ae4d89696a6d726a49b5562f935258ba9c9c19527254d563ee935494b726cc52d5129806e44a26c0c9831b01449e01c91268f7353143dc4e9fab123a7ab04c3a11b711a0e3628682854f1504153502d938a40b297ec3a925f950663e09418ab4b1ca4ad2433f90b20cfa5d1d3231745443e4ce910eaa7712dcb044725873e1c92a7dc1e52a7551963f994fa9f5326a47d4543d90be51924e6c9cd28794fae03593eaa7ab019c9ea53018d524c02995c425265549f61cf927c80f70ec403d55878fc2561aabdc9ab2af5598e4d5966aac7712dcb1d5011936240426b1d5591ac558ae42d9662a347268c8d155618ce658aaa7ec9b12ac14f1e0f794fca6f300649e351eb8e1a4de25d7c62b175d478e8f591e294db269c53650b5933e42d29dcc6c72771527e20e949e964318dc59050bf935242fa2edc9370bb55aa63bf8db0ad0f0e04b4356a190625acaacfc6452b3d20ce47488329fcb0cdc7f24c238c7a308ab41c62729013f1e3f98fc6a74318dc9d053a58fce4e92a5bc421296d4f962ea93e4a7571fb49d551c5935a47129a8c39d26a109363f6824cacff1ca4b4146818b6a1a02af9c99b2be5555e20c9556a9731de4a5c53b1811e4ec25cfc5b5173d4be628492f8a6470cdc991563397b657f60d38d3aab57360c7c68d5d2b0e35eaac5cb7d161e1d648768f8f1a92043c7998cc2a53710e494d4a4991ae2922ac3c90704e220daac2c9a71a8234cc6288c111aa234a445f880a9223244413a94f6aaf71d5c85f4d73919e35caab5c8d70fd23c664138a3d8a6a3c622dfc5bf034e28f2aa8c9a72381464ea6394f319fa31cca6f9192a673531c6678ccb29d2335c6318cb119aa1d5c8618fb6a65b57f465e4fd599a6333c66594e92c6539262e488f2936b17e42c140f7883e0e744da89a107b63fd407b4a3d8b7e03047648e1f0b7e28f479f85bf0182423c4dc89cf13a60cdc322863f2672424c4798dbb0ba6173c7ea808d0aba10f421d932c947b)) (q (ReplayFast.packedGroup 6 0x4e1e4d7853f2c950ae650f8f8d008608e415c457990ea15e29b4c71723a94cc63c484cf13ed4b7e1c58cb89c370e2c53b4a4f949e595ca03410b90b21aa43ab87d50c4a388429f85410cde2cdc7598fef047e386cb5596b5069253f49308a291aba042c50452858e3249e60fb87b29e033a9471e8f00a4e73b2c71996aa9f9b0e947e64e6f806e00cc01a9294912349cc4e7446788ce176c96584cf1cdd176e2ed83ad032a2242737c1932c22022c3c48e6f24a7169c0c845db926e0bfc2ed87f50b4e22ea233c78723de169449a8dd12ab2556c3848da10246119c45b52359b42048a767c7f51b0d1326aff84c9204627dc26792ca981716fc3ba8771246a2e2c3b9874b1d9e34d45c592531a023314253839319de542460590970c4a34ac14a87d52705494e5c58d4aa46b10c470b839d28be100c3df92df2c1d3b3e2df87711d9d471e3699358a1f743ec79f8caca1f716fc3b98caf138a3274a919369195a069c3678e5b1c2e5502767c8810d9e187c4df9331250939ce3678ece981727146a54965938a0e4c8e341fb83f6353c2228cab29ea259467f4bad84aa21fc415871b27c214acadd496599b254b45d68cc3073a10644b28d46975b34cc69487d51f6a33b43128d1d182231445e483931a8e3d0450d81a71e7635046a88d971a7622f418689c911fa05d45668759021e5b023cfc57f03e6181c3d845798fd248d20fdc4450f3e2eb469a84451ce610c43cf8bad1326261c3e9898d0b7e1d2c3ea87dd0af22f9c6808cef1a3e352c6958d3d0d5207eca9a9147052a279443d8b7f0e3643ec7599161286202743cb80ff03de078c74e84e9198a302c7bb90c718ed07ee21888cf1ae621d441387970a6a07bca1881fa8af31f745d685bf0f0e1e242bc466d9a3619b49708b669ce71e7c5d68cac8f3f1e7c6528b8b1a691e7e7398b8b19b62e2c3cf92792a6a425c2df874b270e347c6a58d43052a27144f28b7f1d66027407f8e9d1bde12841318ecd24a634aa9c3cb8b0f3e49e4a9a90970b7e1d2c6808cef1a3e2f3462a8d4b1a860a5466286250d5227144f282a716fe3acc7f7809d1eee1a24087810d18ee14fc6c590c7106e217464952799716336cb688b8b1a022e2c2df879f1efa542493c90970e96189468f8d4b198a1aa44e28ffd25df58cc63b5279971633ba3cfcb8b0b7e1d2c3c3878919b61e7c21889b91da233bc68094c510f6542431286a724f11e7e21884c120761e7cb075279a4f24b2c66289f50daa24dc63b95451ff939ce2df874b1932327464d8ca1135e18949b48ca91ce632bc4e2890313fa27945be8cad1e7e069c6519523270e2b34728937c9ce716fc64e93691952326c3a587870f124e648de89f511f632b479f921525de328c104937f1ce54e061c4938126f94da67a08caca6732dfc75983489c9710d472552e7ac1655ba803c3a902553ff61c996b11eed2c0e268947c8f3f0d8c4fa44458db21e7c1e38ced1a66336458184450ee635244e2838d19fe18944d38d33182253d4628874b0db247048e68a7516822df45a78b331a8e3a846948f411a8235444818b752cc627bc29f91e715b63ff41a88d3a9ffb466c500858e96070f1c6998b03078e353c68e8cd919da33fc31289a71a6653d43cf8ffd1a92351c7a08d4113fa5aca7fec38d29ea33fc3a58fb11a8e3cfc7a095fd1aa23504694833b0c4a269c6998c1118a22f2454a8a75160a390c54b8b330a825ad47c796ab1aba043c0858cc32b0a4d0c69d4ff3884e51e21e3c79f078e3ff43b987710e962eb469a8bad132a26343ea92e7212e1b3c7f98e5b1a5621ec70b89bf081a564414a8c9313de401cb1752e7975a352a8e7d13118dd45163ea8d2a9ffb0f1c7fe91451a693ff61e38ffd228a336a7fec3c71ffa451639189cf13a639142e786cf0fa213944dd5117920627ba7fec38d0f3e0f1c3b990970ee21d2c1d8958919de34046a58625138a2b345be86cf1fe60a544f78e172b213fceb19888115171b3c30f92e700924a121e3c79f078e2eb469a8bad19b634044c6898713262a2c4bf87d51fe60ec4a9a807519de1f843ef89950e96431c68f83b12a6a531c5e68c151a960a5463b89e516fe46d459b8eb30e2e3a7c1a485250206473a7f9c74b1e8258cc6808f41298e34ac7ee8d4b18ee3314ac88f771fab3fdc5884ea388760e1488b879703de4382545c7870f122a2c5d6cf3f034e5362545c7dd0af34b2c26189f5126e34f21e3c79f078e345c6738cf919a6269c31285791a6e425c8e08b7d1a6a069c7a08d2f1f6e34c22bcc7870f1230dc26189f524de0d642bc94c5084a385c20484eb09e206e40aa82088af31e1c3c48c37098627d449b8d2f2d8634c467c8ce70c4a334c54585791a6a3cfc6914579871a2724786913119150f1e3cf874b2d925b3484b83c71996340c5d68bf519be33d467e89c5120627f44d389e523422dfc5c0862b0c5219bc7f78b5f1a023cfc79d8cf71e8e22f48508b7512b2474c2ee8578878f5b3484b96c91fe6269c7518cd7199e33744fe83c719b6069c8ef8ffd1fa90f1e66b8ccf19ba269c1d88cdb1e7e069c66893391ca20f1a751cff30c4a269cb66909717ce5b243a583b1071a5b5c75196d51e7e069c79d954d117a29cc6d6914526d25b644fe94dd1a295b6669694dda18e4e1a9b4d09726d1451669390c72db1) (q (ReplayFast.packedGroup 6 0x2f4b0385a10aaa1c24380818d23061d242e685d10baa18142588743070a220c4bc50d186fa42b614182d6a02f14ac8fa50138fda4d7a804d69508e13f860938f569e4345640948e889b870eac9144ba3885229ac5d1842914d6370a448c63f0d3a1a7c448854f1e413f362c185810b9618822b7c6bd0c7e04842158ef11f9a15bc3504fcda93e048421592fd29f13d1e21490ac9e43310c780c70926f61c0a752c4291cc5370e3c087850d2e02f47e64d738c7e1a7c4488c4302522f163848703011a4dea286c5810a1a4aea5d1c7810f0a00449ea4a6b874a131c9a948af997632fc45f8cc0912318fc34e869f0a1e310c38447b786660982336c3371b8517b60908f208a5f59dc44844c9807600f42034397a66a573a07bc1fb01ee0e5c2338d00891306e4104439781ee0e5c7a08d00872f03dc1cb8cf71a0633e466f81fb19fa34047a381a71e762e2c2428dc119f632743968d97066252cc65a95a1190610eca1d913109e612e4978439781ee3cfc68042aba012279a085c7b71c3103de08580f711023812085c0f71e8207ec26480f71e8233bc07b8f411a3e03dcb6882ab1e8207ec2208cad1a562f34a7196330cd903de0fd810b225a11fc21880f7097626e4b1d84eb05920cb207bc10b086207ec1cf847f05562e2c8968d350a5e122425a839701ee11ac8688ad68a5f042c5c59535055633bc84b843103f60e7c23f83db225a34ac6a594e31a86331414a88590a5e434456b8c9308d609bc25093be8a5f1894aec8c771ada2efc2508eb32d4d0e5e218839f08fe0f6c25a8e9d1d9e3e1caf7410b855607ec1cb810b097627dc29789f50f0e49bc4a08a6b06b2119c6778d1f097627dc3a58d35097627d447d9523088217b46a1843d0d5234ac9bf88591e0219b662a8cc5042231da2f6c4bb137613ac27884832a91119e25d84851b821cb415cd43b1399042e15c8397055607ec79d84851b8248546cb83312966042c738843b174613cc25c91310411042e0fd8dc11e76365c19894b3072e0aac0858ce7222633946758ce919e206bc42c89fd0eae3ea2085c1fb1b823cec6cb833129661c2c90a8397055618940858caf1a5a331c1c58467081a10ec21e85db992a4a9c63c44679b823cec6cb8331090a485427584b92a95042e35486251b821c2c84b95230eae042c21d843d139a12842ed89fd29ba119c5bf8eb32659176e6548cc11d6e31ca233c43d08761d5c3548625212e53742338b7f166e3acc7f791fb265644348c9410baa661aa46e0870b090a425ca6c84eb09e6128425c81f30412119c4fe8d311a7227045e28c0d189a32a43ab810b071644c4647840f268d119e3ab8ee329b9042e65d8c97197e33046148be917423edc8988b7f021631f21cbc2ab03f6069c23381a7057354d41558cef1a3e425ca9181fb088234d46568d2b179a352ca718c55182a350c14a8397198a084463b843d0572434464942b982160ae42f64211871618945df8b0f1d7a08421cbcd4b096a1094755939901fe098c04e901721410aae7fc8f3f03f60aac1cb84c9ad8613221cbc2ab1e7e07ec1cb8cef1fba56243129409298a34d465694e31a7a33141c587dd152a2a5c5df92ee872f21d479f87e91ae615e446792a310520e5c5c694790a56503440b92cb16d212e4b37439790ea5922155cf3f19de3cfc69a81fb05560e5c29784bb13ea27dc3c3926f14d644bc79f95890bb6328445792df0cd9176e0fd82ab072e12ec4fb874b1e7e562435485da94d7109480945db8c4a44bc6568d431a7a324c43d86dd1c3e31dc2b98cc502120e2c137913923610aae1cb8f3f03f654d469a82ab2226338c6758ce9190233c442e87571f52098c0d784b527f90aae79f8397212e0aac68f45959fc242fa155d5352812352c35486252b1254cc3ab89e516fe2cdc75982ab06921a2429f86a91d4a1d5c31287fb195a34f480d838f071649a49b48c76872f3cfc0fd83970976176c99891ef25950e5e79f8cef1e7e34d43128f3f2a6a425c0fd83971a3e352ca718295198a1aa42ca89e516fe3acc7bb86dd18ed165679f8d1f03f60e5c66282951a86305462a94e31a962f346569535212e1fa415c8c930b2a267c1d583ad16d2169c5359299031a1c1c38591b3239231da535c5a708d2451c45942b9931a1aa4312840f04de217489c88371c4204240878b41168e2d246c685411c662cbc1f48b812d6a4c045358a3105720dc47c645959e7e538c6a59535212e07ec43e859525322364241818d2cc211c42508301115627b49db870716fe1c2c0df81bb166e4e4411145958fd220a41248253276e1654a06806d2cc2435c0c684b92596169490e8708872f1fa425a83a5084a3b3c9178eab080600ec865966f09064a62030cb3714ee196c1cb839500c154f647e8d3caa5b0e5c5045461873e122c4e889d32126365ca30832b102e5882a6ec7572a6627b2758c6251d61370e47c81231b85403e32285a7201e56a4af695c126c551e647190a488bb20a441585d308ba019c47a533d886a3fc2886d5fb276631722cac7e911b2167caf68f11201e57042ca8709032a443299dc39f26764cf41ed825701da01b2627c7e911ae313ca9e53358dee11ba6efc503236a377c1c791d482cb02f40098f57261a4cd40b2527fa4fe0c129ccc3a508054da603f8cc4a4d33fec934810326d1) (ReplayFast.packedGroup 6 0x10fc2cb85f91f8e21c4a06935b10a915967a98bd701ee218c84696af219620ac29a940c88bb03dc4cd87f10fe61fbc6c3887110310bee6e08bd701ee0bec4cf86450b8a586422e88ef10de3e8c5c5884b12860d64af9835f239611ac37f847f281a12042b2826108760b5a22ec0f705f619145eb85c52c3237044cf886308ba2e2c36e842b12860d7c235928f88ea39ce6778ddba9c634046628c77078a32b22e2c2fb1b822f5c07b88b11bca191407b9539007e2fdcad38dda85f72f5c07b87010e06064c947957f284e0bec6e095990a1e12047d18e7308d6218c89088ef0b894a3e5eb80f715f650ac2408f87007a00fc5fb80872b4e2142929cda12c3251d428c85c70e920f3495f8304a45338fc31f88b125c6004c0088f20a43b1fc43f98f20a223268455a83ab28ea560a1cbd111072e48d27a9c08f011a19147a98700a437328c1c58cba90470a347e39095080617f4411518597ae24c457d88f1011143ee9b19367007e00e496850af9c7e22c49718013002200fc6ed4fa390a221341b189429ce721c414288509bcb23c449980109bb751cc7d14d8781ee1fbc3f987f113362f5c3809573007e4d949e94d798a9a4de25e1c9431785302e47f8ce8815b02b46904b8b909e0a2c112963d27e910ae4379303051a4254201894308564612545c621207a00fc01c857e90332f5c3809573007e00e49b2857e872f1cb4a038d970e5e35bc17c839688d335bc23445bf90a249bc426445d90c61f9c22e824f2c3112c62a6852b096110fe2fe85f910990fe621b8dda878f1334965412d910e10fc94740f781ee04b43b786bb0b7e0d2c7c28e17243a22421a9cba318ed04b607b812d078e43ec2188b8b1ce6302c66d412d81ee04b4b19888115161dc49359292825b03dc3678e5b025a0e7c896847f086258ec1968e7309e60f6c56b82072bb211c2096c0f706961b3c09684b9096e4b2c3b8861329da26ea096d25301ee04b43ba86cf1cb627343b892cb07f223bca8e8cad136e26ec14b843d26be0124385835307560eb489080f916d24bbc2308205265d0d4e3b8835322aa206c6c34353a83215f430c940d2d160d4c235412d81ee1b3cb4f940d1cb6273471f925307f223bca8e8e17195a26dc4dd9555087a4d7c096870b215e1f1c30992cb05f620621fcc0f70d9e396c4e6925324364da43b892cb05fe35e445e8e8d21e2215c70b8cad19de562422089bb087a01249af870b07f226744cf83ab16d2169c38388bb08be0d642778de50a7a48a4a0c4de5995a331469a8d2b29ca324ca7087d50cb237921fcd6791d9e18642e983f89af33a34b378d7916d14da607b86cf1cb627349298cad1c7e5a7ca0696791f0e2da44dd8afb08d210f438588bd26bf34d46958c932d22088a9a9c48b13a54cd63ee889ca5df18642cd85d6a5bf402440b83ab010d28963ea8e3d14494abe3128bbea54f3a340435253a4d603da90dc77511613a361d68e8ca42b09bc48182aaa3df0cd412f51cb85f654fc38142fb97ae0bec1789599010d43ee87d8c98a38f10ecaf35057887a081c8e3500f836e13ca764ce17096a10943df84f127320d54b074ec38fd20be494c88b89ce35a3465a4dc39a7e58dc6574ba387163b22592d53313cd281e4158335104d22c645881931c7e584404248b18116023492940f781ee18fc1bc87830d7a281cae3456f808e14f47e6437981ee2e8c2df87850f021d2c31f88b10d7a28546e183792a6a4b2c477950920ae398c4de8857052e435c2b792fd097a012490d8b690a9615f49b286210b9a01a476143799b8603dc50a86bd174622c4aa685bf0f0a1d2c31f8f3b171648547c28e171376396c4db88bd201e548c738937d22d654c420688571b2e4c8c9b8833109de12841bc91cb1a6e351464a8caf1a7e331c6969027164a4eca8e5d4d92a6627f44f78ca91a4e323c5be823d06d50de6a91953126e254dc1bc80752c2a40a49578c9918fe56846584dc381ee28545d185bf0f021d2c79f8dc2a0535464668500f93a6125c72490289ae71fac83c48b181ee2e8c2df87850f021d2c0d386bd142a54d46e1950920ae398c6b989bd10ae22c26e1d5350d7a38c436e887b084a10c421d95312b120de469a8d4b00ea012448195152bd631fc6588fcd16fe09bc42e853d2d2522c669a8d4b1926331469582952b2222c26c2c0d9078135ce96584bd127e486c5b48ecf0fea169c807923520fe01a403388f8974703dc6c2874b0d7a370c6b991ef17462854a9a8d8f21af34d46498cc504de435a6c2c0f70d7a370c5d191cb1121312642d95a082c30eb40ca800f019240240de816097832f046048c491b094a8e5dc8c01188236128fdc5d511e93c8601f803b0d49370e07b8d7323de48748fd87850d7a2e8c220863f1b8653347908ecf2b3e1b741cf92298a36539290ec6bd0c7e1a7434f854f0a96370c31f84572bde59c425b9392a3f71e143c09671096e003a6b9d1ef174603dc31f81a71e7e27347c29685097212dc35e8f212b6a35ca8f7ce6501ed460e6568cc5071632b46628c77228f104480a510d8876220c4dc4191811a022c0c9808503220c142e390de974712d45d183a5084a03dc8f993990c7e2ad4114829306aa0d6c23990b109e1435ea9094fe939b27346e04ba381ee10947558127096a24fc9cc83a523e618fc5d18a6b0a2e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc07e87ef0fe61fc44ce812f096a109410084c9032a2f0a097c0f710de03dc07e87ef0fe61fc4096812f0f020dfc34a89b6825f04bc07b80fd0fe604b43cb8be70bfe180c42985eb9d0e0a42097c0f710de03f409687711d921dbc07b87ef0fe61fc44cd90bb06fe26e44db8e05025e058401f445f9b76228a1bfc37f027e14bc429437f86fe4fd4429808706b63a321bfd51f06be4a9a07ec12d01ee03f44348c271c0a0dfc3ba878508be267c70f89b90bd610f4947445f825a0dfc3ba80f701fa21a43c28ea303de064c0458ab508be2474b088bc688bf03dc07e837f011604b43ba8785032607bc4348ea3156a117c7028c270b2e0eac2f584752c6639ca2cbc08b010a0eb45e1445f90d20064148931286ff03dc07e8869025a30ac2df837f0aa61e5a1bfcc2b06fe0044545437f92520dfc7a490e30f825a2a07ec12d08be064c0f785972c22554c07b886f025a117c0f781930b2e58443c2877501ee03f454483ad096244fa07ec12d08be1e1455a909b03de064c2cb961101ee15946b695890eea07b43a5866d010a0eb406485eb2cf2032c0de859f01fa4884863870b1e9617349e9853d19de34043a48eb08cdb165c2d3812d08be03dc0f792210326022c2a688510a321744a0696251d0e4d6a2cbc12d08be07bc07b8597011602344a183ab1815165e07b886f0b2d0c9619283048b2f04b422f80f7011607bc0c98bc3221e02347a9445f825a03dc22f85970c8a191c31f8721227e234c3cb459788be069c09680f70e421efc431866d0b2e234c008459781ee04b422f81a70e421efc431866d2596069c431866d10e2165cae847bf985616fc3cb85590d2a572a390c0f710de1dc41cb85bf1bca1dc459a8a8a88bf03dc437812d01ee30acabf839710aa117c4cf95da88bf03dca9380f7025a30ac1cb957f10aa3a3447885bf007e2fdc287845f09de1efc4db445fa81a1c84383845f134130ae2ff86031099302e4378b8a8dfb21bc1cb466da5c624cc17f88bb0dfa169c33692de97ef1e5ca3a85be978749fc2394b3592660bfc45d8e8d0b4e00fa545c775297a003c21548f186b20d54427485586b60d7c4274823994633dc65d8b1118d91f266058cea8b2f2ad4148455f966a337a272ccf12d9e340a096c12d08bb192407b42fba42e34b20c8c55f0f9104b607b812d184e06444cd87f30fde0bec0ca8bd709ca1c246d0808f0b2e1172272c19510aa2f5a0c8c0f7025a21a40c88f5d104602342724817909625ca3a4ccef03e3347c3548d00832303dc09688690b8a208c493843f109a1c242ab96a4825b03dc0c8808f025a266c3f887f30fde02240ca8bd70e12171c0f88da108bb1d2418281c1102d07c60c8812d133603dc3f987f1011206543848bd70b8e1fbc0479407102e43cc869412d832204b425080f703e2117425a88f110de03dc46994090c7e426ca9a808f011a4234140821d225a154461988fb0bee4f4c28d920d1a96531c4f38b7f166e3a7a469c5a511a523c60f883ab1b7203da469c9311ba111760f883ab1342370437a845c916317f42fc8fc688bb0eac3968d97280e098617a847083e304b40c8955903e22684adb8088832303dc0c8882313361fbc130845d032a21566a9903c904703dc437812d01ee12e41cb46f390de03da2e2c6450c8e10aa1cbc5bf027e3724427419181ee21bc07b81910fce1fbc3f987f108ba1cb47a58a8a832303dc437812d01ee06441d58db9072e14bc42784b9027d14be1b2894288cb2704232446991fe270445f87d708cb226cb28908a872f0eac9e586f30602275c238818d1add06460f881910c8a14bcb0c419183e206444d08ab508ca1c240d396190a1e2f0c1b2836110a907c63239630832310ac32289a1072e1194397870908d2143c7d1412d81ee04b44348c271c7e07c431f921d1e3e549c0c841f1825a309c71f80f710d20bec0f8808d011e13964938c3285f71fc43f98b6883e3309c71f80f710d206441d58f5d0022064c2368e1f137210f427281f08323309c71f80f710d20bec2158645072e36840c8854d0b7d10ae01e803f10a10e5e3808703032616fc287803e85f738fc45890af123a234c6158bf7031a54e4727412d81ee159471f8261025a18fc17d808d0ab61a7435286c11fd604a217dc0f7025a18fca9380f70aca04b471f826105f60e5c31f936324a6444438143978c7e38fc07b9229246a1c0457d88a511e23c8217dc63f0aca38fc4319013222251d438185c51f4504b607b85651c7e098417d812d08560e5c4118dcd10de42326e6c0191e96432c140940d0b9a35862a893d29047098407b95592c324d8c2ab8d608857023c6d08863211a10ac8fd8829104e08742e883052a5d10ae49888f11cfe155c5fb426181ee266c3f887f30fce43ea096c2fb01ee159471f882321d621bc1d580f70aca36848fd8dcd1f462e2c425894306b2459c1af842b08d611d423f8261222604b46ed50eb904603dc2b28e3f2c3221bc7a9c54d1f4537364318829104e3e8c28385d1221e00fca0690ea90470bec07b85650b8a48d443790ae8b8b159443190af11b24a64b3c818d079a267c45587088acb3a1c4e642fb81ee2f5c6e0845d05f646147a994092c32443c2b285c50e02188c4378551211a208c6e696af213644b469e8d879a56350c6628c932c4632b22e2c08f0bfa) (ReplayFast.packedGroup 6 0x3ef60ff86868bf33ef467e41fbacda27da097c0c5025e07ec07b907b0aae17e23c4d5a32c4117e62fc81fb018a04b407b8789025e3ba40098011032e266c37e4197801e3c049ba800f032e16aa2fcc12f13ed07ee6a381a721c607ec09785f9279227ca2fcc12f03f61e2483a85f913ed438e09792b4a18f1f9c430884c8d1f146c32e444b823e112a2fcc63f03d6079c2fc868ea0e3032c8664907920e41c2112c225052142be94d821d0531114e6bd8a091f1a298c17284770302114a821c7f317c507ee062812f20864ad40fd5091864e0c123aac5410ea941c613a9060a08704bc81ec9f71dd259b2811c28729213fd6461837112b51d563aa92489b7f2dbc007801300224f1457e91bd0c4a36fc5b04d63899627da3dfc7bf1ac53ec66a08ab99f7232423c4c12f0f0f130c4fb4783802e152c9e747598eb22ae234ad3652919127e4e487d7160904be3c38789093e4b2c3c48787093e004434a800f007e3ec406280f71fd62bf409693c5017a3a445b089c9025e006cb5f878316de18948cf8e87237a42041c68f0d136650f498690672d8d3fae43187e70b7d3ec624f8fb0907f00cc41f46f191ae2924584882c893f031424f930f01ed127e3c180c5261e07ec3788d46837313ac278940d28620cdc0dc849e8de3130c24286f113a53d4e1c98f529f7b26cc6604fad999e1aa46654f5393662c127a4c62b0c52282c5048ae50a8618243d795f70e2e28a26dfc7d717b5206643988188de3365c3788dbe82b313bc0ac84ea9daf4bc427745f98bf21c22764c92510d6214a751c35b08d50a262688289074e102a51fcc2511323082062ca3f01893a5669590a3192539ce99193e89c9f363471fcd35228a20d2478c87f20e1031647882df0189379643287e7140d17e62fc850f1e01306e9fd8c1a8b3710e4892419780d2166c04281969aa7093c99340c5818a354ca558d469bb71f9c4d04dd583ea45c26e9cc07229231d26a9c0c51aa6351a6e8c5231baa2e7a6a9c729028e273c4e98d53066e23ca6e6c54d0a3136e63f887f3010d368643982d09aa718e429985c92b4a1c1a6a6c4c32665309e2078cc29837079c4fd4c0b84ae35325fbc72911be58e25f9c7df2b152f1e07883e0971710cc9f04b559dae214259ac7f10fe60212584c81f052d2a2e49d89f2947f031458449bd8b92275a478c0c51a8d234e0ff8fbc9147228c2948039007e3f32451c6390cea1c9c89386210a9a15ea40cc28510a5121e1cf951b090e0c9c23847c18a1e44ca3dfc7f101111c8626894108de70e9c6dc46958f0e1e24009466d8fd239d22e2c6cd1835119e944967e81bf18e4394814713a64a2497d867a818b031406f80f58f0e3ba206fc0c5261e037c2ab92ca818b03143c392b50182383a062c0f5018a155c00792e11bfe3fd207ac5570c7203d43c392b50cd903d639080c501be03d4a1085571bee1bcc23384c30d2a27dc4fa80490f060d6440d86c91f9a3eb43df44678022171206fc46701bd17160098941261a1fe44fa912f097617141c98b188e43031416f8bf281eb1c7c3628773256e48e496640c58aae18e44d080c5002a0eac07a80110f0e19b64f985fd26e903d62ab80c50cda18e44d083ab21220e8400a94211bee130c95b89f506b21f0497980f48cdb4b84008878725d9031631c89a10aae19b4062872110321e1c95589f30e4e539a40cc6390aae19b44d080c50e420eb484880bb002e50846fb800f1e02130c3b989f506b21f0670787bf8c721efcb1388ef052d1efe33d867925e2410a390d2e1001e1e1c74a466d8aae18e433687870112168495a93748cdb155c6fb86f30cda0b7c97092ca8de7155c79984c1084a1e0c4fa913b2c0119b6336836d88760db234ac43b0986471c1bd89f709e206e48b5466d8c7226841c494210aae37dc2e280871bee14a43648ed128f517168408013166230dc4a0930d00362d849d989f5136209bc2098b49094228fa2cbc4c1084a36da097c869025d155e3c48db08a0f24cc98a44c9850e10a4a3343c7887e143c2df437fa8922f8a1a5cccb199253a46588bbf18c5059649988ba82c300fc01e80870856214c3f78942825b03f499880fd01ee04b443490232bfe04be49293f4825b03f407b812d09960584097934b1d1905862659095288a27d2097c6f3025a0f8c07e80f7025e1e1c0b2893b010e0a3c3f8884e825b03dc43780fd02c21e1c07b837f025a0d2c007437f8fe60eac008952512762e2a096c0fd02c21e1c07b812d0fce10ac2e285bf20ca004c6e98507109e0a148fa434b899a5042096c0fd02c21e1c3c1874b025a03dc1a58b6f00262d9cb5f93f5085600fc01c892f0a1a4b2c36a94612da62d521a5c93b010e1534899416181fa03dc1a5837f10de05821bfc0f701fa0d2c774800e869713349d3416181ee04bc3f980fd002224e4619412f825a03f407b812f13361fc43f787e7007e00e404488191e9615fc2e68620825f10ac0978397274e004a097c9390aae2132096c0fd01ee1dcc95b8ee906960f1a07ec0f7025a03f43f887f30fde04bc0c981ef0b2d04be07b812f10d2387c07b812f10d203f43f9899b025a0dfc8868e05137226dc264866d0f021a5c0b0466d8f2e2f9c14893f889931fcc3f8944b227e00f46f341578fce266c2a986bd0a1a1a844de815700910dfe07b92d7025f)) (q (ReplayFast.packedGroup 6 0x13a42a682bb10a13d262a88f238c2215fa746c153079621cc21c804729461b547464b919a1a346c95c8cfc879710e40a986d507960f8429dc4951a8d0f2e21c86d502a61afc5c88f231a8e50c47979557074604c40f588d305920f2c29d4b91933a2e42791c6d51a8e091c791803b0d7e054c21c8047092a3cbcaab899f026207ac46982c90796529a791c1530daa10e470d4e8d8a4e00ec70dc3a3172114ee35f824704aa054c0aa86cb0872011ca188dd3070a386c2bf853b002e04c40f584ec9c371afc3688621011a386c09883a325ed386e1ce92f69ba7308c16b84e908020a62611c08f01160dec16b813f09d12f9e21c8047220e160c2c082030b962eb6a18949500d90f2e21c80470796046c2a7854b023e00ec7918f5695170a64047808b15150f2e21c80471cce2eb41d1839d07423e9c09883cb03d607fc2764bad88722e4213fc03b0262091c13f82d497233cbc6a34b61818a5052545c55d002e04c2451c11703fe4332407c7e710ca209a3dfc5f70c061f3a3b9c687104e0d642b8896e8d0f5914413456f8c4e344a22dc9cf063b1cdc946422b8c7e03dc3b78d6683630cd40364197844e267c4ce908d109e24cc45292210021062e06288bb04563d9c9e0808f011650520c1c7e9253220b412b824f279a171c036412f855e273c0de89d480ab0314ac0874b00aa351c69d8d49198635044e088ff13fa34743b787710eea3a84391818b19fe41d46948a1b1f6a33b431287d719560e2c5668f0d161e2df46488bbf13de0dec63a84a1040e1a1a02ac74b018a56040c18d3b1a92330c6a38d4111fe3f5c7508b7f1a3a3fbc0d88ced00aa215c0978d4f0d5e1e143c08c7520ea065c69987dd276632441bd856e825f015442b8ced018a35246a095810e9634ec7eb8b7f1fde3acc7508cc3025e03146a48d410e9634ec7eb8b83165e2e045af8b7f1fde40145568ea11a3a23fc4e08c5118222f244d3838b08b634cc3ee93b3239a32443c2878120ea0cec1bd856f18ea10445d18b97202a11d418e928522e21dcc7d287ae8ee745c43d7895f0e2e289a2b7c6bf008e10e47e682d70a7a098c41e405599da03146a48d412b021d2c69d8fd716fe3fbc7508d1d198601543538d4f0d5e1e0463a8197005a34cc9d98a690ade324202ac0c51a923504ac0874b1a763f5c5bf8fef1d663a846618055025f32ac24a812f1a664ecc6488255085a0f644ce8bac825f330c3a580c52b021f9c432819717ce33fca8f862524922efc29e8c7510a610bc097871b05210156062874b1a92350469d88ff1d423f5c5bf8b7d17022d7c5c18b2f1fde2cdc68e89c118a230445e487fb134e0e2c3d6845b1a661f7480d8a6915563b843128f4900a6015438c91d51f3d116e0628d491a821d2c69d8fd716fe3acc75087e710ca065c5f38cff2a3e432492441b1818a35246a0874b1a763f5c5bf8eb3200a2ab46a3900119560e2c0d886a70d661b2c67f8c7508222e5c7bb8109229218c48359361130214dc5c880cb18a22f241df845b041a499c699455784c6214a0d8c7292cfe4954a5689cf036227520cbc7e710ca03140cb445b8fce219429b882b24ae2e420c1c74b018a560469d8d491986351c6a08d2913823f5c3eb8b7f03061dbc391818b19fe286c7da8ced0c4a386c65541839a7603146a48d4111fe34a44e095810e963f5c5be8b4d1b9e0b6c8cd8b8116be2dfc45f87d7198630445e486d91a3a060c418845b1f6a33b4770855710ae3ee455c87730f0a1e047ac90750b7e0cec40c8db90a5e3a3466c839312ca0b9417587ad141628245518aef06e6257c304860b0b1d1dce6768eb3179233fc6a78625249229dc1ca91628aaf23fc4e08fd716fa2d346e7919b17022d7c5bf866f117e1f5c4ac80f5101a182428f8b9f041e46720c1cd4111fe34a44e08fd716fa2d346e7919b17022d7c5bf8fef117e3544699901d14b2256419f8b7527660c3c1b9860909fe060a22dc6391a5234ec0628d491382350447f95810e963f5c5be8b4d2336161c394922116fe3acc3378cc30db2155c42b8ab90f7e33fc3b98981134a32ac22d969d1eee31d23dfcd4110ae1e047ac86b31c2a57347af9255016e228a3b9c8310c7234ec0628d491382350447f8b4d2336161c39492210c96373c45f87d70e961b645f387972a3e17642ff8dd110a6204c1408231041e1dcc24a90310f7e14a4044477399fe161c31c87290e0e2f2465595a5071614a456680890c62308c8b18dd28aaf192c68e89c111fe3f5c5be8b4d23362e045af8b7f1d6619bc45f8cc312b218246e880f5101e26044d2823119561254b4e903118ea4c2c67f845b1eed062e391818a88b71a9c60393571955065e3c085531f4504be2198bac81eb1f5c45f94d11fad031622d812f0ee627cc06280f701ea2a2ca89812d0aae3d440cb926f133621bc428445b825e116c5b0893522bd2d86097877308b627cc4fb893720ea2d846a350eb86620cdc2774fbf84ae20a25b0c12f0e46457cad9950688b72d8422d95ff1a81116e5b089491a8e03d4097877308b6593a7d5c2db26692d8687590751f56351a0cbc12f0ee6004c008819689c3004c007801116c1116e097877313ee1c8c8af85fd09c2116c7df4fab825e1dcc4fb872303ce541c6dd8faa9e2f2b3478b83eea1d704bc3b9915f06ca27da871d50d1d25) (ReplayFast.packedGroup 6 0xba42274fb99a3e3e9e6a587511a211a464d58690966b1fcc59a8db901124fd25f1c63b13410dfe5f180b706fd3d9e09685129eb32dfc80291c49e6333dc4d18cde9e4733d43128ce29c371d5c7778e072491195632a80c504ff386c13f8cde9e4345e4abb83f49d1b15844db4e1b84fe42a26e9c8691c09053686389271fd50206040814c97cf0b346a5829513c90a0e1419034964307b434e49bd87163312469c9c11386342a130c3ab04c1228eaf4806c877b26941de4849821226cc35692b8902f23247f447c593a6237c83b4791850e380a34cc6cf1cb504de1c58b33167a35c41f48ab326c20ad409b83be8c231c4493c431789ee150a120cddd12b6474c18b829d048116ae9048cec8a27344468f870d19dd13663bb9442899327444e7848d20ed0bde3f28acc85af14cc33e42d58fde21c4264425f99ba332c6588ccf193244046314169887e16aa060c1ed0185027e7b1959a807b011c21c8f5f013e1a9c36586bf0da200f204fc58327361534a29403d808e10e47af802d013e05a405e81ff007a0e04060929a807b011c21c802d013e05a4898825f2536136401e87f1109215fc7a5965484fb17443a0403d805a027c12f929b09b2011c21c8f5f02d202f425c830303d607fc0b184c522620a1c01d827d007a06fc2a68fa32216351a13ed37d187e01b407d801704fa213429e8d4727a23ed46768d2919fe578c66c8d3b0c4a127a13ec84b0afe174c7a594c882d30b5c16a838104bd027e3f3809f02b313141cb409f9ec6056c898966902b100f605e809f0079056e3f38ef3142612fc6e44159a262011c0a987e708723d7c26a81ff03d6058c04280e102ab04646a341538a9a14ac2bf411980da2754852403b808e10e47af8385296a4a6c05e81ff0076030619984f28077011c0168385087252d494d8281007607fc0368fbd09e607ac0de8162813f10e407088a2807701a4035861b04be14d447288170afd00b601686d51a8e054c04f806d018210e4023887329463d7c0b4803b01c6467c2a685270afd027e0608873013d03060a9802d0d9610e402380c1092a04642ba856d02b22eb403680e302b60944b43827d02aa581417b4159892a10e40ac8f2f263a0e8c8cf83d70b8e26f20acc0e304fa467c0ad8495087205641ec899d133e470a1ebc99d133e14620acc2c909e504660608153005a1b2c21c804702320e041bd806d0076038c13e919f02d2149c7f6857f0a2205644d04299898a13b20acc39d079e3e9a01dc495007610e40238f2f219a4c741d181ff02b2467a08cc0c1092a10e402382d70232555cade81168233054c94d825100da091c21c804705ae030424a802d01c6056cb578c23023205620b4c4950b9a173c4eb41598a4e004c2a48f2282330aec08c829882a700ec21c80ed0406433208cc4bf11a5045e21c8047215e0b5a060c02d0daa351a04fc25107024a6a016d1311a8e00ec2cd81ff008e10e40b480e301e20f5c798849504fa467c0608117013e01b4128838125361f14a658873110e374c4cf802d01862f9c3ca41178a961524061c791018a1e5a060c0c10076011c21c816901c603c41eb827d233e166c0ff854900260dec2898511018604fc81c82ce8187011c21c803b02d2038c07883d704fa467c2cd81ff0a92004c1bd849502b103060238439007605a407180f107ae09f48cf84951e621a8c04f806d04a25a1ca659213133a0e04a6d929b10e60a641ad80c1110a0ce4023829906c60d6c04793d12c56030c94d885710fe221c6a78ced2412493a04fc5270b0215f444286112c5617344eb403b82a60464590811b0242047c1eb869904fa00ec2a58641279e054c08b809f110e00b408c8b2107ae1a6408d827d0076152c3208be7092a047c09080471ba63d5c3ca837b2ad9374e04785f5053215f4b43852700d92f9e24a8a1b0d3a27443bc8a8b8baa1d022e5c78b0d390f5e21c80ed029f080c88341319a8234cc6bf8d3a8233011c21c8153013e04c408c839d07ae172c076814f0d32125413e914f2bde0944164806d09d2149ca2f8549223d1a66a85809e8b9704c404f88872aae351a1ebc153087203c49f8867925ee1744b4e4131813e221c0a98439008e0f5c9ac8131029e386a016c0c500590f5e04f8887087207fc0f58d47092a13b21e5c49513ad09fe313862519e509f612383a1092a532a04fc11702a610e4023827d011a047c08e81ff20a2027c13f8019258d09fe13e8153087207fc8838047022e04747d381eb07ae13b213ec1530872011c13e8be71c5e0f2c7ab854f0a92386c13f43cb82a62f9c08b8439008e0dec94d82d7048e0a0c545811b0a961a6434d8f2084fb045c0a98439008e03c407180ed029e09f4af783cb0b0215242a58f5702620dec856427d8032091c38d827d002209fc2a792ba879757bc293943100da0e046e9411782a610e4023887329463d7c08b8f570aa22f9c2c1858101e2038caf785f70a5614347798ee70261045e4398439008e528c0a9811703d607fc04291070a9a03b42c185810b960556a1891af00d9054e36a8153011a14ec7ac4153808e10e41e588731ebe054c0aa8f570aa23a34a188f6707c20aec428899d25ed3d9ea1884f29d1b0f2c43980471d1a3d227afc28506f60b5a7acc153079621cc21c8047294605541f08c231eae045c0f580852896))) (q (q (ReplayFast.packedGroup 6 0xfc1f7814d1d42030c8f1894113e5018e0098011001e018c58d88711c69018e0098011001e2c7c4d2814d003600fc61b885900c60fbc5b789af001a09bc20787c490e30fbc5b7803f186e26bc0068011001e004c0a6801b1eae02f442b8161237a018c5b2930d110e21ec8408b1f04de103c4d287c5847a2da428e8ecb1d7a409c59c83ba8a3b2a145a082b112a2418222bcd9b0f890586008800f0026115a01fc0130022003c01f8b6302c2147443890811bce220a28ec161007e2d8c0088013001e38148de8de71d0e2c6a0b0c03f16c6004c008800f1eae02f457b403f8022004c007814d13b60582017c9af1b7a20ea006c00d16ce3d5c0098011017a003c017803f1da246f44db851d10e242046f38af796ca2daa28ec9b710f60fbc5b78c37135e3b444db8857237a00440078013029a006c01c8f57163e269434c90810b2e08f49869057081e09bc598813717662da41a884e0807f00bc4db83ef16de2d8c4d5802f0022003c009814d00363b4459189bb237a103421d8425087a42049868b31021200fa03fc9ab20ba1d848f2403f90ae004c008800f1bf221ec61b8b1f04de38b4830402f801a1b3c5b3400d87de1e6c061802f001a30dc4378f331c0a3a1c98691bd1bce4202006c3ef16de00bc062917f0e9a1e6c0a680110026003c01f80391eae02f4418807f1f9a1b543648b3116da1c3470291bd23662dac006859680ff0fbc5b789af106200bc062917f0e9a18b43cd80c30a3a3d5c0098011001e21ec4438b1f0faa01fc36a86c916622db44d192b51632165c4e58ffd261901fe0098011001e21ec418802f07de1e6c061814d16d227cc4a0807f22160b7c7a54ad9847a40aa03fc03f0072449c2be88dd1fc500be008800f0026053400d8b6302c230dc48183ef0f36030c5b1800f0022004c0a6816115b230dc5b789ab0eae006c28e803f007200bc4f2885710b22dfc7e68afd0cde2cdc75986d500fe2bdc5988f77261905864378160805f0fbc5b78b6313561d5c3cd80c310622b644f28b7f0cde2bdc7f7802e95ef0fbc5b7814d0022004c007803f007226044c986250c5a2db458a86c91f9a21ec58f92cb18b659fa56cc0130022003c4e189c1138a2da458a84e1163203dc31c872917ee50aa017c3ef16de4e1c41889ab0eae004400780130a3a2bdc56c8f57017a27941538b7f16fa2cdc759868d005e20dc6d98b6b1bde46f403f8b1f134a47045668b19071212d4205407f9eae02f46f791bd0f3605340088013001e00fc01c887b00fe3f3459886c916da03dcb41917e805f1e6c1f78b6f029a14740088013001e00fc01c8ad9005e3d5c05e87d50fc22bf443d8fcd0daa1b245988b6d1eee49a45b58def2379379e1c583ef16de26cc0098011001e00fc7f58b1f029a006c05e80c51d2245fc270862d22490fbe35e83ee9b7f2cdcb414b65884a2d4e260840887df004c007801122b218fc8bf8b6516da00fc7ab86a307de1de45b3870d0c46053400d8f851da226ec70b89b7166246f4206843b261a5a0c1c58c4521022c04585823d1bc22acc57e8ba310c611d461b93b309c238445b443ef8026003c00891590c7e45fc01f8f570d46188c0a6801b16c61e544e18fdb1c2e26ec8de930d08760e2c4d6908116d23a841a88b1f1e1a13820a6d13b029a220470291bd018a45fcb68930d0022004c007803f007244cca10963316ce2db4598870d0e9a46ca0a6c0bd00260044007803907de0534441d1bd08af467c96543ef9106391a0a6c14d16c60fbc07e917f0022004c0078b6d2da24c3401f8039226658cc5b3879516621c340148b6f0d7a115a343cff726c10536b68930d16c614740088013001e2c64253814d16ca37dc5b78b311622042455e8a9720ba5b1458a43ef9d024b2a0a6c0110026003c5b689a716325b449869081081e0e2c1d88b63135a00fc1f7814d10d22d4c58f89b9047a10f45988de7202a36fc55443ef8022004c0078b6d134e5b449868b63094e4204207838b076226b461b80f704de45fc1f78627156e47043e987d50fba2bf42708875119e26dc4148eb90d0d2d9635a8b64a27728545b74de79eae02f46f351338d9e44ea892c9c71e192d9631b91588a3b4b2c89290750a3a1a0c83a851d002600440078f57007e37d45b78b670d5a37dc598451da0ea1a9c0088013001e00e45b68b6516de1aa43558b67166244cc1fc851ca2670044007801320ea2db45b28b6f0d5644ca89dc881250d2d9683a86a7137644ec83a80130d4e003c00889bb136e115c5b28f57017a52e46f3887b110e30dc58f92cb21023b442128351237a4c34ad084e0a2772d9c3579133887a2cc2892c6a7137641d288fc2af0e660cdc4e751118e6619da5b2c8570d4e0044009800f136e2d92317c62f0fc62b32887c39d27c1440634d81ed0b7d43ee50d8de921262a2a06bc0d70cbd4326146837e9457270c51589e496430e741d08f6528ea2c82863c553203249142fb8fa2a15f1f9c73f8e559caa2142856c255104a3f8602485849487254c521811f28b5284e5098559050e219c3f3908d20464d4421583a7212a4eac7f050a9892a4102852c5d107be568c3398740921f162c487889aa07330e40628c58a06b1d5c3a68cc7018a32da818ccbd198e54c44fe89030ea2270c4f250019c8a2742519c6c514653fb64248c6c9fd3) (ReplayFast.packedGroup 6 0x9746578e63186d097631395311386254412e89ef13fa3dac3ea8aed19820e2c08550a78d5e04cc3138b371d665a0cace8f771cb61af464e49eba226189c096873f01723a1c86985d5090a50ec25084bb096a54c421d8741037613cc1c29081226231cc62f8c6118f2240c4fe838b134e270c3a889eb20362dfc6388a771c221f54636425d938627bc12e8e112a65420668b8d09194a34dc6988751138627f44f48b7f166e5a0c8e742b9a81a0ae283ac46d2c2e06d40364e1d890a370486989cd11ba50ea22dc6c508b619dc70e80e981d2021282bd40d08d9414607b8ce71a1200a43858dc11a6941161c5914697af2bec5eb808483af1aac0eb8f8e97cf2f9c69a4fe39902339467387d510b620327c8c0f71a8d3d5eb5182089de30c04b4d4e35898a130c00948ad8c7a18ec042899b109f14dc47847bb8fe60a2c8b3884e8e631fc42ac869d0eee14be35091010d39116e398944c837320a441382570a7201b205bd5f52b8a06e405b42cb98f223fc63841b9933e190c0dc42c38b9e23ca0dccd47092a286c4e8944f1ce641da05bd5c52bea38d435386a10d3a07b43b787770ef202dc009944b025222b42df921f10d624cc2978419040102de165887300921a9c71a95f50d3a1a840f68017016e0b0c0dc8b2118ea33b43578d1d08b60f2c6a3445b9e961eec2be43dd80260a44ae842cb8d4e38d4afa869d0d4207b400b80b7058606e41d18b21257601241ee82cb057e0f6ca238603288a1e5422d8d4687bb005c71a95f50d4e1a7435081ed16424aec02480b707460f7275cd0770fa10b0e590886b125216fc95d885300920b0c15f949896431f9c43285be8373005c00a95f50d4e38d4350869d03da06e40248b2110ca3a4475c85d321713ae605b83a32af13a4619a825a964316fc3f392ba8b7f30ac2df41b9874610b41428b2111de219c0dc4b21abea1a9c71a86a10d3a07b43f7945d1f2122b659088ac9cd71fbc49786531d2138d62a995f497734c145dc4be383da4d6251bc4b908d523e6498893300250b2625c8012850b00b414242bb80da1d041c0956c850b125421688f905090a66427908d12850a167358087057657d424a842d146e4f5c1f091d707b64c74aab839f143602142ea959520ee2eb40dd8a5509e6424c1bd82c9050a0a646a48d411a3a27f471a4a37810e513c50d42bb946e21cc24a8087085a286c2ea944f07c20f6c98e8bad133a51d40dd8851057613ca51bc495085a23e61d18f2f07b2039c19a806d0baa286a456c99f074255c2451c6470c8a02122d6ccb70e1a32e221fc5530d4910ae8be89e4850b1fbc00983c7255906e63f393e08113424c45688f2810f10b404481a10ba617541428087092a0f6412381b90109021e04481a10ba617541429045085a021c14082470fe608bc16888ef114e28dc6a342d190da0e14168428581d618f433d4087850a02160428086850b02240dcc7f117c50686216916f2862228a044c99d07420e8c439842b0a5221cc1d183a1133a10ac4cf88f9011221cc0d0904511de0e141d183a1133a10ac4cf842d286237340dc83c6811321cc0d083a307422674215899f085a3a042949045050a23cc19a8088850b267c4ce88f8811323cc1c082d1050a15346e6884d087e250c06285ac810f02240438012837313cc0f081b89c6b352463a8d0f1986336467f87610c5a430c7a241a183420e844cf80eb0fde10ac294854d1b9a229442648f98b9237320d0c7ef10e638d428381a127c623e2723c5d30cf538d64cf863d0c760f74123842a91f310b49eb955d25ee23e448e9306834310b49eb805b21063cbc98e899f07460684716c5290cf537bea0684b909dd379e10386d10b3536f621e8ef098b722f48698d4a986f195468184e51b4a5b2a494c929124e004a5fbc7611a212e2e72284ec96df34ac42f8c9296db10748f94b6b843a0a42329c65311752da6219804710fe09545c5871b20a23d0c1d1852b08552d9e3c6878b002502d69f980b496c700cc01a936117d10d3e4f2834f13d12ce643f8efe96635aa497080130efa4bb2591c4bb13992c7e26489d50e72123c4e94b1b886226fa58cc4d300252c564e987391b252bf6b358cea95ef420c335941293db174c33a4951935221c44f489c3120634323c4c6c92cfd02e624589d301721e2406288838e5203f205cc48b13a2274c2ea84e1073e00544418d9300da49f405c93ea9107019c0df92ea8f13122c4e889d30baa13841cf92b10656420c0368789037e087c975487193da26144f547c58d6a154c437903f0e4b45cc7e644e1873e122c4e889d31c22275447681b52b46093c3924457886237a424a8ed114363b1c367845709da27dc0dd916a88af131426192f109e60cc41c343ef8ef2438a1c7c49b13a10a864ca838f072228248db8a35123220da0b0c9c70541053646b87e9246502f643387e710a1018e22b84c8807335bc4eb401b8e1a189c6224013801a41d2007c385110a429a006c0130022003c0a6801b001a018c5b189fd16ce1a640088013001e053400d800d00c62d8c4fe8b67210200e41608b6a807300440078013029a006c01f8c3710ba00340318b6316d227f45b3835109c2467c8de83ef16de26bc01c83e323da09bc207905716922cc455f90bc80c7004400780131eae02f40b091bd15ee018c9658871018a)) (q (ReplayFast.packedGroup 6 0x1a3c5858b1710924caa347cabf026a05644d38ff924d63284868887b2b1226e420680c5193e1c34653912f18f6327436e8c5f173a30945f28983130225ec4be868f161e38cc56386e30dca16342c58b2326563264084924707e6128c0be826714091a3e0ac89a71ff249ac6508135018a327c43d8c9d0dba317c424918e826b05644d38ff924d63284868887b194e1b748978049193a317c355958917fe26044bd8caf13fa3edc8528b7f17062cdc7598b2f0d1214f45288c9f0e1a47ac3d98607026a1a3c2bf50d1993a46643ab80c5195d42f608484131eee3fdc8e250a5a6723eda7e6d11322391c963928fcd0d3a1a8c04693d8a08f1af443d90190aa6483c2fb8fcca0271564a4d500fa6521b92516cb7d153e2b1c5a691650dc62bf498c858b14593efe96989f303de030a5ffcbff02b235044d18d2710f62ffc0ac8d41134e38146544bff82b2268c5ff8d292a4622044d18e051a5125b624a8ef911d225b48078f4e9cfb23446f44bff97fe56247be8d4697ff42a40ac89a7195644344708159134e32ac43a926b17fe400c41387ed1cf92ffe29a8159134e32ac5ff88e11eab273c8ee89d09cf3019c3a04e538fda09626f6c7e7208d36865d38ab495a70e841d18084945b360c8f38a2d15a6260c4be847d08a205ec4344afd92fe25f446182e5113921a64c1897d1f1a28b45238a3115a60ba423e844e8ee727444e989d51042568a20ecf55093612744ea861081db03b420e4611a0ee273a20ec41d07b5158685289d6830715fc2c0962b0dae17dc77340e78746039c1ef400989c2235c98d8e11001207040c141af91da3efa0accced035e056467585611ba656222b0cced035e056467588691bda44347028e1f2a461f9c470882710521dcc5b5856110a1157e3be90d084bb41548094159929233b40d78da119d225ec4be815919e223fc12e8cdf0abe218c3088fb719c6381470f95891e7e2c7c670919122b1184667681af0abe218c7858b7f1d6633b40d7855f10c6097466f894902b233c430895891e7e384c70f8ce10d4e32cc862905c8c2333b40d7855f10c638122afcced035e548c1fcc43123550976676922b035d056667681af1b4202243f388630abe0974775815881130314a84952321f60fe42188495143602246f4455f818a338467681af1d0e21bc324920d0c22387c4dc8e0519c61034a9195890abe1f9c13188510ac23d0c8fa8221217906be6768da101ee339c67091451ca645c467181af19e2184435e86d5227e13048b346119da2451a0d7d17119c6339c8a28c811ca633ac42e80f719c2368467489fd0ea23ea40d784250c2238c435e8e792a4518466d08ce71ca62bf46749145190233ac8b88ce313fa21744bd80f719c21d447eb8b8116be3fd47d481af19be3684674897b13fa1d447eb8b7f1fde25fcb31938716fa2d3498c8b83165e3acc5d48c3117e226044be8e1723be1a9c632807f0c22355408195aaa2e35adc9359522a2cf27dc4fa93fb22bf180c0614dc99b921a8a8a3c9b710f6548a729ccef228e394c73c915e9ca7451c729915f9db2548a729d14519ce28548a380f719c2394cb4b913f19c545663b089eea29f2d9c4fb5147a28a03dc6708ce70d9e1b5435e888119c6387c89fcc65227e32028a2d12f1c96548a6d0cda119dd44fe0d78cb30826157e6598c65130625ec66f855f22773fdc4244509873e0e8c9e68509010944ce27684f306ae0e1a6d0cda1223a548c94689d12636364c46f9523224f06fc9de511d8fd2235c70889cf038201b4199924ca22723744e791019b7617440a64da199de23746d087e91bd2548a6d0ccef00d201ac6d0887b023143463bf8012a13f1d44371932908553686a9188dd1bd115ae4bd897f08c90eb61d6808486fb0a1c436909f286607ac954945b0fe60a1c436885327f2004c1be90d11b4215ac8f789728cdb1b2433650e3a5f217f445a492380320054b5788451051248649089230025430e8618ea11a41430e33f864b1e7e344c38686a90e9a21ec36e8e051c3e30de61b8caea17b21947a18de50fce44bc79f89a11c0a37fc915905504b142e65d38ddaa14f07840ef840a92b321cc9a4490590b22414b338958a10354c46968d37198e32546bbc40f0716409c6bb8da69ed70e7c2384da987264a2c8bc4da5916a17f445c4d6b926244725d3c6430c820212263c4c7174d2a463868d12842b35aca1940b38faa147c29080251fde189c4e189a92142240c5ba8a771072279410a8b7d17022b1c5a68b5f14e21b8c6c480b30bc628245488aef0b2222fc80e8dcf1eea375a120c859047e232c120431da6360c7458a40898e6e0222483c9b1120d2efe48192fe95db36a48dc49eba126274239fcca119ea31ac7fd8da5177d097677589f728221e340094133825a1cfc05c870b222610ec24290d30baa50ec25a84bb0266327c6828cb704ba398c8988cf312a346cc6344133825a1cfc05c91131d0e434c2ea84852876128425d84b52a6210ec3a081bb09e60e1484086270266348468d9277194232e4481838b134e25444f78b7f16fa29dc0b087d51a32384468a495188760972099c12d0e7e434c2ea8485287612ec21d813304bb398c8bd4133a22627ac3578133025a1c2c39f80b91d0e434c2ea84852876128425d84b52a6210ec3a081bb09e60e1484090a716fe) (ReplayFast.packedGroup 6 0x36a429e85568a17015464e8cdf19ea319c911810a89cb214c426822905210d2e88681c109c6234447488f70696285479a84e50026030c74b44e59df206ec99184c509dd0d2e27185671c0a387ca9888d1038253644db88e92106015477c81bb1b2e23dc991870b11ce22f435e86d504fe45ec27280490696234c277968b1bde1284009861512ee23ec30093830afe0e245a5850b1e9513966578c951a5a34dcb4884e48ee733741c68cae8acf387c2b345db8bb632ba36bc6d72705159e70289b9081a26dc2718ef9037623a48418d970382234447b93230e16483427786bd0acd1bc63eb810a8acf1a9c37889770ace457442987f3291d1bc613f84a111f62494494917b213612e49be8681186e01544f7938316fe2cdc802959d10461f5cb2946d7931a38249114681a84633544e58d0a8adf15bc67845e5a0a231ba1a5d4d900aa55349be8a77152a2dfc7218a972c665534a63959d06964cb4afd8c370b57129caba4571992e32ec63e823d134a0eea271c9cf13a239144dc84e31bd5070643a88e1038226e427189d08383238443a8979136e273c4e88deb038201b42b883332005158635e886f0aa64904301852e8a1317941768a9315e601f43b3868089a727dc262801288fb0e742028ead03be3d5a215c5d5264641d220ecf3320a60e8e8af89f4830741dc24b939682b3157c79940ed89823cccb5489f50efa0d6400940e7840e1b443e8408980aa19ac4eb405581ce02246a38159134e32ac24a80551f6a03b44758183105a26743b9418381123ed46a380ed11d601a40738159134e32ac24a8055083a2c240c1856081db02246a38159134e32ac24a8055083a3ed4269899d0746481c37880ed0e810e8e0ac8089134e32ac269839f07460e844cf899d1a7611f407380891f6a142440f8d4711da27540ac89a7195612545ff89491b2e06ec0df8d0f2aba10ac6a485ab2cda52ea2d5c08522b650b44f9442b97fe23fc215453b91ae1fa47b886f10ac1134e0ac89a7011232ac02a8d471f6a142426989d48a1302246a38159134e37a465540e78112351c0ac89a7195612544e8815901123ed46a389a71956015424a89d501ce4fb4415852b010a0e84269d5a308fb02240ac89a71956119650d8d46860723fc816427d9caa21320c1c9d5133a20b413e89d681db127403388d7240e3dc4ad183a10a1101560448159134e32ac6a38fb517fe252402a830301da1f9c12a8495261e286c4e8832d16d62754410908d037659b427740ed8112351c0ac89a7195637a40ac89a7011232ac1ce8303083a11946a38fb517fe252447589d5251a03b436b82550092209441087e7030642b42a8962a860702240ac841d08ca351c4d38cab1f6a0954181839d09a611f44ea881d10422094076907900921b5c94844d382b202244d3853b195511f604495ae88cb02246a38055018a3cc47da8159134e32ac127825517fe25245d3846506060e7483c8a8927da207497e812507a20f544eb80c9036a066c3c68c1a8607056404489a719563ed412a8c9117fe34cc42e8303083a015406285ab1a1e351c7988cd91a3a30445e48c51130225fc4be8cc320222d045638b4d092a00244e88d3b117a275457e9319121e22740cf8d8305d23dd43a98d5c88cb02247da8159134e32ac1278ba704aa376c83e83a3010a51d443293788607056404488fb1f6a2ffc5288d3b11fa34cc18189a7195609542328b6b27491196181805501122ffc47d8a511a7623f46998fb508ca134ca054465a0660152181c0891f6a2ffc5288d3b11fa34cc045808f0fce0c0c4328396860702247da8bff11f6294469d88fd1a66015420e808b011e27ec90780c280ab3cc40448fb502b2269c655824f04ae351c5ff8d4900aa23ec48188ff1a6634ec3f388d72cb258b445a8303011e4be4407405597fe02240ac841d1a3a35244fe8f31134e32ac6a38fb5130225ec4be80551a76235c3f496592c5a343c2d58587213d01564458bff0112056420e8d1d1a9227f47988cd9134e32ac7da82571a8e25244bf897b092a11f4215899f073a343c66180551b2e129c38089d70b0e22f4232447d8112056420e8f31134e32ac7da82571a8e12542158d0f1b2e275c40e847d2166534a568c41310d309bc155447d811210740ac89a719563ed412b8d47092a3cc42158d0f1b2e275c47594a52b8a31d44ea819f117a2ffc68e89fd19b230445e48c51130626044bf897b12fa3f5c5bf8b7d17063acc54f8b4d165e2bf444d889d0b0e0ba451687171c76283c568847d1baa479c43484511aaa05bc67f863f0e0d3756044841d2b8a3ed440e898112f6178c34490b319fd28b63d98dd50f5d10ae5ff808902b2107468e89fd19b230445e48c51134e26044bd897d0db21c343a88a2d08553cc60448fb502b2269c65584e11a8d392e42b885d105e09546484a8b9f92113a20ec08902b2269c6558d47083a3ed2528c1590112269c6558d4700123ed24f5c9d31516274209ac49d13d502260ac89a3026a548ca848bff12922c8c0448a511a592c8e24a910b1bd2364c46f912694a304d40ac89a32a4654241fc8d2301722ffc6928e4b1c0a3b4442b86cf0d7a345479889fd214a40a407f936a8d1f4cfc9a18fbb002504d68ec8ff92b1244bc7e68159134e3fe49358ca1193a1b7462f887b026a031464f89b90e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c042403f8c72169c29880b480232f1446d937300220054323845b08b9004646d93730fd20044042864515f6169ca5e845b01ee218c42a81648023236401f80110742093c2189336807f236c9b983ad253223643f4893d030e28cc07b8863032e268437f803f126250a4846401191b64dcc94c87e901f218e407b886305fa1c142d288a520da39fc14586cf043a00447a181fd03210bf63ba87710df200fe01f82fd02c903e646d937325321c1cb0193af114a004c14580f7277203e4519428b85164e9207cc8db26e648ec07c43ad978a04b494c818d11b60eb25e2c8d71a8d0eb631c93f30e0e169c54483ab87560eb259ac013126230ca26cc6b909b12b6625a84851b822744549c5d509da13ac0dd833100d921d633f879b0e9a21d4a6f4a8d8fde2f3c73549df892a0a144e849b5933a101c114934486af0d5c196494381e2286c217941f27ae420a469c7e710ce0a1493d488388be0af47e64875818a3432422c38b0faa103c42d8ad8903b09bc207885b1c0113e637286e3034613e46ba415182a203da3e0cb7d13d11ede3db848d1b36420c4e747b793a61cf46c94797898227d4422893928ee583a327c38b047a193a38ec86f12a60ebc08dc11b28951bf649f86fc8803515425f88510b7e100438e46fda8ea1a6c84a439783de0e5a2fcc5f91a6226bc67e8d41136229bc66045f99a8221bc37e8e1f0bf11bf69158d408de32b745708a8d146235ec02c8dd70ea618d48b2426581fa099236bc63927e619d433b94ad0a6624f22e4cf150be2011c4da4561997240d465a43af8ac23b9a132c0c51a95097e74380f682d32dfc80295c881fb097c0b4872d0e46365c38581c104ca03dc06280fd08be3cfc79d8e4506623a1c3c4842508624df41d787d30de248ac9be805521361724a7486550dae01d2378c05519d6351468d8c73198232a44d6810b245653ca1d7c1690e46097c3968e451b2e3cec1988789084a10340e0826501ee3a1c19a832b1e7e1c2c06280fd00aa117c1d7937d2166268484d86230c8a191c3788571010a08bc13185c91a72335c69387d7152517262b885c900ea58546688c7f1e1a32621d7c1690e46097c3968e451b2e3cec1988789084a099407b872f018a03f44cf83af0f2e43acac986fd1dee079c7804797a2d642c45e292f08f1313cc27581e125e105a612f81688daf27f479185c993fa328468a8c871e1a346212fc265241a03da0b4c1690c8e099407b80c51e763a1c4e9908f009239146dd85d30b9e488480c825e88a333ac4fe8ce284bf3a1c6b086490f2d05a613280f710de070413280f70f1205a406280fd1e7e3cec849907f13421914042862313a639142e790b3092e3a1c50d87b708ea015422f8e1f137226dc3dd909b26fa10343538307045e098c3e08fa3002614f4b06825f00ea15c440e85c908a205bc382874b0dae2c1427187d705f5207602a8875094e277c65d8cb5103a51022b8cd3f195e35146968f0d192911469be845115922ab48028f210ae11f060468c2b1f851e263f887f301091b363538f991c35172665a92231b52332a0b4c9cf0382099407b80c50b9221bc36687c1166a05a2366c5fd128659740458db9078d099606f87892ac2099222fc8d3018a5024aa680df818a220c096846713a61b34a03845f01bd358e67d8c712276594a469c8d31c1234f2469c68111a6315e6e090d30976175415c448fa806420c476931e817f0e942658d6313ea180c9fd894127ce0d7c62b8473091e02fc0cc48d391a634fc4e38d129f6b31ec8d88ca69e6b0e2c6224f319a4233c46898c79161a331a78bc36500253ab63c58db49cab31dc68f8e1919dd38264e38d109bdf32e46438d192c6a346a6e4c935126e004a586c38b0035190e3218ba72d523a4c35d8779282e2c346e44a91952233c26f5cc712bf231ba6eac05519d632046748ce7236232ca6b2c751217d328e6378d091a2e52046524c378502380a5ffcccd1992318cb418c9896af522ca8f4b4b8b165002341c6c50d0626ea584c2df1a7227f468c414b94ae052a579c9a5071a2a52549c4a71b5129468c386e2942b1cdc722411d8026047425f8db6838322040e0498d9a12189c6734975990a189c6404921996a18b465b4875a32233c240fc4e703fe24844ba481d9326488c3eb84e28fa3129c92344e3997e335464690bd18e107062718ef903823cf23bec08d0116251a2abc23d0035142e6b2850b16062c62064c0c90109142ea3e834b8abe27da0e0c4e3069625a40e0855713e907061a583850382138c46888e911ee365c50a908306963be40da9323117a142c70f8e050e161df44db87d1212e536413f881f195e344c69f89c71039207ea6c827f00aa234c5668b41103a328c6538c7b194a325c42d91ec903b015440e8d1519ca042c8d2481d80aa29cc6d6881d24e23f8a40eca951c8629cc6d68ffb103a409cb0e481d8daa31723e8cd03193a337c6418cf719f232d46248cfa8efb0e249be846d0aaf13744dc450b8382138c46888e911ee365c50a9083069625a43858f7b1ba6480c206917b04fe109426e843d213627349be86810a161bc42ab8d2d1a42176c67846f1884a015464b8cbb1972419c65f86f11965155e9be80550aae3ddc5878b171c662b3455f85671ff6464478b456796ae328a2abcc6318da31c425387d7093e) (ReplayFast.packedGroup 6 0x33767f8806099ab1b740304cd18a6e58ac3108eff105e01ac7294c1b9bfe0182483c7eb01090186030836d120d2e9666589af04de55dc1f94b35a6de5092483ccd319a231fc42d80611bee318c59a8cd70d923b4466d8c9926ee0b7c4d28cd51c2e2ecc65889b104de04da030c0f7199a306c5d28ccf199201844838cb119a601542128cdd19a226ec35e8ccb1aea4b1466b4d758ea21c34313885913fa1e645bf8b370166196a5d2c061058232c2483c0611db632c2030ccd301ee333460d8cdd22fa3b5466880551992318c0308cdd1992334466d835119aa5adc64c8c490d3231fa030cccf00c227f4598406187c6333c3a88cd313521f545d28bed00c22cd448340618d5e1d44386862716fe2df45c18061158e3b845978a6314e21bcc423817e9837336c07b8c1b1aea335466781c119ae334487d8c991daa2ffc5838dad17663a1463f4d759992306c6678b2319320a2c17e92e119963eb43a58d751daa318a6baccd3135e332407b8ccd0e1a3fec75b8b0119623abc21284c11ca24ae407f8db698370d442e54b319662336a4c9c237132645b22e5c0c5199a33545b68ea119a21f5c60d8cd7117e172c98783ef19a6332c42c862d135e336434c86cf18fe115c70b8c990c9e32c25cdc207084613c22e5c1590abe32c460985cb19b1296e5cd93da8b973cac4f989f718c61a0c7a885f70942332452d8ccb0d76190c2e54a5b94b65adc64c4c1b83823362609c55f1c6a27da5b6ccdb06a21a065b6868098072b4c1ef460f8a4a43543074bf389821084275400f870a187c442800f12f2234447088e91df223dc5f3c6fb040a180c77b8f1709dd2a6e77d88e11c8a2a6c4ec825320ed2f168b4824f01f5211e3ae8846977f219c0ad8c4a96db0314aa643918722034c1df4993931e264c4cb836a966b070466d4b318382335a540ca8104f12bee3f887f32bdd2b461c98a09140a28d42518fe8951b18b449e484390860a34544c0fb13410206040865e88a7272422944f9907256aa120c02109f1015e02b82408543262c1504061934601824b2c85924e5256602a900a8c9f269432740bf818a02fa49fc9c92d31147642c851c826f104c09b410b934e042a49ec9b31ff924463548e1a920b1f54482490f8382459a348c7570d21241ea8795ea855726b41554595935216522d5c9c10b55236e0e08456919f07a460d48a5935e2fca434c9ad12c920860e0967c8fa32b4cb5d479993522efa3c9c92f15191e0e1c987d08eeb26c46bb47718fba243a3acc9b11b4d1d564d592dc8e631aa43aa471b93661d62320c6410f051bfe9018d4e8bdb0e9c2f646f9934e3612379c6af250908fe42c823e8ddf2e9caef46a3914655ca15cc2b91b8119b632087308ca726ac97f412f8e6604ba323c859120d19164d889108c7b031437744c7874a131a2aec39d16d9141e49787988753393407541a7834e03f207dc63b075103ae1d380fa810b03ac0424189831202120c7c18f01090496092808481c3038404240e581ca0212071c0e3010906560ca8084817702ec04240c7818e02121d4c63d010903ee1d48084814b02940424017802e03ea0ccc0170331067600b819c802b00540cc44b1802a0672094c015025104ae00a812a88bb0084312864b00aa009433044018a9e1afc3514379a25e00420cbd5211f4e2f9a0c5d18319dd00468f4801082d33b54639401191ae00440c582cd032e233c0b4840106f1116e64292151a11100643d83ada1e254d21bcd5311a9632b469a8cc519260a541bc43539946339a0b4c3ad00aa12840c59531032e235c467887b08020d4c0b490bb1f8105a60cb84a110f610041a9818b0022235c4678dfd0d9e05a21a9c8d90fd250347c383531511100643d83ad0942062c0cb801111b2235c46787e91c1a1b744cf887b20aa47d42958085018e37f4367905702d354d41668168875b21ec36485370cda1b7431b804925210de61c5840f10d1062e43d818b136d0d5e67c885d19050d4e80b83aa85174b8417e933f0f1a00320c5c6a723d237fc59889db032e004446d88d911ae233c3f4887b0daa1af4024865525c226e41c3828b05fa062c23a84d713ea24d4b1583530a3647d42bf80190ab90d4e2898cef00aa196c5858ab3195a0d4c66242fda5c227cc4fb8935098a00320c5d2e11dee004c8af91610bf641540c589a085174ad41dc940d1dee457a0fecd011a3e1d3468841b793ee27d449b855e832f10c44dc88d9286210c446d9299119e21f441083e1036e44ca0c8c903202105a6a988d4b19b634d46498c772b2233141c9829515a102d66a58cdb198a340464990bd18ed00fe279835709d9004646d80c5075a004407c8bc5016a00fc1bc40b5978a03e43f4886320be10c438d84b1010900fe3f48639007e304c05a40f991ae351c07c863911b64fcc91d40f991ae351c02a80f9018a235c46780112a6a0eb446d87e910c6065c0b48191245e557c31f90b3080210943798c0328ea4e8c3c28fea83230154a9a8d4b2b5a55f20b4c8cf11ae031400880f91c260eb4a9a819112b21af484d95bf1a96538cac8816913d1064602a80f911ae233c00883ad03220314a9a920d018a5444aa391d12b01065e2d289310ca642320c8c8d72262351a0c3c507166903e607c88d71f21059649f8517010903e646d93f30c72235c91d8d46816b)) (q (ReplayFast.packedGroup 6 0x387c21d8da28acb10d4785447d886a26dc36a80ad059625ac03b88fb086a37144dc8c6f018a342420689f5094227cc70283b91c3e130c21d8cbd26fa2d9c6458cf92276492a165c0ad086a23ec6a28e0513ea128403b80c51952386c2608dfc815b10d44ed9533015a05a42fc8d4301fa11f446d8cc112760b2c67e81090ec218b43468b17157e26e4702840d0f5247145888cd70942159249dc4351e051f1602487c491b710d470f47c996023abc82e40ad91fe02b469e471d8fe21fcc04244e391f61c72165d22b2a6502b607e847d11fe54cc4ed84351372381470f89b71d0e10f43d486a7059602b43e484e3245633ea271c627197e1d8401484e30e163702056c4351c3e32fc4ed95331c0a1ea41c589b70d4e26e421e840d1d0e03f423e8e231cee02b48bd8cfb1ac618b425089cd09c5171609286a088fb343447f8d0a886b10d44379532886b21bc72785c519f224ec51f8cbd08fa01dc68b88fb13ea128421a9263157a2c5c55f8b1111b52af607e8d091092236e76a8c6e8b8b393c4378a3f127623ec23e89f5094201dc07e843524c637f47548dc511fa2af467d8cbf152e39aa21ac07701fa236c21a933d21f6286c6f485c5164139ae07e8d0b109239aa754c47d147e23f465f8e4f19f623ec4fa84a1162239ae76a8c709bfb05a46868d1b1bfa33f2727c47d11f6386e4fa89f31c13130c5b34e0182d2343468d8cfd195237f66608fd51091368e6538c8d1a1632fc207838b1ac5334664f8c5f192e2f5e4248ff7248d2c86841932306621e2251fc47d11f63e2a23ecd4510de25aa01fc39d08fa00fc25f8f56945f1b14768496ba75a34da49dc86f1a6a54f46a1493781fa352a263c3a51d9e131a14ac2951a69131e31c8ab5245a2f5c0ca84c70e0e4aac00993c72111241e65c8d21015a35a2420c9c111fe466a197c4c10846081c5cd84ed065e0e1c9618a7a807f125401f83d88eff1e647ff90a08ed314dc43d86c90b0a16042f98cd08e3b21bc773899b0e391cd63b4849ba106126c39a4769978a1da44ea80f3093a19ec412853118051da63bf87691d521f3e3f689068eff2f1433d87698a72599239ac73d2106275412b873507be2674569853110591cd684182570e7a2754339882d049a241a041c06b11d6020a377c9530d7e047c590869c8c87368c3ac46119a1a05a4b418ca889bf378c7d086ee8907210480940778d9e37f403b447382121da47bb41b783320eaa063c66f14ee55941c58cbe80ef1b3c72d8ed11bae190c2af89371276536422f8363125a27c40db88fb09be03144db89bb1e56385c42b840d298a031c62b86831c1201849c0805514e62b3453a8dd51d36363455b8aa9147e1ee470d87ff16c601dc230c8bd13a2125c308407794e636b454a9275101a01dc11e8bfb190a31740be8103145d031e0db8dd70c86157c49d86cf1c2e53144db88571e56396c768893708be0d7c1ac8363125a27c43bf88fb018a276c47780c727021cd2063c04929b2031c4cf8389075644842308069040a5a2a230d5631bc6118430c85270afa19e429e86551c9e29ca063c46b08e6120c0cc8015018e3eca321cdd70d9e0bf44dd8bcb1bf2190c4fb47359c023402321d4ed0c264b4a1f7c3652b8506de3678779036e153c321869c836f06dc3218734836f38ac43786cf1bae1f3c0db83ef002506de9fd81eb036d1f3e3bc892d125625ac00987cf03c23a4a704c0c51c1139363168daa9c1309fc3418e091a01375e6eb89f49c03117c34c86cf136e220442b84df018a380270dcca5193e325c654862d1f693806a8e94d92ac63804704c62d1a21380669a89af14ea2ccca70880c89bf137c4fa88fb09be06dcb5b86cf136e26ec7958e1710ae103421d8c6d243632ec6448e93069633dca628d2329b2042402ec26f00ba404226fc6cf098613140098dd70f7e137c4dd4dd78986157c4f94db9838234aa6d5c9b31b5500260048fcc9b6f15cc62f8413192d124627684f109220e1a6d3cc6901b233826cbc1c119890d2ea08834a9b0b558c4ed955e9aef1fc40924d598c5a1d8c083868c99bb2d9c9d0844b002533563bd91da8d6f1adc82d4ccb870a187c9ce4cc993620e2c74c8ba2993326ac874497192e244544a3408181b2020217bc39505ed31fe63186a08237318c350869d023e046c2df4c63933635645d34973925225ca5f6c6d125051dae3b58f82972712f425f801296630e74b2d4a5da86213b42758205070601b250bc86b0c2a25ba0f2ca1703ca005250bd61303ca06622adc6b10ab61a7248bcebf122e2e4a259d2a908050a7e0308cd8839b38d48a7406180c221bc0e68e1f1961083621289be839b01844378e05166233247858c6318fe332c355957707c64264a7484b300c220c46168bed19324df406c84111ff62c045858d711d5e2974559936120d62e240a481cd208a083451a829f142d334e71890470876012263fd22b00c1306e4d087f101092ffe0f5812a974b450404244b389663324598cbef00c1096610e8258896712cc3868cdb034e3332392c86f0c7e0eba16ac3a905a912ce0308649199d04163ac899520210186030926b19aa318c598894900c221ec60d80f719a630b45f68ccf19ba10342128431087632c49be8bff18fe01244d88b0110ba09bc6f08d7107e62e943ac81050d7a1c94259853d1075) (ReplayFast.packedGroup 6 0x38fc93086630dca1b8c52c823b09fe178c0558bd48d9b00fc07c8e0510de03dc3428fb90a26347c677953510ae01546958d431a7a3444a908d35032e03d40598b7e8d0b1254591813513d518f66778d011a3e1aa48bd95351a6a40dc1d6c51304fe2dfc59b80550cbe33ba12ec2cd025a56fa07cc87b1c0a02b407c8ed50092015412e80f7025a1b3432495352abd097605680f91daa012443d803f075a0974366875484bb0eb405680f91daa012422f887b00aa00fc67787551a2234d47188627084a0972308c6111a350eb607c845f015a21ec02a95351c3e4764324827f1a6a09766498d43195a34f4b1a8cc481f302b443d83ad01f23fe43f480ad10f60154008920d04ba10943b986852abd03e67fc87e9015a015407b812d01f21c94aaf86490c791a167558685185e2364b12425d8fd221ec02a922b21361ee4030825d23ea3a3485747b98c9201d23b9c3af0aa63f145d3401190f6004434247559a22350c6778d0118ee34f43aa86ab16fe2cdc75982231d3e3264289851b25411a163f486848d9b21ec3f390c68d0b20a45c6882721c622e22f0d0630d52146c3d7888924910fee5c18b2f16fe3acc59b90630d5211749808dde815b0fec9358f3f1ff221ec01f90d3139a12146e0956b1106387c8ec88ed13aa128425b84b90e1606ec056827f22f6426c4f7801322662dfc5c1843d166e40147598fef165e531cace91930bb627f43d786070bc2326c66f8b1118c917864fe804900aa52a428d85851ac21b3408345db8e7e338a1fdd26b1e7e3fe443d8055007e018436e8e1f07f601d48ec827f22f6531c2b789fd1972321c63590bd19e915be6478c73198242f467e43fbaa1e334c84d42fb8fd2292446b962d104e4be429a852b011e311c2b8403f85f621ec49b803f2ad6352a17dc2fb0d923b1449d42fb9a961ee458d80f70ade33c464a8d2d0d0a32bc11e81c105f635142ed8f3107f61b542f0894f00c1176e64a8685195e0bec3dc8b1b01ee15bc6908a9119e234b48ef84250bb62b643b9494f838200fc58d8685195e385c70e8c5b0942420217dc41505f50fee69b87d510b608f44d28cc72a620fec1c5826f06d6193c54182b11682253c8084b1b9daa24dc64a8685195e31e420a886f1a5a08f43dc803f1a960b7c0d38e1f1e611a161fc86848fa30e746bc8ad28d0b3c14342963316351a162188d2d1a6e1f5464a885b0f7231e43e88cc7082609bc34286c91f022c6e01f8b231a951a1668181091a421ab484b84311a6e0154678865501ee2a4494a917b0d0a44e47198acd127a360423f80608fa310c41ce87d120763a74b5c809306fd2af6a9a81968fa310c425f8abd27521f4255ec39d0862101c9a296b901251f4609587d0927700fc16f8d4a908b21145a049378382352a1fdccc72a620fea46dc1e700291ee68788881007e0d446a54571916a22e42fe85a888fb2fdc680446788ce03da21ac6cf1db10fee1c58a7486af37bc68b410786ae1ee201fcd4b007e33c4341803f1a963b5408342c190f614dc73d815d1755041e67881071a6e351469f8e85192a0fec79c8ed105810fee07e8e850092344c31686c908fa1b2469f845f07621da469689a51c2e58da160ccaf1a6e33c46818f390c6e385c66393b3168221146ff8d2c820f2fbc6784103820e040c6af42658862125427584f303c24bd4104403f858200fc1328d4b07f6192c2b78e851a6e192c02a845f1c0a387c6e143fb9a8a34fc325856f1a422a441fd8d2d218648ac68143fb9a423a1464a8e05195e0fec5d9403f926e34fc160887b1a8a192c02a845f0ade352c4438c95007e331c4378d371b8645dc05c8060807f192c6908a910ade34b46a288bf10de34dc21a8caf083e3b5401f4435992a34b4690902707f72cec7218e1905f73b5463c42c18c9609946a5856f1a7e351422f82c11c56340c8618d2d117e0bea160c85707f610d44438d3f1a5a1f5c6a288bf08be32541608cc72136193c367847d9da232ba21acd2d1a7e351422f86bb1fb63e1497489bb195e31e4663843b07163254a1e857087f7192c02a90c310c621f46818d3708be3f6c9748dc285f742ec63c87d70d321b3c64a8b1b137e217c6578425287a193c663415782ae192423e415782ae11f4056843511f60b2c68189f307f60bea3d4cadf0a4917ae29e8692859702b413288db02ae02b421a82cb1c1e1952165c8fb086a11f40ab87a9059627cc17dc9f503de030c0478c2b27ee1fcc2f542cb9276055c16580ad086a117c69f8cc721363a1417d8c950fae22fc42f864f1c0a32ba49dc47d015a10d447d87e71cfe4e942a8893b12d6430c6784a3fa4922c3c7198fd892d727cc1cb89f48f5323ec21a847d02ae117c69e8bcd182a331468881fd13661ea43fd8e7f274a14f449d80550e9233bc28986891d622c3c7198ac71fb21b9437185b50152163444a91d5072a2c1249dc6c9290e14dc07d821d1e851ea669e815703fa10d423e845f17de347c67785130f521f167028cac8f5333144d983b123662f4c6c345f999ee269464e43fb93e627d426881ef1372004c1fd85ff10a515962ff89f289c726743f987f1010a410a0abc4e308fa10d447d8e2b1cca3b9c3e2815689c7138c23ec2cb015a23ec4b589f313ea38242b282cb08fa23f4056896b11f627d42508435137201dc6e280c51c0a))) (q (q (ReplayFast.packedGroup 6 0x207e4d7898f0c5a2fe40628c1912061d5c4fe89e4903b21ec60846ef9822215c4d78035006e30047728b4907d2221c2ce45f797f218b43b086928b3b215c5f08e8b082a3b545ee40e58fda1fac072452f90ca1f9c2a98ee710a215ec7a1821d0bee2e9c2974395872a54b22b2cca91f6a3292222c35719410c6e3408d411a66324469d917719b106ae02586891d622c3c3898ecb1c663af40d541d399be1c3467a41a9a1a232820c2c857104e354209dc30105f2063c0c2859d00d9010e46881c11bd232ac4e88e4511a2070430d813b1a521594699804319222214984413b8fd24ed2021c8310382391430d813b2a8635242428cd912923d0427d89cb05be33b4313838d00aa1bbc11e885b008629d4783413b892e391424288d1123e58fc6dd9438808708f437781c105be33b44a48e451e8213ec313848519b20e342d8847500aa222c4d489c5008633fc53a8aa90776309c722861b0382121466c838d08ea0b7c676805511a23de41e08c7501961afc40f813a8087012c0e08cd9138a26a442d823d10620e3467680551792252433f8625239a111453a9551159213ec5998aa9161e2d043b08043101a29b47bc83c129fa598c466865701a60c547c7844f03aa20fa021c04b04de1d844e189a90c4e216c1c5840f047a193c54a8acd14ea390c54b8a99150a2adc55492af103a0ac47e883bb077e010c18d81a90cb2074a3e4c88526991bbe0e087d50fae34cc69d856590d624722abc503021a1f2227dcd0d0382343a111c513044511ce49787ef008b21342b2896a803f012c00f925f0089012e0258c211d0a3142215cba70297154c377409b893619ec29c8531251a300a04cca3d101d02561c28094812f21fc12a83d9133a3c94569400f9996003c4738e44812b10e49cf408188562742039c18900d901c612a804c80df0ea45df404b80963142027c3a527fd01361ce849529d5012e0378071009a01cc025804f013213ec62a81c1189a217414d809b187a052c62c90391daa115c60e8c25082a02046ff82df11322f02040c095012e015461886270e1a1abc040414b813630f462a81c1189a0a6c4ed89fd029631041d7cdff01f1052e0378071009a01cc025804f013213ec62a81c1189a240c42e8d8916b238a45ae8fef0cde26a414d87d5214240441318c29029630944d2904d204e30b4170c8bd21a5052e05c903b185a12844e289e681371b3c04d8ed11849026e3678c5524d626ec2068099009a013c037807100e6012c95184fb0382313442e823d06a20b8204ccc511a26309461c8473133e26740268073009e01c4025806f0aae2f049068c1d16aa333462681571132218c04c83af186902664318099012a025c04d8e1319e2387c353895d18522d74084814a96ab333442b829b241a01246898473133a313442f8c410c92334c3b480f91a42387c987853d16a9344e1fc8c509a0714a433a4cf1917a22fc6208c5510c63c6261cc473187230941ce8c2919e2104c60e4cf198a210348374c3998a210340268073009e01c4025806f0aae2f044dc8d911ef64a8c6268157117e344a239cc510aae0134027806f00e201cc0258c39254611cc11891bf05c2217c67842e1809a01cc0278071009601bc5e0809901360b845438b5d18aa07046268157117e257261cc473187221943f3829b18a239fc42883631c3e2daa61cc29b0a7a154c61c8d0318a234866188c3510ca025c04d80f913b601dc81c8c3d0e1a1d3435487b116563acc92489b31c3e30a2681cbef18a130e66668c5088e711cc628489980e601c4037804f0096013495188991dda2eca239c04d00e6013c038804b00de155c5e08c550382313423988bd117e31043f3926488e7155c62a81c102ae31346818c251a2611cc3248c3c88e731542ab80fd187211cc9158c3488e718b43a684729a270134039804f00e2012c03785571782026404d885710c6257468992a288e7025404b89b9136e387c206843d0d4e30a42398c1c9a2741645d94d0398aa314424a958e99e33134666c1c118a9155e2ab8c5483cb440c0f24557999a155cab58c40989f292417d8c4f2cb1155e6668c5113720b7c1a881a71c3e3814206843d186230f461c8c29184a30741c58556923b1fbc48e88d1116625bc2e18ce39c8a446a66bc9fd007d33364378c50995f14a433c4c9986820dca64acd111932340263cc39d269d316e1c0806c807f3a1401f4c47ab02550c210828705a1304e3bc8d4d18250d2e1a58dd7127259b2609d33f18252fde3ea8cf697ab30445e48d5e97a721e49a64397a53e0bf461583968b2f27d42cb893501812d8627783872586023c0458b60975710ec8954b1b876236dc63e841118b928862088f591e89287e436934c8b8303145fc44fd89fa1b8c92485b50a0a178c29291f10a8916e65d3834c83a7287c5108a5f1b0616e42e081d30cc52a462948de30cf1253e89e80848d47228c351914d0e0d24ee304874f0f5d24de81f8e1503da04a22f4c5430bc617a43714889acea273a3dcc2012b1a10123b9cc85193e01ec66640e581ca19e23aac0190fee15c2392c333037a01b2366c0eb134108eeb5b80f900aa00fc702885710de03dc342953504ba33bc68f85131f721b344458bcd192634ac6a18d112a4234d414a81970c4e1f545bf8b7d170219bc59b8fef14ee02cc5638b5f1d2a) (ReplayFast.packedGroup 6 0x209433d45df8fba270448189a90bbe27945bf8b7d1fde2d3441a85e322a11a8e0ca86a297a3055c5e84c3d8fd61fb4071409ba81e03cc04d4a3b811e10845c98a3a987322b492e4c358d92351a618cae915ca08fc11b805902ee2812616cb6313d130a668e8cff2bc61d340628d0e948345945a547118dd61b9c52087111451309e64896ad198530961279212984344d45bb4c1d87160e4c6568e6119b5178659785e09833070469887d51805305648189fd1a2d21f68f1887d0011304686d8ce6981b1cec8418e4523ed0fee4fe83fa97ef2fdc67c4c09887a081cab6859c820b37846b88104980b2f745bb4c039b72349a5eaca3116ed033651480cd14110e56ae99060806300c41ca41ab806206aa025c04b17a90fee01883fa820700c402581028de300c402586f095a300c40258ad09697012c0188b4a95ab00c40258ad4848300c402582408a1300c4025850880af012c02b48178096205a516c03114591d7e02580310ebd28ae018804b14550a86025803105413006018804b2565114e025803108a5259602589648423012c1084bff8096530a41fc04b107d1f3601887cc89f3012c27c4bfd80624752513c04b144d202e0258031101505d6025803102e92fee02580311f3d128e025803109452fe6018804b23292cb60188b2c97eb00c40258f7e97e3012c01893468633012c0188318839700c402581ca948300c452040238062012c0114bed8062012c5fd4321809600c419043238062012c1914a0b8062282a5f4c0311da52f960258e3a8f4300c43d04ac380622b0a578c04b00622bc25f0c0310096479a523c04b0062291a053c0310096029a506c0311419001e0188006940b00c450240dd809600c406e4a09806228225eec0311af52f06018804b1ab928d6018804b146928c6025803114610f0e018804b078501f6018804b00f9283e0258a0e80b3012c02c4a29809628a25dfc04b1b052dde0258f8c96c700c48da4b55809646da589c03100963dd254dc04b1b65290e0258d8a931f325c9be8f0c92d71aa46ba47559dbe171c3aa492383ce12c248ec40717fe100a471c1e922bd23366cb8cc091331cac53a884dabe2336241ccd4919b234cc6948cc30faa21a240fc0c521f5061e43987ef030d20769a095ee812f10b404b468b95a61a2a0a8cead02a11e46a1a806c8d271afc521855316ee1a843f983b2871f1254899859d071d1a2e07183da8bef125401c92070925170624989ea8b671b2c2d941a5889e11540d291568b6715ec7e7442995a6267c36584288b3b13cc19891328af72b4c4cf842981e232ba20fc7770ef6004a0afc57b02be15fa10ac20717d900c60188c1082a33a5c009411b8aa621cc2108791042a3f146bb40a1870a21b454d40379246214201ac55310e6318c6b3403390e6154c35f811a806300cc01b80a117ea00c4757841f17fa10a45f886250d520542018c035180a21bc0508bf5006200cc529859d0d3238143678e2321762f845f2820d17e22f742b980d90d5605222cecb01006a30144378bfd0b3a03147028bf917ca2fbc5f89683241a2f722cec035180a21bc40e80a117ea2ff460c8757135600d4602886f006e10a45f886a924922c5c55f89b91c3e10345b14429806a2fbc602441f806a192460241518d160d2442685c11831028601a922b180900d60508bf51822476460880a117ea00d44d48c1913622fa42d98bdd00ee2ff40628bf91316261c600815117c2216c214840d083e2f9411e8e8b00362a145f886b50c6e40aa214cc11014239045fa4151982200d40508bf513623a945f44035982200d42fb8150806b02845fa8c11006a1f548ec8c00806b30440508bf510722d241f485f7006a10a45f0859d1d1610546de8bdc885300d441c8b49157e30440508bf51cc610342148b62806b02845fa8c111cca30445f28839169202845fa8be1006a3b745f4403581422fd4608902517ba2afc1f48035006200cc20983f3056a0e4c118912d00c117de60880a123b22fd22f6c47f073e4ad4a9d8b668af3109c2f64437885a025c43c82552862238c87e40a19822207c05081519802216421b40a18bee2fe431689af006600dc608884d0d262c5c55f8b0f1c66028460c807717fa207c0a8857917c22174606963328422f745f89683103b38145f24579937210347a38e6716c62f921bccebb04a6420a050cc11006e17dc5fc862d135e00cc3b08693162636347598b7f06f202845fe4379806e00d42fb8bf90c5a26bc01987610d262c4c6c68b73181205441bc883d0faa20746004379806e00d42fb8bf90c5a26bc01987610d262c4c6c68b731812207c0a8883111f6240c60683791802216c34c8be086f31fa41bc857912de185c97c88b2903f207c60a484d8ec21d3401f807717f9207e60885f717f218b40a88035006600dc4268c090fba207a426cc110bee2fe43168151006a00cc01b956b18021f5440fcf0325292076ab58c148ddf130c87545f78bee3042233c0f70d8a119a050c437006a00dc48189fd014220f22fbc1a7182905466088151086f30340e08c1482a300dc01a8857135e20746008ee5168e2a5c3778be5182200cc0a88bfd00ee306460a831d01fa17da0a8c037006a215c4d7881d18023b946c68b81168e2a5c3778be50faa30444188033103e39bc34986ad0e9a2f745fc843702a1)) (q (ReplayFast.packedGroup 6 0x26c6a395e505af015441a89d50e7a3cf20eac87f0e7a27541bc409b9a8e0154a0f82d70136351c02a842d03a90bce5df8a2915ca28242a1810127b90b5e16b8d4683ab286c4a18b20813701546a3809b1436051e57b80fa8137324404d8d291a8e051c68780891a662f2402a898312f625f40ea899d1d0212547e78d4118ea0b5c232870b21060c341798d49106a0444590832b0b1a162c47e840d08324b6c6618cd904de4ecc5a08b49153e2d3455f8dcf0eb20fcc17584a50886040456842f39a3a351c02a8e811a8234a40a38d0f011234cc5e483330b0e26044bf897b12fa240c62c89fd13ca2dfc5be8b811fde2b1c5af901116ea49843728a59198613fc0b78bf928da336216bc12b00a909963c593a083ab41e402a8d4718a2330c6488d47028e343c0448d3300aa09947408d4105ae2d045a48b4d157e09bc02a898312f625f450d8835157204444a188bd27ae0e7c2c6858b11fa31d499a840d19b20ba43ac83f305d60754080804a85af0224699826f0666161c4bf897b05ad09960448d331a8e32446618ccb04de099216bd011026223ec5e7426580aa351ca0d80f118ea34740a38d0f01120ccc4bd8a1b05be20d4590813107922d1c8728a97109233fa0dcc7eb2c9a26d204dc5870136351a0a3cd4700aa06e40a395e48373161c02a86390e52497431c8729149e5772044cd3f0372022443295e48497329c4d28d24811306e443780888337099450d83312105022604480550d6601540cd8d47011219a44cf8c632285066e044858700aa066c338871d13423734569419b8b0e351c04d819b073a26843f987f1199a21cc0dc419b99fe092c63a8cc30212351c04481b900aa051ca0f85750cf62ae41cf819a849702243658054845f125414289d681130154044857b1a8a0154044822f26ae1cec9468fce845f3514044805501e203eca099083189a19f2044cd3f037201540448cff0c6e120c350822f073a51a44d0422f80aa351469f808919fe24dc81f8e1503da2b3c7b2867283cf1cec2b440899a7e351402a867f0112301c095c733143502261838d451a7e04ac1cf848b03ce0d7468789d309160e7c33f8055130225ec4be870b0e76420c3998d1d18524ae45878ac70dca05bc2388089090d079e6a2812b09160e7c33f8d3f18ea01544c0897d1986079c385873b0e52420c3998d0f1a3a30a44248b0f158e1b940b78261090e03ec60d41e79a8a4d4c095c3071a7e161c6a282f30256286c0cdccc31a1e336463a819b13be32420cdc70b0cfe01543998c29130225f468e8849161e2b1c372817b22ca2c5c55f9083061a2f244c1897b082641ac5a581108257351433f81b900aa0e74421812b0e76420c946945903ce1064201412b8336515ca2881eb0255066e6a2858701360bcc1ce81b900aa210c0cd81e70816100c095808b214e0b5c1fe899b01f608bc1ea83d1049619f44eb81c3285d0ff602a89a115f619da095c05502564ea4185c0fb010a19da0f3cd450b0e026c179839d03720154421819b03ce0ff40f584e302562a220f3c39d037201544218d45080e0c2c0f3419b873a30bca28819b08150bce02a872905e50c1e69f8c750372015407f810919860e744218419080d079e02a81e7133603ec11783d104960c1a0f3c05513421fcc3f880850191066e0f3892303360674034866a87a71fbc696435d80aa18e4394967f156a367c3f987f10d450c2e2c38d450136015456b835d05ae122c71b8089060f420c4e940898916015419582f5011202143f88ab485af026c56b839d00aa0b5c1ef80f3060e01b419580891b3e26843f9830a860f0154035873b00720c1a16bc3d3251a1cec16b4d459a8e34fe43781b89a6f41ac5a54d2d926222ea690cca9134a300a392ccf119a61c9442489a518bd344e64489a518f533c664f89a51a0d21d643a8cfc99cf34544d28ca099a732ec4d28c968e4b341c7f68cba8d0f04243438848837306e45f780548a5b1c944e941b98a5a351caf280550fce06e44138a0713aa420c79e452d80aa351c296899d0fe61fc40428672999b3334335c055010a4a3433583de999b266c02a873b0a6619ea339c5870136450c797842d0cd74fac12d452d9a8e19ac296867300aa59cc84182510fa114b6569899f0b0e01542968dcc8ce7351c946867307c219ac21687d09997447c02a467380aa19ac569899f1a8e161c3e882852cca19cc6e6466b9a8e01544d08ccb199a4a341ef866b1435333602a8d470e76286a665c9a11a8e318e02a80fb049631468418a1a989b14ccb394ab980aa39cc841433395720ccc62889d500aa1cf4a4143339572314442b8055139e274484183331d7506e629b80548137015424d809b03711e1e06187870025093633e86792106093407d42c185821da255cc85700aa2ae470795e49573314402a8c4d18c62ae49024caf9df2276484183830f11318e626805513be3a046a84c599a3a1d2c3a88fd31a1d2fae62c885f17d53166647885b1a612b6e56d8bc098ab05740244c519a8e313602a86c91b1d2c662688b1898831fa4b16882c8137015424d89d5093a026a5d8c53724b120d602a87cf939e274439d8e448137275402a8bc501e6026a2ebc1ed1ec915a6299925883730154b32853900aa2f1424d867b01e61f3c0dc882d04ae093c03680850bae15a45d8409b8136) (q (ReplayFast.packedGroup 6 0x7042608f331c2e27d48b38b670d2e0d8c5b242b99a1e13ec68280b918ae434c6e08c9f007e17544fe82b9094212d465b89ad0576117c68582b316fe40141c589ad1a1e13ec76a8c6908222c446798e652456116a15dcdc121a6175415c84b70972004c25a8cb7094222f405c8c9f090a21f416f8d931a0e04cc0da8c851de21dd41488d090fde24c496041fb87ae0eaa0bac39f2591051e047808b018504a64e889d302524c3c1a58d1d02ea30a467f903d028e2754476873d037633b40cf8cc303f627c45498b6113be10e46558eb718e907ee0629437018617fca4b905528c9067e2608a9308422d820a3c129207a4c3c0ba834b057a34ec4e989d10baa3504062909303f223cc4f5830d06623bdc8af89f5098212ec66c884d261e05d41a5903d22be27d42608c3f018617fc0628d0f19fe18b46148d1d138e1c2c45e819f010e051c4a1946518ea301c66183dd127a267438e8ab8833f34a44e38bc9195657945798a7315322d44371916516261b9444e817b12022d2a0baceeb22ea07ea094c2bd1a76274c4e885d5117a35040628d33070e12ec26184c119b21cac42681751a3a04a415d91751ea2067c84986b713d5067e47e87dd018a343c4e3870b117a2f2416b89d5033e1cf4676862714e629dc5a88b1d22a24cd458982e905ca1d4c5a542bb93a6274445e85d5057a0e1c0ba84bb098221343958cd91a76350469988fd0fba031468789c70e162f246148cff0c5a0aec16b8a7314ee2d4458e848285772f244e989d1117a175415e838702ea30a469d8d330fba1c2c25d8cd91a8223f40628d0f19fe18b40e58b33025238d42ec84c1109a1cac66184a1138e34a48498d5113d6250c65595e526aa058453b8ddd0a7e2adc06e83b517fd04a64e989d1117a175415e838702ea12ec260884d198633642508d3b1a661f740628d0f138e350463a82bb212627ac590840d03b6324421695e5025230a467f8c07151904a64e889d3057a31d415d88bd0baa0e1c0ba84c50982130c06291751ea204a215dc8bd0baa0e1c0ba8d1d09761304426872b198634ec69987dd018a343c4e3870b05ae275439e81bf19da189c085831b23ae32aa094c9d1212627ac31b86a51eca04a49528fb282eb12ec260884d0e56330c66c8d331c6a13142618d3b1a8223f43ee80c51a1e271c83b87391d420abc2af830d1a52354402a8ced0c4e0c6c154816124ea184c15d853d161e146c63a81750d72296a0bacced179233fc8828d5902e90e1e69d8d411a6623f43ee80c51a1e271c2ea88bd17920e1c83b87391d420abc749830d065643ac6948d5100aa33b413f8cff036e081c3de85cb18ea57d47998cc302ea1d8c7cd4387952634ec6a08d3311fa1f740628d0f1a3a0e1c655842f083210b463a8cc3192221748088b47152e212467f89f513ee4fec5b383592bc10e1e68e8a93018a343c69d89c70e1617546a083871a520b5c4ea88ed0e7a06ec67684ef0c4e0f342109404879b34cc3ee8cc30e560e2c8d88590870f34ec6a08d3311fa1f7445e87fb10b2424c479833121d6587c6618387041210e46488e5f204d0e1e9fd8ef713f106de06290df08d6233c0db42bd93a61c2c4e888bd05be0d447088d9311be34a40cf81bb057a32ac1f08d51070e12ec1e688a713e90e1e69987d5018a343c67686271a3a015466c89cb070e130471a8899267e15da1c3c38d018a343c4e5862709da13bc2f9934308420e1a2f9cd330faa330c395864f0b23042c648843918e915de6a78b331602140c40543e1a0f64a7c25d966d0bf617fc3c942bd818a343c16f8ced0c4e274c6c981b5037e067c7088d2906a21c2c4e888bd1a820af463c8e6125c20f8469987ef13be24bc2bb907b286e0f7482a914087c321346618ced00aa20c43ea88591362226493a8b331602147c2908ddd04620f84217842d2b8a31d4648865f019e008a2bdc5c7278627d224ec1bf093a0f6a13bca3514fe09da09cc05511ae04e22bac4130eb115a64bd897d094e55a43c144e3a9aa16aa125c2e905ca2d2a0fac1c100aa1b244c18e171da226ec6fc836d19a63484125840d1a26129c0fa448783be1012232c4a703b50ff65738a3487ab016457043c9874e24721aec0eb024a4d1204dc5370b0216142f9881b252239d2044c09b01120154b5c80551bfe558a199cadb0b21022602a82df011107d623281db8c864eca044c08901360f54243835d0bb20f241fe890f094203f40e08157066601544c0897f12fa20d46fb8c570336130445e80611a42092c67885f919ce334c2c685890e9a1c945878b171d962b1c5a68abf1772459457e889d10462ddc17482eb134a28c45fc8c5f021e07d40ed448781360f541e483fd038201541838b671daa20d42618fe5212627d48b5835909dd120e589933487ab026c1fe805507aa1ad4768809b00aa0f241fe83d50d6a0db401f80fd0382055c044833312fe25ec4be8d2119e2339c68989fd0ea259045bf8fef1c2e334c80884659a46269465243fd8d0601521eac09b007e03f41e4917b00aa1b2407e81c112f63b547688e171a42092c2fc8ce70e4a27f47038fd6833737dc0cd43d18a6e2f6491d887b252219f44568c5487930f2402a86c901350f2604d887b136e026a1bcd1b90f290b061b681c124d61da4160804886bb01dc48781c11f7d0c1e59a8dd88137) (ReplayFast.packedGroup 6 0xa543ea8859010a018c166836d19260a4c68087990efe2dfc136826f04d23fbc6629663270e3ad40818d1f0d5a01fa149c19d013a1b241b68c931a56350c69a8859052a18dc1498eb5145e33140728cac8527067404e86c906da324c0428d2b1a8634d442c87d5052a347c0cb8b7f1fde4044111ce17198902161b6819d013a1b2431c8d2b1a8634d442c82951926021465695632246039466283a504462ad436b8425009e12d424082291d460a4a111c4c70e4e59ea072c7d5108a4042042cc93033a352c04e86391a56350c69a88590faa0a54a908df718ee03942c89141198a104c137901116922afc7e88cdb073e44f4042832881cb03940ce809d0d9234ac6a18d3510b237dcaeb90d70e962244a7140e5813a565c07288ef052e388a072c19d1a96027434c95970a52146c38f8a330c7254845d28cad2ac6448c82684c729c902768ec809c816b18dc29b80e51ce9027604e843507a202746e98cad1bfe56c467785ed198a34040ce8d1f29c61d24111963318ee02d47b391b28447443404ec19d1bfe09742f68cc51a0221ec6a580f9239231dc08490f11a3e54d404e8b0f1d6638cc5bf8eef2b2242dc09682228bdb06741e884251fba01bc5ef80f887a321ec70f86dd198a340443d819d18ee04248788d1f29c60ebc36480f719de02741e891b31d6632b45bf8f7d15790ebe7628bab075d0f4638585130d920f421adc9b110b22d045ad8ef515562414112ca05248507f61ad8224833b06748c580c5033a01dc68f89b70d7a1b2436a81fd1a02144c6778c7723661f120cec0771a3e03140cf886f10f6221c4408d351a56324c6a183b5198a067469e93b316822d1c7658a97176632b4763843118ee39042f6419d910e324c4378d35076a331413789b100ee347c062819f051607f4680819d13763b441f6843d195a1a1c63b419d818a067c3168887192621bc69a83b5198a09bc4d8887b1a561f5444080771a3e1a9c36486d500aa144c6778c7723664abc0848413195a2c3c89c819d183a2b321dac86f1102221c2128e410c860ed417e4643898201dc8b345f3843a0a4a0b3c16709d917b64248d008bc3022c2678bc287430e845c745cb951e2f022e0c8751a35165e06980db1809164607b863925cd14c668b853119f115c66438531190515ae044856a8abf283454045559a3233ec298c7570e9a00fc062819e8a0f21bc61944fb898a3ef2264c42f178d12c636695808923155485543cd81de053a1c3c42106970ea41439466864f1fa446b8a49104e14e42988e45299e15c490383272105053e21c814e8663109cb26840686370ff42a142b9938e23f48a8933514b2256c378852283bb45cc06080c303c605aa0cfc0631a220f3403b8d051d0a0e1c0cd8c9f03ba0b7c885828b05fa33843858cf30e96067c9918e451b76141c1da8cb723663b54634419f80c6077417e874b051633cc688910b0e160b7c67083871d0a0f340cd8c9f00ee34144e889eb11be06ec0cf859d196e10f44a841dd9d0a32141c38d0700c60f34688819b193e08f4678807705720184686845f1a16055c5d98b33167a37846e58d711566373c0ee8df718d210543a38475088627444e98b21084a32dc9d98b111a1233cc9878b67060d07760318d11079a01dc1c38ce103ba11d415dc9d1212627aa0eec3871a0e0f346868e8500c634440cd8c9f190a342c5d98b3d156601dc15c8061071a08f467883bb0df210342078c69137232dc15d87210f2d066e03b8de90336157c40f419d863610c40ce808b098a0774248419daa0612c40ce8ad306510c6e21880771cc24ad42f688e30771018e18d834b1a0a3444b5b834b1a0a0cc458a8d0b0992018c03085851d0a32141c38d07193e33c41c68bb31e1a2cf43118ab309f61b1435d827e89f73a1464283871a0e08f44dd840d087a0efc06591111b4d13261a58d05007e26ac4d68cf325d232da198cd1108ea018c030834b1a0a3a1464283871a0e13ec24a8351193e33c4685823d17662cf45598747081a10544dd86d318d1018e0318d1083cb109475584b503ca51b2031c34b1a0a3a1464283871a0e13ec0e080b90d0613240318c9f19c2342c11e8bb3167a2acc6e08485139a41dc25a8331196e30248228c688b0b00fc22f82cd00c645f21a5c31b069634422bbc90917810d2e1a58ce10f360ae403085771c4a3b422bbc03f13fa0d2c670879b1d0a0e1c678807513522fbc684434b807e34443cd834b057245f22afc1c1086212541c7931b037627aa1a5c55f1a2215dc65b864b0f363a1464283870696104c63484950b810d2e2bb8cb7007e34442af80b900c213ec4fe89ad1d0a0fe41a5455f807e344427d89fd070e3a140e08577196e26b468389a30f36157a2bbca6f0aed160659b8eb30bc115de679803f1a2226ac1c38d071346192c3cd8e8509f607044fe86850abf0ae43b9448381fe429222dd3bb13cd0f762568afe857b143c15e43d7940e209c2c283d71ec223d21ebc8270b0a160446c923e83731fb43f381b8879b070468843b585164b8403b84c10b2d0e1e1c380771a0a44bc6428dff0dba476443d805519c209fc6348cf31c0a387c64f8cb70716344427d956b1106342c75b91b10e96342477489f71ea213147f54387a25e34440e08dff01590d2e1c984a708b50c6e27d8d10857b155478842bb80ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2972194d53303823c3a190c83320ed0bce1c2956c85cf28245774017802e0eca171cdb7163631ea112c22516010b5611e9044859b0e2c6988ed518e6349c647823d0faa3a6482242c591b611c2150ca9d14e10a56354840f05290046062819f0c4e31846378b9518be317458d829518da09bc1c588a5159a266453b8a75201a2c3c58e8b010e361b8c28196b5002216d45fe875f18e228e417382e316950a561c588a50faa4af411e8acd14e6266453a900d0a822a145878b411b5a2acc58085210e360e44b5a832084bf14f49e9425d96f2196a115c6a92492117489491ea844b38a454e89e9044a27920e8c7511c522a744f4834f1e521b940e88ad4844b0d3c37186e503a2179c56a417f8152068c0bf41f19c522a7423d41e5882608f479a4011818a00420cec7511dc63d120c5c62d0ec24e0a06fc0df090a0792082cc9d19f633f465a8c8319f22c6c23240d7934a33ec67e8c83047a30ec5d940c7938a226c44e858b0b1a162417482eb05ca02cc53a8b01018e2efc38a80d6818f27145f08bc10ece4e0a059c9c50736112450289ef0ece2f0204ec6cf137610f402e86cf1c2e018a042c8bf17663c34599862d0c6618d46f08dcb1dea49843b8822480c71b3c4dd840d136e221c43d80770c92119c2c2803f038254c4768835102ae021403184a1139a01849be84a7198232fc4578c97197631f4813876d16f5018e0e086490d9e119c03b8585136e21ec44389bb081a54c47688351010a215c01f80631a72323c6608ca923da09bc1c58d9480c7070432486cf08ce01dc2c289b710f6221c4dd840d2a623b441a8808502ae215c01f8063191a32fc6928ca7020a09bc11e877507162a0c15589550561018e0e086490d9e119c03b8585136e21ec44389bb081a54c47688351010a055ca6c885700c600fc04e8b9918fa31ec6448c5d1a260e2c45f80b313de4e0c1ca8b7f16fa18cc31a827504e640145a68a05172e1dc45e040b38d9e26dc43d8887191222fc63e8c7b0716344c5cc81c10c92119c03b858513761034a98808502ae536442b8063007e1d843b28c8301662ccc5548c0f0b7a377428d8237031649c44ba8a010a3e031c56682f3169e2d043ff88411b9e1914284418b8e664c92059cdcb14ea1b7c420409d83821924367846700ee16144db887b110e26ec20695311da20d44042809d2436076c65d409d83821924367846700ee16144db887b110e26ec20695311da20d44042815729b2215c031803f117e027464b8bb3047a2ccc59e8e291bc2372c54e83e913de3bd41a188410ee21d843b383c30dbe1b6c2c68ae90bd102760e086490d9e119c03b8585136e21ec44389bb081a54c47688351010a055c42b803f03b609bc9be8395139a1d2c25b84b929da184c0094085997a348c6458d31194a34bc1c5823d134a2ecc7868b3d0c4626345598daf222101760ce805d010a02cc6e98cad110233bc04e8d2b1a962f34b198c7724563404ad892d71a3e538c0c58c932316065e35590bd042102ce02e8bcb00ba22043e2808519de02cc0f88d0101ee067468f8fa70a26018c313809d1a5634d43ea952100ba09746a583b10316324ca70885b058a147cb198d1f19de01545e68c771caa03640858b011d62378475785411aaa0a820c5d10d00b902ce05986bd010a03dc2898d1f19de06740318627013a34ac69a87d52a420174440825d1b7a26fc63b8425137a042a059c6bd1da232b202ec08519de015404e8d2b033a352c6a1805d0316347ca9a922b1a6a03dc0cb8fb904562164031851316fe324c11d94e10cde02cc851422b80ba1af47178cad045633141c5819d1a9626b40c595351a3e021412e8cef00aa02746958d3501ee065c3ea806316fe189c53b422b9d4a01720c5c699010a33bc0ce805d0456018c3138d4304ba015404e8d2b1a96324c11d8b6f195a062c66289ad071648ac69a8295041b1f5472e418b94de017203fc7d504de0fb41c58acd0a390176042809d1a5606746a58d0100ba03dc096886f00c201fc3678e051cb626fc85d820d29c2103463b8cc5031639a43c1407f810a01740ce8d4b013a54d4096825f0476361202ec19d1a9634044d580852b62350c12e8cef00aa0274695806308fa017444386990876347c28981f12a6a35d469a807f198a088c64a92af0a7a31dc16686d506522792111c9ab161e3acc7198b7f1fb2197c28f8a2a80ff0214677819d1a960b541d49433090634f202ec19d1a9634044d58d43010a0974677809d1a56324c11d8b6f195a3b5463b80d900fe18f43678223082a04241c5805c80ff02140ce823b195a33bc76a8c7701b2324c04e8d2b00c63404ad88d4316de1aac02a8d4b08fa26ac20a81ab0a7a012443782cd00fe54d4367820d2576143400c827c80ff34040428cef0d5606746a5847d00c626ac12e89e500fe0eb408486cf041a3312194cb7f0b022e0a0c7c18f08d90b3647d8f1302ad0a5e5be8ac716fe2cdc38a865f03461b92149d3411f6509ae485826b05550216a108df718ee0274695819d010a54d43628eb5145e388c4dd8cc5195a215c206843b0716324c1498d010212192402ecd4b135a34d414a87d500b90a4e0ce80852a6a1b144dd843b1926388c42b8a2f195a3ad4662809d1a5618dc3248d35052a0392042cbef1a8637dc63b809d1a5606746a58bcd1a6a) (ReplayFast.packedGroup 6 0x6d444445ed8b7a04b41808755139d133e2ea89ec899b18b4b58868c801b133c266800c8bcf070402e45c585be01722dec7b700b916d602e81c117d6300c691885d1911077e0ef82088b5b260404486e281bf037c02e4599a1f227aa2c8c61119d5163e3fa88a9031211c2162c2c508d516163fc8a888b0300fc6a445738b1a162460241aba10606aa2b0ca5916ed024e1ce840701264d121f5cbbf07d515363fb8a188a3b153c009451385ce163a286c60b16ed13764eb894b05f2420a22cc91f08b227d2269d30f16cd131e9878ee909a513163f782871ad62e4c625800b01d6049ca2e94708973121425d89f713ea457c77b896921a5120e24284bb256a27d4576915e890320dc41d87df0a8506de740848505be12ec6e089d121061cec39e832b036d073699f92e1039911f646b8e111c8a36ec29a8c4088933034a4243ed8c820eca1ebc6cb03550f1e23f839f07be0f6c216825a82a30544b618b6682a336c40a843af873a10642ae8e5709d2049c7ab430b88320e7420141ed89822d4c0f683a2833f067c68741ab81f6340c0d5430792ce25a44738ef91c8a1ce45f342d386ca07bc3018012820347145cb8101148504ee19089d90df63be2039c2ff05f204ec0098599276201ca164ce45171613ac1028c5a857f12dc16441538312054a140d30f2d52375c49c801284cb0d446f48a1b066a23da12cd03f1c2a16dc3bd8ace849b10641ce8b9309d23d5c0ef8b3084931864073422581f63a3c185422190fe0954224910f16d107464fb8db51631058e21c80e102c50576140824903a213741694155986e04be2a98ba70d4903be02e8d46817b21943f38eff017a235c11240bd82ba078429b88650fce03bc73a86c91bca3bfc09793e5187202f4074815482a7088423740bd90ca14dc0ae812f1e8615340a982bf017908960778c351ce9088642a830482bb21943f380ef02ba1f444d0415381de527429b88650fce3bfc0a98dcd0be258aa0aec8650fce14dc7a191f504421f9c4d080ef8a6e03bc0ae824d1bfe351a0aec8650fce3bfc3339483186904be43287e71dfe23845f78d4681df22b429b8de510ca3d0c1128259274a1f9c77f8669025e14dc472896701de3f82097c669115a14dc43287e71dfe05741f688eb009204bc825415d8cd222b443285370fce09941eb804902ba49446a342658cd2351c03b83ae84bf21943f38553174e049c092852b078e1462112c53701f6093c7a141e18fda213a0e8c24910ce4e220d5c0fb0cea19dc29980e900d9066e1c284eb14aa4d340f08928804f330c004ccc50356331c0138cbd03a200241838b670f1a099436489bb081a070403b819b19763a1463e8ed505be3b4462b8e35115e325c9be89f516f60d6423a84ef25e2274a0e8c1ab198e002436481c1198203140cd8cbb004e3a1463e94c512420b7c7688c57197e117c4c741ab80121b240138cc50382330404e8cb913b606ac65b903116fe19bc0cd8cbb00123a1463e82df1da232fc5d98c968357069c662419b998a002476a8e850092011604e81c10ed21b2429b849b178a19d2004ce85198a070402280f9004e32f40228e85196633140048cbf0fba07044418ed518c2027465c80f70b5a32dc313845718ae325c9be810b23b25312022c027197a32ec02a8cb3198a0704660809d19723b5463086af01ee32dc0228cb51aea331ca6287d50b5a189c3428c57192e56746588e4313962bca022ccbb196633140e08cc1004e03dc04e85ad196e189c7428c7d1daa1af40228cbf1da2325cace8e3d176501166598cc50382330401380f7013a16b465c8cb70c4e015465e8e851daa3b44145959d198e54c458089fd138601d40e84027a456027401380c5124232dc76a8c61197215840228e8518fa2e84262929f197e117c5f78cb30b5a331462b8cb107f2325c6db959d26fa2c0400d8a9d047208cc37186e507a216345fc4027919a009c6628bef213625242b08e85196639c40d38cb70b5a08ec66389c300aa3a1476a8075044a5672013c8cd19720114742894913fa331466384c513ee078c0138431071d009e65c89fd198e01146629437125e32fc26289f703c623ec62b8cb1034e248465b89490ac232d40e28e8518fa3b546308ba1192e36dc9be819b1976218c3f38bef196616b400d8027046211d441488ed16c1066e4e5885f0fae22fc4d28bb316662cf47658dcb153a072c5598b5b1b9e466c8b287ab23fa257419e8b4a808b3a1463e8ed51742365c6608045198a02740d581a7197215844908cb713fa331c3c38c5712723ba42fd8cb10bfe1e4c73f8cbf02ae22bc65d819b0fae325c6db8cd3047a2ecc5998b3d03962acc38586650e8d06ae0228d97198202749888cb913fa331a022d22b008a0fe464b4045996a2fbc659809d0ac23b546308cb90d5e33140d385ad196e01546cb8cc11d0a31f42b98ffb160e2c2c7198dad15662ca48f5860710de06ac65d87e7008a02b20d5c0d90c4e217c11e8bb71ede06ac28d825e808b011449c878688cf45443b8858d05710e8e1d18f3288b3133c2668013125623446da85fb116e11644e844658aa63b220b0c05519da189c0b0445d8d72154c4358fc50cda2e9c2e24449987a526221ac97f0112226a03ec07d154d0fb64ea80ef04990f462c487130dc50eb621c91188687106430e86171726)) (q (ReplayFast.packedGroup 6 0x165a01fc0771c0a276c32a8e1f00120174a42870b038200349be89b9081a531c89780c5033e01541dc806119be2ea463291971902431464d8dd519d226cc7bb84c70fce2c3c58b8c2b01863af45638abf038a03548fe8d370dc500a60228029225e179c07c4029808a00a47288e1f00fe489484b806301ee00fc02a800d00c2220402e8ed51c2e02742b6917b00ea04140728137092e1264a1f81a71fce006482a82290d99069e212840503be1d1209bc09d084a04dc88589d90b3a424c10484bf090d04de3c4943f00d639e2082c09d084a26744cf80eb238639147aa89eb13a606ec2ce40e5a98e03dc13f819f084a100c20384a101fe0394082905d172227f467a410581ee0ee45878eb31c662dfc65191170b21039607b819f00aa0ee4006806119be304464d838d0999018e72896d1047500a6022807f00520174437909b001200fc0228055001a01840e081a70c923b5474383f90dfe26dc13f917b0ade01d44fe8f4d18d642f46434029801201fc01f805501ee067c13f85e700ba3b5403194c722f602ec0728bf718325364591910b29821c2c39f802918da25ac63740e581ee45ec13f803f001a018400484a70726426c02a83b910d22b349c18b0f182a464a05dc0f704fe01541dc800d00c2337c6328c11127901fe2f38a6f245603dc0cf803f2a1e002435e8055001a018402e8ed51cb63b44031807508a20ee431380bb13fa32846438d15047a01fc68b40bb87720b346544045808a02ec07296b900ba5084915803f0d92003403081a705be0db41608df71376385c0fa809d0b6a067c165840d00124df4a878751019a01d458489fd09c6323a072cbef017600fc36494211a023b44006968100c20b7c6fb8e171cb6041205dc6c92842385c6fb8ed10012396c6ff8bef136e215c05d8c9d19fa319c6418cf70bf233e4a62826f047a04dc02e8bb305be33ea05dc6c9136e215c4dd840d17de37fc72d8ed1001a385c9be80091bee03140cf94210c6e0a2c0ab80cd0176323c69380e5195102ee3648e1700125084062819f1bee3b44006937d1cb637fc5f789bb081a0a2c06689b129b2055c31b89b710ae0ee403082c51732344c6448c8d117e02ec28d856326da49d43508b330c6a18cc07f8de11b9635c41f894f70ee2129452140bb8d923b446ff8df717de0a2c31b8c170cf22a4405d42c58d92385c0049421018a067c6fb8ed1001a4df472d8dff17de26ec206828b019a26c4a6c81570c6e26dc42b901104de2d2455f83f301fe37d42a58563182e19e405dcfa101761612066c157077200340308bbd1a62348c6378ca5191634bc11e89a517662ccc59e8dcb1566466c6e791fd077e03542c6858905d60332022c04517de1b24a10867f077226ec212843b086210f402482c5059603140cf80770c5a339c2e284448597508436489bb084a0034218937d001210ec206809d001a018401f84a71a36345c6438d1f03b60b7c68c4045888e37dc004879b0cfe0034030836d00925084364805d034e0b7c0228ed113760b2c5f7840d0b6a117c25084a7079d117e0cf80091366003403083930f3619fc1dc8e0119a2358c5eb8c5d172a31b40428c6e83031f54637407980f206021e7c90f0b01075e08489b3078a46cc06c871708ee11e400f81d68773003403089cb138a0d5a1bcc9f314f62d9a1abc19f018a1602195c7dd02150bee0be8572819f033c5fe424b97f203f2115c0c5033d08364d88c6d041a3172099c00d10f60bea096cad3216a152c2eb8df4820f0f3c4a740fd8e221c3c37340df8d3a175c35040b9913a092c44d40ad8e3a2682006c05d0266027406f800901720e2c056812d298a003422f81c101fa370462b89cd02ae067c385803f22f612846fe89ef16fe2df45c18b37200a3acc7f78ac7165e041c3168b110dc602246f5938306ae37dca788f9d13fa08aa099c09d06da04cc6e0805c817302742f3832b001a055c09680df00120de401f805d01fa02e40cf8c9d1942194c76a8b7f18be3acc424421f843e42421bcc12d015a00341bc432b825a02b4006832b2a6a0de625d9166865702e462b8ca119ae32a2176c5cb05d90b16364887b013504b62f391d9058a1ad435d805d025a003424282ba858b39948ec80ad001a017407e80b91f0a12146e089cd21a6027415d9083210a424c31b832b06f22a44162858486f318dc06f83ab1eca3a221a9caab08cd02b65f7805d18ae01740e0809d025a00347438485015a0aea006c09d00ba434c2de81c10172222438585ed1b3635bc2c7800d13422e9c46b88df026606ec0da812d0b3240243118471114e22ac1dc812d01be0afc0cf803f138645ec84d878f09423804004808d226610f4a6385db13fa27a45bf8b83166e401459788230f5e141c303835320e61812006cd6f111206d46cd81c101be267c23188a708de0d9400685a306f2023430186010bfd0de645385bd025a25141bc86108b4716f42318d6f111206d46cd88a708de00341b284a1071206ec09988df11ae168c49882be8b4704b48bd827f033e00fc4e188fb0172070402a80df001253144a29133087a17649c189ef081a531c5fb94c116fe20545fa85e4801b24d400644639ade22242de81330bda366c2c783ab139a118c15f85a3117518464cf92408b1f26742c745ff8d3a1a943608f648bdb17b46cd8d6f1de2) (ReplayFast.packedGroup 6 0x17060338ec28b7b1b643a040158db200520ccc6d9033116be36c85ae8b531b642d4419f8e0e067a2ddc701033d16d6381819e832b06540cf45a18b42067a2d6c72f033d16ae37b819e831b06340cf41938326067a2d3c6f5033d1696394819e8b471cb40cf459f8f0a067a2cec76f033d1666391819e8b2f16940cf45918f02067a2c7c5a7033d16262cf819e8b0b228c0cf457b8c7e067a2b8c639033d15be3f880190ab209f22b6cb7101dd159e4a480d688a70c3c3784223871a114a0cbc62d0445015e3ab819680a3014402b40b9938e02e22b2c9b11cb9066e216819a84d712b41354563934e38e215ec7f50579156e4d489168aab26ac3b54429934e332201ec873007904b6214812c852f189c14b43a389820e8a298c0330d25141e31d8a9089e327248bb44e383ea241a26bc9ab1221134e4d1896a823b108c08e441d898210721bec0eb06f912e611c915287a316ec30743318c4e0f42010c0210b2d026e05e809a827b03ac1984103827a040a258c9b10b55027e43f809e807721cc01d4025804a3002252c02517f90e9e25e938c81ab0e9c06a4491a64212e2243c7f509210f3636583cc88c72744077438790e60e1a22fc9ad1fa1116631b8cdc88af18dc2ad4451924e285a223d32315250e464d38390888b0d8c5ab443d938e1dc221dc87f1ec510ce2168bac82b7219c0ad4431935e1cc2213c7ed11e108fe4d2823e85a7109c169430192fa16b2110c433044101ce1808072884b1fcc61b40bb81761602204c52b1fbd0fce49483f285a704842bc8ba705a5100e382819e85a70a1ca198409133a03ac2ac947105a61a921fcc709033d0fce436828729223bcc4ce837c87c354cc0ab809d02ce039485f89c12ca2373a1cbc99d0fe60a3c3f88396879f1fac3f68124878b055c04e818110ba04c21dcc581013a240c0b48055020a0b043148a0b15462b942a185dd24210ed60908ff2872f0494205400980123c3a0b0c00902c10e4e0048c2686db0024af2433380123ec217ec00909610bee0048c288253002409442e380122262166c00907c10b2e0048c46858b0024426404b8012012a160c00910710616004818483f300240fc42bb8012392a05bc009016d0a2e00495c482630024098427f8012473211dc0090e5508e6004952884530024ac042278012550a106c0092a8d0826004956683eb0024adc41e58012553a0efc0092be9075e004895883a70024a8841c1801230fa0ddc00929e906a600494d6834f002460f418f8012301a088c009022106060048c9082d300245e44167801234ea0abc0091a8104de0048cfe826700246a74105801233b207cc009195503de0048c7481cb002469440d78012354206ac1271e39033e8c0862d0162396454a8a990dc903360048d1c8177002405d8d46818b216c32740c38b0e2a5454c86e28177247c22c88d11f26274424b857b1c8902760048d32810b00246618cff19b224f463a407f86a203ba03bc3ab031d018e45a8073116501864e186ea80bb24b4009404580122f2466c8d3b02fa05e42b9403f82ce13c2014c78913b1004626984c6801b22944d9870d0faa13345668a9517e2403408783e716822a6429086471afe0ccc3714009805200340048425076a26e2006c03f0052011403188871102003422b805c801b011401489db010a195401f806310de221c03b805507720034030809d00ba3b54a6380c300fe004464e8c5f298224f2008c077298e01544ed865500fe02ec1f194c5001a01841c980c5033e03346358c670e1a0042066c3e3298a0334067407f801a01841c9874b05fa01fa067ccf719ea074c0f240cd87c64abc0848eb7162e4f7c50e40c3808a00340308c87190615c462e8c7b03ae320204ec3e31daa0b8a042cf850d7a26ec0228029007e018c440828b02ae21bca6c86bd1da2221c42b800d00c20e4c03b80c5033e01541dc840d019a26c402e82bb08ea0214313856519920832042cba919ca320464d8ceb010a33a2031cf0b1c1a0034030839313b6015432a806300ba1d2c4dc82fd087601fa031c06313b61954006806107260f8c03b80c500aa0ee4a63805d038226e4206843b013a0aec23a84d72c8e27d40618cdf19ca3194674918d1f35030e1f19517018626cc1e28c6d1e1a3172061ccf718ce036406b409d80ee276c32a8e0500ba26e421d94c700c60f8c02a84732216531405d870b0e7e004467b8c6703ca320a008c3e307723adc008818118d9018e4ed86551c0a01dc02a83b9001a018464e81a91936328478586a918be24f43e98567072e530201fc02900ee03140cf89db008a01541dc800d00c21fec89786dd10f6476470f8e05298e1954004937d00ba5214099870b007e01fc0318c9d173a317c6538f9b255e1f943f18b0f1c662b1ca54865f07a2033a03fc1c100ee0ee43a585c10ae2155426391b10a61018e4dc840d1c3e0034702937d00ee531c02a8815007e276c32a800900ba5214385912f018a067c1dc80610bb6018c6338c8319f60364b418c451c722c04119823908f22a7437182fb14e1018e03b8e0513b6195470f800900ba521438585db13721034006937d298e015440a803f038244bc062819f077226cc75b816918ba31c46f587e700c62c3c344853d215e21441138a0280c726cc1dc800d00c238cc75e8ac70c5e0bdc32f91fd07a2))) (q (q (ReplayFast.packedGroup 6 0x459213dc7fb03ca192c2c089c10fae03340b4813702660834312849f14ee2bcc9c18b4f1c86371cb5a85e3148d03f63fd81e50b02231c3eb80cd02d222f444780fd099604fe4e889cf0b46391207ec58101fa110c175888f05d2224c0008989041a0b2c10483e310621fec0f2864b1382231c46288bf019a05a445e80f70516036437c8aaf156204fc74d8e430e1a2f9433085f914fa2a8c400818104f60dd420a82b081fb0bac4478893000216044e088c7118a1f5c06688bd0226262410680fd08ea0b2c4ec870b027e082407b8f6f202a060420683850f11082643585e481fb08341d884410b0227040668169072205bc1048ac915962ab454c80fd059615ec37c82d2872308344c487fb03ca16041c882cb0e8e1be41e0840d01ee032c010812109ea03ac203828d174e03221c8c9c1019a04fc385870d13b215ec722819f0b6a17ec2e1859f1252356c009413f9562390c5548a9d155e2d443eb8169027e38642bd82d3869a03da165c231047a0b2c0c0417181b61fec0f28b37155a198c4038a6c82271fec0f2864b019a05a49c189ef0c4a2fa45bf813716ee2cdc556871914da201c11e8bfb03020b4c145400190621fec0f285811382231c46287d702d222f41148027094e17b407c800107220ba4447938313de18ac3128a0b17d22dfc5be8a4d14fa2ddc5569005153e11e43ff8f2d1746103c0b8827902260fda1c8c00101f2009c25387fb03ca27043eb8169072227bc47d8913122a287c0c08393047a0e5423c8af914d90e565df8b7717822fa453b899915922afc905845487232dfc5be87ad153e3b845ee844f08f22dda000c0f9004e129c3fd81e513821f5c0b4800105d608dc1c88627072a287c01381810726099c55d9178872b23ec49489ef038a2dfc5be8aad153e29b461084548723129c4cc9383147223ec1338a1f030107de45e81670ff603bc2f38065048211942c0809d044e00240fb8de9004e27043fd81e50fae12c45bf8aad094e4e0c5c288c7118a05a407c8c4903020e445f48b7708f229b45d1880301ee0e54131809487231f5c175823704e628e20fbc7fb01de05a40b380cd0fae231c03285810482079445e88c50bce11941138009099602744e08de901f207dc579899917b629cc9c18e43152e2acc5998d8d0942105c2ff85f90302216c11e90a320c229b4131802528fe0e4420a80f6882f192c0668169026e04cc21896b5148d07de1f18169019a1f5c46387fb03ca132c4e088c5117a18a42ff802114162fa45608ae516ee1c640fb81810bf227bc5bf8b37155a29b43ff8807082e1abc32e41f78e32189409b86290ff6079442d823d14da2abc5548ab11b5a36347148b2f2146418477a89ef0c9a098c2a184a10bba51fc3d881f701ed17fe3eb82eb046e17fc0c0885b04d2498451c8b488bff0bac4e085f913de2df454f85e08bf320842d189ce8bc3413c22744cb9382189c3868a7727062c7425484ab14821b8a125c0ff0242092a092c74b05f615ec4d096090fe2049421f4465871a37a407c424b869204da120c7fb0bce02ac07741ef972652c20d4c5bb2baa067a0bcd14d1e2a58a42da41478d963b0209fc8a10dc60bac319824a819f27044898915111a1b9c0bd817917a901963fd85e701de0194055ce81020901963fd85e70c9601940a8813280cb1fec0b380ef0bce0194055814680cb019445e80cf13ea50dc09f81ef037504fe1bb8ead047604fc23240cf819e051e0a88136819f0334115870d0ff6079431389c7118e23143eb8169117a19fc4fa89f3286e051c00985f512de215c2f680f903de02744428181052a17e4013829309960a7a055c0cd04561c3435487fb03ca059c4e385e7118e23143eb867f05f605a447d892d124a24ac04e81a9002607140558b0f168217fc87380cf1bf6060429f885b16aa20da055c22b0c5a059c4e381691c662b1c56682931f5e196c5388389053e02ac120816f041617822ffc7fb0bce24940d480cd04561c3435481e50c5a059c4e380ef118e1f5c33f82fb0bfe20047ec900d16022a743718a7109220a7c1cc80448bff249404e822b019a1aa433f82fb03522c3c873853f0c5a1a3407f8dfb168224ac47d87d702d220dc1318a9b004e2c6400545f9845619fc17d8b0f21ce14fc6fd89c70fae033438680cf168218b40b48295004e3e2c47d915f106e07145aa41efa0d23a0c0a381ef08a2004a2f6c8bd1bd10a4e4e38ac705261634371441b8a7e147c51f4293958e2b34538839917f1094620d839d13ae58141ed849d048e09445d390830525179e0b38157117e039204cc8650fce0262148c1fd052222d445d801911ba17ec2d445e58aa63f142dc45db80aa02f41b6444d969a2b1c4cb89951322227c22686e88baf150c1e1cae515d22814ac383c286ef07445818b66841f271c59f8b4516823fbc7658ac7169a2d74406889b1b9e10f452c895b0b1a148c10783768b973a84347848308f902061c4937d090a02022e2c0ef05ae0db22acc167013a0ca43ee93828a4f0e3496a44b390d62e9c298415f8a4e186c0af44538fe60a3425943619f960d842ae43fb934e0fea1bbc33d08a5065e3b0819680af189402b405399320dda028c05300a1066e436819a857b156415e412d8d6604b2298c34d0a61018e2a680628663271c198449182a2124222bc77708ad) (ReplayFast.packedGroup 6 0x143c91b400188c2000202cc22902a20702001c7e50041000600080e501de112400140059e6613041bc844528fd000e00082cb024a16041158167138e026404e87dd07a2055c46188c104fe03bc45e80030476001407b8f33020a08ac066816702d237a405f80f9053e5a0c8c383ec800b001409086bf16ce0a242688ba70d42152c0759188800b1afc090834d08020a244a08b1913f5000e092858100020b2c1158167138e026404e87dd07a2055c46188c104fe19fc06681050e1a189c02a88fd01de03940b488bd02c229d454a8a7716822d6c5808a99169e000c353828b000a198c06580590e961d4c3a7834d0416029c17080db01f2354c1d085352519029e31388fd0fba271c52f8ae31462029c374858d0042150c07c8b3f044202a642e8180814f271c370931702fd0166065822b0e1a189c4e381690dc629c40b780a9034615cc1058ba7069a0d741f683b301920eac14f400582ce02740ab867f0006189c3ee89c7152a2a6453a8aa90e1a23f407281690a36195c00286e314e216342c5852515ba2b8457180590a8605cc0bb883d146209c425240058d4e059c04e815711fa1d2c3d287a3069a1fb46a98427030a20b407c8181078a258411882a3077d000e4e387dd0c4e29dc5a78a95153229d4580870d11fa05a4806865f07aa1d4c3a782bb000600142c684f70dd2228441e81a3068a029a15dc51b01ca05a42928add15c22b8c02c854301b62cfc15d80f887ab189c4e386e314e216341ea427f819a0414386862700aa02740b4813705f609fc0dd813307d6229458e8a7514e22c0432f83d58a4a068c1ea43d182ce026404e87dd024a160411589c70596000407280cd12920fdc02a81050c4e1c34077904102a2391409b82fb02660f441f585b1114a27fc3d48b8687ef0004072844901dd0f4606681050e1a189c02a809d026e0bec13f81bb02660fac4528b2b160a47ac2a083d087db08ac3868627138e1d2c5b38a710dc6459419d817b16950fae0dd8133201900de14580370265026600080e5117a026407742419bb60eac432856e824b049400080e510ca00040728125117a09020b1c20302c50c062c285ba85330a1c14c41538942219c3f383870a5604640138499094e054c14f424b819a05a409b82fb185909063f38f1901dd066e0cd899d048211b20cdc87f1051049645e800101ca0b2c180819b024a059c04e87dd0012276c113810500aa270406686270ea21c340b0901b27062c3c0fa80ef086e0e1443c90d301f225c414f810b094e03dc013824b1be10f3ea0189d10b46501a18fc7eb21fd0c5609b82fb2c85066e18a819a82bf060404e802704de00244ed822702ce270484e82ab16fe103420983931fde03dc23f839f23da0f145b98c2526760f6c42b853d02be038a18ac167019a0b2c1808055020a02744ed82270012060409287dd138205a431387510e1a29dc4cc938309962c7425584a9063e0c5453886e302fa16342c58b551472012a180c30101dd0d1e3f6902e82eb0b6c0ba42ed868e0bb2180c00101ca123c18043b1813a055c0b38181078a4ecc1318027096a2ad41d283cf08150c068dd829f000203940b389db2106125c05e809d044e0c047b481f4860303342d2875101ca126c38589db217e2df4563830103aa01d21cbc229041a108c736920128aa1bf21cac63723f10e4605e809c83cb16b40f24375abb2071a1aec037013a1fac295854b0812209c6ab818110ae4044013434d974e47fc34f844b07d900de3f388650856483c2a98036864b15ec6ed42e1918623045bb42cb859603ba169d07d1ae60d72165c8bd21a6119414f42b196021d4488442a19316265c4c88751201e2792120c1950b4e1fac4d041f785422c02027c4b508d6013ca9d84eb21960c920f2c5a300d9071e7b59009043d066e0cd80ee800303bc000819b85c20a7a092c0ef117a04fa067c64b0516019643585308003019407788bd000203342c08751027d01e61ce8124800322f40b388c5118e1fec07785e700ca090423281e50c961f5c0fb800100f203e408980ce82e3167c2c88012822712540269557027e066c4ec81bf0b7a01ac12d90211f965a2207ec39d0942515c2ae84191cae432418540cf8c9616044e08137026608343128a95152e3e3c07f80cf0942395a067c9c114ee2c740668169117a4e0c09f870d019d01e600087fb03ca192c2c089c1118e23143eb80cd02d203f403c8913122a044c09b8133041a189453b8af31592390c54b96b51f1e2efc5238bc1039e1152089c915122623ec46388c5117e03340b488bd02e2044c0e38a1f030208f45368bbf17820714228886b1dce2e4c1cb801284f7082407b41c7922a244c3fd81e513821f5c0b48aa915622b145ed8b2f089e11544ee847508f22efc5e089d9038e1c2c1f587b48227189c09f407981fa00042c089c1118e23143eb8169117a09ec0b882cb056226243158629022627bc11b8b7f16fa2ab454f8b4d14da115402c8a0f15ea299403c8f96856315ec3fd81e50b0227043eb938305a61c2c1ba8aa9069a0ac407b4375958a2a2a169c9c1019a082407b8e1916022b142f042cb8ff607943eb80cd02d2132c10480f72d062c2c55982b19ede046c0c041719382231c0668169117a12a4255813f0c4e1c3410480f702e25a0c5a58a5082e31c343138171163a)) (q (ReplayFast.packedGroup 6 0x189c02a85d100d20e4c02f803d024603340ab802701f20e2c0b4823b013a06b4149829f13960a9423e81cd01ca159c09b82fb02661f5426692bd07ca150400642a5853e0e4c02f803d02460334013858103ea1d4443482c10fa621fc4134293890a364a0d6c09d04761cec08285a30c4e015438585b1019a009c07c838b007a059c00088fd0fba271c53b8a75163a2d3c8a890d3008b16344e38001113a2c043138169053e0bac1728b13008a00843a9865f01721e9c23c81ac851300f44e741238246285407386191c8909c617c95cf057e16ac86f42218e2e496c32e41dd8fce412203bd2e30fde153445985970b1e162415f8013281a01da0b6c90b0aed029e1ee90ef0aee279203ec7ef126201f2046c0a7116500ee01d808d04e1048eab689d9070241da053c58900d9025604a87c8807b0e4c02f803d01de01fe1c282a51df1017e01380a701f1016e2678e44807b03e401e80e506da22f40138393081a017c115807f019a016c0b388ef03f2048c33f80110476035c0b6810503ce3914094416d82ae027447e89c7071605a432586270e1a058453a8a95133249d49aa8b4116662a64290851f0bd204c4555880d15ca0f9c6188baf1409048e02f822b00b6059c4e3803d03f223bc206839300fe033401380f90716055c072836d117a04dc0e082fb0c5a29dc5398a75159a2cac6d68b01161e048c0f9816d020a04cc386865f0f661ec41db8957101905b602386cb0252391424b932309b6139c2e79137028e3e54288887322aa27da091c22b0c5a011c05a81050d9604a42cd8e4501fe173c2f59136816b18b438686a91f1e197c07f907080b710341c9803d00be01fc066822b004e03e41c5815702d203941b680ef05be35bc02d8105059a080c276862701ae02742508e35097607342ec829f026e0bec09989cb001901fe02382070da208840708c1306a2048c05a405f872600f402f86d100fe038610380e111dd017e114858102ae03e40b4803d01ca0db445e8027072610340fa80cd01de05b40ee805f02ce2f4484981f90136092c313862d0ea204dc07a8fd7203a00cc5bf8b7d170202741f08fef158e2d345af833f061e0d4a125c623008e22f40ae81050d9616940a3867500da146c1c0833522960b641678b3310e6098c6f090a1013905760b486250c5618a409b8033013a177c1ad8ecb169a4db44068841046e0b9c5cf409b87162b3453a8a7324ea2d6c5be8b3316a2256c7eb8d69101a303c44e8841068208dc284405f82da0e4c013803d01ca160411480ef03ea055c07c836d117a10346b7805b11be0f34082805f0b5a026a02fc1dd019a0e2c0b488bd0c4e1d44386819f013a00cc09b813302ba155c02f8197158e13f4566419f8faa240c8d6409b879a080c0fa804702ae026c0cf86bf0af60b8414494fb0d3616d20cfc29f019a05a41b6813705f604cc3128f1b058221a45bf8b8110e63acc5af8f9506921c6c1b4810d12c6256c3d0860912162f020b6c393007a160407781f502ae103442b8567006605b40cf81dd938227144e18167053e35bc02d81c3840616b404d419f872600f42b3803305f604dc06682290b02009c07c838b01ca0db4206815d1c662b340fc87fd1ade016c10183cd020a04cc7ec86610e16032c86694bf038505b609b80470c46189431681050b4a0f3436586751ade07742e485ba82bb2c3c5be8fd71dde059c1f28d6f06920f3408240e1844223cc2e78eb88137063477881c30b0a03842c7819e802f1afc02382e1060205b40098017037a308a01ec29301de009c07c841101ee026c1c989d509320d3401e956d06f6004c0f58de6807b235c125809b069a16040b3802701f2104407b89d504062f4424c822903ea58ac16584a102ce270401380f9082203dc1c58393081a011c43f80e9184604140098301026e0bec312855902ba00f21a6c02701f2104407b89d50406126420684ec8603047c17042bb976a0aea170c6bf0b35092e07788e1022d026e149809b022e03ba110c381066e55b208bc9d5093204a204dc293004e0e4c206858104421e6c0fa80f90716104407b804710fe026c08280ef11ae27540b389c10495023e023808f0066153c35f809d022e441c2c1917306d2433c30385f112be100c0b08b5a8497080c24c8229011e02343fd84ed09421354a01870b037e092c35f9106859722f402a80ef0ad623b425390830577500c14f422184420332152c49907590a4e47080ee80bb0e149a6911500b901f62cb88b280a71d743ad89e113c62584afb834100fa014a0b5c5890b7502d60b58be30f95028e24c811881371b2c05a809a802f028c00b42898d7e15ec0b690cf033e3db49b2857c812b0254442838506c6045c493803a84e322141c2808f0c2a25cc08b426d88b2079c1bd84c3247909a62eb8b7482c706340cf409f808e14ac0b1809e83c31acc92c94930aa640fc024857d0b9a17d431041d582ae217447e8581026e03dc0c781f5019a0bec2ef957b1f5240745bf826904da0a9452b8fef02924e1c08140e98a6e21fc07781d5187203a459c882b11d614b2074c0ef03aa30e40f087eb01d227544e742219d4203ba0d1c599060105de20a83cb01f105ce12790b8824b4c8414f40c98c4e05a4563829314e20a7c0b7847080170a1c00540038fc6000a000c00101dd029e20880f68133) (q (ReplayFast.packedGroup 6 0x18940ef82e68117154c40c841f00690056245839f20ee166473980150116038c1704321938a2db218dc6270a4249b2046cd6f01190c360c68ef085331f9c433902314260d9414c4301969a05848a8858705e716742cc857b0b750b9e6aa80f685c35a24aec927c85b304dc0e0802707162c12166c9e913ca128447d84dc837b19d42948533037a486416642cf8c6e1ac43bc8296859b501c1d5820b2502275a0ded219059a06f42468fa103550b3601c8ef10597019c0d541798ae205e433b426191620f4a0ccc65313ca1d4467a401585ea098451b801482f315c40d481790ce9022e00c927d0332022c8798a36831338b40c44297ad7a1a7a043c3e3007a125404389d683b307646f9420b91e6082a12ed4d902d2033407281670002027447e820e8493110c14f420b80da420c33b81bd13ad05de44580010096082c17581771681082e0b48a3516aa2b9c2a1883c83af04143138055138e222c000816914e629dc9c18b51163a12ac44e80b90e2a2c4a0c1c02713b608a414f82c5270905de5a6933481e303c404e886b0c3e41dc474838312f1051e42b886d0c9e0602078c831009102ce1c6829e80930274024888b000203c407b80b31e7a3be2059c00f03020f2c4ec965f1d4205dc07c8475053e2eec0724049813a03c400780490302187c4e0890d1352276c44580010fba05a438585990e6641dc50a83210e720154082830d070623a43be862712f23a8442b80e5028e1f0c0c1894706760d941af8339046237745998e291bc2372c53a8a6924c2226c99a843d071213fc05992d9053d060e07281050c4e01544e0890d1352222c00087dd02d21764300857d0a363d2c8a5927509ea06645998e291bc2372ca7e91ed24c24cd401380b316e20a7a0a3c1050c4e015430f89c1111600040b484ef0942518c00987bf0d4e1ae409b81d70ec20a7c4f7938307360e645be82970ae61132078c9c1121a1f740788e4505e6060410a861f20ee051c1c188e910ae25e20a3ce81020a015410385990306189c211842f004e03e41c5856481e3187439b80e6817b02f439b8248817b033405e875101e102f64ed81f5019a270404e89a911160ca405e8105000205a44f28b7d158e2d3499a82db01e20584313870d07122c4c372829f02de121423840f1845607d406681570b02270411380bd020a0274165888b00021f740b485b101e22dfc5be8eb3169a45440a386230af61614566813705f604cc10590a5054e1a24058853f0a25051e0ab809d11160004115858113820b2c0788b7d169a45442c38b7f1fde19bc0fa82270b461f742dd874b028e03e424a89d711d6039406b880d2142407414e802d0301051e2d18157013a222c000822b0b02270416580f116fa2d348a885870b761d2c5bf8fef0cde07d411387dd139e23ac07280d7204e2034850901d030208c41318369008e10e416740f1845607d406681570b02089c2d1809d2af63f5c09b874b0af606ca05ec73b017a0274035825d1d02055c47e873b0596222c00087dd138e0b342c0822701d62df45a6933505b6051c29986cb05b219f407880f885b3188c4cf91c1159a0a7c1c592d9096a009a166c9c71d02055c39d809d059652143e78a1b036e03e407280d70ba6173c14f8395071a04dc0dd862d26aa3c34365853d0302011c89b42cb80aa1cec50d85c481d703340fa8d650b01003639d800d017b15c40a3400d817a003408840bd8e7601ac05e8495085e03c41178f4e801b271c4458e8100d6097439d80f9028e14cc0f386cb017a176c311899f026e0bec075867d01ca07e4065827d0252107423a8485001a149c14f427d9116055c0fa858117a23edc8d08b7f053e19bc53b8bb307160604048802681d701ac12e81c1072e108c20e84c11e6607b44ce899f01d627d442591c284bb1cec36382071d72173c4e741b3939e274c19b85bb0b6a36ec0d9425588fe0e7c1ef83db085a2b5c7b541d7826e03dc30f84a1096a0afc25d81d7004e08a42c0847f14aa04240c0905d08262c5c55f83f504c609bc9fc809c843f171c2d7421d8fce21942a9827c80bf03dc013805f161a03e20e2c5810fce21942a98851043a483c1b188fb019a059c000821f138203bc12a8b2b169e2dfc0e2802704522dac6b489e52116094c14f875109420464242818d08dd07164e0842b01ee2e9c3f388650aa62144907836311f605a412f8ab50d4a0a7c3a581710b7e1bcc4f281c5130e02e212ac7e710ca154c428821d085603dc5d3920f06c6192c02a8b37155a095412f86a52a3e05c447086270e1a097212ac231004e2dac822825501f10a9600081670b02089c04e8009217e1f74a7b8a690ab6226c99a875d068a13fc18d42939f9e267cb0d4087810e0a4c0c0899f0826582407b8e9109910a4e2068087252e060420980f680ef23ec0ab8bd1120601dc04e405d870a13ec442805c8513163c3fa88b284eb12b448c827508b500f61c98289007a025402f4289801a03ba047c1ff0601005e047801683d7189c0cf41ad835a369413841ad933a1fd40ca8470801b0034722803d08c500361c9805f007a048c0668047004e1034144870b0e7617342e88055020a003443980331ebe15fc7a4813703820bec099853d00263ac40ff80cb219a07ac06084ed098e12142c081f5053e129c4e284d6801b0a2439d81050b46) (ReplayFast.packedGroup 6 0x161c9b28f6d0dc615f458e8041150e0ad200fc1f50b02033407c815705be05542628227013a240c00f87e9061a0a7c4e2808f020a160407b80a305625a0a00fc155011e03e40aa80cd0b0207d416f8055020a1314113809d01ca0a44039829f071a271406b815712060a6c33f816901ee0a2c06c80530c5618a41348b3316022c9c5ac8aa914a6088400f811581b21c6453686f30cba211c11b875b100e012c6be833f1701007e2bd922d02ae131404e823f0c560364039829f071a1f5421083e3053619fc0b4880b102e007c45e8a4b17d208dca9586f90a36194423a884713ae04540f28145070207cc2748a3b172605c42a784870dd909a64e28e291bc23ca4876826880a71f54481819f14ee042c3ce8b5d16fe014c4f342918faa055c48187510c4e1c340f591a105420a7c0b78b7082ab0b7c082805503ea160406680f902ae08a401e802702aa0274481829111ae1fa409f89c30ea227945bf887f166e209c1a396830a5603dc1d9809e8523055c2c0809d12060e2c0fa80cd02d2039406b87d503d606b414f89c5094e46a41558b7f170209cc3378aad14ee2d7c11f87ff17d215820f5c9c30ea207aa0aac2df01f200cc114810503ea160406680f702aa270c3a8968316022d0c15e428383ce391435980e506da18dc0ab92590cee275c28d81bd117a4db414f8b331c5246a2138cea109820e8c4fa85cb27f502069be84bb010107be26089f527f63ccc8af860312820d643e7909303de079c722426d898e4c3c115892f0fde50dc14895d10025094eb5482831be22e6c80341e39e6613044fa860303da078c9fd894122be0ed41bd94b709122fca0f1c42109823ccc4fa86030d1e4d0c6e4910b0182078c2238405100a13b462988b90b8e39120f6c4211e66004414381ec840321cc239419b85be1f3c84986b303ce0a5c4798b6704da45ac37740f388320e74079820082ab1fbc0aa88730aa6167c2df418d890a12d45b883a5031a05ac4ea89cf03ca094c17a819a82c7235c0b181e50b4609c212dc5a504b6481c72285390b120532178c7e911ae2194918880f149224c429a852b171a16a445c4195892a235c3f49207279a12742e385bc83272dc41d2816b031a064c4ea89cf03ca16ac2d382f105ea004c0ca8549063d028e3f4887f1492094c0f280a2861b121425a8f871b410bfe29b8f7084e31fa413885970b8109860b185ad00f9048e0fa81228147028c903425b8fd2235c59c40e386aa0cb2035cad701c6096c3fa806b117216f42c7424d86c217cc7e540f384c22e4c3dc4039892a03cc2d28038820f0134aab81e72a0a041a100c419073a09845c9824d04020cb2130c7ef15ae36941308e9081ab035447c42a782e20a9a0b5c4b525b1023e090816b011e37c428e416b8af21afc5d38d5680e7121425a8b71074a3e1c87a92d905fe01cc0c9818d032a16140098d6f00da1fd4459860302d50b2e3a587510af61a7207dcb71243203ea0c4c4210d66059428b82cb0a0d03ee1d28b71096a12147c390f501f6420c0c4803880fb35bc3f789cf00fa168c138806c838712140e1421993861c3487780a714c20862159c6270e1a07c20bac9c1056623fc25081751b9d02b631b80ac85f312147c3839f1ada43d4aec83c6859316940b141878af608bc212843f0b5a168c40e8432811b02340aa893302e105562bd84250fde05540c38c43272a163c1fc42bd90e64362144c495073e28441ba8f2e811b10b424a87ef050a08bc14485ad15a657a404642458af6163c10fc2bd0a3106b60d68163890a058c01c830d0b0906b624285ad0b4635bc03682f9070209140d64163890a275c01c81630b1e165c45583ab057e4b62096c1e7025a0682091c4b90ea2138c66740e182460d440704099876e0264210811b0e860eb43e3873705922e4c2a786050d3a145410f43b78842107c25e83a71be20594164899d133e1a6c8e143ad8842184c30c83ac858712541ce9459074e41dc20f83cb05861f1a1d6cb9305910ce639980e1139d0abe05b842f040e0e3a04cc59905e6167419c87c70b86026202dc733055e016c4e743238ec2417496789ee842f225444b832308ee113a03dc07b042e117a1d0ce331d96125456683891b020f643858231203e0f2a00ac0151b810e5e2cc8a1a869f270c1f187610aaa421c1a784a115aa312c826433788a63a4200ac73906a200541ae41b18d62183431b87330796013407984cf03610a3e358863719aa183439982df08ae2e4c009828f061651fc0f38e1529de424c48d42598e6609620d4c7331b820b7c2b8813f1d420abc19b8e491c8a06a4723431b9c1622720b0c09d004e08ec1c58160838f23242908a25063506d6a0e848b073e0d7477c95a3036a071a18ac58726b90a9e0b585b50b5a01b210cc6271c660e5a058c9c1019a05a409b82fb062a1654abd82a701622dfc5be8b371d662d348d19249266a226c29f82190a250e5e563865f02fe29c21cad41d295e07920b5c5a302d50e4e2a98fc70b710da698d85ad0b464a346c9436386a60a7a1aec48b13a10d4ea0183cf0b5a2752001c6271c663af456395510cc21d1c198847700050d3631387152d4106ce2cc857b0b3a06ca1a5c8650aa63f1485c434193861d942f186e2867315ec2ce869c8653154c6ce42798fde21cc1a54217842e09e2173c105026e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c24a8129005607d40668581098a1fbc11780270e1600b404682bd084a380c07b828b13861d4431388fb174e098c4f2906516fe0a7c59b9005033a197c0a1845e805700cc750801713be035c18e81f901ca027424a81290b020e5c4e18bd102ce00040ab867f00aa041400a8627053e1ae416182c5030649d418d93550eca1d9c18b82e907f9005e00b8ea1002e0d4400b802b020a00ce358863700b500ae022811b008a005c020858102ce27040fc8bd106da1ae40198553036600d4045887318fe189c3a5841f0eee1dec6218f6507de00ac0c14045802e010402286b901310116022810501ae027400b80410b02059c4e081f917a20004072836d01f2055c0b4803d004e0e2c1808ab71682191c8508aab0d72038407b8b970366189c18d8a7724ea10a45a7851f062610f48a881010a120bb49c1404581ae027400b80410b022f4400080e506da1ccc358860d0c6e0ce433a851b168a079c29e94ef2126137a020c0f9045600441a892e51d260b3c0b3803d004e128471a816107162adc1f880ff09b1005e07c8157019a005c11585c503c600440e68027013a00040b3838b0fba271c47e80410892521408281290e16189c722848514ee29d42d88b1d169e01148a8404182ae005c008809d039a059c47e822b138e1f7407c81e3004e0e2c00085c5019a039406b8041020a189c386831b14ee29d4154927505b62c745a7853d0a3614848a880450b0e07ec96d4041802e18dc0cd4017803e1604020801704720a6411340178082007c07c801700a60154082808f02ce0a6404e87dd0e8610843fd829b0b0227045e8800103ea03340ab816901ee052414f838d023e019c5bf8b7d17022ab453b8b4d16be4cd417582e905ca2fa453c8aa104860dcc536850d12bd019e43f857b2a02270485f89e70e9612840b287eb0a9614ac4d086a510561464503812707fe4d942d083090afe004c1638366802f01042c0801f17a2059c00081f501f2055c01e80270716014c033887f01be10e405e86bf087601b4101814f037e005a06fc09d0fba041402a802707161fec14d8581138207d40ab816901ee037c14f84a7176a0aac5bf8b7d04e62ab453b8b4d17d2411499a8a790621037e0668581138202743ee8105004e0e2c07b811f06a5019e0828027071616040b389c117a207d443387e700661094701828b04c60714155882b105223b40a9405381d201062c080df02ae03942c0801f03ea059c0668067020a0db414d89c1000219fc07c81690082046c047809d01ae03dc1458149053e0e34029862b0c5209a45998b01164e2aa408a880a8293108424284b516e20e94535851725b242c48d783048137035c07281670002055c0b483e11fae03d480e833d061e2e0c2908b2f0de6289a020c15701ca160400f8bd103ea059c0668067020a0db40fc89c1000219fc07c8169007a009c1c58041013a035c0f582750bbe026c0ae862b0c5203dc1ad815513261d740254041804e0e2c08280e5053616044e081f5019a055c0b48831006621cc212855301ee2e9c06c811f00821d2c0b8859f0b7e3f5c19d881906be26743f88b7f0292029455690050f5a0a7c00e855f08bd052625b92d880830a2c2a9843f01fe310c1fc85870d2a21040208b4f14ae05220aac9c11fae03d45be8b8306d62cbc3798bec823f189c386810a80cf160403380df8472035608d822680cf192c072836d0b02007c0b389c1000207d406680f902ae05a4033811b011e027406b8189094212d425e8b93164a0a7c9d08b7f16fa2e043a581710cde2b1c5a68b5f067e0f8407a823f05d6119a033c6370c9603941b6801f03f216040b389c117a2000433f81f501f2055c01380d5013a035c04d86b303ce391406f85a504160a0c4eb80670872092a06fc00102ce02742ef80cd02d209743a886350c66150c7d48ae504e6281206ac0330c6e039400f858117a2059c07c80d50b4a1acc33b81bd02f1035607b80270c6e16044e081f5019a055c3a88fd716fa2d346e782db0d66079c70a855301be391407f8c43144211c414f401f81aa1fa408f830d03ea007c16f805503a6089c46b82f10af60bf42958244823f03543f488d7003e060433f81f50b02033407c815702d208a401e802707160b7c02a810503a6058c4e187510c4e1c3478c885705e20274481826f13ca15941558b7f16fa1f7c25790051fde2b1c9b0883b14e217a41a080af0785035600f81f5019a03e41b6811f05be04140aa822703020394199867f1062072421185b901aa0e4a0e4c98b1312261c082823d111607d42c080cd02ae05a407b828b1ee6036420a801b202a311446488cb00e62abc5548ab115661c645f28b77053e36b45af8e291c862cbc5728aeb1022147c2a3859303921d743ad879d148a2bc20e4c1c910e2291c30485ee83932534404816c82ab160407c81d3090a0e948d380730566051607b8b012d05047e07c801f0302039411e833306da07d42c080cd02ae05a4114803d004e01d41c582df020a047c04e826f0faa0c648508b41168e2d247658ebd06d62cbc55f823f05aa0efc3ac936101b6195c32c89e10391047e2c0801f06da07d411481d305be0414242803d01f20604072823d019a09844e187510c4e1c3402f86bf0aa6051449888f9057e047c7c38ba70d4105162a987ef06660ca413181fd1176) (ReplayFast.packedGroup 6 0x4143128055084203943b081d707120e3407c802d03be0e845878b7d0645011e0038137020a189402a8157001a027448189db01ca1f5406b816906a2033417d813303ea134c71081ad0a7e0a7c4e291a113ca067c07c8b7f17022e0c1cd8399005a19bc59b8fef16be2cbc50480f72346418402886f3145100c6072800d013a1f5406b8007026e05a40ab8027008e00040b388fd00621604115862d138e011407c803d071600841b682a9159a29cc93a864b036e150429f8ab716a20a7c5ff919b09462b7c2914021804e011407c838b007a08ac4e3862d02ae027447e87d500aa04140b082a914e6266493a8b410a7e36b455985211556303c01083bd08ea04a2022c495025100c60ab800d013a011c0b388fd0002009c06b80e5000e04dc0b4829b13b627040228067019a0bec0fa8fb71f5209d480e83e116fe2df4139830f1fde2d341b9938710822a8455280890f9a00c480d40679382055c47e80270faa06a4399862d0ec2370414f8183096202240158b7c808b276c0ab800d013a011c0b388fd000203943ea8007026e01540828625008a016e066813303ea134c0584045808e03940ab800d013a059c47e87d500ce01540b38001004e001c09b80f703be0424029842d072e0a24162804480a7015401380f9007a014a023c02701ca003404e87d501ae001c09b816902ae011c2c0822b06a20b7c241862d019a0bec0998055020a0a7c16281c70e1a272c7a9841b010a0b8c56684cd0a8200b45998b011682043c08680f9047e0d3427c404785be276c006809d01ca001c09b815700aa04143128351019a0bec0fa84d3035a0b02022c9c3008900360728007026e05a40ab883100b6033400681e3050e02442c081f5053e2714023800102ce07e45e88fb7070e0ea45be87f30fe23d6ca378b4d027a029425080ff108222740c7869105d6458a023c00d084209e2006c00700b60bec06680e5026e01ec0b381f9012e011c2c0822b13be04a431689c706da3914242800d031e0212023c0e500b601ec000816703f2025c4398027019a001c09b815717a227047db8b7f16fa19bc8028eb3169a210444e8089010e10e4023800d0d960f34825806d0a360e048608812810f001c17d80cd106204dc0b4818f01ee04247bb8849229218c42d29163045e021c109936101f1025e4398027000e0bec066813700aa04140998625012e160411589df01f21c344e3838b05b2042c5668a95201a14f407b8b0f1652390c28d8439008e1e7c05a4097820a189402a80cd02ae276c4e090a504fa042407c802d01ed01ee16f805b040207d42c08873004e001c17d80cd1062039409b816900aa0414099862501160d249578689021a03dc29e802d008e1a5407c803d0716023c0d6829f138a3c6c253886916fe2df43ed87d90f42401454f8a0914fa117c531807b068a0692047c53d02d2055c4e1870d011a403453b88690a362c745bf829f03f6121423d408d938614143d086e32652029a045c0070266041402a82fb019a04dc0ab8b0f1d662dfc78d829f043206b202dc007026e277c14080f906da160402d842115b20a1c14f8321071a21cc1c3827907521f4c3f98bd11eb612845c9855110a617f4301818b0345016e02d80678da2038202dc02713be00f4140858106da03e40728007026e0d44000816703f22f444e0805303521ccc31687611b82060a029c9c1026e03dc084838b020a077c06c8625159a26646d5831b161e2acc0ec84a7171200741de831305d901163b084cc800f0114003805902a20352022c007008a016c029822680b7001c0f180110475011600380450022014e08d8228808b089c972823a800f001c0a8808b008a238443c956b00ce016c029808c80cf21e4ab588e117a60284033408b892a235452a4045800e3a04022800700fe016e0478094808b001c0a88581000e0544029805b011602344748385110a3bf4722804503ca274a046c385110a3bf472287c912e227643be83651dad01164e18053000e022ca6c805b02a203e408280cd01ee011408f81490165022e1c288851dfa338a02dc05b008301042c0404f890a013a02dc053000e016c0244067870a0c1c4b8930906ca1874722822d29dd0126024816680b7010c0034053800e21b41c284250aa63bf45d38e4500a624a44bb88190c2a004a029cf371dee10fa022c0f90b0204140fc8027019a03dc4e1838b023d00ce09f88e91df2079479e4017890a0afc2774007802e125404b8017092a001c09686b303ce555ca2c9505035500ae5a68840800f00cc00b849502521604072802b03ea033421681570cfe0a6c02a8105005a03dc1458289008a027404d80d7006a1d2c003857b2aae516412895d91c920fe2022c017085a00cc0fc8495025200ac0fa80cd02ae03942c08bd1020a00b4144829f051603dc02a8167138205a408d8027058a2ed45bf8b7d170629dc5a68b2f0c4e373c0c382e905ca08bc3a5870b0de628b2019c0170066041c096403381ca005c24a8129005607d40668581085a055c33f829b00aa0414019809d01ae00b414580350af606b4003839d2aae51641d395d9054d001e2c0829f138a039404e87d51206041402a8169004e0b146b4827516fe2df45c08fef14ee3b845af8b75155618a40038501077100d648189c30ea207ac38689e51b323602019c10500aa)) (q (ReplayFast.packedGroup 6 0x180c003827101821f9c84a80828053002c066800702ae07d42c0802917a200040b389c1005604dc01687511fae2df45a6843503a60e941a5816b1f560272016c00706a6074c02a85a5176100ae2c0802902ce27040008bd103ea002c066800702ae3edc5be8ac7169a10d40e98b71074a064c0b7816b1d4e0b6c386933507220412014c58103ea03e400580070302055c46b87e9003e04dc17d80190c5a00a40e9829f12fe01540448139064e0bfc04e8857171a240c3cc88b51b4a2dfc5be89451fde2b1c19d9261270e598c030817d02f6012a014c58113860bec09b800b0fd2235c0fa87fb019a05a424284b516e20e9487a89d700c605bc385908311f60a840828b6303310066003816304b601540e9400b819a001c0c0833301ca002c1158f33008a0db407c823d001a00040b381f9101a2ccc59d8e43002e04dc008800503de03dcb418104802f08ac33f862d07462f6c0f4856d053d003679984c113ea180c11589db019a001c0c0934305be4a7c0e6811d0caa041424180f70e1a0a7c20a838d1889002e0728007066603340ab81f50b02002c24a804d046200345e8800102ce07e40078fb7211604dc25083af01c60c2a007cb7f16fa19bc5a6880d01122102006c58100160e74003804d15ae05ac14f89c504621064aab849503ea039419980cd02ae03cc04e8903001a04dc083824d01260154082828b06fe00d42bd922c801b1f540658495019a001c0c0867f0eae27945bf866f166e3acc7f794fd24c24e1cb31800d1f9e00e40c780f702064172006c67f00aa04cc0828ddd1f4a3eba005c58103ea0394003818102ae0db407c81d3074a05ac16d800b026e007c5e8816713822eccb478dce801703e42c080e5019a001c0c0815700163c240b3400b86da03940fa800703a601cc3168581138619fc5b8816f074a121407c80cd02ae002c04e800d0266041438682b3032e3a9c5938ac712762df41a7400d890a12d47c383a521ea03ec36581aa801701cc31689c3090a12d47c383a521ea1d5c5b8816f1206067c26982a1020a1c2c1eb80fa800f001c00581c1041a06ec14081ec8017002c00688e110f20e1477e9000801b002c007800b000e005c00c813706da002c0068017005202ec31680070b020bec0b381f909223a044e38133010a01fc02e4029801a0d5a00bc00d000e002c1c284210b02074426090e10745004e2428017057e43dc0094019892a10b452a92f51df20e144428efd012a3914014400d8016010c07281f9001a0064007802b013a009c0038137020a189402a800b0086059c0b480cd05f604cc01688fb143e01fc14280f701f23e6c108402d800e0bec015809d026e041431280550016010c0b389c10002060c0da805300fe00ea015c007026e041431280550016010c0b389c1000220c4486804905f6060c86981b500fe014a00cc00d020a0154005804303f20e1414d8421005602740d382d113be0df41f98019097e4fbc275402b8842001c09b86250016010c0b389c1070a20c4486804905f6221477e8e451e4e13cc25084b517264e0c14f9115071a3be497a80f8801b3a04005c00702ae04dc00687fb001616041158ea10892521408b804505ae04a431681e30102391424285b10b8e174414f81dd1882272c04e800102ce1f7447e831b05ca09fa005c00d000e04dc0158055020a1894016816717a2002c0138031013a234c07c8ea1008f0e2c4e08137020a189402a89db0ff605a40ab80cd05f607d47db90a516fe2df45b1810f021a1eb454f82f70e1a1c5c38c822306c500c60038ea10fba009c4e089db05f607d40c1901b216e0e2c07c400b805a059c0158105001a001c09b8157006202740ad800b1d4203fc85280cc8063003403880f9005a2f440b3802b020a1fec00381370fba00c43b08047163e0a7c1c681d6808f1d844e089db02ae0334075870d07f500c6006807101f200b45e88007026e00ac082862500aa276c75082fb03ea06348d0829e805b00ac08289db001a001c09b82ef11ae033417d81f5005a0274433806f03ba0d1c013808b06924abc07f809f01ed00b64ed800d05de07d400382fb019a1fa446b802b020a04dc016802701160d2495780ff01ee21fc1a3809f104d00b64ed800d05de07d4003802b05f6033408287fb026e055c03880f90146270c38683fb0f3100ae074800d800e00c4006858103c61304076825302b1003601880e5000e04dc0ab802d008e059c006808906da210424a839d009a51640d08b51048e420c5c082251f6e1b0c066400d808e059c000802d0c9600c421083e301ca003404e87d501ae001c09b829b005618b43b0805b15b20a7c028812b01f101460b389c10002055c04e8903071a4704154831b27062d042a082eb05d212ac028405b8ec2059c0008157013a240c4ed80e50faa035c0b480cd03ea03ac7d483e1041e03d42ef901d16fa2e041098345061e14fc5638b4d16be0ae2015c64b13b604dc0ab81a9019a0bec0fa8fb701ea177c5be8dd10055011e16f802d82ae003404e890313b603943ea8007026e01540828625008e00040b3805b000e04dc08280e502ae003404e8903008e00040b389c10c4a0154018842107c61f5406b829b075a2b6414f802d0b320e5c07380f9071a554449f831b161e2d042a082eb05d20b9c028c277026100b64e08007026e) (ReplayFast.packedGroup 6 0xc54ae7400981f2001c0c080e5047a160400180cd0002059c0fc89c11d02055c19981f51766003c5998fb71fae37846e581370e9640fc152400381f2002c013838b000e060402a8105000604cc004822b02a200440e680190c4e055c04e81670d0246c2004c0030266005c2c08013000604cc145805501f2002c013838b000e060401e8167138200240ab81f503a600742bd814b007100760fa81570b02059c4e080cd020a04cc14586a700aa060401386270ea246c47eb809d16fe1f9c01b88650a5e052c907821d0aa64014412899f0f763e8c428951f21ba1002004c013000603e4005802707160334470802f006600dc14f87510011004e0018133020a03e400580270716001c0c080e5002608ac0a881cd0c4e055c89281668027000c0998013002f010c00f40138b0203940668105000604cc14586a700aa03e400381810016009c01e816703f200744e08c49013a033c43585531336188c0098ee7059623ec0c14003804a000c00c801708fa059a00bc105000608ac3138025290a015407c800b004e0e2c0038181138e00c40ab8129022e46c47228497013a174443280168063521400388e12082391424b85d110ee005a00cc485092204a2001c0250ff6041407c800b004e0e2c0668169000e16040018043003e055c0fa813705f6006438689c316c61e64178809c80071604012810500aa03e40058027071603340b4803d000e059c4e08031053e01d425381f511c200cc38686270ea200249138ded0462146c806865b00061f8c3f28b0116fa2b1454e821713dd002600481668063059c2c0802501f2002c013802f008e002c01380cd01f2015408280250ff616040b3802f02ae07d401889c10716001c0c0803d0af600ec01cc09d007246c201dc00b004e033407c8055020a00943fd858102ce00bc0ab81f5006215ec003824080730414314862b004e0e2c003818102ce2704017815704d6000404e83b102be02a413785df16822d24257804b146a3af41f482331446411415b403193820e2c38686270ea23f5c5bf8b7d166e1eb456382f70a06196c19884a4805f23848694025820a015407c80cd000e0604005802702d20394012822b0e1a189c017826d039a120c04e813705f60a7c4e58294805f08ac07280f90016009c1c58007030200040b381f9138e3c34327815710ae216c0a88491013a04dc17d829f261e249424f853d09c90096072810500aa03e406680070302002c01381690b020094021801f02ae0ccc0fa813705f6074c312805701ee00c40e18d6f00fa01dc04e826f1d9a428401784ad095e2d042a08965178100c6312838b0e1a270c0cb855721ce023c04680c2804b1604072810500aa03e40058027019a001c0c08169007a059c0fc801d00620a7c01984a713820e2c38686270ea2403454a8a771b520374721826708f211dc2818024803b16040b389c103f200040c080e5047a0e2c066816902ae0ccc0fa8bd104d63c345d9800f06d643bc4f2862b0c522cf45ad875b00962acc7fa801d01b62b0a018c00b01ca059c0fc8001019a00cc2208027020a03e40038181189202744e0823d00aa0e2c386862700be1d448068147152a147c7218a971532197c37186e50b16004c09b82d90e3615140bf8a6715d1004e00380650966154c4cd899f1eba13948698f1f12d2004a00bc8271ca620ba005c00b002e0e7420c8030806b10640268495000e0c2c2758383204100c60168395143637a424e85d50b7900b624a8fcf22de32ba014c419009a0e74003811312da0cda00bc00b1d02002c00b88e1005203340058017006604143868055005a04dc31680f911c2434c14f838d0062059c3408007013a1f7408f83eb10ee03dc28d84230372209a016c00b1d020334005801700660ddc2c0875101f22384869829f071a00c40b3802d0013027400487dd03ad00c60038e111f264404722402d91c200a643087e7147a37b200bc36d0016001c0c0804301f20394000816703f200a42c0837709823ccc09b8e83002e027459990268053002c0218167019a27040148751005a00c414f8b71234e3a040b780f7020a5a0c38681f6806319fc3a8804302ce2704000800703020e340188e81020a047c13d4031871a059c4e0809d0012409c5998e291bc2372c53a89ef29fa10f431a8633095605da016c0290016010c0b389c1019a04dc016829f16e20e94740816f020a013c38684231d4e03dc6df8b1c805b00a409b862d019a1d44005804302ce27041f1838d23822f6c5798b0f16022a64740810503ae00d4386811f0692245448980d31d4e05ec41f40298066002e003800b0052013420c824f005a2e9c169402d819a00a40228581005a059c0ab800103ea00c43a88fd717a227045be8b4d086a2dfc59b800b2aae032c39a8035826e18b4066810502664782018c02d02ce000401480450b0207d4005804d04ae093caab80cb08320e7424a80070302055c2c281e520fa0b4c4eb809d05f623ac0548fa90f22407415181d4805b00a4022858103ea002c0268257049e555c0658419073a125406687e9240e1cd438581e500aa04140ca862705660c3458081330cbd00a600580cd000e03e4014822b0892521409481050e16391424286271b76174414f814d13960e340b3802b0022001404e832b01ed00aea4281291c8a174479984c113ea))) (q (q (ReplayFast.packedGroup 6 0x2acc3a58ab5113a0eec1248870802b001c0018181047a00240ab898b12f604a408884751f122eca009c00900060a04114828f0419002e00180f9000e0604072823d00120ccc7b9800106a2000c07c800703021054004898b019a006c115801f0419002600490a9000601640048419073a0054009820d006a12fc494800b005a00a2004c009002b000c11381510375002600180590012004c104820c8027000c02c84c11d050026740800301ee004c01980e501f2001c0c08415001203344c58989020a0a2c06c870d0ac611d482040138156000c07c8007030208f420a8009019a262c00d80328013000c02c850b044e1174106400380063a8400180070012125418e83970302059c0fc89c7002e055c022858117a2005439982931b8203dc14f8013004e0b14253841303b6027412c81370ec215a47264013892a1ccc1e58293000e06c40268419066a004a00ac0170006002418e80450b022f44003833302ae0e5c0b389c703f20004072818102d2015400a8105053e189c00e8027058a060c2788a7514ee49d418d87670eca02745808b4f0a3e0bac17480b9055e012c38a80d10cbd00760018009072e04143138017008a005414f8055063a16045e880070666055c0fc8167000203940b4839d2aae013420c8231071e20340078205040e2cccb4480f71b960dfc06380b70125005e00196970011004e74890210791002e24a8035068612f420f813a8013000c003836d00121ccc16f8dc10d02060407c80e502220a7c11e838d1d02055c0d48bb31e1a2ccc59e862d1c52372c5598137008216dc5e888410196373c36f83c1088627ba004c00306a20024072810501f2001c0c0833302ae0db4001800102ce07e45d98b33001616040208281026e19540108bdb017e0a7a005c157000e06040b38bb31666372c000800313822f444208dcf0b0e0b6c00586250c4e0bcc09b400b800e06045d98b331e1a193c5ed8389004e05ac14f400980860db407281f90066059c000810501f2001c0c080030c4e271c009858101e2002c20a80088027001c0c080030a160a0401380c50139002e0b38627000e060400180f1024a08f41c68bdb15524054004c21501ed000e00482df0006002439a80030012004c00585a51435004e74080448017059c4e381f901ca000406680070302002c0138009000612542c087510026055c19981f517a23f5c80e85b316fe2df400780f71d663fbc5a6829d109210d41e2813701ea146c0f040139d02002600184950012004c903801703ca302c12b853b0a562b4a00bc003092a002400992070e16007402181f502ae160408280cd000e0604005802702d2015431389c30ea2005c1628c4f053e215c43284a710d23d1404e87e10fbe2dfc5be8b83170a09bc48190051d663fbc5638b2f0aea4e3c41d91650dca02bc0e7834100960f0c240836f05ba0ab200bc055020a002c01380cd0006002400e85810026010c3a88627092a481c38581f50fd2235c1cf81f10a762c045938a830462093c12b8017051604cc21794a50d162e9c2e385d1043d005e00381810cb6197c3d9851b0196203c0c28f2f013a1034217826f01ee050415a40138006002400e8581020a001c0c0800b004e059c00b829f002600cc0ab81f5176a2dfc7f793b3013a1f9c43281af0fa204641928069026e0bec09994a50c4a42f407b401d892a41040224013820a189c066870d002e1a0414f8167000e0604005802702d201542c08751003a055c0fa8123002621a45be8b8502fa05ec3f187e5158e1b8c589858b06de012a00ec0092152000a00bc00909c2000a009c9c10e1a1d4453893291fad00260058003020a00240218495025207d4009829f00aa05a40138007030203340728157066616041b489c50e1a189c3a888691e8a2df45c08ac716be4594372817d02f61e84596816d102e256c1b88ac280270024001836900060e7c0048043092a04a40fa8581020a033402a80070e1a189c1598b010026032c32f828b0bee124c9098d6f0b7a52840354013892a010c09485810ea2270c082870d073e0954797816f085e29c417c8ac709421f02004c10500aa000c005800702ce07e4004822b008a37a40a880190c4e271c77c82fb0266124c042400983f2059c00080e5020a033400381810016009c0b48055000616044e0800902ae0ccc0fa8bd10026005c162829f094e0c0c5da84690c12182c5bf8b7d001e1eb477082350a25005e003833300aa12541cf80170462484c1ef813505c20d7200bc00f101a5a3c0ba40138012055c4e08105019a001c0c0805500061254005870d0c4e1d440c18fd7203a03d41cf8b7d06e214845a6938b019100264e08105019a001c0c0800b004e05a402a80030066002438686270ea20b1414f818314ee29cc48a8913163a0cc48b28b130dc61b942c6817d02f6012c01182670435002673e81b48007002c003803d030203e40018009089217147408019022203940ab8129053e08f45d984751c4d002600180cd000e060400580270b02002400b804311ae1fa4193825b02ae07d400f88570ea204dc3168013053e074c7a2897f02722dfc04e8fef0321005e00485810006033400381810016009c0b38e8102ae07d400b8fd705761d442d2401796fe3fbc9d983908013000c16f800880270b244e1848513ae0b34385908316fa) (ReplayFast.packedGroup 3 0x59c00288fb03960512006c00d001600240018ea1002200ac0e0400d8006002c004820d001a007c001820d04521f9c004920f0aa621947d18fc50c06097c097400d9d42002e07c80070302039411e800b01ee004c0048003000e089c11d81bb065e003400240138006002c07b8009000e004c1408011261e070421184c1074607fc01f40138006002c07b8229041a108c09085b912a60a344cf84068017000c07280f9000e060420a800b020a005411380030016041407c80e5000e060420a8015041a18dc2c08229047a002419981571316261c4bd8985002607d400f8bd10002059ca44800f16662cf481f946b1b96)) (q (ReplayFast.packedGroup 2 0x24003833300060394002804504520134118858102ae261c000816717a2003c438400d800603340048005008a160411482270ea201e2005c00300120014022822904ca0132002c00b0892002c00180f9001205a44c48987020a0034113823b037608aca428ea1003213040e683790e16033414f929d0002) (q (ReplayFast.packedGroup 1 0x1141138229041a0e740268173000a000c00480450452555c1ce820d044e02b40058003001200140228229000e0134106822701fa12540fa800d01e6) (ReplayFast.packedGroup 0 0x3bc0018009000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h60 h62 h96 h100 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2553,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z775 96),Z3317,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1365,Z3965,Z1365,Z1365⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z302 71),(R u100 Z2690 100),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z928,Z3505,Z928,Z928⟩,⟨(R u96 Z1509 96),Z4037,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2181⟩,⟨⟨Z477,Z2810,Z477,Z477⟩,⟨Z1048,Z3707,Z1048,Z1048⟩,⟨(R u1 Z1655 1),(R Z4130 u62 62),(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R Z2323 u125 125)⟩,⟨⟨(R Z602 u5 5),(R u57 Z2917 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u96 Z1200 96),Z3884,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z1849 100),Z2419⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2580,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z826 65),Z3352,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1406 96),Z3981,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2726,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z955,Z3545,Z955,Z955⟩,⟨Z1534,Z4055,Z1534,Z1534⟩,(R Z2220 u123 123)⟩,⟨⟨Z510,Z2835,Z510,Z510⟩,⟨(R u6 Z1077 6),Z3749,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1710,Z4146,Z1710,Z1710⟩,Z2357⟩,⟨⟨(R u6 Z635 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1251 121),Z3909,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1889,Z2439⟩⟩,⟨⟨⟨Z141,Z2623,Z141,Z141⟩,⟨Z866,Z3410,Z866,Z866⟩,⟨Z1428,Z4001,Z1428,Z1428⟩,(R u121 Z2104 121)⟩,⟨⟨(R u65 Z408 65),Z2756,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z981,Z3582,Z981,Z981⟩,⟨(R u96 Z1567 96),Z4073,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2259⟩,⟨⟨Z538,Z2855,Z538,Z538⟩,⟨(R u7 Z1118 7),Z3786,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1763,(R Z4162 u60 60),Z1763,Z1763⟩,Z2377⟩,⟨⟨(R u70 Z679 70),(R u57 Z3116 57),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1294,Z3929,Z1294,Z1294⟩,(R u6 Z1924 6),Z2470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2674,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z897,Z3443,Z897,Z897⟩,⟨Z1462,Z4017,Z1462,Z1462⟩,Z2141⟩,⟨⟨Z448,Z2790,Z448,Z448⟩,⟨Z1009,Z3641,Z1009,Z1009⟩,⟨(R u96 Z1621 96),Z4114,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2291⟩,⟨⟨Z569,Z2884,Z569,Z569⟩,⟨(R u71 Z1153 71),Z3830,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1827 100),Z2394⟩,⟨⟨(R u71 Z720 71),Z3227,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1321 u122 122),Z3945,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),(R u57 Z2503 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2561,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z3321,Z787,Z787⟩,⟨(R Z1373 u123 123),Z3969,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2019⟩,⟨⟨(R u71 Z310 71),Z2695,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z935,Z3512,Z935,Z935⟩,⟨Z1513,Z4041,Z1513,Z1513⟩,Z2191⟩,⟨⟨Z484,Z2814,Z484,Z484⟩,⟨(R Z1055 u69 69),Z3713,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u65 Z1673 65),Z4134,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2328 u125 125)⟩,⟨⟨Z612,(R u57 Z2921 57),Z612,Z612⟩,⟨Z1216,Z3896,Z1216,Z1216⟩,Z1860,Z2424⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2589 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z834 65),Z3375,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1410,Z3985,Z1410,Z1410⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z373 1),Z2733,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z963,Z3563,Z963,Z963⟩,⟨Z1549,Z4059,Z1549,Z1549⟩,Z2224⟩,⟨⟨Z521,Z2839,Z521,Z521⟩,⟨(R u70 Z1091 70),Z3759,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u100 Z1721 100),(R Z4150 u60 60),(R u100 Z1721 100),(R u100 Z1721 100)⟩,Z2361⟩,⟨⟨(R u6 Z650 6),(R u57 Z3010 57),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u121 Z1258 121),Z3917,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1900 u69 69),Z2444⟩⟩,⟨⟨⟨Z188,Z2636,Z188,Z188⟩,⟨Z875,Z3420,Z875,Z875⟩,⟨Z1439,Z4005,Z1439,Z1439⟩,Z2112⟩,⟨⟨Z417,Z2765,Z417,Z417⟩,⟨Z990,Z3593,Z990,Z990⟩,⟨Z1572,Z4079,Z1572,Z1572⟩,(R u100 Z2263 100)⟩,⟨⟨Z551,Z2859,Z551,Z551⟩,⟨(R u7 Z1126 7),Z3792,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R u100 Z1773 100),(R Z4166 u60 60),(R u100 Z1773 100),(R u100 Z1773 100)⟩,Z2381⟩,⟨⟨(R u7 Z691 7),(R u57 Z3123 57),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1298,(R Z3933 u60 60),Z1298,Z1298⟩,(R u70 Z1941 70),Z2483⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2678,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z902,Z3451,Z902,Z902⟩,⟨Z1471,Z4023,Z1471,Z1471⟩,Z2147⟩,⟨⟨Z454,Z2794,Z454,Z454⟩,⟨Z1019,Z3651,Z1019,Z1019⟩,⟨(R u96 Z1634 96),Z4118,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2301⟩,⟨⟨Z577,Z2889,Z577,Z577⟩,⟨Z1163,Z3839,Z1163,Z1163⟩,(R u100 Z1831 100),Z2399⟩,⟨⟨(R u71 Z727 71),Z3234,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1332,Z3949,Z1332,Z1332⟩,(R u7 Z1976 7),(R u121 Z2519 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2565,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z802 1),Z3328,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1378,(R Z3973 u60 60),Z1378,Z1378⟩,(R u100 Z2038 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2706,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z945,Z3521,Z945,Z945⟩,⟨(R u96 Z1518 96),(R Z4045 u60 60),(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2195⟩,⟨⟨Z495,Z2819,Z495,Z495⟩,⟨(R u6 Z1063 6),Z3719,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u65 Z1681 65),(R Z4138 u62 62),(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2333⟩,⟨⟨Z619,(R u57 Z2925 57),Z619,Z619⟩,⟨(R u57 Z1226 57),Z3901,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2594,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z845,Z3382,Z845,Z845⟩,⟨(R u96 Z1414 96),Z3993,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z382 1),Z2745,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z973,Z3569,Z973,Z973⟩,⟨(R Z1555 u32 32),Z4063,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2250⟩,⟨⟨Z526,Z2844,Z526,Z526⟩,⟨(R u70 Z1099 70),Z3763,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1727,Z4154,Z1727,Z1727⟩,Z2366⟩,⟨⟨(R u70 Z664 70),(R u57 Z3014 57),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1269,Z3921,Z1269,Z1269⟩,Z1905,Z2457⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2644 u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z882,Z3427,Z882,Z882⟩,⟨Z1451,(R Z4009 u60 60),Z1451,Z1451⟩,Z2122⟩,⟨⟨Z428,Z2781,Z428,Z428⟩,⟨Z999,Z3602,Z999,Z999⟩,⟨Z1578,Z4083,Z1578,Z1578⟩,(R u100 Z2267 100)⟩,⟨⟨Z556,Z2868,Z556,Z556⟩,⟨Z1132,Z3806,Z1132,Z1132⟩,(R u100 Z1778 100),Z2385⟩,⟨⟨(R u7 Z700 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1306,Z3937,Z1306,Z1306⟩,(R u70 Z1949 70),(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2682,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z911,Z3472,Z911,Z911⟩,⟨(R Z1479 u125 125),Z4027,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2158⟩,⟨⟨Z463,Z2801,Z463,Z463⟩,⟨Z1032,Z3666,Z1032,Z1032⟩,⟨(R (R u96 Z1638 96) u128 128),Z4122,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩,Z2306⟩,⟨⟨Z583,(R Z2907 u128 128),Z583,Z583⟩,⟨Z1176,Z3861,Z1176,Z1176⟩,(R u100 Z1836 100),Z2410⟩,⟨⟨Z735,Z3257,Z735,Z735⟩,⟨Z1345,Z3957,Z1345,Z1345⟩,(R u71 Z1988 71),(R u121 Z2528 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z809 1),Z3337,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u96 Z1402 96),Z3977,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u100 Z2048 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2719,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z950,Z3538,Z950,Z950⟩,⟨(R u96 Z1523 96),Z4049,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2211⟩,⟨⟨Z503,Z2824,Z503,Z503⟩,⟨(R u6 Z1071 6),Z3733,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1687,Z4142,Z1687,Z1687⟩,Z2342⟩,⟨⟨(R Z628 u69 69),(R u57 Z2929 57),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1234 57),Z3905,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,Z2434⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2618,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z856,Z3388,Z856,Z856⟩,⟨(R u96 Z1418 96),Z3997,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u65 Z399 65),(R Z2751 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z977,Z3575,Z977,Z977⟩,⟨(R u96 Z1563 96),Z4069,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R u100 Z2254 100)⟩,⟨⟨Z531,Z2849,Z531,Z531⟩,⟨Z1105,Z3780,Z1105,Z1105⟩,⟨Z1736,Z4158,Z1736,Z1736⟩,Z2371⟩,⟨⟨(R u70 Z673 70),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1290,Z3925,Z1290,Z1290⟩,(R u6 Z1915 6),Z2462⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2648,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z892,Z3436,Z892,Z892⟩,⟨Z1456,Z4013,Z1456,Z1456⟩,Z2135⟩,⟨⟨Z437,Z2785,Z437,Z437⟩,⟨Z1003,Z3613,Z1003,Z1003⟩,⟨(R u96 Z1615 96),(R Z4087 u60 60),(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2276⟩,⟨⟨Z565,Z2880,Z565,Z565⟩,⟨(R u71 Z1146 71),Z3826,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2389⟩,⟨⟨(R u7 Z706 7),(R (R Z3210 u122 122) u128 128),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1317 u122 122),Z3941,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1958,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2686,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z921,Z3488,Z921,Z921⟩,⟨Z1487,Z4031,Z1487,Z1487⟩,(R Z2167 u122 122)⟩,⟨⟨Z471,Z2805,Z471,Z471⟩,⟨Z1039,Z3689,Z1039,Z1039⟩,⟨(R u1 Z1647 1),Z4126,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2313⟩,⟨⟨Z590,(R Z2911 u128 128),Z590,Z590⟩,⟨(R u96 Z1191 96),Z3880,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1842 100),Z2414⟩,⟨⟨(R Z760 u32 32),(R (R Z3262 u123 123) u128 128),(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1349,Z3961,Z1349,Z1349⟩,(R u71 Z1997 71),Z2537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2554,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z777 96),Z3318,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1370 u123 123),Z3966,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z303 71),Z2691,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z929,Z3508,Z929,Z929⟩,⟨(R u96 Z1510 96),Z4038,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2183⟩,⟨⟨Z478,Z2811,Z478,Z478⟩,⟨(R Z1051 u69 69),Z3708,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u1 Z1656 1),Z4131,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R Z2325 u125 125)⟩,⟨⟨(R Z604 u5 5),(R u57 Z2918 57),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u96 Z1204 96),Z3885,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u100 Z1850 100),Z2420⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2583,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z828 65),Z3353,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1407 96),Z3982,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2064⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2727,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z956,Z3546,Z956,Z956⟩,⟨Z1545,Z4056,Z1545,Z1545⟩,(R Z2221 u123 123)⟩,⟨⟨Z513,Z2836,Z513,Z513⟩,⟨Z1079,Z3756,Z1079,Z1079⟩,⟨(R Z1715 u36 36),Z4147,(R Z1715 u36 36),(R Z1715 u36 36)⟩,Z2358⟩,⟨⟨(R u6 Z638 6),(R u57 Z2954 57),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1252 121),Z3910,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1890,Z2440⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2624,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z868,Z3412,Z868,Z868⟩,⟨Z1430,Z4002,Z1430,Z1430⟩,(R u121 Z2106 121)⟩,⟨⟨(R u65 Z409 65),Z2757,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z985,Z3583,Z985,Z985⟩,⟨(R u96 Z1569 96),(R Z4074 u60 60),(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R u100 Z2260 100)⟩,⟨⟨Z539,Z2856,Z539,Z539⟩,⟨(R u7 Z1120 7),Z3787,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R Z1768 u36 36),(R Z4163 u62 62),(R Z1768 u36 36),(R Z1768 u36 36)⟩,Z2378⟩,⟨⟨Z682,(R u57 Z3117 57),Z682,Z682⟩,⟨Z1295,Z3930,Z1295,Z1295⟩,(R u70 Z1935 70),Z2474⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2675,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z898,Z3445,Z898,Z898⟩,⟨Z1465,Z4018,Z1465,Z1465⟩,Z2142⟩,⟨⟨Z450,Z2791,Z450,Z450⟩,⟨Z1011,Z3642,Z1011,Z1011⟩,⟨(R u96 Z1624 96),Z4115,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2297⟩,⟨⟨Z574,Z2885,Z574,Z574⟩,⟨(R u71 Z1155 71),Z3833,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1828 100),Z2395⟩,⟨⟨(R u71 Z721 71),Z3231,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1322,Z3946,Z1322,Z1322⟩,(R u7 Z1971 7),(R u57 Z2505 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2562,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z792,Z3323,Z792,Z792⟩,⟨(R Z1374 u123 123),Z3970,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2025⟩,⟨⟨(R u71 Z311 71),Z2700,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z937,Z3515,Z937,Z937⟩,⟨Z1514,Z4042,Z1514,Z1514⟩,Z2192⟩,⟨⟨Z487,Z2815,Z487,Z487⟩,⟨(R Z1056 u69 69),Z3715,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u65 Z1675 65),Z4135,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2329⟩,⟨⟨Z613,(R u57 Z2922 57),Z613,Z613⟩,⟨(R u57 Z1220 57),Z3897,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2425⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2591 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u65 Z835 65),Z3376,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1411,Z3986,Z1411,Z1411⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z376 1),Z2736,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z964,Z3564,Z964,Z964⟩,⟨Z1550,(R Z4060 u60 60),Z1550,Z1550⟩,Z2227⟩,⟨⟨Z522,Z2840,Z522,Z522⟩,⟨(R u70 Z1093 70),Z3760,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u100 Z1722 100),(R Z4151 u62 62),(R u100 Z1722 100),(R u100 Z1722 100)⟩,Z2362⟩,⟨⟨(R u6 Z653 6),(R u57 Z3011 57),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u121 Z1260 121),Z3918,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1901 u69 69),Z2449⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2639,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z876,Z3422,Z876,Z876⟩,⟨Z1440,Z4006,Z1440,Z1440⟩,Z2117⟩,⟨⟨Z421,Z2766,Z421,Z421⟩,⟨Z991,Z3595,Z991,Z991⟩,⟨Z1573,Z4080,Z1573,Z1573⟩,(R u100 Z2264 100)⟩,⟨⟨Z552,Z2861,Z552,Z552⟩,⟨(R u7 Z1127 7),Z3801,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u100 Z1774 100),(R Z4167 u62 62),(R u100 Z1774 100),(R u100 Z1774 100)⟩,Z2382⟩,⟨⟨(R u7 Z694 7),(R u57 Z3124 57),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1300,(R Z3934 u60 60),Z1300,Z1300⟩,(R u70 Z1944 70),(R Z2484 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u100 Z2679 100),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z903,Z3467,Z903,Z903⟩,⟨(R Z1476 u125 125),Z4024,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2150⟩,⟨⟨Z457,Z2796,Z457,Z457⟩,⟨Z1022,Z3661,Z1022,Z1022⟩,⟨(R (R u96 Z1635 96) u128 128),Z4119,(R (R u96 Z1635 96) u128 128),(R (R u96 Z1635 96) u128 128)⟩,Z2302⟩,⟨⟨Z578,Z2891,Z578,Z578⟩,⟨Z1164,Z3840,Z1164,Z1164⟩,(R u100 Z1832 100),Z2401⟩,⟨⟨(R u71 Z729 71),Z3235,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1334,Z3950,Z1334,Z1334⟩,(R u7 Z1977 7),(R u121 Z2522 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z804 1),Z3331,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1383,(R Z3974 u60 60),Z1383,Z1383⟩,(R u100 Z2042 100)⟩,⟨⟨Z315,Z2710,Z315,Z315⟩,⟨Z947,Z3524,Z947,Z947⟩,⟨(R u96 Z1519 96),(R Z4046 u62 62),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2196⟩,⟨⟨Z496,Z2820,Z496,Z496⟩,⟨(R u6 Z1065 6),Z3721,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R u65 Z1682 65),Z4139,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2334⟩,⟨⟨Z622,(R u57 Z2926 57),Z622,Z622⟩,⟨(R u57 Z1229 57),Z3902,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1877 u5 5),Z2431⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2606,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z847,Z3384,Z847,Z847⟩,⟨Z1415,Z3994,Z1415,Z1415⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z385 1),(R Z2747 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z974,Z3570,Z974,Z974⟩,⟨(R Z1558 u32 32),Z4066,(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R u100 Z2251 100)⟩,⟨⟨Z527,Z2845,Z527,Z527⟩,⟨(R u70 Z1100 70),Z3775,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u100 Z1730 100),(R Z4155 u60 60),(R u100 Z1730 100),(R u100 Z1730 100)⟩,Z2367⟩,⟨⟨(R u70 Z667 70),(R u57 Z3015 57),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1271,Z3922,Z1271,Z1271⟩,(R u6 Z1909 6),Z2458⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2645 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z884,Z3432,Z884,Z884⟩,⟨Z1453,(R Z4010 u60 60),Z1453,Z1453⟩,Z2124⟩,⟨⟨Z431,Z2782,Z431,Z431⟩,⟨Z1000,Z3603,Z1000,Z1000⟩,⟨Z1579,Z4084,Z1579,Z1579⟩,Z2268⟩,⟨⟨Z557,Z2869,Z557,Z557⟩,⟨(R u71 Z1139 71),Z3817,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1780 100),Z2386⟩,⟨⟨(R u7 Z701 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1307,Z3938,Z1307,Z1307⟩,(R u70 Z1950 70),Z2488⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u100 Z2683 100),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z913,Z3479,Z913,Z913⟩,⟨(R Z1480 u125 125),Z4028,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2161⟩,⟨⟨Z466,Z2802,Z466,Z466⟩,⟨Z1034,Z3668,Z1034,Z1034⟩,⟨(R (R u96 Z1639 96) u128 128),Z4123,(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩,Z2307⟩,⟨⟨Z584,Z2908,Z584,Z584⟩,⟨(R Z1184 u32 32),Z3866,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1837 100),Z2411⟩,⟨⟨Z739,(R (R (R Z3258 u123 123) u125 125) u128 128),Z739,Z739⟩,⟨Z1346,Z3958,Z1346,Z1346⟩,(R u71 Z1991 71),(R u121 Z2529 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2573,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z814,Z3339,Z814,Z814⟩,⟨Z1403,Z3978,Z1403,Z1403⟩,(R u100 Z2049 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2721,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z951,Z3539,Z951,Z951⟩,⟨Z1525,Z4052,Z1525,Z1525⟩,Z2214⟩,⟨⟨Z504,Z2829,Z504,Z504⟩,⟨(R u6 Z1073 6),Z3735,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1693,Z4143,Z1693,Z1693⟩,(R Z2353 u62 62)⟩,⟨⟨(R Z630 u69 69),(R u121 Z2942 121),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1235 57),Z3906,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2435⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z858,Z3390,Z858,Z858⟩,⟨(R u96 Z1419 96),Z3998,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2098 121)⟩,⟨⟨(R u65 Z402 65),(R Z2752 u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z978,Z3577,Z978,Z978⟩,⟨(R u96 Z1564 96),Z4070,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2255⟩,⟨⟨Z532,Z2850,Z532,Z532⟩,⟨Z1110,Z3782,Z1110,Z1110⟩,⟨Z1744,(R Z4159 u60 60),Z1744,Z1744⟩,Z2372⟩,⟨⟨(R u70 Z674 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1291,Z3926,Z1291,Z1291⟩,(R u6 Z1918 6),Z2463⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2651,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z894,Z3437,Z894,Z894⟩,⟨Z1457,Z4014,Z1457,Z1457⟩,Z2138⟩,⟨⟨Z440,Z2786,Z440,Z440⟩,⟨Z1004,Z3620,Z1004,Z1004⟩,⟨(R u96 Z1616 96),(R Z4088 u62 62),(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2278⟩,⟨⟨Z566,Z2881,Z566,Z566⟩,⟨(R u71 Z1148 71),Z3827,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,Z2390⟩,⟨⟨Z709,Z3211,Z709,Z709⟩,⟨(R Z1318 u122 122),Z3942,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1962 7),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u100 Z2687 100),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z924,Z3491,Z924,Z924⟩,⟨(R (R Z1505 u32 32) u62 62),Z4032,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩,(R Z2168 u122 122)⟩,⟨⟨Z472,Z2806,Z472,Z472⟩,⟨Z1041,Z3690,Z1041,Z1041⟩,⟨(R u1 Z1649 1),Z4127,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2315⟩,⟨⟨Z596,(R u57 Z2914 57),Z596,Z596⟩,⟨(R u96 Z1194 96),Z3881,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1846 100),Z2415⟩,⟨⟨(R u96 Z768 96),(R (R Z3263 u123 123) u125 125),(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1353,Z3962,Z1353,Z1353⟩,(R u71 Z1999 71),Z2541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2557,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z781 96),Z3319,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R Z1371 u123 123),Z3967,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2005⟩,⟨⟨(R u71 Z308 71),(R u100 Z2692 100),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z931,Z3509,Z931,Z931⟩,⟨(R u96 Z1511 96),Z4039,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2185⟩,⟨⟨Z480,Z2812,Z480,Z480⟩,⟨(R Z1053 u69 69),Z3710,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u1 Z1659 1),Z4132,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2326 u125 125)⟩,⟨⟨Z609,(R u57 Z2919 57),Z609,Z609⟩,⟨(R u96 Z1207 96),Z3886,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u100 Z1851 100),Z2421⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2586,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3372,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1408 96),Z3983,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2067 57)⟩,⟨⟨Z368,Z2729,Z368,Z368⟩,⟨Z957,Z3547,Z957,Z957⟩,⟨Z1546,Z4057,Z1546,Z1546⟩,(R Z2222 u123 123)⟩,⟨⟨Z516,Z2837,Z516,Z516⟩,⟨(R u70 Z1086 70),Z3757,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R Z1716 u36 36),Z4148,(R Z1716 u36 36),(R Z1716 u36 36)⟩,Z2359⟩,⟨⟨(R u6 Z641 6),(R u57 Z2955 57),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 Z1255 121),Z3911,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1892,Z2441⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2627,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z872,Z3415,Z872,Z872⟩,⟨Z1431,Z4003,Z1431,Z1431⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z411 65),Z2759,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z986,Z3589,Z986,Z986⟩,⟨(R u96 Z1570 96),(R Z4075 u62 62),(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2261⟩,⟨⟨Z549,Z2857,Z549,Z549⟩,⟨(R u7 Z1122 7),Z3789,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨(R Z1769 u36 36),Z4164,(R Z1769 u36 36),(R Z1769 u36 36)⟩,Z2379⟩,⟨⟨Z686,(R u57 Z3118 57),Z686,Z686⟩,⟨Z1296,Z3931,Z1296,Z1296⟩,(R u70 Z1938 70),Z2476⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u100 Z2676 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z899,Z3446,Z899,Z899⟩,⟨Z1466,Z4021,Z1466,Z1466⟩,Z2143⟩,⟨⟨Z451,Z2792,Z451,Z451⟩,⟨Z1013,Z3644,Z1013,Z1013⟩,⟨(R u96 Z1625 96),Z4116,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2299⟩,⟨⟨Z575,Z2886,Z575,Z575⟩,⟨(R u71 Z1156 71),Z3835,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1829 100),Z2396⟩,⟨⟨(R u71 Z723 71),Z3232,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1328,Z3947,Z1328,Z1328⟩,(R u7 Z1973 7),(R u57 Z2506 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z795 1),Z3325,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1375,Z3971,Z1375,Z1375⟩,(R Z2033 u36 36)⟩,⟨⟨(R u71 Z312 71),Z2703,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z939,Z3517,Z939,Z939⟩,⟨Z1516,Z4043,Z1516,Z1516⟩,Z2193⟩,⟨⟨Z490,Z2817,Z490,Z490⟩,⟨Z1057,Z3716,Z1057,Z1057⟩,⟨(R u65 Z1676 65),Z4136,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2330⟩,⟨⟨Z616,(R u57 Z2923 57),Z616,Z616⟩,⟨(R u57 Z1223 57),Z3898,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2427⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2592 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u65 Z837 65),Z3378,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u96 Z1412 96),Z3987,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z377 1),Z2738,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z966,Z3566,Z966,Z966⟩,⟨Z1552,(R Z4061 u62 62),Z1552,Z1552⟩,Z2230⟩,⟨⟨Z524,Z2841,Z524,Z524⟩,⟨(R u70 Z1095 70),Z3761,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1724,Z4152,Z1724,Z1724⟩,Z2363⟩,⟨⟨Z656,(R u57 Z3012 57),Z656,Z656⟩,⟨(R u121 Z1261 121),Z3919,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1902 u69 69),Z2451⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2641 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z878,Z3424,Z878,Z878⟩,⟨Z1445,Z4007,Z1445,Z1445⟩,Z2119⟩,⟨⟨Z424,(R Z2777 u62 62),Z424,Z424⟩,⟨Z992,Z3596,Z992,Z992⟩,⟨Z1575,Z4081,Z1575,Z1575⟩,Z2265⟩,⟨⟨Z553,Z2862,Z553,Z553⟩,⟨(R u7 Z1129 7),Z3803,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1775 100),Z2383⟩,⟨⟨(R u7 Z695 7),Z3204,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1301,(R Z3935 u62 62),Z1301,Z1301⟩,(R u70 Z1946 70),(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2680,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z905,Z3469,Z905,Z905⟩,⟨(R Z1477 u125 125),Z4025,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2154⟩,⟨⟨Z459,Z2797,Z459,Z459⟩,⟨(R Z1025 u5 5),Z3663,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R (R u96 Z1636 96) u128 128),(R Z4120 u60 60),(R (R u96 Z1636 96) u128 128),(R (R u96 Z1636 96) u128 128)⟩,Z2303⟩,⟨⟨Z579,Z2898,Z579,Z579⟩,⟨Z1167,Z3841,Z1167,Z1167⟩,(R u100 Z1833 100),Z2404⟩,⟨⟨(R u71 Z730 71),Z3236,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1339,Z3951,Z1339,Z1339⟩,(R u7 Z1978 7),(R u121 Z2523 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z806 1),Z3333,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1389,(R Z3975 u62 62),Z1389,Z1389⟩,(R u100 Z2043 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z948,Z3531,Z948,Z948⟩,⟨(R u96 Z1520 96),Z4047,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2201⟩,⟨⟨Z500,Z2821,Z500,Z500⟩,⟨(R u6 Z1067 6),Z3722,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u65 Z1684 65),Z4140,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2336⟩,⟨⟨Z625,(R u57 Z2927 57),Z625,Z625⟩,⟨(R u57 Z1231 57),Z3903,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1879,Z2432⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z849,Z3385,Z849,Z849⟩,⟨Z1416,Z3995,Z1416,Z1416⟩,(R u57 Z2083 57)⟩,⟨⟨Z391,(R Z2748 u125 125),Z391,Z391⟩,⟨Z975,Z3572,Z975,Z975⟩,⟨(R u96 Z1561 96),Z4067,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2252⟩,⟨⟨Z528,Z2846,Z528,Z528⟩,⟨(R u70 Z1102 70),Z3776,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u100 Z1731 100),(R Z4156 u62 62),(R u100 Z1731 100),(R u100 Z1731 100)⟩,Z2368⟩,⟨⟨(R u70 Z668 70),Z3098,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1280,Z3923,Z1280,Z1280⟩,(R u6 Z1912 6),Z2459⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2646 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z886,Z3433,Z886,Z886⟩,⟨Z1454,(R Z4011 u62 62),Z1454,Z1454⟩,Z2126⟩,⟨⟨Z433,Z2783,Z433,Z433⟩,⟨Z1001,Z3610,Z1001,Z1001⟩,⟨Z1586,Z4085,Z1586,Z1586⟩,(R u100 Z2269 100)⟩,⟨⟨Z560,Z2874,Z560,Z560⟩,⟨(R u71 Z1142 71),Z3823,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,Z2387⟩,⟨⟨(R u7 Z703 7),(R (R Z3208 u125 125) u128 128),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1309,Z3939,Z1309,Z1309⟩,(R u70 Z1951 70),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2684,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z916,Z3483,Z916,Z916⟩,⟨Z1481,(R Z4029 u60 60),Z1481,Z1481⟩,(R Z2164 u122 122)⟩,⟨⟨Z468,Z2803,Z468,Z468⟩,⟨Z1035,Z3670,Z1035,Z1035⟩,⟨Z1640,Z4124,Z1640,Z1640⟩,Z2309⟩,⟨⟨Z586,(R Z2909 u128 128),Z586,Z586⟩,⟨(R Z1187 u32 32),Z3868,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u100 Z1839 100),Z2412⟩,⟨⟨Z746,(R (R (R Z3259 u123 123) u125 125) u128 128),Z746,Z746⟩,⟨Z1347,Z3959,Z1347,Z1347⟩,(R u71 Z1993 71),(R u121 Z2531 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2574,Z35,Z35⟩,⟨(R u65 Z821 65),Z3341,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1404,Z3979,Z1404,Z1404⟩,Z2051⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z952,Z3540,Z952,Z952⟩,⟨Z1526,Z4053,Z1526,Z1526⟩,(R Z2217 u123 123)⟩,⟨⟨Z506,Z2833,Z506,Z506⟩,⟨(R u6 Z1074 6),Z3737,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1698,(R Z4144 u60 60),Z1698,Z1698⟩,(R Z2354 u62 62)⟩,⟨⟨(R Z632 u69 69),(R u121 Z2943 121),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 Z1246 121),Z3907,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1884,Z2437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z860,Z3403,Z860,Z860⟩,⟨(R u96 Z1420 96),Z3999,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u65 Z403 65),Z2753,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z979,Z3578,Z979,Z979⟩,⟨(R u96 Z1565 96),Z4071,(R u96 Z1565 96),(R u96 Z1565 96)⟩,(R u100 Z2257 100)⟩,⟨⟨Z534,Z2853,Z534,Z534⟩,⟨(R u7 Z1113 7),Z3783,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1746,(R Z4160 u62 62),Z1746,Z1746⟩,Z2374⟩,⟨⟨(R u70 Z676 70),(R (R Z3102 u122 122) u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1292,Z3927,Z1292,Z1292⟩,(R u6 Z1920 6),Z2465⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2654,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z895,Z3439,Z895,Z895⟩,⟨Z1459,Z4015,Z1459,Z1459⟩,Z2139⟩,⟨⟨Z442,Z2787,Z442,Z442⟩,⟨Z1006,Z3632,Z1006,Z1006⟩,⟨(R u96 Z1618 96),Z4089,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2280⟩,⟨⟨Z567,Z2882,Z567,Z567⟩,⟨(R u71 Z1150 71),Z3828,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2392⟩,⟨⟨(R u71 Z714 71),Z3216,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1319 u122 122),Z3943,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1965 7),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2688,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z925,Z3500,Z925,Z925⟩,⟨(R (R Z1507 u32 32) u62 62),Z4033,(R (R Z1507 u32 32) u62 62),(R (R Z1507 u32 32) u62 62)⟩,(R Z2169 u122 122)⟩,⟨⟨Z473,Z2807,Z473,Z473⟩,⟨Z1043,Z3692,Z1043,Z1043⟩,⟨(R u1 Z1650 1),Z4128,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2317⟩,⟨⟨Z599,(R u57 Z2915 57),Z599,Z599⟩,⟨Z1196,Z3882,Z1196,Z1196⟩,(R u100 Z1847 100),Z2416⟩,⟨⟨Z769,Z3272,Z769,Z769⟩,⟨Z1354,Z3963,Z1354,Z1354⟩,(R u71 Z2000 71),Z2544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2560,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z784 96),Z3320,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R Z1372 u123 123),Z3968,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2011⟩,⟨⟨(R u71 Z309 71),(R u100 Z2693 100),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z933,Z3510,Z933,Z933⟩,⟨Z1512,Z4040,Z1512,Z1512⟩,Z2188⟩,⟨⟨Z481,Z2813,Z481,Z481⟩,⟨(R Z1054 u69 69),Z3712,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u65 Z1670 65),Z4133,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2327 u125 125)⟩,⟨⟨Z610,(R u57 Z2920 57),Z610,Z610⟩,⟨Z1212,Z3888,Z1212,Z1212⟩,Z1852,Z2422⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2588 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z832 65),Z3373,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1409,Z3984,Z1409,Z1409⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z370 1),Z2730,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z962,Z3550,Z962,Z962⟩,⟨Z1547,Z4058,Z1547,Z1547⟩,Z2223⟩,⟨⟨Z519,Z2838,Z519,Z519⟩,⟨(R u70 Z1089 70),Z3758,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u100 Z1720 100),Z4149,(R u100 Z1720 100),(R u100 Z1720 100)⟩,Z2360⟩,⟨⟨(R u6 Z644 6),(R u57 Z2956 57),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 Z1257 121),Z3912,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1895,Z2442⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2632,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z873,Z3417,Z873,Z873⟩,⟨Z1434,Z4004,Z1434,Z1434⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z412 65),Z2760,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z989,Z3591,Z989,Z989⟩,⟨Z1571,Z4076,Z1571,Z1571⟩,Z2262⟩,⟨⟨Z550,Z2858,Z550,Z550⟩,⟨(R u7 Z1124 7),Z3791,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R Z1770 u36 36),(R (R Z4165 u60 60) u62 62),(R Z1770 u36 36),(R Z1770 u36 36)⟩,Z2380⟩,⟨⟨(R u7 Z688 7),(R u57 Z3122 57),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1297,Z3932,Z1297,Z1297⟩,(R u70 Z1940 70),(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2677,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z900,Z3449,Z900,Z900⟩,⟨Z1468,Z4022,Z1468,Z1468⟩,Z2144⟩,⟨⟨Z453,Z2793,Z453,Z453⟩,⟨Z1017,Z3645,Z1017,Z1017⟩,⟨(R u96 Z1627 96),Z4117,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2300⟩,⟨⟨Z576,Z2888,Z576,Z576⟩,⟨Z1158,Z3837,Z1158,Z1158⟩,(R u100 Z1830 100),Z2398⟩,⟨⟨(R u71 Z726 71),Z3233,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1330,Z3948,Z1330,Z1330⟩,(R u7 Z1974 7),(R u121 Z2516 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z798 1),Z3327,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1377,Z3972,Z1377,Z1377⟩,(R Z2034 u36 36)⟩,⟨⟨(R u71 Z313 71),Z2704,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z942,Z3519,Z942,Z942⟩,⟨Z1517,Z4044,Z1517,Z1517⟩,Z2194⟩,⟨⟨Z493,Z2818,Z493,Z493⟩,⟨(R u6 Z1060 6),Z3718,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u65 Z1679 65),(R Z4137 u60 60),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2331⟩,⟨⟨Z618,(R u57 Z2924 57),Z618,Z618⟩,⟨(R u57 Z1225 57),Z3900,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2429⟩⟩,⟨⟨⟨Z88,(R Z2593 u122 122),Z88,Z88⟩,⟨Z840,Z3380,Z840,Z840⟩,⟨(R u96 Z1413 96),Z3988,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z379 1),Z2742,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z969,Z3568,Z969,Z969⟩,⟨Z1553,Z4062,Z1553,Z1553⟩,Z2236⟩,⟨⟨Z525,Z2843,Z525,Z525⟩,⟨(R u70 Z1097 70),Z3762,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1725,Z4153,Z1725,Z1725⟩,Z2365⟩,⟨⟨(R u70 Z661 70),(R u57 Z3013 57),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1263,Z3920,Z1263,Z1263⟩,(R Z1903 u69 69),Z2456⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2642 u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z880,Z3425,Z880,Z880⟩,⟨Z1450,Z4008,Z1450,Z1450⟩,Z2121⟩,⟨⟨Z425,Z2780,Z425,Z425⟩,⟨Z998,Z3598,Z998,Z998⟩,⟨Z1576,Z4082,Z1576,Z1576⟩,(R u100 Z2266 100)⟩,⟨⟨Z554,Z2863,Z554,Z554⟩,⟨(R u7 Z1130 7),Z3805,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1777 100),Z2384⟩,⟨⟨(R u7 Z697 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1303,(R Z3936 u62 62),Z1303,Z1303⟩,(R u70 Z1947 70),(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u100 Z2681 100),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z907,Z3470,Z907,Z907⟩,⟨(R Z1478 u125 125),Z4026,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2156⟩,⟨⟨Z460,Z2800,Z460,Z460⟩,⟨(R Z1027 u5 5),Z3665,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R u96 Z1637 96) u128 128),(R Z4121 u62 62),(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩,Z2304⟩,⟨⟨Z580,(R Z2906 u128 128),Z580,Z580⟩,⟨Z1170,Z3854,Z1170,Z1170⟩,(R u100 Z1835 100),Z2409⟩,⟨⟨(R u71 Z732 71),Z3237,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1344,Z3952,Z1344,Z1344⟩,Z1979,(R u121 Z2525 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z808 1),Z3335,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1400 u32 32) u60 60),(R Z3976 u62 62),(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z949,Z3534,Z949,Z949⟩,⟨(R u96 Z1522 96),Z4048,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2203⟩,⟨⟨Z501,Z2823,Z501,Z501⟩,⟨(R u6 Z1069 6),Z3724,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u65 Z1685 65),Z4141,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2340⟩,⟨⟨(R Z627 u69 69),(R u57 Z2928 57),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1232 57),Z3904,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,Z2433⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z854,Z3386,Z854,Z854⟩,⟨Z1417,Z3996,Z1417,Z1417⟩,(R u121 Z2093 121)⟩,⟨⟨(R u65 Z396 65),(R Z2750 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z976,Z3574,Z976,Z976⟩,⟨(R u96 Z1562 96),Z4068,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2253⟩,⟨⟨Z529,Z2847,Z529,Z529⟩,⟨(R u70 Z1103 70),Z3778,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u100 Z1733 100),Z4157,(R u100 Z1733 100),(R u100 Z1733 100)⟩,Z2369⟩,⟨⟨(R u70 Z670 70),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1283,Z3924,Z1283,Z1283⟩,(R u6 Z1914 6),Z2460⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2647,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z889,Z3434,Z889,Z889⟩,⟨Z1455,(R Z4012 u62 62),Z1455,Z1455⟩,Z2132⟩,⟨⟨Z434,Z2784,Z434,Z434⟩,⟨Z1002,Z3611,Z1002,Z1002⟩,⟨(R u96 Z1614 96),Z4086,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2272⟩,⟨⟨Z561,Z2876,Z561,Z561⟩,⟨(R u71 Z1144 71),Z3824,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,Z2388⟩,⟨⟨(R u7 Z704 7),(R (R Z3209 u122 122) u125 125),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1312,Z3940,Z1312,Z1312⟩,Z1952,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u100 Z2685 100),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z919,Z3486,Z919,Z919⟩,⟨Z1486,(R Z4030 u62 62),Z1486,Z1486⟩,(R Z2166 u122 122)⟩,⟨⟨Z469,Z2804,Z469,Z469⟩,⟨Z1037,Z3688,Z1037,Z1037⟩,⟨(R u1 Z1644 1),Z4125,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2311⟩,⟨⟨Z587,(R Z2910 u128 128),Z587,Z587⟩,⟨(R Z1189 u32 32),Z3875,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u100 Z1841 100),Z2413⟩,⟨⟨Z752,(R (R (R Z3260 u123 123) u125 125) u128 128),Z752,Z752⟩,⟨Z1348,Z3960,Z1348,Z1348⟩,(R u71 Z1994 71),(R u121 Z2532 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2579,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z824 65),Z3351,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1405,Z3980,Z1405,Z1405⟩,(R u100 Z2054 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2725,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z954,Z3543,Z954,Z954⟩,⟨Z1532,Z4054,Z1532,Z1532⟩,(R Z2219 u123 123)⟩,⟨⟨Z507,Z2834,Z507,Z507⟩,⟨(R u6 Z1076 6),Z3739,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1701,(R Z4145 u62 62),Z1701,Z1701⟩,Z2356⟩,⟨⟨Z633,(R u121 Z2944 121),Z633,Z633⟩,⟨(R u121 Z1249 121),Z3908,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1886,Z2438⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2621,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z863,Z3408,Z863,Z863⟩,⟨Z1421,Z4000,Z1421,Z1421⟩,(R u121 Z2102 121)⟩,⟨⟨(R u65 Z405 65),Z2754,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z980,Z3579,Z980,Z980⟩,⟨(R u96 Z1566 96),Z4072,(R u96 Z1566 96),(R u96 Z1566 96)⟩,(R u100 Z2258 100)⟩,⟨⟨Z537,Z2854,Z537,Z537⟩,⟨(R u7 Z1116 7),Z3784,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1760,Z4161,Z1760,Z1760⟩,Z2376⟩,⟨⟨(R u70 Z677 70),(R (R Z3104 u122 122) u128 128),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1293,Z3928,Z1293,Z1293⟩,(R u6 Z1923 6),Z2468⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2660,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z896,Z3441,Z896,Z896⟩,⟨Z1460,Z4016,Z1460,Z1460⟩,Z2140⟩,⟨⟨Z443,Z2788,Z443,Z443⟩,⟨Z1008,Z3633,Z1008,Z1008⟩,⟨(R u96 Z1619 96),Z4113,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2287⟩,⟨⟨Z568,Z2883,Z568,Z568⟩,⟨(R u71 Z1152 71),Z3829,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1826 100),Z2393⟩,⟨⟨(R u71 Z717 71),Z3221,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1320 u122 122),Z3944,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u100 Z2689 100),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z926,Z3501,Z926,Z926⟩,⟨(R u96 Z1508 96),Z4034,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2170⟩,⟨⟨Z474,Z2808,Z474,Z474⟩,⟨Z1045,Z3696,Z1045,Z1045⟩,⟨(R u1 Z1653 1),(R Z4129 u60 60),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2320⟩,⟨⟨(R Z601 u5 5),(R u57 Z2916 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1198 96),Z3883,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u100 Z1848 100),Z2418⟩,⟨⟨(R u96 Z771 96),(R (R (R Z3286 u32 32) u60 60) u62 62),(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1362,Z3964,Z1362,Z1362⟩,(R u71 Z2002 71),Z2551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
