import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 1558297154291458122)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (lf 14698520779) (lf 15973531814)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 14295916739) (lf 17114718415))) (node (node (node (lf 303109) (lf 1148555359906676926) (lf 303109) (lf 303109)) (node (lf 12282306727) (lf 12885426193) (lf 12282306727) (lf 12282306727)) (lf 106115691405487) (lf 9224371956933029609626)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 1144037465621479582)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (lf 14832738507) (lf 137454927315114)) (node (node (lf 53328528793625) (lf 12214255621) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 121510330785989) (lf 1153054011731607728))) (node (node (node (lf 79790579942186610048679940) (lf 141304224555201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 16643981329) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 68725987057693)) (node (node (lf 46732801187861) (lf 3506473) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 7449862223) (lf 16175177933)) (node (node (lf 7084274890716363292816) (lf 16643981317) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026781) (lf 48934106603593) (lf 17181909176))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 12550791339) (lf 125354526933016) (lf 12550791339) (lf 12550791339)) (lf 106115557171377) (lf 139103322218701)) (node (node (lf 7822230220957683957892) (lf 3227961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 53331750395977) (lf 69826572574767)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 123709622493385) (lf 208915598770268)))) (node (node (node (node (lf 1335429) (lf 141304358985951) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 17046683655) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 1558297154224209946)) (node (node (lf 1187857) (lf 3227925) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 52232909938767)) (node (node (lf 84628054252196339615170568) (lf 3539273) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163571364) (lf 15301640278) (lf 846777897163571364) (lf 846777897163571364)) (lf 14698504387) (lf 66527500738633)) (node (node (lf 10805829783) (lf 3383707) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 981901281160872082) (lf 13577312605488510992432))) (node (node (node (lf 1351813) (lf 141304359002305) (lf 1351813) (lf 1351813)) (node (lf 12282355879) (lf 14227767313) (lf 12282355879) (lf 12282355879)) (lf 106115691372703) (lf 53332555817045)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 12214517814) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 53332690051105)) (node (node (lf 7969822190145161560200) (lf 3539287) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828762948696850582) (lf 131956697071716) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 137454927036586)) (node (node (lf 53330676293657) (lf 12885991488) (lf 53330676293657) (lf 53330676293657)) (lf 105015911276699) (lf 121510599237781) (lf 1728691))) (node (node (node (lf 7379382255801213173892) (lf 141303419248833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828755251310133384) (lf 17046683665) (lf 828755251310133384) (lf 828755251310133384)) (lf 96716463925156082222497824) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 136351925076026) (lf 106114751766697) (lf 106114751766697)) (lf 927851487757353094) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023605) (lf 16040730831) (lf 15906676909)) (node (node (lf 8265006124671490523280) (lf 17046741118) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860077) (lf 66526963769431) (lf 17114833147))) (node (node (node (lf 253969) (lf 3547567) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 9298167940976811344076)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 6863008549520194945170) (lf 123158724870216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 972891882211819716) (lf 13134568226422339960868)) (node (node (lf 10537361557) (lf 3408249) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 101553310987325458780586000) (lf 16175194319)) (node (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 119311307448473) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 141304358756543) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 122610379350171)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 12080300084) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 119307280507029) (lf 3211601) (lf 119307280507029) (lf 119307280507029)) (node (lf 846777897163456660) (lf 17046683734) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 34638576050203) (lf 1531274456747122756) (lf 13577312604388730732592))) (node (node (node (lf 319495) (lf 141304358904033) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 14630469649) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309487) (lf 68725718605909)) (node (node (lf 14161240211) (lf 3457315) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 136355548954736) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 106113677910173) (lf 1089622) (lf 106113677910173) (lf 106113677910173)) (lf 9224227824150620029098) (lf 8117540287063797563540) (lf 991287))) (node (node (node (lf 630801) (lf 9482761497348356702400) (lf 630801) (lf 630801)) (node (lf 32438613270563) (lf 100065759117336) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3375413) (lf 117110136283283) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 116561118134336) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485877828) (lf 9445746397716005191888)) (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 14966972615) (lf 132507057823949)) (node (node (lf 1306066984232058915) (lf 10201653272) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723839311917) (lf 53332287332425) (lf 2089211))) (node (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 105564391079976) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595480224) (lf 9298154428528259072156)) (node (node (lf 87421443301523) (lf 3473729) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387141674337476644) (lf 138551887888456) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 972891882211803272) (lf 15369535652)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 132505178579145) (lf 16175194287)) (node (node (lf 55528894341157) (lf 1106006) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 136904298930329) (lf 141304224653533)))) (node (node (node (node (lf 873787397950718084) (lf 1153061709118554334) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 12214255633) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 122610245066955)) (node (node (lf 1712273) (lf 3473689) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 119307817394325) (lf 3424597) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717107957927) (lf 136354072559706) (lf 101717107957927) (lf 101717107957927)) (lf 7315628109) (lf 16040960203)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 1414163272302936090) (lf 12544200349672429617172) (lf 1153054011731837136))) (node (node (node (lf 1368199) (lf 141304224751841) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 15301640209) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3375401) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 3408225) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558569) (lf 139654620758136) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 13429734148748914294828)) (node (node (lf 123708011454623) (lf 15033475168) (lf 123708011454623) (lf 123708011454623)) (lf 9224227823600260169882) (lf 990910679573102740) (lf 2039929))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 11611234467) (lf 116558433779736) (lf 11611234467) (lf 11611234467)) (lf 106115691389105) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3506485) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (lf 99135754527527676485861384) (lf 9445746397715736690848)) (node (node (lf 1946378261) (lf 3408241) (lf 1946378261) (lf 1946378261)) (lf 94300641436780481776779288) (lf 1712209) (lf 139104127590605)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 66526963769417) (lf 2056379))) (node (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 119858042454056) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 711652314142883974) (lf 3178821) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363464596172608667668) (lf 123159530176596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486230763086635074) (lf 1949894)) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 8855446076609906966672) (lf 1958095)) (node (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 1117015867454554264) (lf 1153060609606910172))))) (node (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 1558297154291458074)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 139652204838996) (lf 103916265447573) (lf 103916265447573)) (lf 120410416439491) (lf 66528037642341)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 7084382990303170461848) (lf 14295916691) (lf 17114718383))) (node (node (node (lf 565253) (lf 141304359002361) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 12886089792) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 9224362949183415074970)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 1144037465621381278)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 130857723052202)) (node (node (lf 53330676293663) (lf 12214902838) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648923) (lf 121510330785941) (lf 1153054011597390000))) (node (node (node (lf 79791760533807327459983364) (lf 141303956250849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 16644186232) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588483047582) (lf 68725718556749)) (node (node (lf 83417800140907063963435012) (lf 3522857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 13490512067) (lf 141302345490593)) (node (node (lf 102815008776339) (lf 3539297) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 14027448523) (lf 16175177901)) (node (node (lf 8264866511433774596240) (lf 16644087928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 66526426882133) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 12550758563) (lf 131951596797976) (lf 12550758563) (lf 12550758563)) (lf 141300197728441) (lf 139103322218653)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (lf 119310502125705) (lf 1603340847951945796)) (node (node (lf 6241361941) (lf 3539313) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 62127843418185) (lf 1648386740299874350)) (node (node (lf 29139809902627) (lf 12885426183) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 136904298930389) (lf 208915598770236)))) (node (node (node (node (lf 1597573) (lf 141304358985919) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 17046757502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 122610379350227)) (node (node (lf 139273) (lf 3277077) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 84628054252200188107210760) (lf 3162443) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163571348) (lf 16107044950) (lf 846777897163571348) (lf 846777897163571348)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3408255) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 1744981) (lf 111225344864161882050265136))) (node (node (node (lf 1613957) (lf 141304358969585) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 14228267092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117047) (lf 68725987057755)) (node (node (lf 12013723795) (lf 3244321) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 1941613)) (node (node (lf 87045020344130017658339344) (lf 13422862408) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 119311307415701) (lf 16778936498))) (node (node (node (lf 7379454313395251101828) (lf 9482770506747171700960) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828759099802173576) (lf 17046839422) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208975238779568176) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 3457325) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3506533) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 13893198023) (lf 16980484301)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 53332287348761) (lf 2072827))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 8265136760400524181660)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 936859236700815496) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 101553901283135817486237712) (lf 16175194287)) (node (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 136903762026649) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 140204578824415) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 11275477032) (lf 25841275035683) (lf 25841275035683)) (lf 69823350956079) (lf 121510733439179)) (node (node (lf 1187977) (lf 3375385) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 11584834534455803985946) (lf 1531274456747122708) (lf 141303419363565))) (node (node (node (lf 581639) (lf 141304358904001) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 14630920282) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309471) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 12986944728738332016672)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813353) (lf 138554572243056) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 68727060930637)) (node (node (lf 123705863954589) (lf 14630469637) (lf 123705863954589) (lf 123705863954589)) (lf 9224227824150620029082) (lf 990910679573217428) (lf 1040471))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 102264782405656) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11806208974138999439392) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3391797) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 12885606464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135164195684672269221896) (lf 8302034753247350751392)) (node (node (lf 981886983952621714) (lf 3211631) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524816023593) (lf 16040714439) (lf 132507057823917)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 66526963769429) (lf 17114816731))) (node (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 109962437656616) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 9298167940976408625308)) (node (node (lf 100615582834835) (lf 3506497) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387141674337476628) (lf 139651399532616) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1663051) (lf 129757741613220)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 136903761928345) (lf 141304224653501)))) (node (node (node (node (lf 1089541) (lf 1153061709118554302) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 12215001142) (lf 11342766243) (lf 11342766243)) (lf 69823216705583) (lf 120410684874907)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3473749) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 138553095848026) (lf 105015777091751) (lf 105015777091751)) (lf 100344827939109294114947140) (lf 16040960171)) (node (node (lf 8191210140627843104918) (lf 10201636888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 121510599237843) (lf 1153054011731837104))) (node (node (node (lf 1630343) (lf 141304224751809) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 15302008932) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833775) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 109963645616186) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 123710025179345)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558553) (lf 139654889193596) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 13429788191944442740780)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 12617996333166656798742) (lf 1693419987324829752))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 12550774955) (lf 10201251864) (lf 12550774955) (lf 12550774955)) (lf 106115691389089) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3522869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 131954281152576) (lf 12148170915) (lf 12148170915)) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3441009) (lf 6241361947) (lf 6241361947)) (lf 106115288719541) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 12013854883) (lf 12214255623) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 53332287234073) (lf 16846119099))) (node (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 123156577386536) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 819738705199775878) (lf 3195205) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447603) (lf 125358553464916) (lf 103916265447603) (lf 103916265447603)) (lf 13893214411) (lf 1949862)) (node (node (lf 8117414157133615939732) (lf 3391869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 8855446076609906933904) (lf 1958063)) (node (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 1117015867454455960) (lf 1153060609606910140))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523735135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 16912449543) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 12765570287955624935450)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 14161633475) (lf 69825498701903)) (node (node (lf 48930482233365) (lf 3457353) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973625493) (lf 14630469718) (lf 101716973625493) (lf 101716973625493)) (lf 13893198019) (lf 62129454227529)) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594024) (lf 14698569923) (lf 1974385))) (node (node (node (lf 1122437) (lf 141304359002353) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 13422362641) (lf 11745419427) (lf 11745419427)) (lf 140200686117051) (lf 9224371956382669815962)) (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 1144036915530023070)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552530086) (lf 138553498501216) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 1126030764565676202)) (node (node (lf 35736342732825) (lf 12482723845) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 117112149942421) (lf 2056403))) (node (node (node (lf 110512261243017) (lf 141303956250817) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 16912449553) (lf 97318121808009) (lf 97318121808009)) (lf 9371806279240076607646) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91880723694654925561987088) (lf 125356808634426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893181639) (lf 123709890961617)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 14027448519) (lf 16980484325)) (node (node (lf 8265006124671624773776) (lf 16912523388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 48934106603545) (lf 16711876792))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 136349643374616) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 139103053717709)) (node (node (lf 30238247673875) (lf 3391803) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824099) (lf 13422477384) (lf 12550824099) (lf 12550824099)) (lf 119311039013061) (lf 1603340847951945764)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 62128917192781) (lf 1974511)) (node (node (lf 55528088969251) (lf 12886007872) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 123709622493337) (lf 208915598639164)))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 10200743953) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 122610379350219)) (node (node (lf 270353) (lf 3162391) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 84628054252200188107194376) (lf 3440973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 828761849185206420) (lf 16643981398) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3441023) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 51133264076869) (lf 13577312605488510795824))) (node (node (node (lf 73735) (lf 141304358969569) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 704529) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 53332555816989)) (node (node (lf 14161207443) (lf 3277089) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 12986944728738600517712)) (node (node (lf 50029859676187) (lf 3391835) (lf 50029859676187) (lf 50029859676187)) (node (lf 855784546461073558) (lf 138553766936676) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 68727060930661)) (node (node (lf 87046200935750735069642768) (lf 14228168788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 102816351084699) (lf 121510330671253) (lf 1040505))) (node (node (node (lf 237585) (lf 9482770506746634698944) (lf 237585) (lf 237585)) (node (lf 828759099802157192) (lf 92369177608216) (lf 828759099802157192) (lf 828759099802157192)) (lf 11806208975238779568160) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 139650460008506) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 14966972619) (lf 16980484269)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 66526426882121) (lf 16980599003))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 9298167940976811344028)) (node (node (lf 84022336846697872777953286) (lf 3408193) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 131954818023496) (lf 31339638464533) (lf 31339638464533)) (lf 972888033719779464) (lf 15839568068)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (lf 136901614297241) (lf 114912858317001) (lf 17114734831)) (node (node (lf 55528357437477) (lf 14228185172) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 136904298930377) (lf 139105067180253)))) (node (node (node (node (lf 1597587) (lf 140204578693311) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 12080021521) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956063) (lf 121510733439131)) (node (node (lf 1319057) (lf 3408153) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 119307280507017) (lf 3375445) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437260579666835849238) (lf 125358956118106) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 66527500509225)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 1414164371881812010) (lf 1531272257522401300) (lf 132507192107217))) (node (node (node (lf 1122439) (lf 141304358772929) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 15033171985) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866551) (lf 68725718605901)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 12986944727638820388896)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813337) (lf 139654083887216) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150619963546) (lf 972894631594852500) (lf 1040439))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3424565) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 119859653066816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754527523827993837576) (lf 9445746397716005191840)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 16040845519) (lf 139104396091597)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 53332287332377) (lf 17114816699))) (node (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 116559507521576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387139475112755220) (lf 14227783764) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 50033081294923) (lf 129757741613220)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 1117015867454554312) (lf 141304224522429)))) (node (node (node (node (lf 73733) (lf 1153061709118423230) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 9224371956933029675210)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 1144037465621479630)) (node (node (lf 119307280490633) (lf 3490133) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 139652607492186) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 15906463915)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 119311307530437) (lf 1085498367919390896))) (node (node (node (lf 1122313) (lf 141304224686305) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 16107044881) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 53332555767837)) (node (node (lf 46731190542357) (lf 3424553) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (lf 47834058006599) (lf 141302345490649)) (node (node (lf 102814874558611) (lf 3473761) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 7449731147) (lf 16175177957)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 1777753) (lf 141303956054201))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 139103322218709)) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (lf 119310502125765) (lf 1876069)) (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 62127843434569) (lf 9298240007367613317292)) (node (node (lf 12013887651) (lf 12214919222) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 66526963769369) (lf 2072701))) (node (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 125355600674856) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 819742003801809030) (lf 3342661) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103915996995733) (lf 131955623329876) (lf 103915996995733) (lf 103915996995733)) (lf 120410282221763) (lf 15973531814)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 8855446076609772716176) (lf 17114718415)) (node (node (lf 125906229436579) (lf 16107044871) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 1794139) (lf 1153060609606779068))))) (node (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 16912539772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 1558296054712582170)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 945866985711370435) (lf 69825498701855)) (node (node (lf 84628054252200188107210772) (lf 3490121) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103915996881045) (lf 15033172054) (lf 103915996881045) (lf 103915996881045)) (lf 14698537163) (lf 62129454227497)) (node (node (lf 10805829787) (lf 3359103) (lf 10805829787) (lf 10805829787)) (lf 9150418326558640242840) (lf 14698569875) (lf 13577312605488510992464))) (node (node (node (lf 1220741) (lf 141304359002337) (lf 1220741) (lf 1220741)) (node (lf 12282290339) (lf 13422960712) (lf 12282290339) (lf 12282290339)) (lf 106115691372719) (lf 1810525)) (node (node (lf 14161191059) (lf 3178785) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552530070) (lf 139653010145376) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277) (lf 137454792818858)) (node (node (lf 53330676293661) (lf 12483338298) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276715) (lf 121510599237829) (lf 2056371))) (node (node (node (lf 6198790635083801870468) (lf 141303956119745) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 105180088500219139439820828)) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 131953878499386) (lf 106114751783081) (lf 106114751783081)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 14966989007) (lf 15906676941)) (node (node (lf 8265006124671624741008) (lf 17046683653) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860085) (lf 53332287348809) (lf 140754200232120))) (node (node (node (lf 918828892453732484) (lf 3514795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 139103053717661)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (lf 119310502109321) (lf 1603338648727093284)) (node (node (lf 10805813403) (lf 3375481) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 62128917192777) (lf 17114734831)) (node (node (lf 29140078338083) (lf 13422362631) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021037) (lf 136903762026697) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 10201735192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 138003676373211)) (node (node (lf 401425) (lf 3211543) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 101715094462613) (lf 3178833) (lf 101715094462613) (lf 101715094462613)) (node (lf 846776247694688404) (lf 16912449622) (lf 846776247694688404) (lf 846776247694688404)) (lf 5167996997) (lf 66528037642313)) (node (node (lf 10671579287) (lf 3506559) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 51132995510293) (lf 13577312605488242360368))) (node (node (node (lf 188423) (lf 141304358969537) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 1187926) (lf 57727649128457) (lf 57727649128457)) (lf 140200686117023) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3391779) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 62129722662989)) (node (node (lf 88521357631641) (lf 704517) (lf 88521357631641) (lf 88521357631641)) (lf 7010609527555859234970) (lf 990910679573217476) (lf 991319))) (node (node (node (lf 368657) (lf 9482770504547611443392) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 3211569) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 48933166964805) (lf 141302345441441)) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119897) (lf 16040714443) (lf 139104396091621)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 66526426882073) (lf 16980598971))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545760) (lf 9298167940976811278492)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 136352864600136) (lf 33538661720085) (lf 33538661720085)) (lf 972891882211819656) (lf 15839568036)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 132505178595529) (lf 16175194319)) (node (node (lf 55528894308389) (lf 704519) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 123709622395033) (lf 139105067180221)))) (node (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 1450129) (lf 3424537) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 101715631349909) (lf 3391829) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091763) (lf 131956025983066) (lf 105015777091763) (lf 105015777091763)) (lf 7315497029) (lf 16846282989)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 1414164371881811994) (lf 1531274456545656852) (lf 141303419347153))) (node (node (node (lf 1237127) (lf 141304224751857) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 15033573472) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3162407) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 139650191573046) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 123710025212121)) (node (node (lf 87421711769747) (lf 3375457) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (lf 6376005711) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 15033171973) (lf 123705863954585) (lf 123705863954585)) (lf 9224218816401005428890) (lf 990909030104334484) (lf 712759))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 109961363914776) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 139103053766861)) (node (node (lf 117110136316053) (lf 3473717) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (lf 99135754527527676485877768) (lf 9445746397716005126304)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 12013838499) (lf 12080021511) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 48933972287513) (lf 2056411))) (node (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 11274993704) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 53332690034775)) (node (node (lf 100615985488019) (lf 3547567) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387141674136010772) (lf 119860995244116) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 50033081278531) (lf 16040648871)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 8855378520966094717072) (lf 2089199)) (node (node (lf 125905424130211) (lf 15033171975) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 1008925627771322520) (lf 139104127525053)))) (node (node (node (node (lf 172037) (lf 1153061708313116862) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 12483436602) (lf 11745435815) (lf 11745435815)) (lf 106115691405495) (lf 9224371956933029675162)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 1008928926708908190)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 125359358771296) (lf 105015642841239) (lf 105015642841239)) (lf 13758980293) (lf 137454927315146)) (node (node (lf 35736342749209) (lf 12080685108) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 119311307530389) (lf 9445818464107209818288))) (node (node (node (lf 40134926082057) (lf 141304224686273) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 16107315312) (lf 101716168335525) (lf 101716168335525)) (lf 7084410014100092207262) (lf 68725987057741)) (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 12482953274) (lf 62125695672361) (lf 62125695672361)) (lf 12027628456416746422278) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 6375989319) (lf 16980517101)) (node (node (lf 123708011454617) (lf 16107217008) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 53332287348821) (lf 17181909208))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 11745452195) (lf 123155503644696) (lf 11745452195) (lf 11745452195)) (lf 141300197744817) (lf 123709890928797)) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 138551351017536) (lf 12550856883) (lf 12550856883)) (lf 110514274869385) (lf 57731139018789)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 62128917192783) (lf 1957999)) (node (node (lf 801734203301724323) (lf 12482723847) (lf 801734203301724323) (lf 801734203301724323)) (lf 139101174472891) (lf 66526426767385) (lf 68726792364093))) (node (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 53332690001999)) (node (node (lf 819742003734659206) (lf 3211591) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (lf 13758980291) (lf 1622182)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 14698586323) (lf 17114718383)) (node (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 52233044189211) (lf 1139548160517701820))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34365178075139a028407f8c231a09342e517807900ea016402a860b0ce21a9433588270d6e342a684cd09142d342e3d787bf148534263d787b714860d8450d4d0780ea0154058814c9a0b1ebc5214d0380aa266405380e09a031edc50d4caf8fa201e403b805710361fec390839d04ca0774657871e99ff026404b87670e7e1e7a67ec2c30f1133ee24a859099f31a4436b4cf7812e024c1b58c9c99eb161c0a54cf394460d9c50d4cf186ee1f0265dc09701260cbc1a18cba99df089c3804ced844e1bfa675c7cd0c9a1ff2628c1a918a133a63e488250ff5339e3e488250ff123d63e487f890d321a447a4ce58c76164c61a87e899c71f5440d4b5396a6251a670c097012a1edc3d98a1b149610ac417847299bf0d8416b830899bb159c3c34cdb8ace1e4266cc7b51435335e3d88a1b065e0d4c5098097012608841234cd589261b8a669c7cd0d49334631384890b6d333e16d82dd0031333641b87c0999706a42294881910201ca138c27104da114a664c3770499331e05f8594998b0ef42264cc386920ef41784cc18132025c4128ba2997f18a42c8487390e6014a65ec7af145d32ee1258221143532e62158cb78442325a65ac0bf0b2521564a486e290a721544294cb3879e1f92658c0bf05e532be3d58485192a184c3fc4cad83de32a45e186e4995710344034ca9817e07bc1a582f4994f25d448543fd88fa147c25b43fb87fa01841fd4ca583a60c741864ca38afe187a650c7fd0ff6199c61d4c9f86c63276110824a97af0fcc5eb4c9b8a5214943764c99844a1bea64bc363064932565c1850a99272b94648c5ed160d32066408c8f14e61c1c5754c8f8e261c1453e4c8d8ee21e82643caf30e1a2cba640cc811651321664287590eb6321a645c029005626ac38686f11379322664287570eaa321e5b8806707e61ff2642c7f90ff60fc45b84c83869600fc0864c8195da1c3453f4b718cb22dc263fc42b0f92207263ec3ef061531ee26286f898f31db437c4c778eca1be260ec1730a5e307263ac4a10de131ce164824c98e3218449c86ae920b257c4824c6f8e561bb2636c6770d5d31ae3b686fa98d32f1c4b44c67850a019a632c2110df5318e108832898c31d9c5c24c5f92fe1f82492c96d124931761bc87c0924326244904c5b86f21f0a62cc2c30475315e39f87f898ab1cf4377488585b20f64184485f80e6217c4424c53878e0e5a628c5670d65313e33b8602989b245c4be893898971f5c3d54c4982920ee2623c75100cd31161f787fc918721a44614c438e7a1e7245ec96d117931061b087c4987f30dc3f24c3d895a1bb261dc755183930e62158be4986f2d4c46a4c3596a62462604c41f181130ce11086fa98230b7c21a8c1098631b9c4a288ba985f154c3d04c2d878e2f025e9c22117a530ae469889498530ab40434c27865e1f02612c8631275308e1b087c29843234c4764c1f86e61f0a469c97d11a525164be8944983b1d5c033489b9282226a60dc5bd0f7d306625686f0982f218c4b5489f92ea227a60ac96b12da23ba609c2d918231f541d948a192ee2282607c2df07be0eca606c2df0faa0c9c23183b298170f941d94c0985be0c9a603c3610f81301634a8c038efa2062600c4af00cd2ffe16b8361064d2ff61e187e4917f235c11b886590ca22fa5fdc5070c492fe63ad806697ef0df43e04b5f8fb22d7a5fac36306552fce3b6881a97e325f44bd4bef908e1efa5f6c82d0f7d2fae1b987c097d31f542128b5e97cf1f3430f4be585ae0d6c1934be386c610ac1954bdd8afe2f725f0c5090c492f7e41d87c097bb192430f48db90d2236a5edc37d17b30b3c1254bd787e2019a5eac97d11a60bd25e9c2d706ba0ca25e8c86712392f3e41d87c2929316544a4895f12352f3617a8bcb923a2f264a088d8978f25f448b4bc586ee1f125e1cb7511ad261e4c4898690b7216c09a4bc18c561f925dfc5e30f7d2ef617182e100312eee41d8bb986ce1f02471c7650df521ae43588e2976f20a43fc4bb58042007c17a4bb386ce1f0a5d8c4ad09e12ebe460890790ce241a5d6c74517571f2c3fd4ba98bce1efa5d3c373174b21143e04ba38eda1e82463c3ef08e9216e452885b118e094a5d0c2d706c20ca25cfc8430f7d2e761e382f0973714ac0334b99892a1b9a5cbc1790cde14842978726972b20b42f887c2972703442d94b838a422e0a5c8c6f10dde14b43a98066971f1bc4377852d09612e1e2a98b86971b1e0c2a980869717098c3944b898eca1ca25c3c2b1010d2e1641588189707148c3fc4b818f520e8c30f4b7f8ee6209440c4b7d94be02fc54a4b7b83c21bca5bcc0b505e92dde0a4861e96eb21944a44b65800a07c45b24b738b0e161400c4b718cae019a5b7c3e916c52db617282e700312dae39087290512148c0334881910221d6029885790ae21d2429c85300092da6284872696cf00145b2c05310a625d443948dd931223725b1c74d0e96019a5b0c5070d3218725afc2d907b20eca5aec72d16b70f3c3f14b59892a2ba25abc4c10a07140c2434b55910201ca5a9c86312fd2d4623e871e969f086c37f4b4d84421bfa5a5c1f506192d261a48aa2968f2a8c5a2c35314d92d0e5a18b070bb22b925a1c5c90b9a2ba25a0c337067a2a2a59ecb3d167e2bd42e48af8967f174c2e18b06967b2bfc58685bf1645) (ReplayFast.packedGroup 6 0xe8c6838ccf9a3228ba5b6c999139a333a1d1c3a31b2219c43eb8a2f0b36015402c86730afe1eac5b68d830bce1f146cc8d189b07273403c84c916e61be25b6c7d700ae016428486251b0a0eb469d8b890eb90e8e3388a2f00ee015c4cc89cd0746291c3a286ef16da2dce3bb8d1896db1f5c37d8b7316d90e8e6c886710fae28bc2cd807700ea015402c87dd0ce615fc3d587b314961ddc40c88210df20e8c4178d83087d310e04c80970eca310a6ccc6710fae015402c8d910ce615fc3d5859b00ee01d43bb881910420e8c4178317087d2ec62f38bb09b2319c43eb8a2f0b36364468c4d978e5a12546cac7e11b2730d42c8491992da24626c8c82d197534f63c38d3d12b12dce0e98b729b1f1c143f08d8d96a61b924a3c96d128d225e4b688969b07360c5de84810c49362e41787c29b1321143df4d4392fe25b46a1490392da240a5b6c7ab0e3e1c8428481dd16d9361e215897a9b0b01d402a80af815e052a5dec999139a2ef26c1c07500aa0b7c171814a9b0312542cc4d7f85ae1eaa692cd25149519c63388cf29afb20943b68d689af70f9421f4d6d9ace23c2338cd6d0ce21efa6bcc2df0f5535b65178d6d1aef208c68c4d0b8b8e342a6bac099012e1cac3b2879c9adb166c04c8671012a015402c8d6c9ae7086c37d4d7185be35be3ec87aa8bbf177c3dd4d6d8cde1b646b5ca2f0f5e1ecc521882d14952ec604c8093176135a63e488189acf257c4ae4d658ace13426b1c50b08fa1bb26b0c2d90f552db65b6826498d331a42c84d5f904e1b626aec2dd0f55356e3a78099012e20dc3d146718ce228ba6acc2030de12f262c9891d923a2f241794d4f89121642338cd4f0d8e166c02a80590f5e290c2f186711a32355e3e48cba918f025c04a8373118d162600980170b11242e4ba890b09f1353e02a80590cde166c65e8a43145e34646a4c7c91a0f208c65dc777103131fe3d98a2e92d706a4357896b0f7524fe1ab8cbb1425218e4148c7e8d4b250449f43a3874610d450d805900aa218c352866e90c70e8c21a8a1b10c61a9641686a490c70e8c3ea859b139a016402a89990ce615fc3d58b6d07522f821d1c7d50b36016402a83a31a0e208c415882f105a2084511866f0ce615fc523859b0c4e273402c8057133235241d882df16da0b6450d8d3b142e0cc4395875d079e129c3f5897f10c623541788d4d83c21bc26a4c9cd13321c6c3d58d3b16d9350e46a82f29a0f0e8c3ea8d430766352468387aa9a9318543d54d439a2e290a69dc7a90a122da41d686249a2f0b7c4bdc7b114350e8e3ea859b139a016402b805513321fd44bd87a916da0b641d18403106a2f84337497b92f620b46794c2584c60ee2611c72d0dc525ee3fa87d500b20154339866f10c315fc3d546a58f62290a2cdc62700ea273433a8c25145e1a946a18a3f197a290c6a68a231a82286c68b836105ae3544507859b0d72204451b8bff0b96353c07c893901a22184185897b1a91166e6a08a1b1a2e0b5c65e8a430d4a309403c80751846178c2cd869f0fa61eaa68bcd41143635343528d3b00ae01542018d17143e304416f86111a0e35563ea87aa9a2f34ec5238d4d1446350450d8cbd148630946a18a3f145e19d43138bfd12f6218449c8d55146e178c68b4d559aaa1ab435785670352289c50785e71aa535562de85cb141e354e1b687c49aa3025404983790bd634d26a7c09501261ab435785670352289c50785e706f234d26a6ca2f0d4a32f45218d471a01352e39586ee9a930eec69d8a470c4e1f926a3c82f012e0254215836708e535161e387e49a871a945178d43105634126a1c6a51747026404b8ba29a831edc5174d3f8e561d9c3cf4d3d90c225ec3f04d3b984a01e403a86530cba1a7a352cc2500f201d435186490d4934e64c288db05e134de16c83b29a6b035c0944d33879e1abc698c7e51a5f2fc449c4d2d8f7e1f141b3884c9a570b843d545d98ace1764356486790ce24fa694c4050f121d7c40d4d2783de1b92692c7ad1485348e3da8a4a9a4317546884d1f817e0bd268dc5d11a17159c3564bc383de0bc45e18b98984b28bc68c805900aa309433986910ce1309603a8079184a1a7c3068a2f1a36342c6828a2f1a3e0b846804d1f90461ddc03b805710361ca41d3826490cf336c43389609a3b015c4cc81d7040d342e6858d1b0f5531c605f8361142d245e6388916984b28bc35b8c249a3701e403a805900aa183c33887c90d4933ce65e8a42984b33cc682496b984a25aa679c07900ea016402a8cf30d721a8c411867299e733cc3e14d198f66292a679ccf31a2f1ae43df4d15807e07bc62c4d0d83de1b9a684c2c3047133ce6868d0b145e19d4313807900ea28dc34f86a30fa634245158095012601544cc82eb19e6283c09080e1014a1eaa679c5bf017e164c48b8861112a24e467980eb14360d9c5118d1183521aba679c32f020e1edc0d48cf29a1b28bc515862700f201d44e6805900aa038c68a8a370d4619cc2df8cbd1486208c68687c3142e34441978a0f01fa02fc1b385931446245c0d48861112a041a68aca2f1a0a1ae46868d0b145e01d44e6805900aa344407e80f905c61ecc52586910ce2344e3e487aa9a23025404980551332343c079836d01c204a2687cd01145d343604a809300ea27346868cbd1486308c07e83790251)) (q (ReplayFast.packedGroup 6 0x2a1a72cca5d01d62aaa726ce4d160e173c52f4e57802e077428587289cab394c33785ae9ca716d40bb85ae9ca30b742c187aa9407166c3288a029c9f09dc3904e4d8b92177452d495592aa17244c44e4b91ce18ac4aa4e4988fa128c60549ff80260b744ff4e479a8a1f843968a969c6b2c8c58685cb14c933961e3872d140e322661b87e2981f00ec01c870098171c7c4f0875c93b307544ec4a0b949e0db45434a0783de2e72501c60d0caa278403349ff81a227e6186830b050a08224fac34513e307bc17849ed880e0ce422549e98a12121a4f2c5e70f89278638f827d0e5127760d4835108a5276613c820693ab18ac56049d183da1b924e6c83f1c6927162df8ce4936b1f346444019937e00624c4c9b1131125f64d6897c92eb26a44ba4965934625924afc9c512bd25564dc89549283270c4a04931939224c2496c9ab125924ae4cf892a921b266c48648f7933a23da474c9a711d1239e4da88e693331f3c6054993883e303a043c999010d23964cc88e4806b009401a4047804a011a024c0250091010e04580428083022c0204043805a010a020c02d0081021e4c9808680230044043400f801e021a006c00d010d00664ff8018931327c400c497d93da00624bac9e5003125964ee801892bf281c00c495593f200624a0ca03003124c65058018925b27a400c492b93b20062486c9d1003123de4ea801891d3278400c48e793ea0062472c9cd003101f603e801880f701ec00c403b8076006201cc039003101fe03f8018806f00dc00c405391d2014a002c8e9000901ce4aa807290bb255442e485992aa2162470c96511c122264b2888890e3259443848c592ea231245bc975116d22364ba888c90f325f443c48cb92fa24b2458c97d11c922be4c4892a913b23dc473488391ee227243ec941126109d64af827483a3257c0e8451b921a146a13ac8cb04e9074645881d090f322bc0e84073910601ca029c87d00a521de43b805290bb21e4029400590ba001242cc85900092e2e3ec8b8a9c6b1f3c71a4deb8fb237aa5e1c70d1785363e3968d8e983b025460e4dc580763712644c83f191139163ec87209a771f5c69d4ca585c23292657c823195d303621a8c0c9c870e047054dcd85c237326dac3651b69302e16c8c0a9c831f4465d4c0f8f9e303a5c6c03b171903be01780ee835702340d541ad811a06b2062c01f0189031e00f80c6858b023c16241f3804207ca076c02f01d908560188214897f00cc25f449b8046126a24cc023093115a6048856896ff1f245bf4b618fae2d82021c01d0085010600e80408ad702442b540c3803e030a5c0c7a71701383e3e887aa9bf320ec70748c79076231a6bdc0991af515ee3e88c60899302642bd44b580761322025c02b096900d601a804a8afb02642be4575813215d22bcc0990af115de04c857681b7009c06d40df804e037a06ec02701b9038601380e085a7025c16942d1812e0b420e0c0950381071e04a81c6808f00d402341c9812a0722024c0350091070e04a81c2970f00ec5c340f9806e03e207ec03701f903ee01b80fa845700e411540ff806e03fa258c02b09610b5604b82d4841f00a410741c5812a07125b4c7d716d112de01584b6896700ac25944b9805612e2106c029041908260148208841700a410542078052081a6d9c0951bf136c66d98db087fb00ac1fe4e3f83520d1c2264e3d82f219cc71dc065080538e602281269c6f141c30e4e3587be307423a4e338a0e1c7a718c5550a8e1e82717c79b0a921e8a707c7cf1c1d38b63d98af49c57141c3bc871e9c5311ec37f4e27808a04a2712c21109761bfa711c2010499388638d86ee9c3f12ac378496d8e3a188a46ac96d11a938760b3846e9c371ed45534e198e8e1c7c28f86ec9c2f064c1d94c1d8ff630743fe4e158e821d0c0334e1384b60ec243fc87f00e524d632083d70fc921ee029893510f538463158af68d9b1b343d1495d92ba257c49e4def831a11ca4bbc7b715e9233e6f7878690af0b140298857119d23ee488897711f5383e1ef87fa9c1b1ddc40d4e0b8be61f1a704c045023d381e3bb86fa9c0b076c0ec83b09c0718ac3f04e018f6e2a9a6ffc777104137f63af86f89bf7098c1d84df9830e059c0e14df78e5a37c26fac2df1bc937ce42387c69be31e246f7c7e317e225626f6c4ab0dd937ae1dc83b102d62daa6f4c7d10e41311e3a287208ea71d4c6234de78fae1c826f2c2210649378e3838cfc9bc310641cb4ddf9bb237763da8ddb8f6e2c426eccaa91baf1ecc55b4dd59542374e3db8abe9ba31ebc6e7c7b115513736113832c9b9715fc32987fd1946372630e828902d62e0c0334dc7898a1bfa6e2c4c90a8a154c3ce4dc38cce19940334dc18cc2198c0334dbf88c6115c1924dbd833211026ddc82b0f7d36e62df85909b6f0c34184817501b936d621480f5064d36ce3e987db159936c658e87d515812e3e5c78daf80561bc26bdc5290ae9133e1f78d7a899b133c26686ac9b5b07dc3774c29807230a26d5c775086e206a6d4c027005616d26d3c5d119f533fe4158cfe9b4b280c0434da382d6188a43fc97510fd368658c85e715cd367e013802b0b6d367651783a31a09224603980ed110625544484d9b886a0cb26ccc3a9029536464118d689b07159c3958d0785861e42182c3050de10e8e33887d70b36) (q (ReplayFast.packedGroup 6 0x194c3fe87f907ce0fa429680669ff318a47794ff78b8a331a7fac1410c453fce39e87989fe3171405f891d0b293fbe2e28cb49fdb0ecc13d83b89fd7080c3774fe985861c443c74fe783de3f827f2c7d90f560294172803a93a315a44e889109fc70f4c0d284529fc3251c3724fdf86c20d7c71a4fdd8faa10d41d844998a1e12627edc2030e921d1c184830d02ea019a5b2c1e916c91cde1ea87370fc53f661b083248a7f00cc43a853e9faf0f1c3188bc89fab1e04410453f8a7e06160c28b549fa708841b582489fa321145dc4c018b6616d40bc8c009cf31e9c73c4fcf801e004401b4fcd804e00ac2dc4fcb8fae187a7e4c5e317653f1e25786ec9f8b024404584d914493f0e3818a7c9a9707846a54fc1908e3af27dfc84717651ce643d87389f7b25e44578600913b22744c24fbb8576112a658c34719613ee641c87be9f6f15fc32485b29f6b1c7c7d9c4811f63152c25a4faf8bda1efa7d4cea10cc63ea27d6c0b50b293eae048808f0f1d2fe63ac8bf89f4f3c6c0f78a388b37166c7d346db804e00ac4d6865d0b71166e04a80990b361b6a7d4cea11b960fc46e04fa7812a026436c4fa5936228bc7d28b049b971f2c6e54fa58f9a3212489c053122518be31785909f470d341a28adc9f430ef47724f9f9d322c527cec72b0ffd3e6e2f086490afe3cba7bac3511e911cce1e483cb10e618fc39987e0879719041e587e49ea70b847a94eed8ace176c77a8eed0d6619047ba43c987923e6639a87e29f2f12246dc429b85220a6c11c4f9586a206a42284f938f961d147c8cf670e413e3e23e851f096527464e888749f1b3cec6a2487190e221da7c5c86912853e260d381630d5d03be04e80ee9f0f15fc32985b29e9b1f2c7a6407380e606b27c2cc371a893e0e1a58cb09f0315fc74a4f7f857e1cd43c44f7d8c563dee6a28e8d9a5e1ab24a7c0911d191ce64a787389e430d1c7904f798be61f127bbc40d1da30ef47684f75834222027b9c4f10dda13b42948f718a8a15e27b7c5e71e5d3d6e7ad861c9edb1cf43764f6b8de63da64ec87269ecf27643774f658b0e0b8c3d54f638e9e1bba7aec62d1eb93d862068f5f877a38fa7aec12f0c053d6e0c986229eb306ac039c07311593d5e11487009eab13cc38f4f5384460c927a8c1690146036a7a7c8b111d93ae6019802d1d72279a7a6c7450ffd3d2e41f89be8ab70f243f1826b072912f62ad84bd09ad3d262068f429e8f033c0bd4f458a3a15d27a1c3c3035211327a0ca17001a0044007892a9d8b2fc46a24e118c763842499c5bd1d890a5614a82528c8f191c42e89329e7f027c0624f3d801e250279dc9830d4a1aba776c63f1dd93ce60e7826904a53cde5a987e29e6b156c3594f338bd6296a798c7d719453cbe25685ae9e5b078c5b34f2b894e16ba794c0b90b253c9e05e810c9e4b12243784f2383b20992790c3bd1e153c7e5708407156d3c7617082e312613c6e045808f04753c661278de69e2f0a4414d82329e2b16fc2c94f13892a1ba2788c7450ff13c3e2f987be9e1b1e243c382b91d193c2e05f8e3f18420bca784c2591bcd3ace3e68eb29e0f004400680389e0b1d243794f03807e1362780c745165d3bfe0f786e89b931f343fe87f91b92187a759cea10cae19647594dcb96c61fea6d1c7cd0ca61fe43a287cd0ca61ff43fc82890afe367c6e58da302ea019c5c18623014639c26d1c2890afe194c6cf87cd0b6616dc2f3852d0966019c23e8da29dfb12242ca4efb8c7a18e443a43c5869a0f125e5cbcb0b313be605f8bcd1de53bde3868b989deb159c2ed86ac9de7175465a4ef1817e2932777c1a902153bb62b086ac9dd707843774ee98de21bb414382069dcf326c2ba4ee58586112a1e2c3c51dc707ac1784ee18586277276fc7cb0e8a3b7c6e187f89dbf1d6c3e587fb050a09ec37987210e4e129c2a78c949dbb31342c84edb8912353276cc1790cd53b5e1158ed5802e074c5c74ed39da62be42e08ae89da716fc2e38ae29da30b0c1a2844a9d9f22244514ecd8aa612d2765c7b715613b261618cda9d8f160425384869d8b1f0c1b3836d14a93b0e2f58ec186da1f0a75fc0e3064d3af62f58eac9d7727245258eb515c13ae62b384d69d6f024404686b29d6b1f2c75086670cca3ace5b18bd70ff53ac658f8b090cee2c52519ca330022003400788e6800b126c00288fc9d5f126c485c90b11f13ab61bf87c29d571ecc5484ea99c5a2c0a753cb2f1d4b1ecc5844ea386da1f02750c7cb0ff21ff41f98b629d3f06ac42e88ac9d3b2a4c33b8a909d372be457b867715e93a661de89f49d2b3a5474b8b130d162c1a74bc67b0d022c1274acb27162219dc58e472584aa1c92749cb230c562c62748c4070786112a747c2631bd53a362b2855f11013a2e06c83ed06153a260c9814c9d0f2c9c3158b1c9d0b12bc3794e8385560abc0ef4e81844a1c0273fc2631c2a1c8273ece150e3d39ee042854d1cf31ca44f082649cef15442a684869ceb151c2644e73881a10645514e718326052a737c7b5154136be0148dae9cdb02043514e6b8052009c18646a185b61eaa34ec6a101061a72734c5810f55399e0cb80f89c6b393471a4e65832e03fa731c7070e222caa730c30b06220b6c1044035812600d272fce5f14da0cec5264e5f86a20ce45284e5d8b961aba72dcaaf140e) (ReplayFast.packedGroup 6 0x402c6d789bd0d9626b44d48027004a1a9c80a89c9216a266c85785f3022626c44d5811f092a03d4305895f079e18ec6dc891912fe41dc6a289bf11d220ac81890c08c1742b418b805d00b6017c41187c9202e0fe43fe866b1c1e40343058818a02f208c8058435202d42d680a89c90012001c00590ad1256402c36589ad1352417418b8101216a0c9c725895f10461f24733881ca16b402c20284351e42269a857c05b004e009481250198bc61f12365d0b50016001c00490bb0d962434856892b135242fc80c900512bd40664dc89b12016002c00480070fba0f3c6cf90750bce26ac85790191a8a26fc474882b0ece430621a8ce2a15f06a44c189850d4a21a471f86af0d6a10142b390af105626fa85fc5e3105a1f0a85ec415110142ee00580070012410285cd05d1b5e26f480583170f761c2c6f2899c8227402c18b805b022607140c58326a16f402c5d9883b20e91b2e805805b004e009476185eb025204947e681890d9641d441d81c4a0bb417485ad01513914176004800700160cbc82e89c3215a24ac85a89a9068a00a44ce50b5865e41744e190b3905e1f02043c555010d42c624a863b0b21427e415909ea15f002c00480070cea19dc40e87d311cd42b618b8e6a8053402c01280291fa54176197900b004a00a482e899d04420922855d00b062e1eb44e4842b1bc942a630e85550e3d429e3bb870085470a8c16a50a58016002400385bd214a00fc49685ed0bce26e44d681a9017e041a852c109021602fc0d486db1371428e16183cf1be142861b0830ca13f20bc80f509d8586112c84dc7e321332fc4476509784ca1ca2849c8332125417618b832f069a417284acd9f0fc1424e215881a85330a64147844aa03340643f5509187ca0c3a847c6310fc9423641b87bea11718c42c950898586159c3c750178faa338c40e8555202e1f5418b805b00be1a6c0c9866b07721c6c3fc4ee3879a3b8a843c63b1a8921c64388040a10b23b45f88cb2a1070ac4221508184c210dc1dc507f879e112a796c1eb1e5933161988407198940fe0158025207d41f613083b89c970f3c5e4c0bf0c7617545e44d9f9372002c00480071b3e392a83dc67f1e69247605f85c5123a32d283cc7cf0ff941de39687ea9b03175c6c0507580b600ac013805f0b6a3f342bf866ea0e721143e34ef783de3bda838c7651f3308ac37d43d587aa3e62289c4930a261342837c02b004e41b6329906b8afe16da834c02b004a40fc64550678016002400385f10bda26c448689ab092a3fc236dc00b0012001c4be85e30db5367e0058009000e18ec6cf857f12f941963d28818a0c71f4440c50618d2e207282fc0bf1fad40363bf900ca0bb39ac4cf505b854a0b4a0aec45102ba112a82cc8271ad1415e1d08264a0ab20a43fd50538cee342a828c8410ff9413e3d88940a03300ac0149018a09b0f34178504b8a0e021a824c2610e41367e0058009000e189c31d8d9f12f9411e4a087af1311411611486faa0871eb44e44317800e002c0048317208340dc4a0503f8ae613c281ec19903260ed281dc195023d40e63d78940a06f1ebc4d850358f5a2502818c7750ee6021a60fc847183d40b637f87710455407e02e8025005236a6124824d05420b525cac3810f85268e1618232902f3f9c47b43178016002400389b1102e0c5c4af902d1b5226b4818892b134624342e280bf1b5e26f45ca89bf10861efc3e085ed135612547f88595079e247c4ba88db06fa407c17a4b958012001c00590311256205c6d489ad1346243405f831712be40b43968b95203b3224179501392fe1f8a5cac9b1000e002c004831712be40c449583c7203a23a24d1c9b1172a0db44d14b95902e26c45ca9012a06340c44d849ed858627b26d4c7a90bc636a2819c6f90dfe1dec115502d936240b44cf903185ae268a816c32f102e40b44cd902f8be21f12816c0070012002c40b8347069625d44ce902b908e2fda18bc81710720c5c3e046b7892a215218bc7a7102e20e418b87fd13621adc4d1502983de1c1c1618fe111de112a35bc2fb00ba016c16f836707f10c5e40b89b1107240a43df86b70f4e002c00480070f6e1ecc4b289c9062e2072814c817204f20e43e05025825204940c481c4902f26c440b9012a04700ac012805f1ee313b47b884f0a04316fc48bc1a9122e32d280fc1ef11ed36663a286ee902f26c480e80070012002c6cc895f10461e9c70689b1000e00240058d9912be35240cc8817010e10ec4d14817902e1e9c0048e7aa01b1df40434d99a01a016c02f87dd0cde1ea43398da90bce26c46cc9012a03b0b7c4d14d998f4e1ea402d800b000e1ddc37c84b501061a642a588211b321892806c9b913621ea40058009000e367c4d685bf201a257c805901d12ea0d9c3e0882f2025407616f89a70012001c00582d7125626b431d8bfd12fe24642c88ef313360db46d789bd092a3de4496501b892e123c5b350198e561cb437989bca02f1dfc04350158f6626c2806c9b1201a404e3d989c8a0231de473c500f8a9a188a806c7a700ba016c41187fd20160b5c16f8bb907f1402e4d889a38f6e268a804c191087d401e3bf881aa00b208c3e05003831a0712800c7490e8e019a7ffc3791ffb035c1854ffb87ea0fdc0334b9b8ff61fe41fa83f71735319e3fd87f90dde05e46334da39b46)))) (q (q (ReplayFast.packedGroup 6 0xdcc82742bf82da0532147c00711ca20fc1f7807b007200dc03e828f059e0b345d5800718761d3c1048e61061205dc3d387fc851f001c41f83ef139a11b423a828f183a30ec3d3816f06150a3e67487fb0f4e0ca422241858a6e0612043c087000e00e401d90a6810f021c4a087ad1261021e00388e516c60fdc3a2874d0f9601f403f808710461ff45b88177192a079416c822f8eee39e20f2c30b061e0ddc10440e98f6a24c2043c007126200dc01c8ba10f6a259200cc0070031017e34086ac80bb209c47a402b879e1faa013c497091e2d9200cc8411f51002e0f681e516cd002605f802a800f402c0058009000e0064013899f00ba0d841af8941121a173c4c4405d804e26b2014c8471f91009e00c800b0012001c01380291282170c4c44029803216f43e280270032402c0058009000e0db448685c51311009e6d789bd003216f4805800b0012001c4be8fcd0c4e009c4af802900ba1f844bf9037138640641b588f71fce1c1c83489be80bb0064003800b001225f4014802712be16f46d789bd0e5a26fc81f89ab173e25042e689888053009c2de9074804f16f47e6800b0012001c32e8955136200a401389c280b73e145ce40298b7a002c004800712aa42dc4e140278b7a402c4dc85cb13360db485740258fb21dec8244019800e002c004900b004e00644cd836d2081006e412881a8033002c0048007004e402c00c899f06c2410200cc00b0012001c012897d0032006c4bf802900ba26a2014cdaf137a07c4805802720ba002c004800706ce0d8c4a088f70e161eec4b4896f11a621941e288e900521cdc4af4029a016107c18b805b000e41bc1ef8993029a063c0c3832d042208cc15a82bf1e9611c200dc02720ba36bc4de900b001600240038c17003625d41b38363128223dc38587ba803723546d789bd003207c482e904c8033001c0058009004a25f482e8087045e257c02f8947112e22f44819047000e002c004897d1b5e26f401486db11ee26e400d80190e0e345449685e72045006e0d48daf137a002c0048007005223dc0f789b1132e264400d908d0bce42944d58c8b01d200fc64186cb097a08dc11d80bb09260a3c440405f810e0176477800700160024012897d045e257c80583171362239c02f805d065a101471f89b90db640e202ec0070012002c080802512fa08bc4af844705d6009c805805d044208a41c582d1139226fc39f8765106e1e6a02fc00700160024012897d020208bc4af87cb136241bc02f80f90106142c3d789c3139226fc39f87650e3d239e003800b001200944be822f12be26c449d83bb11ce40e25eac18f01f1239e003800b001225f43e589b120de239c01386db137219dc0d486af0c4e3f343de87fc9393002c004800700521b6c47b8ee1137108be223822f139225fc5ad49c9888e08bc0058009000e27244df90470fba36bc4de800b0012001c01488f71fce322c2f3906920e9272660b905d1b5e26f40058009000e25244e1802911ee26763838fe692931c0c3dd422f8fba36bc4de900b0e561cb44df876518661d94805805d001631dc37d822905a21e746e284e10ae641d2043c007001600246d789bd2016009c82e897506ce0d8c4a088f70e1607bc3dd896911a60bc41dd905d001600240038027201625d41b389411b5e26f41b188f70e161eec4b48945010e257c11790430e561f4482a422f9b5e349c4de4087a0ba002c0048007004e402c1b389411b5e26f41b188f70e161eec4b488cb11a625140f78a0711d2107c3728007001600246d789bd140e23a41dd83170e561f7c3968087137e0ecc1d887650256098438f84f30c0e239c0a3904a804b36bc4de802720ba402c0058009000e00944ba836706c6250447b870b0f7625a44698ca8804b02fc6d789bd20ba26740f78bcd017e00942ca402b892a252477b4025a0ba02fc6d789bd133a07bc5ea88ed112a111c01382eb020208b41c5800b0012001c24a892d05ea235c5ba8cb50c4e00942f687bd1372367c0d4862912be043447387cd0ffa1fe41dd872b08a608bc3724025817e36bc4de905d133a07bc223802705d60404116838b0016001c0048495125a2f544ac88bb005600942788559139226fc2b989b91c9642344af49c99b5e26f40f7905d05861c1c3c78233134f1d7c632499d933a002c00480072016009c1b5904692570af40f68232810f36bc4de800b0012001c50387d911d1009e013905d1b5e26f48058317001600240038087202a272421583271a1a23dc8598941217225a45f888d3202e40343ea8e6b134e281c495500d903620740cb900ca02f36bc4de800b0012001c419883500321cb484a4d0d804e40544e48d0d1386427c5fb4d0da156009a043c02700160024003895f010e27245ef9034810f402c18b842b10c6021c0cb8326810f402c18b842b10c620a43e4832510360abc0434c638c76365a4d6d0ad133d205e15a8dc48d9736bc68689bc804f002c00480071312002c0048007004e40e2305c0e318c5044e0d48106804f002c0048007004e26e4089902712bd044e01389b90012001c00590ad125626a46d789bd0c16210c00c901f02261c1c47b460ba0ba26a436589ad004e26e40048007001642b449583cf1b5e26f483387c6822736bc4de800b0012001c3968b5d12fe00a440b40278012001c00590ad1256) (ReplayFast.packedGroup 6 0x18fc320885d1116031a858c2fb146e176c8584ba398fe2e8c52550d198fe292c3848705148628fc4a9c82b1745217e42f876282cb1e4452587d105f628dc044899503520b0435986b50cea30044108763080a254c0b2844c9b0f31fc52588291b0e3f22657cc7f14961cac6ba8caf148d23d647a8a46a19f07bc63f8a4b140e0bc452383bb10521f243fe50cd80ee01d403c82d705be3d0474c8a1ea197084486349498bba2522864c33b067e0d0c5118a131b82290a863cc7f1c0e292a862c5b90b66160425950c3802a036a85dc3671a1d42e631d87e08dc31c3401f835103520b0c2b386b3127624f445e89031ace08ec78186e119b542ae357863b0c52291c51987cb215542de2f587c484df09bc13984529e6b1a1479a416582ca21d285ac20f03bd42be1a38e4a9fb30b5c7ec4d758e5a35d451f50ad83a60822855c7ab214b161c2c288e49ad702d417980d7142d0bee6b582faa13f0b646b7509580f201642bf85830b02142c5c588e49c93129c724459b8026052a17dc2fb1456166c2f18cf2a0ef0f4c32287e48923190c2488590a073025404980550252049c05080e085f735ac17d4b9b85762e6a17dc2fb0b3628bc2f88d04996b02d408f46db8856207217dca2f141e0bec5238099012a01dc03a80791ad631fc52587af0f6e290c50d83a31a8e1b5c36d8a230cea40e45198cb5122a2464457897f0c06423c5fe812b0776304450f4cb58b8a32d46038a16a0eb038c5ff506f9742110a834c5850f55419e05f82f8a0bb161c0a487db0c3d3166389803f06a2316282bc4890dd9415648c8bf10b22413e3f08c6f891231ba6c2ccb31a5330d48454d258c3e1eac16c8d8499ff078411b4cd387861f8a638c3d10895300629b85410f0d0bee17d8839104e349242ac5090c390bee17d8cf28ce30b0c267cd2908950bee66986710b3616f42f185ed0be2283c6678c010f921ff41dd87c9144e33fc51f8855099e28ec17d87c0899f33fc51f87c9145628bc395807700ea1b7424a87050dc63f244a58c71099e2f4467b82d70b2a1eac05a858913f121565158a270e5601dc03a80791e8202fc8278a3b092a1c1442a504f945601e403b80751e8228bc3e0832f209e1bc42448ff0a09f28bc3758d011dd23474826c5890f550bee18082fb0de22e3c23fc47f0f55340667b8d0098e3252c5e887b70b2a31c450d4cd38132025433886d700ea01e43fc805d19a519c63268670a0970c340508990a093067c226504382920eda820c72d147d40fe1e782f29227244c2b5503980ee01d403c863b0c6228dc3488a32a0471cb481186e2a06f18c43f05035a1321132818c1490c4534fe04c80971a7d408e5ba901f93021f8280cc473084a100280bce050455405605680ab0f55403e25d8c76a01b0f3c80e4c43988628fa805c745148d400620f900102d22d7a800c35b06153fee16c82d715460f0c5504fe5859e1e6a7edc3f310813f3e1b587c09f9b0f9416c83b09f931f447064fa9802a03727c2c7d904c61c9a76fc30d061205d476f4f4b85b20c241f0c3e107c6019a783c2db061a0c2437786f102ea14b476fc28900cd217e42f895692cb0b9417389649d6b1dfc4104eb386ee0de40234e89877205ac7444ea18a5e05e40334e8f85b23ff273ece7d0f9e198c4cd89751cff0f9c3fd4e7d8f9e1ff43fc83e912e939ae3e5884107ee1ff2730c5730bc21b4270ac21f0df537ae26186fe9b9710bc40e4dc990521f246e1c783085a206a1e4c3cb0c7e0f2442b4dc1905e2fda6dbca1b001e003400889649b5f20fc16787a29b470b7416d89a905b239e46cfc4810df1345601180210dd133e637d8cf90df134363b28c770df633e62618227007532862bf900f194531362df80c1191631342c94c95815a399a645c1a70c7a1aba642c7a9064a0ca40ca80f881bf029c06f4c6796162afc7688ad298772074733832c983b015c02a842b086a0fe2607c30d014e2642600c8270db52fe622683bb0ffd2e6e1608880800f001c5cd4bd7800e368a5d5c0071ff52e460038fce96e3001c5fc4b6f800e40025b5c0071b952d9e0038eb496cb001c7ed4b63800e319a501c007180127360038fe49393001c6e449c3800e3aca4dfc0071e0d26f60038ea09373001c76f49b5800e39fa4d8c0071d1d01f6003807c935b001c73e49ab800e280a03dc00700f500de003803680ff001c03f4039800e00e201dc007007526a60038c0e933f001c6e14753800e1d4a4cdc0071b81265e0038dea9327001c70a4991800e36da4bec007194125d60038c3a92ab001c642492d800e2f5a486c007136923de0038b7091d3001c5c84067800e019a473c00716d521060038b628fd7001c5b746db8132025467c46cb82f205b41da465d800e00e401d86fe8b9f14b425945cd8bd2048225ec51f0a15116e13d9056862f05ac0a5428f8e5a1b92074c27904c9021e0438829126220ec81a4087800e0a3c1f7807d11ca03a4043836f097a0b4a043c3ef062e1e9c0434317800e00e401b83290f82413c4b240e9800e0fbc4728dcb000e03a41f7807b00fa116c23a835b062e021e04387fa862f1f2418b445b87de116c0b9816f0ffa170e3d3830a81d30fbc236847106b625942e181730ffa1f2407445c3800e0fbc4728dca897b01846e543c599d21fec18bc7cf08890a3e147835b12ca)) (q (ReplayFast.packedGroup 6 0x2645078cc187021f12631c07900ee01d404c8a0f19e623d46a88f4118fe292c17e882f1aea288a47acc7f149633cc17e8823148e20ac51f86710132283c47a8c1d86f21f1247acc7f149633cc17e8823148e0bec51b8a2b0c7620ac51f8671105e288c1cd8099141e01dc03a80791e8240e4015838112fe144e4ce8a1285fb33cc63f8a4b12a601e403b80750a263d0417e8a47073633cc1d18099141e28fc33888f51d863af43e188c714460cbc05a900c91eb0bf45238a3f19e619c403c807700ea144c7a0839b0132283c17d8a37145640e431d837f0702288c509802b03de1c1c6c6467199e6026450782fb146e16f42f585f31456318c51342fd98fe292c6608cf318fe292c3e483a30ffa0eec17e87ab0736026450782fb00ee01d403c8a3f0a263d043388d031a0215fc75e87c30d3e288c1978381103a284c20290288ce301e403b8075147e144c7a08cf318fe292c3e483a30ffa0eec1cd8099141e23d450981ef0e0e3074197837f1fc2288c477895b0ce130762898c7f14961f2467983a305fa1eac3fe8099141e02540498075023e02b407f8c1d1f9123d66798099141e1ade1c087c08a2733cc04c8c5d141d0e6e67983a318fe292c395839b0a2623d21cdccf318fe292c411882b2082291a17eccf3074631fc52587a7073637a417e86b70e561ffc523872d0a2620ac51f46b79a7e0e6c6f482ff1b0e284c16c8a1f143631fc5258cf30132283c35b8c5b104620ac4178a47147e288c858c3c319a6425684c89ec8d6f0e6c6f482ff1b0e284c05a8099141e33cc6a88a2b0b7a17cc513870d0d6d40662408e789bd302645078cf307360de416e8d3f1b3b02540498075125703fc08f439b98fe292c6798099141e24ac411839b144632261bf87c087371e9c4958cf3074631fc52588230ffa015c02a844707f20e6c7e4492b99e631fc5258a47125620ac4178a3f14461cb4644492b948e33cc04c8a0f18fe292c2898c8914460dfc4954c8980f201dc03a8f411a7e286c36e805706620f3c6ce8a1f05ca08346c38a1303de32241784d8799e6026450780970126361a6cec3cf1a7e286c1988cf30132283c04b809319a625fc46a8e9905e2284c0f08d878702093269fc7a719e60e8c04c8a0f18fe292c36e82fb146e025c049807700ea015c02a80791a8e0db416b82df05c20b8c5118f41143e0fe41068d3f0642091c50990cd11aa25fc6c38ec30ffa28ac8438a469b0f33cc63f8a4b1aeb208c4158a4716ba28fa69fccf30132283c04a809300aa049c08f85eb01c134062cf8d02995f07541044c4587ca1ffa463c095012601d42d988c702412fe62f485b2977b035c2db4ba391a60bc25b6c2630e41172617d85c9146d27361e78fe7202524ae04b809500ae015480c847491bb1cac37245c98b9228ba463c58301fd22fe5e385908f1f0884194451398fe292c3968d3f147d12de17d8a3703520b6416b8a1f14360f0c19d8407206a1f8a249c42510350276009809c87971f244148c44813b074c4c8409989260f2c04e8a2718fe292c08086dd0eee0262249cc7f14961ddc04e8a27096e285c2498d0f18fe292c37c84c316da1bec36e805700aa351c1138cf906c208244fc87c10612029c4e6882307fd12de25b8a430a2631fc5258777096e290c4a98a3f195e0f2c5158707195912de63f8a4b0eee0f2c04e8a2702021b743dc809985f6026404980590df2130c2fc84b709e10f2e63f8a4b0eee027451383cb0a7f130c37c43cb98fe292c0b2c7770fa201e402c81651c1e15fc2c1850b11ca1ca40ec90c682cb2ef468740e5892a18ec811409d82ca290c86590d1013a28fc0728a230796144e50984939a0228ba1e5c2fb146e06a42b385db011226541a8803f05861b8411c88c110ca22f444d890711e2256c0868f0309ae27747ca87910f1e05842498273053a14fa072c165148631fc52583cb084a039450f8d750a26291a1e5cc7f14960f264178fc881cb059452183cb142631fc5258d47143643244178447013a28fc86890cb1b3a025c04a8405084a287c2898a4701ca433c50b837308ea0eec3f1897f12061ddc1e443cb98fe370452543c9943e144c36e8057013a01643ae8c7f14960bec51b8a3f0ace43442ed8077007e135c25d87011e4637a2072c2fb146e159c4e58089132a235c46888d516ea359c46e897f19b61e1c18a87e107960a44072863f07921b94371848d0015144e63f8a4b02ca290c6a38a1b219243448658d9d00ee01d403c88c71b823d04509803f03de22fc8674165925605946c38a2282cb31fc525892b0f920bec51b809d147e159c86885db1b3a06a41aa85df12e225cc35288690d6619d40b2872b0eee20842028bf882cb25ec17d8a37013a28fc2b381a90bb643441aa85df12e21a9463f896f1ace1e1c3af87910576341c50986b512e621a448282210e0212ec2898164927f1f4c40c492b813a28fc523872d0dba015c02c875d05f628dc2b390d1099631fc5258079127e177c4b78d670f0e1d7c37c87d10e3e031e24084b4813b31fc525876d12a6290c04e8a13186625ea04ed0d1174631fc5258953148620cc51183550bbe25c444d896f10ca25a45f88bc705f628dc0d48825148e1db42ed90cb007e24ac085810d046e02740f78a17216228ac0638bfd143e0b6484a8e0e818f0bec51b8089132a) (q (ReplayFast.packedGroup 6 0x288c85d897a87bf0f7c83c497b944632f44bd8a42943f18ec77c495383c2254a50dc057144e026461e8a3a81c303845118cf306e625ea2e4c63b1b71038668780e10b7a17246208a42942f0b5c18583250776101422540e1945e341416b80991476015c51382fb146e0e8c5d8836114561f047bc8a2f141e06a44e580e11276246450b8d77148d285e04c8a3b05f628dc02a863b0e56415c6dc49cb802607f44c840e185f628dc03b807500f242ac17d8a370d020384525460b912e22f4085860b046d26561e788e586620bc20b2c22b0dfd025671484b080af015c667405985ca1eaa02bc0950fa20594265807700ae01e402c8777132a1c7c39084b10a1615fc70781dd11ca0b9c132499588fa005c03b805716a21c8c3ec826492a7025437748f5905e2faa2e9c67b0c561ab2190c03f06a208ea0b2c0991476025437640e185f628dc03b807500f219d433b8a330fa6429469240958132025451d40c385be10d419240978026036a04ac72b00aa402a049c7c9176d02264ec872080ab28bc6828a2f00aa024c1b98ce080ab33cc190898510d2260c3528979115e25fc48c809705f628dc511809305d602540b28a2b0c761f7404c8a3b00ee01d402b805500f202240fe8d4114360d8451785bf0b2602d418583ff071a03843d590a5146619dc64586af0c0606a40d1809f01863b3c09940e18faa3462044c8f51426288c51582fb146e272c044805700aa265407083bb07fe174c3d58953061a0de450785d5035227742c985910d6a1abc22682b7057a02f428888750309254e51582fb146e015405a8303014e164c06e85d11ef2289a2e9c7d5199d038651582fb146e0c241878379016a283c2ea8592812f0bec51b8093012a0594515863b0fba1f8451180991476025c52183531426080c66b409793061a944bf8919065e288c04c8a3b05f628dc03b807500ae015403c88f514260d445078a2f0b7e164c05a8f79061a0c2c51381fd07fe1ecc52587d50f56429451989530cee346c51f409381c201e403b80751e82025c04985d314860d3419b83491426286c64f8a228ba701e403b80751e82059451582fb146e18ec50b8a0f0ba63bca50bc07900ee01d47a08a1714460d141988a1319ee286a070c07900ee01d47a0816514560bec51b863b197a290c2e98ef3141e0c844bf88d5142e288c1e782f103c2038481c836d1a1d038604c8a3b0b7a038250bc37f12f7338451745d382ca28ac17d8a370c76100648c8c5e8643059451582fb217228da04ac3211486287c03c807700ea0c84521897b1e82285c507816514560bec51b85d30c761f7404c8a3b00ae01541c683c7188610044bf891911aa0254178831f83c203867928590812b01e403b80751e82025c04a809300aa0cbc19b83491436288c171846b01c20c7c08f4a179796285c4bdc2d712f52f2e0b28a2b069e02fc25b8a1f9a2e287a25bc3c720390c860b28a2b05f628dc31d807700ea01e41908013002a029417380ab05ba0b8c50f8f4114360f1c3f4897f11aa12dc507892b817e0cd417944b7813228ec04a809300ae047c09083810be6081c5c7432185f628dc0b28a2b0c7624ac16c8a1f0fc2261443482d714360c8450984b7147e2d3c51183730f8220bc6914b4f878627b225bc2d7174e288c25b8a0f18ba20ac6ef492b86420bec51b8165145618ec04c8a3b00ee01d403c8f411a3a24ac50785d5017e1bc42448bcb0642347404c8a3b142624ac5078165145601e403b80751e821bc47c183c7143e0b9416f88e5045638a2495c07900ee01d47a0816514560bec51b863b0fba24ac511802b12fe24645a7492b80aa038404b80950126015c1bf811f12560c7c16f840108d52d3e0b283211a3a28ac17d8a370c76026451d8a2f1f2e1bc2495c05501c23672190c16514560bec51b863b00aa025c04a809300ee01d403c88f51e8203845a78a2306fa093412581e10fc225fc46a8c63141e0c844954c63817e347c17b8335078e286c16f8a1e969f01e403b807511ea3d040b28a2b05f628dc1e78b5b12fe23545a7832f0702392c5074b4f812e0254049824d0496078417b82f1017e0cc45078a1b06430c8408f492b80aa23d40708095012601d41c0892a91eb026451d80970126318a17ec0d706ea0c320b2c2fd11ea059400a8581169e33ca0b2c16518fd33261e78d3898ff292c17e87ad148633dc66c4c6384063322621c3c70fc52d3e04c8a3b00f20e8c62185b7094e239425a8b4e9887026451d8055188617ac2d58d5901b5310e02a87c5178a0e0406d4b738bd6330247ac09914762ec467942fd813228ec50982fd11ea290c3888c4291eb284c17e809914762ec4513871318850bf617e8cf2918f076c11542fd85fa12ec37c8b73145d0bf604c8a3b1886284c04c8a3b145e0bec51b8bb1144e0bf450785db007e01dc03c856709ae240c4ad8d070f0e288c3af86f90df612d400b822b1a8e346217ec3a300ee01d403c8d510bd63d0417e8a3f0ce2288c5ad83cf068a25fc46a87c506da35ac4634671908a3ab217ec07900ee01d46a88f410bd6026451d8bb1144e0bec51b856705fa288c289c37f0f890e6e4178ebc85fb341c4ac8bf116b5026603b807500f231fc5258099141e33cc1cd82fd105628fc47a8d511e82318c4bf851319e631fc52582fd1046291c4158a3f0ce2) (ReplayFast.packedGroup 6 0x237614287b1041e2aa464b842b1cf90f2e2c18581131207e44cf88dd15a60f2c73e48dd8b0616044c481f514ee07e44cf81d307e62c242d08b0b0e06097455f87b90f521e941a987ad162223743dd8dd1142e0c04864cc7f0649285e3d487a50ffa209c71a8fdf1ff923760f0896912e625144348a1711ba1ffa50bc2c307760c0418389ed142e2aa22d0c73f0b0616044c487a90b42267c3d68b1119d209ec14290dc9b1b1ea40fc83f5061d339e1978355061a035c52d44d183c207d46618a9087e7160c2c0898907e607ec4cf874509a22c2c2d0cce71cf913462c1858113120fcc0fe8a9103ee29dc1a681e10f4a07ec4cf87450ffe0eec17888d312d21c443d687bb162230f402e8b4287e70fcc3a287a50ffe168437943f38e8a436454890c902f23d8c58590c707e62b4c1a485830b0226243798489095a2b9486d87ad162201745838b430ace1eec4b789051b1a1342864c5830b0226243d490c904f643760ef90db844e374286cd0d907ea0fdc86450d98f521e9418790d30b462dc43ff50d78d2e003a86ac3b703220532869c7a901b20c3a868c3dd07b6019a867c3e9219b0f9c03350cb8ffa1fe41f48b70988f1e9462350c78e1e431a864c0671d0b2dc47424e7d8f5a2c4241ec83d1cf9431e60c8ae4a157098c0ef425d8b0616044c4857f0f521e943d68dd1162210d46e6822704ba3a2467080f521553a263d2878110421544380425d886a097475a8e89145542ee3d286951fa942ae21a90a59cce37fa840c3651c6a20d461d507b883e0c9283cc14d00ce06441f382570761410642087fea0730eac767502981962fe27edcb230c522c6202ac0551fb53a8602a8ea09d6701547594edf80aa3b7a7a5c0551e9539ae02a8e6a9cfb015473e4f0780aa3c1a00cc0550031001e02a800697af01545eb4bab80aa2eaa5c8c05517212dc602a8b7096df01545b74b6b80aa2daa5b3c05516cd2d9602a8b6496c701545b14a0380aa280a4e4c0551391270e02a89c2937b01544de49b980aa26e24dac055136926c602a89b0935b01544d6400f80aa003a006c0550019004602a8010933f01544cf475380aa1d4a4cdc0551335265e02a8996932701544c9497d80aa25f24bac05512e9255602a8954925b0154496490d80aa243247bc05511ed2e3602a8b8c91d30154474404780aa011a024c05500912e1e02a8b8680cf015403348e780aa239a420c05510811fae02a87eaa01b0edc1d882bf83220afa805c2f105ea1b9c0b0851710ed401e26286fc9fbb1ecc59d4fcd8eda31ac37c84c500f13f1e02a86550ca2019a7d0c0d702e205cc7fe87a90b653e5e142820c9e7b01540088f3c9f131f5c38f4da580aa1a6434d8da49f07292c43a46d98a5a14bc2db46d580aa080c7f586f10a5a3b7a2bbc6d50db2149c2bb43e180aa0f827acc17907fd3d16144828706213d067a48f2fa132334a489c6ad1f12244a274c05509d613a42f980469e4b01544208720873f01543e783e907ce0e7c03388f70a02188263fc05506521bfc63f86fa9c2f066470b465b80aa196c32f80669e4719443114ee38e4e1c7c15582649d9f0aa41324e8380aa39ac3fc4e7b80aa12b479786ed0de2394c297828700cd396e1be90729caf152c240850a9c97015428080670c9e04ec30f4e2b83ee3a0a708c01501f137a615882a90e4136ae0a083b6916f22dc4594d9d87a20b042254d8d8976429a6c3c54d0e3d35de0ca80b29aeb150c7a24d6b8b82365a6b2c7b5153d356e13b82d09aa312542e88edd1a35351e38290229a83086c1244d3f850a0ec269cc5070a1212d2692c5bf0cee1ab2691cac503de29ba68ece5b14d934660ca843e9a2f01843394d0f958e1cb45624d05817e12da681ca8b150e293c5448d018676101c7a14cf78e5a2a5c6598ad899e71c1424a85d11ac9338602a800d172133667088af90c622c4a66bc5430a3a15e2667c16d0a5619ca48bc5d5122d087610e8324822702fc1a38112997b065c1574c9f9d3230847d04c8b8876401a4afc055001e0044006895e98ff06545c34c6983de3be2631c0450499317e022824a855f0abc03bc05500ed30a6396876716152f5670887e097971e9c72b496b8bba25aa336c05502d2019a334c66900c619b24e8c09113a1039638280e48017008400540278042009a5dbc08d1eb125ae1aa896a9763171c83d4a4b868a3b8a3a8c7511f8d291e2aa8e7a9357183c4d54a438ee2385251fc7d921010616048818494771f546d54a378f9e3f32517c7d71c55126623c849894570b7c7ee4a27854e3c8a22dc1dd08b503a60ea80e8942715343944a0f868a2f0a4dfcd97154925ee63d82fa92a71ddc39043a381522f5217dc055001a004400789a881c30884540409986da0da453b87af150101e602a8c2880ef003c4df407598d21eea02bcb3b0f662c3a02ac97b00f201dc03a80e11e82343c02a8349068e290c5258a0e80ab28bc68c8cbd1486015452388230f920bec51b897b013228ec02a8a47197a290c6ad8a3f00f201dc03a80e11e82015c5138bb11456343c5258a0f017e0e8c4a987c10ffa0dac1dd8a1305f2288e16188d311da27724a9c09912a628ea50dc883123d015668780550e56286c5158a23141e33cc525c057144e28ce1b68f78944725ec03c807700ea03847a082fb215e28da4bdccbd1486))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1968c39029e1ebc3dc822900ee1e0413488210f921f4c55f8b0514ee43945878e350f76305c583897f17820f0c56950e58e2a25ec57243c18782253a2fac5dd0e2217d41a443f187863d0c1f888eca1c705dc06e42d58496092413f82d49fab1f447ea50e180ce12bc2d750df9322037486ec0610411436e5f88e02a1af1bec114897aa1a709fc16950c785ae1c2438a8b0914ee42ee1ae86d4a14b053c07c80ad182b0b5c7074b918a8a12d2367c2d11b89053e16b835f20c2053c36780f5127e3b345c88c1500fe089c37d508183fa0c3260ac6cf01ea053c16b835f20c23b345c884c7182941963e888209d9b08a421d8324982b418436780f50df224fe3c0878319c11b3e0a7906106be0b5c1948327044e10f401c8e8900f11afe42888188beb30543dd414f86be0b5c0798329064e418421e80790876032476687af0f7208843c0814f00e625ec01a86cf024a047c83286bf0be91b3e01a8125023e1b3c2fa414f86be0b5c0798329064e10f403c8781044230e406480b32102053c49f84c50069420640a8d7e927f03cc16b835f06520c9c21e8e4b00f1053e092811f02ce07140a786cf127d41863d687af16213ec62aa86f89d9b1eb43d78ecd162101d631480749d9b0d7c16b843501860c9c07a80f30452089c03b80371d13131c725c7810df10a4e5428a9f1ab22cba134c4350faa208210ac6931c9507360e6829304d208526d9c2dd05b624c23f6c2a105a5061e29787ed10763a24238846d02e60dfc033827d076a0ec46d9818705ce19340a64e898a5e1fb414180670d960a7c39f82d29cfb10bc40d4e1381a60c2a303c6310c0d38361f683eb00cd22de45b861e9be715fc65188b78c3a05042808066842b085445b81f29b9f1e946c6c72913c2289a6c3c44b1abf30841784ce78fb20f9c7094ca58bce25f61b587c4857725f415d8c289877179c6dd4c298ff61fe43328baa97c718a424a8edd1a492d9e3e787aa969708845f180f5169a2e346194a17887608a475a87a70649259e0db843d01ea066a46ec1f70de116863a386f90df6395c0ec872889a3093c39043f197e22f021a4c2c31f290d0e0fa8308866f1ff43fc82bb8eaa2eaa12ec6fb1d9a1bfa097c83b16cd02662f18df280e739f42c1858113121ea43d28073013225fc60b88dd16160aec12e832f025e2aa42158325064e086453b834d06ae2a4452d80d7194909763dc87bb1ba210ac1139081064904be19785830b0226243d4833706860d045488a5b14ee035c5a5409980e60264587857f160a097455f85830b0226243d2812f161620cc1a48b070c56380c6a2872b15220fc4216842f001e1dcc6c3906487e31cac419881b18522c241a9c1fd0ddd0d2641987a507e21dd43b9800f085e4182097c073025e10ac6e8412f9ba201cc04c8b0f0afe2c1412e8abf0b0616044c487a90f4a04bc70187e318862c1c1dd8a91106a30e41ad881d1ffa399a097cabf0f521cb4584812f160e18ac5e08d4507762a441ad81fd061104be3d2883507e22074645855521ad01ce268835310622c2c15d8dd1025e25fc60b80728577160c2c089890e061c445848a7703ee431a097c5830b02262411384d106a620c45858099161e2b4c12e8abf07861e943f1872b0e5a1ddc584871f0e0230f47d8407381322c3c56983490b0616044c48dd1044e13441a9883116161a9c12e8abf078615fc5828a2d13de25e44c2886b10d21ddc38085a115ca12d42ef853321761014226844b072e05fc15d812f00e516862c18cf886a7134404c87b90b0616044c4835310a1134612e85830b0226242bf87a509a232ec2d0869f010a1e042a8881b0e02089c21f45a183323832268cad301322c3c12e8abf0786160c2c089890f521e942d0872b0fc625fc4c288d510d2237458589670d2a3f2434b84d091bb160c2c0898906a7285c6e843498b0616044c4834906a62a4453b81f511b9285e1138c6a8b43160c2c085a113111346007807908760aa455481df13da134453b4967903a206415889670f02003a2d0c7a50b421dfc3be800f0d2e20744b3c43d1b9d16863d290650e421a5434b83f384be003a1f8c7a520ca206c0cc8695085a003a04cc09915a61eb458883cb90522d9a04cce7d07960fcc58485a116161c0c12e8abf0f72160c2c0898901322a4446e8dd1044e0fc43dd896701ae168c6428303142d259e2de87a91b1a0c3c186899f17563f7c2dc852d00b90fc64b48973116221a41f848dd8f52339a1f8cabf0f521e941f883bb21a60c3c2d1904087e3160c2c089890f52077c12787a5072a10142038aa9064a0d741af8a7714b630ec161882713ba2c1a04cc9890f52436c0ef824f06921c0c1de90db0f721ea43d28dd107e207bc53b8e8905e602d485288eb12ce1eec2de88dd080a0aa421e844d001e0674082878114b61c0404c8e270aa215146af8b42a14b21ac1ca8405064a373404c90a49d1337443dc88d111a621ac4b483950f76101446ec325013230ec4138e3487e3374412783bd0f4a330c468886b072a10143bb8e891b9a097c410819705f50f2e1f98b090b422c2c381825d157e160c2c089890f4a07840ea83cb15220fc45698cc311ae2dd43d68b110dca1cac4a943f18f4a23744cf83f1050e43743fd48dd8796160c2c0898903a60fcc3d487a511ba1ff486ec8291cf9) (ReplayFast.packedGroup 6 0x10ec6e4825f00fa0b8c196832501e60e2a049c7af09ea2c2c03a8b0921ea43cc395871f0e5a2c3c00d8a91196e29dc0f78711069a418421e869b032e206c5828dcd10522b4c161809304660844380832d09020b8c4d440938f5e13d45858075161243d4879872b0e3e13cc398801b152232dc53b81ef0cea13445838711069a28b44d788bb10ca251446988cb12de1b9c17a82f12016180430487bb129216340b088891e7d01d627a872b0cea1ebc2688b0721ea4184879801b15221ee403a8b0f0e3e13cc2a686fb045201dc21e869b032e064c40d8b0510a218ac6068601157e21f44c18d4480eb1b7426890f50f5e32dc53b8b0b0e22024c37d8229044e01d44bd40938fba13d439586750f5e13445838cb714ee2c2c388906100362a441a68a2d135e2b945a185670f7625a44b888d30d4a1764359862702be14640498ad31496014c4a8873a89eb43d482287af00362a4465b8a7716161c441a690610cea177458784f50f7625a44a28d2716123d4c4ad893b09a22c1c87a8b3f00e62bd470b8ae512f61a6c2c48074967f1ebc00d8a91196e29dc5858711069a418487986750bba2c3c27a87bb12d225146938b091ea6256c49d84d1160e43d459f8af519862b9470bc5671a36341c3148ad310523e92661c7ab05c633e259fc7af196e29dc00d8a91069a41848798b0b0e2219d42ee8b0f09ea1eec4b488d3128a43d459f86e51612344c17182e105be197455f84a7198639dc5698989105239f259fca77152207bc5848d1305c60b8432e84a71dd1221e25386b985c60b8432e45dd9ea625fc3d784d1160e4184879801b15221ae470b44f58f5e006c5488cb714ee16f426887b9167a2d0c0398e7b161207bc1a68b0b0e221b944a688db05e20eec17a8161016a230c58385dd167e3d4c4ad892f20c227bc51689af1f0e16cc5828627133e180430182670256027c60880c5157e221c445813110ba3c3427a8f1710fd3d4e26887af196e29dc585871100362a441a687b9128e305c3dd85bd16862cf40398e7b1a4e2c2270bcc430fc6380c55f83bb160a0b7c70b869913111ae63ee84d121ea1ebc65b8a7716161c4483090f300362a441a687b9010a0204114843b0d3e206c42886b90f7625a45f88c430fc62afc1dd82df018630441968365029203e235cc43b04521ee47268b3d06ca01cc7668f5305c61ae44d444d1a1ea1ebc65b8a7716164184879801b152243dc2688695208a2622268c819104209a482c8835080a2afc5878ad31da20f1c4768bf111622d6c1ca872b09a143de21e8697104143d63bb906080eb43cc65b801b0f5e01d47748b0509423d9403d40758f5e2c1c65b8a7700362a441a687b91dd212242568af5167a01d2879c7d120c143c61e38c43113a0e5a877c2e100f543b60958c10820f02d41798c2b020d439e31385aea18f130c5a64e4b86d2392a35cc5bd08761e0c75a87011036130c23d8b430d7216ba852c69520b1401e3bb8c32848f0b1c1234fe98f02401a793c5511041392e21e8e3581ea0caa703c5091f1132de1108e0720c125ae05f901c90c70f3c226462d855e1bfa2fac41f0765177e110836318fe32da00dc7ad0f5e006c58843eb89e6121a138cb870df506960d28f2684df10a403c82d706b6109c6708328833f1dbc3b88ce0829f1e843cc828305a1006e0cf843d02fa053c16b87af0f72296c4d789ef06aa011c53b83eb161e1f242ef8ad304de0cb4108862d0cea064c34b869b133238d45838b05157e09c4585876d003509c60d483570e220b0c2fa896b0f761024138462d8f92296c1ab87b91afa20744108b0b104e1d7c37b87111c6a2c1c3d587bb00e625bc2fc8d671fd215642b384ef15c909be2ef8ad30f92296c21e835514ee0d5c4f789af02fa0b5c3dc80e3032e063c6be881d1042266458588270ebe2afc3d58711058638d458380730f7606a42fa8af512de25c44b984091ace226c4348fe90f12041c13780bd129d177e21e8be5032e218a1f5c19f087a1ebc1aa814f05ae177c5698be506b6065c07b8189064a089c01b862d07760fac1ec8e4b20cb1db4419881e9c971ebc52d8a7706ae1ee458587ed0e2211cc41a8e35160e1eec4b48bf10fc62f043958b050fa2304e2848ee28c5b11bc23588330fda09fc18445df8f5e067c21e814f14b61ee43bb85df0cea064c34b869b1c6a2c1c58281a90c561abc49c8bf117fa1f9455f83bb1825177e0cf843d20c90d5616b835d1bc9067e0a787af214a30e43168405086a10ec8738a5b135e28b44f78ad3157e26241aa85330f021a5482c8b0f033e392c2628ae5218e177a0cfc3c312d225cc5f888b110d22ff4669855b072a112c226815f0a320a340cf8880a1d30b0c6f850e78c5a10ec21a8405214a30e40a787af14b62b4c583835517a629dc2fa8b0b21ce1db48768675102a43bc58782bb15ea262434c8b050c5243a24c4c011001a003c4c450ef86aa2afc1f88b050d320bea876cabf1ad2206458787d307e22c12873c3550f5e2afc202880f1022202c6be8b0f07863d0c1f888ed160a2fc44588bfd072e189c31d812b05f6328457a462d85ae4294196862d045201dc34a8fd48c5b0b5c852832d21da439a138c96f12e225cc31688650d4a21a411986b304e2253a876c22900ee1e04875c5510df143a6872896aa1cf0b5c852832706ba)) (q (ReplayFast.packedGroup 6 0x3cf27c4c5850b0e01ea4b2c2df12c9193e325864e9a7f34fc10347698a0e1da47c451b78b5e16dc06b85faa36b3fb47e34d1780ca345a8d9c285076946c61b989f8a35f161400881470c4946b656e83cf153546ae3408af49ce739cc78f46158fb61ea430a8feca3532be42b38ae2a34f23544ca51a5960e2a547f88a5ea34729fc5998b29158e2a6453181ef0696016a8d0cfe712fd467e0a58e13062e01840f2519d8d1e1a4c008519b955a18ec55351998fae464a8cbc5c10b8a295a8cacaeb15f6175c5305141862e4502866ca8f03de29d25a3c7ff094643321a0cb47067a0d0453851938b0a3d6c8549153002146464158a3a9bf70b946fd4c2585ca30928c7c69b05ce052451f9030a31b051c1dc518b9b6e1edc4c451898aa215543805139a2722a0a8bbd17715f9461e0a386931ba10e9631083a50e4d46165138de6a30745a407c4e6d810a39b2057c7a7015d46063da8ab4a2ff08a4192517d956229b47688aa2a2f72d4c37150b18e5a42c25a4ced315ca2d2457a5179a2ba2c3a8bbcb330c762c828bac30f06120de406e40af8f52188c7ad80aea2e71f9488c8a8919662ae28afd11922be2a228b8c0f519c145be35c87aa8447161c11140a9815200da8b6c90712c13c7e78f8acca2d72b2c561863b157945a60cb916896ef2ddc59c5169831e3742854c7d72151459e06a85b2a153141c854516585ae0d7418451638fae141c347861c84471ea41968077044600e28b0ca5914ea3b84568429587320a541cb425584aa019a8afc3cf157138760b58e1c84471ea4111832c9d6f3adc51a515d960e18ec57a5157a2ae2a9a73ece7d14f9456e17d8e81135145660508036a2af101c568515586de0c328a9c71f05561c9a8a8c7b5155d453e8a2807ca1df2b1c6a28a9884ab1dfc12a8de685c70b8c877514d8e5a310a8a5c7771f4945260ff8308872722c41c9514795721044550514587e6379a8a1c2590e4d051609d81452286019a89ec61d227a188a8a1cf0900f54506709830ea27f1ea4196832506be325289ec1931c2544ee7c784b30a56187289cc1ef153944de00982089a07340c54a513586e60c2a899c25b0e4d44c6587912f8f6e2ad2887c2d9221d44b63eb80172222291c0cc8010913b446444e512b9592351454d4bfb97f60032888c5850fae0054284911092ab20ec4aa5129964e2c0c54f8ae1122e29a2327c64f00cd449e0bb8179061d44961ae90f4a247383440b5121815e18926e4c2d71b91447e1af90f4a23b0f1c44ecd45113a0e5288dc6a100f544661e383c31515445e5628bfd15b14456706830aa2270b84171807ea22318940b681910295443e1f0830ea21b01e48534971801a25c2885c7d70b0e38dc0065109832201ec2c3861ea20f0034882c03b214d40c6006854d0fb6161c8184e77803639dc59c457d8afa155a87fd0ff1605440e28f847d0961440600d8b36a1ff2bcc2e08b10a1fb033405950fb877a0e5a87cc085087d43d616b830c9a47348c54450f388f612d2872c37506152d262e88b0696832d04559833115b92d065a08b48a1230b5c63e50618c3a402e2c2858700fd3e9600d8fa51671384e0518e129f4b1ecc5864f538b0a161c03e4f3f80c601941ff4f3195b20f3c54b4f1795621edc5854f0d833206447984e7d85862b6273bc01b0f6a2aca726c4370872003a70bc19903223742709c16902952d0e5a18aef161a171c5914dff8e02076c3d546bf88561afa6e8c7d70c413726706835b061136ae3e986990c41364e00d8b389a830ddc1a14cc386ee0c2265bcb3b161e1a045924b3f967e2c22633cb3516161a045904c1796222c9c2e48b0296ef2c343408b22967f1a0458f4a4b94962cfc52c85cb15f12cfe2df85c514bd292e5838af50baa296a4dac63b15ad26be00d8ab30f6e2c324b9c3e900cd25c600d8f3c92df0f846d54969832a063c1dc4951855a110a4a4c18f015203fa489c7d9136921563eb858510a921c62c38b76902f080c1b783108f770b64848473b8ca63c4238ac49d09d61474243460980ce383470945dd83ea35022ecc5e11cf516363e88dfe8a1b07f45c744f5927e25ea268c1f7171d0ff62448d58857707fc188425f834e06a4438401b803637420afc2ad0455024e1fe84ea80eb1f2441282ba80e712546c9401b8f5e006c8308cb7152226bc5168a77069a43cc03a87850eda024c33a909315a6057c40d882510622c3c58383cf04be2c2437d86f9045215444c4869b160a18ac659897f12f2260c46a8c17115e1a9452582f30c0201cc3dd86ad0e2a143429a891280e71ee42de8b43167a01cc73d425f8f5e006c548906121e601d43b6909315a632dc53b809302be206c4128b0f079e20c41a687b90e1607bc4fa88d711a623545ba896912fe1b9c3dd87e5091216f45a18e4d167a189c6868073019616c20afc76d087610f4875898881271ebc65b8a7720c201d43b690f3104210ec21e898921ca006c5488269157e35f458783c7103220cc569840510620d344bd86f91686131c3dd896912e62fc44348b5b08961cac40b40758f5e41848798cb714ee006c548834d16161c4487a84d100ea20841348405087610ac21e8c6711de305c3dd897b168501d626890f50f5e2c2c8798cb720c2006c3dc84f50e5601d4584872d161e1c8438f854d01261a7c4c485090452) (q (ReplayFast.packedGroup 6 0x20dc35b52198be636ea2a0c5290af114de2a085370f19466620590fa8c7b030431e85929bf303042c9496d8fae25b2438c7db10e12f8e2df8be2913b0bac44e415180260542370c5db0dc1097e046825e830f061c6fc44fd8fb613f285ec7db217941e63c19044a00314248cc4e838fa2322a6f4c7cb1d0526e61f190008e771cec4dc49d18eee1f4441688190d221a5440d819900f21c0417d82a90e5237a42918e56909334544e846cd90921b324b6c96d00cd384e2bf8e1290e305244384f0b868e3c2a0a8d07902a143962f18fb89e331f2c8724b478f9648623fbc7cf168d097e00e825e830f1fdc0c34c4d8c7a3132308c6991e310b8e21482e28c1f183c30851cf8fae473a5abd00b16ad46be3ed91aea213066488442238b0a088a93bc5d70011134600b84d0916f1f6445b42158fae0852089c5d5022549d600b90329a4b18a46924bd78f9a2f5a4b7c65512dd1c960308724a4231f5c90851ff8efe47fa90ac6972429410e3ec9042a4471f2c91151338fb244ca818d03120b9444688888549a830b6c6a049678d2e259a814c5832051315e3e58c569e4715fc7914f258f963c92800c2d7200139ce1c68e72a4a7111c92950598d2241627fac6531fe925563e689549bf71f646fd4c258fb230925a0c2eb168142461ad9090a4e7154425a473b8f9a1cea840c2db210131163e78c44897b11f425e4ea185123a82631c37b18c549c677986ad0d6a1a0c0d5526f811a023c229526d8d0649ae0d186aea4d3027c14a52678e8a491637692450ddd49963e68745239e1bba931c585171d4986206923c9e4329a454f8f2115c1497e3d18e2f0ae948f691e8a909e932ff484c8f48a4bb211c5f5516584064592783c1fd1e0d496e10186d50de212846d952599a8a30d47f74b958be22e5292bc5f11aa549568818f68a4a7492c19d8a4ea4a32b4c927c7b7154549168819153a2a64912926c3791ef13e5e87c88209c03380457a4ead908e17c475646cd859e092c12681d31f2e083423a82870d99492e198833514a9492657d8a8f15fa339453a4c8595c2490c54f485ba48e0c2c1868f3f10b5264616b85870b0a32149138990a48f028c0b480dca48b03a43935243a15e29a2920c34b14d148fe29785270f4548f655f8af5160e2b4c7908a5a9e2320e43268f10a47721a48b049c39076270a91cc7cd23aa476a91bce6f159948d63da8aaca0eb101483a523386660d2c528523186663392917c52f0eb948b62bf86490bc616ba4e5c2db139545668ac89f8a4571254579522983c202d487a4ec18be23b027d6cbc71f59489e0e98038a44b1ecc53b49c98afe194c4e4522391ee184c3a69142a3e703048f9521b8fa6486a910c42d085e3cf290fc75b03f61bca892c203224943e604190f890b70a140b58066889b112c226828d02fe216a90ecaad154e2a1c7798a50a43720a440c5219a3b6485e280871ea42b20d46e54e338fa61df4719521384f22da28e6c50910aa47346094f058caa3f1c5b78f0504f2379a908c50713c1483e35f8820a41b141c605520b91ce09ec1ff5209a22e1f843f28d0f0e5a0f0c56d520786de07d4188511586de4452171c36305c60c924afc42d085e257a902c2c908d5471e031852f0c4146d63e9843900f642f62c390bc9c2708147e391b69947328c83581911c25463e8da8ca2928336943ba84370fa625048c782e70c213c663e985070ed2471c5b042478a0e091a3b4c9930ed10e561e18bf11162334c1ca872b1e3146d6709906a8c2318448da5203a0d627e418681f91f8d480621d881aa3ff10dc4d8807ca3fb44643f151938a12464a8d9c061236527a62c289e8a3f72c3c8bc8ad317fa2afa8fcc7d30d3644228fbcad717fa2b0a8fac7d3102240e4312496f81aa25ba8f9c0b9004d47c689e906aa3df210432c87cd23db1fac3fe504384b6410a8f5c14900fd47a62f485ae97f3142403e496f8afe2fe24b6c14112da25ba872c7ff21ca034c420424793c235da10bc217048d05c60b78171061520fe41f880108ea06ec4ba51e7932645128f2c2e5076d33d615483b28c43187467a8620a3c71f343298c568e4b264c3b587249feb15fc2d74e078122023435a4941936215fc3eb8e0712821d0c4c985091f8e3fd28f0d0d123b1477e3f08c4322d545163b49145001d304e3eb8017182545163b591449be714244f04d778fae37ca438c2e710e235dc006496f85b225bc0334e079362381c4a049b185ca26c285ec2e710e1104e20990bc9be73f1c6f9453185b20f848ec44a98e8214042b884a90ca214c28eec08d011e11424b9d1d919ce25ca8edcbab0ffd47663eb83b30762050412d8066a3af1f5c47b88b6a3ab14042984c71857a31c2657c279195d42f683b90bc9cc3192473051d384de0c9a8e8c0d120d5473e8e7820511ee3d328e7c2850e8a07f45d585011dc54736312816d16dd43a61e190e8a39703cc01b51c981a60c428e3c16d0c492dee4698bf118862e743958b7aa38b161c6ae51b38afe03648d951c3878e0e521abc34d06ae293a8e0d0d10beb0b7c2fa51bf9f8e328a8dec3e711ed46ee2198431001d410e1739042a373311410288f6a3673f1c2db44fd8b0a187c30e814109fa019a438c14910e23fb41d986251f8e193c0bc85210ce52d5e5ab807e8c1327648d9820686e30dc43044f3d801a) (ReplayFast.packedGroup 6 0x12d20e0c07f0c9607041cf864c89b7136c369464d8c9a37d25b3c9a90a12302a325c07f03820f7c3258ceb1c564b642118b669c571f6c13890bd1c5619743a4850900221dec6054b6780fe07041ef864b0fb6358467580611bbe0b7c5b382711c56100c8ec4b6788664b62111c223160121c60318e3a84472c942df8b0e80ff088c03f86738a0e1de45c546598a9e152c677425784ae0eda03fc07f0446402c3ed850725b9088e03f839f044513f65708ee515090e7e8dd8dde844701fc111842304e1088e111807f073e09c21efc5850b0e19721cfc14707d201ec2c3839e84e3134403c8270873f1f6c6b0861f0c4a38f429085090ce619740bb82e719ea21c2111c07f0fb6088c17287ab05ca1f6c1cf922304c61ffc1db81411081088e111858705ce2d9a111c65d0b0a2d9c7a9865909f901fe03f92bb217a088c3b783de8447088c17287651701088e95d82229ea71f6c30e861f028e134432bc4810075088e85e87db0c9a38ac3b2899305f626a40a08f5317c101fe1118187217a195c03f48b7898a13a2281c4c70a05195e3bc83df93621be426389a880ff01fc1118187202e061c3ed8e2b0e8e2dbc8f081410d961ea438e8624830f061c1d2c83b17ed01fe03f83a487b7466c90e43a587b6088c1d2905d0c9a37d42c2865c87b7088c82e8855116e0f6c6fd865c874b20ec1ef4223874a088c8308a2f0cae4a42830c07f074938165818af3153e2a145349277165d01fe82e877910aa26c403f43a5874a088c7029017a52238ae85e864d004a0044316c00f007618b2702c3a5217a193442a862d007637d64d8877b001d18b6316915a9b37130c93a4b818fb61bec11281d9231a0bea1d2c3a50caf195c86788f70cb21f6c420825b254925ce3e284e304950e963ed8b810f5225cc3a58501074a1ffa5c0c7db0f56475c5c0874d0ffd326e1b58df489fb210469d44d18dfe0abc37c422389a221341118083010a185c71b84fd0c2b1de44bd44fd8f821efc3ed85f71b360de435b8ea31c7a405a111c4d1109a1f0485e84fd1e1e185411183830a62326c25592be993714c4255874719364752111c64d04451856268884d217a13f47e78cf10c2a38f485e864d1bf6462c03e8b57898612844f44615a17a193442a918b1c5601f227ec7c10f7e17dc1bc86b71d4613f400b8ee9094a4b7a27ec4b5255e2e3a268c7db09fa020c04286171c6e1344262897b0a92418430a84e920ba12ac5ab90cf1c094186956821b20c1134604284d10c2a366a71bc54f0a961be230ac7db0cae23dc86786151af2405a6cdc7db20ba18742c2922724c5185e37d85530dfd13463ed84d1255a402c71b44fd89fa4b846cd87db23de1d146cc92550fea276430b8726a5c34ab492ac7451e9a1bb425590ce89fb1f6c27e8d9b24a94b7e25890f324e94abe91386fea4ab1d146cc92550dd913f63ed84d1255a417496f84fd0eb64aba96fc4b500721bfa96ec62507521eaa96dc3a3064d2e564218b94843b0dac10e464b80ca192c45b4c498fb63122715c2e51c5626c25abcb57094201fa624c2e718914b66349864c8d9b210c3668b9500914b5e1308996a5ab0e8c1dc52d385a209dc14083b0a5a30a1c10652cf8c9e13f2966c0171dd14b2e9408b1084471f6c85e8d7901f2088a8dec0490499461e36b86ed0a46019a675c64f116d1b5e37882870dd91b461988d428c9b0fa40a390bd184a01ea1f4c08101064a520e0c7db1072193467591bd07be0fa4867852917061b5c36891870be20702964c4251039391e72390eea58f02fc17b52c580c601843ae4881937627ec51c8880a5870cd468f52c186fa2e9295fc52f0dd9061e41d818707bd33d667a83b6a57b1e8c3cc82a505a14aee41b91eea5734ae457185d514ad4ae62e885db14b13c865668f1f16063c8459352b795862be456b8a5f152a0ef465852b59576422453752b380ee0b5210ec2df08620872958c331067229aa615cc2b02254abe37687ff094a433a956c65911ee2dc4955c2010ddd490e9218ae0a5530a9412544038512100a953c03700720ca2952c6172265350e6a187e4a5470dfc2fb52a186fe3de2661c203198546d64158cf0a0df42644ee5043886603dc5ff4e1b9c362c0a673ca3f001e39348da496d85b20f944b6904319ce00e403e807b006e41ba4b6c8f7188a1d2c4b650ab85b207f4855529f80c20814474529d86f236da8dcc3770da936de16c83e11e960c2c10280d300cd366e3ed874523721bba30bc6170769259603b801119c236dc4b28d9aa3eb1ca480591f4a487490c59d529b879e3b8294ccaf314662ada436c86d10e6010c0f5823a9adb1ecc534463f8c8218fc5cd47898f1235b422951efa3de46f63ed87f9237a1fea8ffc439236928fe8ff82e7029228fa8dac147184a020434d929523694a5e2f98cc0a52b14248d751ff8fb61dfc13091ff2527142439452919a2e48ba6b2cd65150d4a3e2f687c4a09f18ec5e38bf1209e1722946c7b7155d4a2e21d927e936b334c4da87e09e231f5c788528986fa1f1a366c37d0d9a396a943cae1196229a2942cad9196229826f7c84506fa0b3c71886a3033237ba6bdc7451b3203a46f347a18f4235ec3cd507386fe17cc83952839fde29a2940c7b7156d49fe4158775103549f66108e98a4f70ef46588e9914991e7e140879ea4f3)))) (q (q (ReplayFast.packedGroup 6 0x25bc0e38255128226a212ac167029612a412a496fa05225bc8f3807c84ab264c12a4941827e3d1a3d8c0ab0296006c4a045fb96462a6c5648b3715ba299489590991ebd17361108fe8870b048c2e68045070916c650a8fa71421052e3e985fb0d22059c5ee85e10296028c7db414b8fa617ec3488bdd02ce3e6c2d8857f0c922d840a580ab12e206442c6414b8fa602043bf8da5029517ee3d885fa8e171c2c53f47b19b961ec44d5c6990d3600343bf81670afe383c4d580a51c7216ca73ecb29163e298453e8e7d13ba2b62665cac314a6332c55c4e3989ba1be26e5cdcb0bf715fc2fd858d16c23c341384dcb82ce1ec424f89a98eee372c64c89a88f632fe42fd87b0929f1f4c7b247b197f215fc3e98b6110aa187c4a791b323a2052c3d8911b231d1ec605581470f623cf20a5c081147e052a4a7c1670fa62fe44a74bb1976244125fcc0ab17f2339c3bf89aa9b4b018c0308c0b0eba14248a74ce7803636925fcc7771b962fe43bb857f0fa641ac707913d014a142403e81db0df52fe65fc869b0d3228fc6738bb100ee441a5fcc69b0d3215fc3e9865320da2fe489e85091c713ad6052865c9c73383c3bb80a50cba384e64c82fa92cb0dec71c494f8afe47a470947b18f6225920d0c1a1129d145628a85110d5939c626184869c47215430e861f0a0204ec4c981449c2715fc30f8f5120d50a7e7c784b30e46149414f427784ee1c8a14fc29f0f39328e1af832697f705d43084bf98ca61a6c2bf87d3147e40c402c8bb10cb92d9e1648e2285970b2c0ff824c948700d408f476983f61bba308cb7100ce1ffc14286ee86eb0dd436a427784ee1e720b3c57f0fa6059c324869117ba2d8442a858d032212d488641678eee059c5fc86110caa3c142fd876925c9184694a8bf90b1a44443bb857f16c24b7a0b3c777252a15fc3e981670b1a444489d8a430c224b7a521c58d0fa6328c2fdc7d30eee20642c680ab1f8e194c90885fb10a210bc17d41678eee4a5405587d30d36372c4d58b6720ba290c0b392e096cf1a6434d8bfb0eee26ac94a857f0fa6134425a8e13002a14245b3862300c639c2387c70f15d527263828b2a8bf71e0c75a8819085a21422d8c8271391059e01a857f002a462c37c86fb227a188c23d82290b62052c4a491b7070a17ec0b3811ea0bb20cc6e1503f904a478a5fcc6990d362fec5fc84a725c138565678aa513da29ca709c57f24e611ec240913d20d9372e34c869b05f5140e28180109a070b9432e4bf98d221a6c34c80ab0dae1bc497084d11c26081c5d88b8d1c2902ae5fc85e70f7e208c416857f1cf627941978c3b1b961f4c2fe92950eee383c37c86fb0986131418c81db0072029472880ab0b6a16cc26f86271f8e26ac133858d080a01e40c581212262498c928844da07e4a148778979130a417443588691a060f3c71f844d14a5327e55a92b1193d48c6538923115152fe66e5928b0eee4a54971869917f24b9687986f8a5c71ddc3e9858d1f2e444496f4bf9a52a15fc70787770fa61a6434d89ab17f60bec2db913d014a2fe294ac57f1c1e1ddc3e98059147e0b9c12389a917624a52970c6990d36476296fc4b50df13e5e3c08f96a5bb20ac3e0528b8afe1f4c69587771c1e3d946bc89a90a1239e44f08e8325163f1c4118e4923e14b6611082d4993f2b7c5418b2d1596327c54e52cf99ca29c295fc3a306594ace21d8820a55f0d145264bb18d321a6c00846d1879e1b42123c7d30d321df4123463f8ace24e44ac8bb10d661ad466d86830c7d11361e788632386314c0d381cf013e1132954c015002e0ba473452a5a5660abc954528d8afe4a32951c5eb18394a3689e85b2a50b2c1c941c7b71559445e2f38bc4a1df445c877872d24a941764bf898511aa21a482e8d02a4c73d4c3968f16a07f40fc55c84b7151540fe92a897f130a2354434903f1a0549568fe802b151148767c78728a0bb0f3c1784dcb8fa620bc6e58dc3241a4172882c00d00ee003c882520d8fa61a646014dcb905e1f4c34d8dcaa3df1dec70a51e18fae1de490651d9896a13428ebcb8f1dd2081c03284b0a3ab08841b5919798fe37928c6cabb158e1c4c537518b9c6e120426850dfa1be27e28b0c77b0e512e0603f8b810d3610e42c6515b8eda0bea85ec82f1d0310947e44df595be2a0c5788b250dc2299a5fdc017001e12d43c18e80970301fc5fd8699170237d451f800c92e70ddc4b94b8185ca003c7268783170137d603f8bfb0d3228fc008865c8a7f1e0c29f807c97f701fc3ed8f8917f637d2830c171038941763bb82fa97f71f6c03f8f890b0e05245fd4f89886e3ad26facdf51f11405e57c916115f93e2603f87db0cba3a241388eb500211aee95187c080ff01fc35d8147033230947c487db1f6335e46ef44b98a5612e2624ccaf076d1aee03f86bb189137d6339800e9893070435146bb8d1e09c42688df50d1e1aea360cb35165e1c1457946bb8d761f6c3bd82610e523124284803a8d771a4c8ce800d0cb90a9615282a10df50e7e35d86c10f7d0aae15382ab0df507062a88fb080ff01fc1cf81c09ea74a345844e3d9652298c53f927715d938ee8cb85909c572c0c9418b108c9b4a1457d439f8fb619cc28387792422402c327861c838301fc0e088430fb61d9463b864b259e0e7a325c25b0e861c821cfc7bf0bda) (q (ReplayFast.packedGroup 6 0x194c2bf906d0f563c74170847d1eb6187452386a293532b845348c2b250d25c616c830b1e9603641438066929f07743d38bcb0e42148c394491d879e0b0c842844a91d3111c1759172912301f456047e7868e0f3c318891c8fa71ecc55f478383b61e9c3d486170df61dec38c8f5b001d1a4656484b7153517ee5b786f3040a07f4771852100cd15be9098c12887f2c0c9158b2e83171a6457f407d80fa274400d87830ade2b2403e877d20b22cdc3e98691010a206441a8add0bf626144348821010610fc4188b31080a28fc61992111502193c768818b15351e0e03e8691089a26ba387c17524151c2e3a18e4f0f35189610286ee8bf7334c3958e328adf141c3be807d0d221f4c5c5900b19d618946f991ea889b163421d870a87b7294c4958a88859b08044744223886a20720c5c08300fa1a443e98f971afe0b5c4a7900b03fa196438741678f06206203ec2230bf60b343bb81670df2062c385807c831713144d4407d80fa0b343bb81670df61f4c1118819105e22445c085fb07b608ac0ec81d30e421bc4395848903162b445698ad715be2ae42e48c351369062e166816700fa1ddc37c8b81044616348888971096a1bec2fd83db0456074c37884890fa60764390872b103220bc6308891031649347009131089a45ac31d856e889b38045258d9483170b340b3807d0eee1be45c082230b1a44444b884b50df617ec1ed822b03a61bc426e87c5065e12243e981d90e422dbc39588c71c1e373c3098819105e10fc0c5900918c222441fd817b016a44c422687e722f245ac88c856f096e271454747e78b2e1f9a1edc07d059a1ddc37c8b81044616348888971096a17ec3e98819105e10fc37d840511224a5c10d807b22120f7c6ae8d17247a289c390872b226211343db83da889b24644bf91fd1ba9059e03e82cd170217ec111858d0fa61ddc40c882f1122318451f843f2012444420289c90df629fc70b861f23f214043d48587043607640e987210e561d741338061051245d45c085fd1e2e2d1464f844d22d6059c8cd4b4595be2ae4551923115b1113664f844d1ef20cbc5a2897f24a92d1646a8dd502ce3472594d249157929fe68b9291230928fe2c687d30e1610f42838a2f238e47824e4c07d059a088c3bb8b810b1a44444b892de889b397c22649aba34e25fa3f3cb01157a2a9c57e8a7507862d3c84c87e6935301f4744861712e22e3c4a7922692e301f45c087d3241a20bc7cb496f802247620b3d2b10f6e059a4a0d12722e90c5620383310629224616682231a911afe3db8aa48ce702fc6a1453f9a2e48bc60943938a7e2b1a166c5fb04461f4c339801b164616343bb88191282141c51792110f621ca45988a270e0212ec2628aef059a1afc4d742cd8fa6141c394824f080a2b2403e8aff2436224416687f115ba33cc54d8dab12020ef409583929283088c2fd870b135d22466bd8b2a8f63141c5c49211144e1bea392c1d904550b363be921b059a43e488891130a0e1df404187d324221ca44a788f701d21c3e8a08daa8e17163417dc777087a0bea339c2230bf61f4c2c687770872206417d85070ce648448fa470385ae1c0a384cb4d044230cc7258b8c8e0703d4651469b8d362cc43858b288d37398c7e18a80895312a45988b290e122bb2254c4a913922bba34ccaef092a2caa306caf916b22c7a2fdc22304a914fe55e8ac3158a33cc55d44a98e061c3a19ec33d16890b363e988208127335c049428b8efe4aca111c6990d36088c5d842478ece3fca111c07d0fa628fc3bf84a90a7e49fc7e4882f104647bc2fd907905162d241238223059a0aac2c387211aba1cac8fe898510d215bc2df8ad315522c2c5a78a768adf2b5c2b78b20851712a403e91ef0a7e3f24411882f0fa649fc51f860d1baa0a2c56991fb15522c2c53b83c321290a2e3068675147e12a43e9853f24fe3f2441785fb1baa493c76583c323de1dfc145856f0c762ff44bf8983130a246449286a510d2172475b926d1a161ab435784891c2a15642af84e9035212ec16685bb01361edc01788908adf2ab453d84070ade2d3a306c4a90a7e3f2441191308bf71dfc822807d095214fc7e4882f15a21f4c93f8afd23de29d451f8abd10462c041e1877f154e455c4f6856f872a23b229fc69b0d3209c2254c77f208a26ba1c2ca6f1a46268a166c783193214fa13bc63b22e5091e56185bf157d059e5488b0914ee3394587414b86c20b5c7664145a3522bf2055c59315f101f60b3814b00fa1a444188e6080fb052c3b387250caa3f1c4c9807d10660b3203ec7251f8e052c3b3865513263c243e98df300fa059c254857f015609dc03d814505ba03440598195104102ae3928fc702961d9c32a89931e121f4c6f986270c1a01f40558167207e091c13b807b00362084202818b087a34642fd85e901960e1213bc0ab02ce052c30687250ece3f1c32a899312e215bc2838276848f052c3b3903f048e47fc17d47258afe2d84055860d0fa601f40a587671c4625c2306c07d04ab020404282710b1901f6055807d04aa339a166c2cd0f3509560a588330fa6370a03ec0ab19ce052c3e9860d0afe09540b387d30d421c9424f89ab00f91c962bf87d30d42059c8e8853e84ab052c3e987b104aa18367e3860d0e491ec60558ce684ab052c81f87b107f6059c5fc849f0d36) (ReplayFast.packedGroup 6 0x4fc285873d0e4530a637b80cd0f4a0b748dc929f174e0c2c0b580b3185249344bd80fd055a45fa614c4b5010a0b4439e8dc4826f0b7409b90fc98471ed45934c13943604325fcc0f5035e034c08f4b9999e21e4c7f5483d8df61e74152822a870f2ab45438a5115463d84550425785ca095a17ad14900cd0a3e534833506260bac46a8947150a0e0c1c381ef088e347c17882f516060eec05a8d89166a1c1c147883b08ba2cec503872d159a3bfc6fd8489176216d2147c70703de3aec1478b3a898334bc68540418ff61ff43a6899e807b364c265843f16062cbc48c8c13007a0104593883d03de130241ec919165e2c0c265843f182600f40208b27128e2e6464384c1950a16542c880bf0c7629a493c8b3a808300f426582eb107a2b843668ead1c0900f660984cb087e2cbc4a38b350d8200f459384c118462cea01ec9471606240c2b384d9173200f44a381e103de07c45428fd3156e1b8c46a89191492271c395872d167616443e586271df61ffc43783bb12560102260cb031072006457084c117f217c43df4c13899643fa260cb2f1606006c59c84cb087e0eec1e783bd16762b343e78c130d8230a42e88b271072130462fc7fd0e9a266a614c3bb1232251c2ca859105de189c7ce8f1298270ef456683cf1676132c21f8b03123220f495d8b27163a174465f483d907a132c5818b2f088e251c5fc8b95150a07bc6438b9897f32354943483d879e0ef459d883d15992f663e2836d1bbd2f5e3b4806685f31e94257806717ae2a7c0f084ad15e6129c2f1865b0b661efc3e280b5019e211c421832f12622b8459a81f7079e2a1417c83218e260b0c46b886506412f5e0cf8b87840a019a4b2c017121b074c12e488585ce340a41fc4ad0bce16e405a86f103c20be22b6c1ef0e0e1cb47f042bd91aa32c458140bb99060af405d887489df3f6c57f44eb99b22c6c59286291601139695c8ae90bae297a24ec7cf093913063e78839093b1fec3fc83e71335119e7508c2888cb02d44fc437b85ae4752165c7c504421e3c08a82d4842f12544a28bc71e26046691485948127065c34f408784960924164820c80f730cc5a68429170d01de26184a109d500ee0338b711bd900e61bd804500f6085c67585dd193e019c01d82cf17b2318c0438077036a047c06480390986489a043c57119461dbc296879c807700ec2f48217193e019c03d804506f633ac2f7808705ba0324609800d08ce38242628ca3012614b408c824b05960f645138723008a0dec67580870192304c3bc800c85970dec04380c905ba0c2a08cc4650615021e10b8c9f00ce0dec02285dd007617cc08c80870986411a08cc49d208d021e10b8c9f00ce0dec02285dd19d600ec2f9807b208e0b2c5fc803b0232085c64f8067008a13ac29485e90bde3564049808706f633ac2f982cb17ae1bfc2608307047a11ac23a842f1095130664f837b008a17744428ee2810f085c64f806706f601142ee8ceb0076130427284ef0192021c261849d09d513d63d4848689df0fbc03d837b008a31f4704920705ba06d4165808689cb0fbc2f784e509c2335c29385290ffe1e942e184870192021a260c3ef042e00ec2f485ef06f60b3c4868975107e36bc293866a88ab2c045878b1b0c5231b2078c0f116622bfc58c8b3716562c343968fdb0cee3cec70142cb893a004426084f4842f01ec1bd80d30376382201cc37b008a0b2c033837b008a0b3c2b88c5f09d6127401c403b8076115403d8965036a134201dc07b008a0dec09280c912ca06d422a8217098600ea22ac455008a1314277856d00ce327e0ff82c918c5085e0fa8217001d1a7e34f807d0d4531fe297866a88ab0dec06981bb1c4d03fe64f859281e3006c591407b88aa0dec0228ceb00f633842628c7f09de03242a48c3301fd01ee1bd80450bba11540788195036a01ec71384c301a613bc27685251c1a481403344558be611547d24ceb843e0b1c1254ce7847a1bfa651c4c509eb15b427544679946448a22ac11106f613d41888c6308aa119c7e44ca38956356227ac37b008a177427a82c7047a328a27ac24b043e13d421781970b19328e7f48ce101e237ac03d4c9f99b218a458d4c7f86f6011471384ef09da06ec29282bb9c1a0aec0334c2b80fa1a7c40f4c1381e22fe60da8e0897af1e9438ac4c30e292f2e3d38de5044231fa0cfc19f0bce12b460c8e5303fa2ec62c085831261067e0cf8c412595067e3678bcb15c22ec45348af301b2018c2de85e3164e06a46ed8ab7224a0d84542830b033e0d4401f8bab07c22c7474a8b3b159a18ac357893b1286225c434810b20ea3d0a0cfc6cf17ae178c5e587c1033e21325ebd1b301b2018c5eb8bab0f7a0c2a5e5c3731d161b3e16b8dde833f036439e86ed0dde129c0fe8db31262160c6ef8feb174e01841b0830b02d602cc07b91d9033e021436786f897632dcc01a8b6181b20de42f58fa102512d663768e2f0f4613947734b4585861c4c35386ed0e56336c4b086a51d2a346a53fc3ef10761fea51fc661175527263e289b586d64b2a4d4c37724b5041e08380e3153e2b345ef8ae1077a29a43538b03250e234c4768ccd1e422b841a381a9166a3c2c229840505860cac1108a84820f2f7c5888a9f159a2b841de8a69068e06a42e58107153e2b343e686a715c20ef494089a91606))) (q (ReplayFast.packedGroup 6 0x1cac3cd857b1f9207041528199131127fe3e8871e922736ec2de89830d4a20f23abc07306f20d843ab885b8f6e29423abc07306c22e9c92785cb0b5201cc1bb836102220ab45d381a90d5e24e45f88bfd0f6e2adc550882b0eda1f548c8875719c516a60398361062d0e7e030866e862f200c6ef4073855a4b742d48e95055a4b7418b85a90a4a01cc8d58b0280e74b744898ccd055a16a465b8ba701fa044418b852510b649341cf868100e5216e66692dd055a16a465b8ba70222244c29289ff0d022b845668bfd12fe246442d49ff855a333496e85a9196e2e9c08889130a4a2c445698abf14b63d2419d835115520dec53b485b974e0ab408887c525ba333418b85a91226149433a85bd0d02164c05a87b7156e0b5c87a899110b60c2c1428f591f95244e2d4831725ba0ab4305cb811d2916a618b85a915ea16a4156860b160d195e0d48edd0d5d182e5d382ad199a0c5c2d4860b123225fc8fd8ba7055a04443e28ccd0b522c3c48c897f0fca0eec2de82d906162f1c49c86571079182e5d380fd055a04443e28ccd062e16a458785bd1612182c16c8b810b2203fc24a80b515ca0c2c92683bb1a6220f2305d1fb13061a94039924d107916a666692dd1fba16a492680fd062e4b7408882ad174e182c3d98b03087e0e7c6dc8b81122a246458e88af12fe318a32bc0d3019231dc3b287d91226195c4d645a9a5ba0ab42d4860b8f662c9a2d4cba725ba27fc96e8ddf02224b7466687c50b7a3f742d486af035235b22d4c2d7055a1f1418b85f701fa16f496e8111127624e448c8bf117fa1ecc5818acd0b2602d43b28d0d0fb2192c87a91d5226d0c5e96e8ddf06f64b741568525174e03f415681110f8a4b7485b89e5062e377c16b8e950b7a182c5848ad314ee3ccc572883d06a200fc0d4870d0b51182e5d392dd0c1627fe3d98ae08c1703f415681110f8a4b7485b89e5062e377c74a85bd0f660b5c5428c8714d22bcc1a881a9007e1abc2d4c93b112e182c914810c862f1f1485b82ad01fa32343b2857f13fe279465186fb0df219749139273096a0b6c3d5830901060c343ed83170b523742651c57f002e1be437d847b098e46cc651869f197e1e9c16c9120997f15fc4ff92030f5616a43ed919f1ba1328e4ff808104560b5c65185a9240532364f287650607367c71b92de82230c0c16b8111191a15fc6254ca3a306385c5ff4c8d86060d8466692dd055a1e3c3d989759d0e2cea3c7cb07161e18ac582411186060d8466692dd05ae0ab407e8ba709d61e3c926896523aa04424b2c58507be089c12e411189d62e0416b836118822594088832917fe25d411481910881259692682d706c243d44b289f892eb13ac5c082d706c2189c1948bff045236f47e5478f855a0c0c1b08ccd09d62e0496e82d70c4e03f45d3885b13221e3c4ba82ad0c4e0c0c1b082d7199a13ac5c08ba710b626447e540a193f2028486f497585ae0d847368dbd1fb22ffc1139159002a399a3c7cbcb0f1e187c31188018a9a024a3aac5850b0e197410d825c86070c0c8da8dde8607189c1568c8d0606377c898875525091fbe3db8b068eaf2e140a784390a8e1a7a3aac07d0c56327a292cb27066f1ecc583430381fa2e9c666908d106e179c19b87a50eaa0fd418187ef17564af429285b68eab20dc19b87a70f4a20043ab89750eaa03642db81e5002e12ca64fcaab0f6e2c12646c627055a377c03e882b18ae13aa631c7e10c021cac6314c83a3ee1f8439587650fb2009437d87250e41318e3b287d91ea901ce5a48b0f1612457457a8ae500e647ea1cfc43f15c22b3460b8c3517f90ab64218c0719e2318c00b8ddf10861db437d822b055a05941cf881e98db1d943cd4c63908633c45d387bf0bda04dc63b4bf9876e0ec40c89082826f12d45c88085026d2e6678f8e73228d25be72c8b0487ff422c2ca830195e2125459641378ede053a07ec0fd03fa315207ec0fd002a0ffc4218c63026e31041b082d723aa1d9437c86fb19f211ec26382290bee00d4376896f17f21d4a09bc0fd06021be45cc813698c703f42538f6c907b296c5838d1115a50ffe07e8cf1180e04dc180c47b1ed90a4e56f863115a103f632e82dd237203f460387bf026e0c042f385ed05250c065c884b502ca08ac30b42938cba0b748dc80fd180e04dc3df8c5d0bee13747b64165854a323209bd02d0df103f632e82dd23724a7c5d38837108603f43d58e51014e02b409b875300ce1bb42558525052620f43b78771096a0592149c2dd18820d842fb830b0602410c1ff413798ee210c41b865d01fa394416e87ab0b0e20ac05880ad014e46e45d3813718c61bdc1808293061a30a61b08dde86030de4926906114850a4e33481c702f60c043e285f712f608a46ef4137908620dc32e80fd05ba1eac2c3882b015a46e436e8ba705d6020c04084b5249a238c1158c4120862ffc26e84050dda1cac09b87b3161e296c5698b0714ee2afc1a88f40826f2cec5708b27163a0a4c5348acd06a20fc207ec65d05ba46e43d280fd010230a409b80f720e130a607e8083253e1d4c03386ed095612d463b40fd8cba0b748dc929f174e30a463180fd0ea6019c37684ab21e6371404282d098c71bec30b8771001930a637c876f09a103f632e80cd00c61e9416e91b90dee30a41b08379045603f404282ab0166) (q (ReplayFast.packedGroup 6 0x348c5901085eb20ec5f5405580aa0bd4296852f0db2121c10d81f503bf077c38d86fa8db303442c185b684df09bc1aa44878cba01542c08e0f090e47546ef448780aa16047078fa485eb0dbc7458e0d05e9015602a82ff05b61ea406c80d701a20dbc32e86d9090e019c164824d0092130c73886f78e321be236cc52d093e019c0248c72890f47bc3d485231b46121c73886f70092092202ac97123de015436c81b092e31ea42c1858122aa07d432e41b186de3d1489191150eba1d946d1405586de3d143e58745108201543a5899f18fa0c4490389710f520b7432e80e90b6e127c23d921d0dfe1de411e82af036205ec0c8846a9b971f8459d4dbd9cae31da4d6c76500c601943a0879d0a3a26b26d9c7d70276188a6d5c7d71c4526b64d68dab0e4536be868842308e136ae51388e29b4b088447147718c622c723b7c7710ede00326caca5b14ee2b9457a9277161126b63ec89ac9af720bc5dc4d6d94c21c1c5264d33962a1c1c53c4cf5965a1c1c5414cc7962e2c2c54c8a6316422ccc2e58677035218ac6994cc3906a370a624c7d71f1e18747ad869f215214b48f04c0583a608aa5b5cae100fa2b522e6c43b087a17340064b45944e1ca24c7c7b315a5263630e8f5b0d7a1a8a4c5cfc723e125b6602800c8d931c4c43289051a12389426a430593ca12b45d48eb309e21b2418285b8812b1bbc376823f0b4e14ac04a49518e8a1f2c3fc86ed0a562d8a3ddc5d7092a331a381c8391f5d198e3e587fd0cc62daa326c2eb077a0bc4326927b219914a656a8f9f14f10afe87c881b0aaa207213ec0850885075629481d504fa208c41d8839057e0b641f287cf0e0639445828b071d2a292c57a8629107a24ec48c8593016a377c3acc36106151c0e3e783e505b209f441181d50f663574053830b06c24a02294c1d5002a004c13e8823107601fc2bf896c83ab0afc16c83e50f9e075462285290e060c2c92383b70e36098c32e87ab09061be2381c27d0eb214a45c081d5188a208c41d82bf05b20f943e7837706c21c0c1879247076e33d438d82631f311c0e16c83e50f9e0a1c6578209146e0edc5fc8703002e064403184430e520214285475983aa1d14622452983aa311413e83e50a522dc43ac80d912e21eec3de86eb0b7114a64c581d5188a0b641f28951131a263c294806701b2098c0f24529857e14b42948d7b1945263e62288410e960364862498d84fa0f943de8d6c92a309f40ea8c45104620ec1f287cf146e35b416c83b703220d845fc89510df5262e0ea874d1889075613e8823057e0b641f287cf0fe2263c80681d51283096c4cf41d59282075413c865d131a262c23fc47f0dd9263606e806703ca14ac376427d87ca1f3c3fe898d04fa01f44c7c65300fd26361f287cf0ffa352416c801316d6262e030817703c909f61f287cf0ff61ff42978d4905b2403413e899f00ce25040bb81d503c90afe16c83e50f9e0de4747830906162e0406980c90e0609e403382bf0ff614bc3fe42bf90460afc6ef470385b20f943e78d94857f20dc411883b10720b641f28379061603240698e8f17020c24189898f03aa09e49538067057e2c445818b27163a2b8459a86290e0632bc54284a5168a4a62381ccc3252e2cbc579856717c50afe16c83e506f20c2c06983091d1e2e04064898f04f2019c0ea92a71072208c74a87cf1316263465788411e3213fc38f875f057e34dc2028806857f0afc381814c931f0b641f287cf146e0edc219814c931b0b641f2837906160324069898d0611262e1bc83e505b20c2418580c901a6262c4c6cdb703fa2dc495384a50dd9262e41c837907ca3a3c5c0882305b20c241858e9501a602d43e7898f1b4a2c1c5c08b131316232c4c689190156180c769812b252e31224c7c98d12320de41f28e8f170220e416c830b10463a5405a8dab131e2bdc78a8b049b570b641f283790616034c6d2c627108231124c7c98f0d4a262c465898d12320b641f283790616034c05a8309106e20e43e7860302560edc65782791e32019c29585271b561ab46d785f31b4936be2c981449b5716f45a48da5808a13c26cad0d5146d35ee1f283771adb1d2c4b84d4987ca2eb2698c25d09061bfa53fc7cb14fd34763968e029a3306a42ed86b49a2f14542c84c5f8e8a3daa24ecc5f093934463e5874b242d34363148ef898bf1fac62f4d038ebe418a67cc5e71b1118b64218bbe802320b47d7400d802200343164c9580c2096c7924b9386ee01ca1dac19701f232545c943af876a1e9c1d74cd7960618ec59d47a185ae1b52180c3010b2115d63d08575029d333661a8cb2997f19ec48b40a185ae0dcc7ec8be5044e028265bcf2f1d21328e02384f0991b14ac18791270b5a19aa641c8470bda4a22631c581094e16dc75086f28c0f01f45558ad5162e1d9c849453b946201f452440038006027c30386030a7613e2614c6810cee2adc03e8aaa96a71f5496449898fc22d4c77f49139fc2404a3abc5e31f6d16a6039837906ee0d8408882ad174e16a43ab8b27155a320c6dd8913130616f433a86a50f6e20f23abc7570cea1e6c489c07306ee0d841568ba7105636ec3b68c61103e31e43ea90f904e202040a784e10f4215d62ba806505a11e6e61480728eaf01cc1b08ddf0eae01f45828ba7055a044403983790eae244c3b6882b1c06) (ReplayFast.packedGroup 6 0x19542d980b501aa0bcc639c33514d12ec62f38e7a8ed326d43e285e316222c9c4ba8e951a15191e5d88b110c8e07dc378859d12fa4a02323cacd0afe1e941758a850ed22cec1e38c470e56191c37881e118e625fc46a82f1065e0d2c3e285eb14d131ce3f18b3a8c8f1cf459a872b150a15fc5d887a5095a167457987bf0f8a191c389884715c2428c3af85a0988f1bb4377915313b22f7625e854f0e411da63d287451b321bb48a989d9097a153c62346d385d62cbc4da82e70afe2ec433684211e022cea210c2eb05ce15fc5d8866d0e8e098c3d487d9065e13f41b390d118e637ec0da859d084200343788c050c2d19b613186ed1c4a12f47c244fd95c20f3c395873d16de2cd45ad898510d213f42028dfb02d63092173c7d900b235bc77482e7094e1972323c7850f7e1f7442683671bbd169630b86ff04ba43cc9664573802e004c91386ee81b71cac00b80130b56189c2d2806500c21da425980db165e1cb459a91450ae606dc34986d28b4b169439587d70c4e191c597872d166a451410a8f5a8c8f16ac2d285fd0e561f5c35385190026189c2c58a49138e12bc498866d02aa2f7432386930e6a451459a434f8fbe189c3ee89750fae1cac59385a50b5602d41a78e6102d205d406a8e5914d20bcc46988ed00362ce43d58d2b03ae2adc3778d01165e2b843968d8916690d3e2d285ab065e398c3118e6701aa29a41a787c51671399e280872b002616942d5893100ce2cbc784872d0eca2cd2731c72b002616942d5816912622cbc3968b35228a064c3b28daa9cc31cac00985a50b5624c4597872d166a45147ad850100ce1d947844e59902e2b32727c8391d81392e41d8e428d771aec3df4e4397724b2a71ccfbd0fc138ce1b587c10f8a38be2f6884c84fb020c13e4e2785b20eda712c7a50e42153c3934e238e421ca4291850a9c37152c3944dcb9032206c51d81990019326e1e7906698e71efc3e2845d08c637ea5ecc7d9086241f25ebc2c30e0e08ca5e7cb030a2717ac2894a3f960617ac5ec49318b5e3cac2578b6f17ae24c24eec37f179d25ce041808508810e3e57082c3035217543538b1d1d2a1abc49c8943119621a430189dd071e0d22083c629163901fe03f8b03194a377a03fc9b50b1625cc3818b27147e01fc7bc8106947f1c0c74a8a3f17be2b824b9c3770f8225cc88b8b0292e70ddc2c5883b12e528fe223858b0f823de441c8b2712e644a43148b1d00fe041a4b9c1d5259607fe039924d05ae2f4c1aa8221209606540ff844105460ac44b986fc8cc737a451f86628cd3101464d460b85be4752221d0570b2108765c086690c16208c63981d50c4e3a5410e91291d563aa474a83370f66372c56942cb876e0ec40c88442843b2e04334860b106e31cc70d82df043a0e041654e1b970219a43058e179046377a6eec5211cad376e5488dcb922e296a305cddd0c163f3c556460b9bba372c3058c73170219a40ea86271bb6390c7e78a5115462a1c8108aa89bbb2e0433487cf0f821efc1c085f71bba1ddc65d91ef1f9206644bd4ded887210dc0064ddb8f821efc1c085f69b973f3c700460b8cea2e0433487cf0c1635a440e8da3856210e46a0c77d001931f62b38d1898e72e041d28668981f1a9477a44458bc611142d98f2b019e19725f0cd29206d2d9616b81c38de21bbc2968ede82e305c40e148dd8b0a2f8240bc7d904c6479237bc62b1f7a380a371cde71cae1c8a36cc2d501024a9223ac5830b02197425688dc8567003411283f30ef60aca222c65b21c10dc65b7836f8dde1bb410284af00cd0d0e006822b23110bfe1438208857729a4137c7b314b506ee3d48c0e81e31ddc5a290a681bb02143bc9096807300e40dd8d4101e203740a9c5231cae1bda06ec03903763504078836f0f8a16f45f58847105e054c02a80dd0a5a09bc3d482dd0cba39c42fb426f8e8e01946a0872b03ca475405a8e1b09d6164c48c897f1b961f848c041b18f662c1206ec039037635045f5884723de054c02a836f036203741848b65050e1d7206ec7c505ba197406e80610eba356425085f6843f25743c640f197d620bc8f7815300aa01fc3eb83df1aba1eac32e84870a123d6c29790e3036100e6078803903772fac417845706aa377a01cc0f10776015401c815303762dbc880872b09521f8c4bf894700362cac0c586e281e30dbc07880c9043e197416d8342843f0aec0788483098e09bc10f82ff1c1e377a122c7170f55087e15d84c704de091437d82bb0902005c10f837105b239e21b8c36f06110aee15d82c78ef21be215dc3710df106d621183b081e30aec0da80f10df21de43bd800c81e30aec0da81bf033a0dbc0a981bb16de3d14917920700aa00e416380850ef2131c2a88da30cba2d2488581e5003603c2163d1ef00190aee1b7815303760aec29183111e8a0b1c11e86fb0c2e0dc63bb826f1bbd0b1e1b7846b240e170c18582d905ae3b3c39482458eee377a0ddc06300c20fb406988170eb9054e1b783ef0db21d2c420874d0f9606ec06983710622481c84882d905ba197423a88290fe205ec122846b2072064422281530a124582122c2c7048a121c0c7811e88eb11d423782c7048a40ec24346d986de31cc17a86d9212226ba36cc6d900aa438c7354c7385ba31f4066884092e32aac3148aac8db320a417a8fa4890f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec5488b6309822a32361c6170db11a4e62d8aba8d1f1a8432e4619827e197226dc0cd061508562bf87d70a12129c4c540a59e1a003e3a4864f1e121f5c5b78745001e00542c3813f0c3e458c3498d5d23b21eac7d780a5108e1b0c1fd817a801f1d2432787d7001e197442a8509233a0aac8b0400f801e1d243278f090fae2dbc09d87830f56186c70987791b9e185a007c7490c9e2dbc10a86191ba2141c38c83030df61be464c85ed03a6003c37881b309b518663eb86930d1e1864709c00d07e6458210ac7490c9e1f5c3119163042a1c647094f15819e2a7a784cf0d1e122e02786c07d1f493c2e03e8e769e132dbc0a087d70e9215fc7e386230a123be64428d6e8c2b1854006446d8a5e11bc23681730506019a633c6a70cee3be46334f0593c203c2780c0d50caa16ca77dc5810f4a19944cf874d22860964712850a9df301f458b4ed581ae447a6c5cf8f1c92173c38f4ce186fe362a625c3391df10f9e3e7804107ce1fac4cf87f8971717ac3298f8701aa36a207fc0ff1dc50d0e3e487771f92274465d82bf0d8a10dc1a1869f0a9a2e2a49fcea3099b1efc35b8f0f0bd631746258ed50b4903fe78b8ea301fe3c5c1b687d501860b7c21a8229064e03d449f8ce11e4e1be207fc07d162e208c599882d164218ac5858677105e2b6c5638efb0b7a17cc3de85eb15da2bf45fe897f1306246449286a50b2203fc35784cd016a067478b85bb0e12038c3304efb8f8a0db478b4ef983de3322773c8230f7d30fe61f82f0893b1f3c24e4cc9999232ca771cb351dbf1ecc5854edd909a1f0276cc19904e13b4e3158c37879e32cc61b89f49d9707847e94ec981ae409275dc37d10991ba679b86e888bf327422f8354810f191c043420da5a20834032925e9d670dac7594e359c6a29445438347154530a65568c2915513ace7e98c9d04fe08324e2cb03164e2c444e28b3a9ceb2b845938a851d922bca264c4c91cea020c3104e7f82ea0a1418383f89ad320746018167087200323adcd69133e1d6c73f4e9d966a2cec5798b2f0ba2365a4c4c713092a2622611cb210f7e20ac6114e9196ba15b44bf49898e5a26226c2ccd91b0930d661a8ef29a1b2c9c5818b1d1a1a29a2747cabd14a62aec537927715893a1e4768f769cdb1ea48ea4e679cce29549578a4e9ccf399c1a5834714e1399e545835114d5398e7af8ed1149939863be877f0019041e0838b029cb31d143768d990f96499c88181d51ed138d6929924b151535a63e790ca948f2b0455e8a531ff22a2213bcadf15a209dc56b40c785523d5c0639160857f3f243bb8cbb03321a7c15f8a470aa233ba62dca530bb62b0a3ddc7bb1499290e2f88c5a93e3263c57044618f96118241bc0bb16a91e8e74c8c211ec11dd66ca8a9080132a2455e8ac514de002455d44618e7e118236dc1ef1a1902ce059865c870f0e1c55b43db95420f6c55e46c5903606646b44695801a1a7c3ba8b8481ef29545389277159d00de07b80368cc3290c2fb4527950e2abc4f88a6c88c320dc3fc87fb02f21efc230806705021e8c362925f09c231da230c8370f8205e4032923f0cc219942938461257a087467883f889271f54417849287831b6c90a8694877f102420583bf078136a63e590409a93219c63e495da0a6257461741a18d5e06843564c7f8ffa31fc3fd46958d2a00325b1ca911d3a1a0403e8a9e8a5714ac5b141db83b64132697ccf1009217dc423850d86ee080c7f5824d0506080c6d444a5802e143223fc4a500cd03ce079847f0cb9339e8a98e37097932361018feb16e21fcc8e44bad8b121a825acc7cb24cd15ce3fc8ed90ff50b7637786ed0f7e3ebc26e8b590dfe339c13f8573040d08fe11f86fe85b70b6c16e865c80bb2eb41fa83f716e201725d6c7c9104e34ba4cdc0d3175901764cd805c975b0d7c185466b991a1ffa2fdc07d104e19aa003cd490f961d146f48bad000e05e42fd4d2f8ff61ff43ad899a819b033432e4c738eb6189234bc6950d2d317e2ff8c7c98973ba43e083831e1e40cc8eb84c721e530be389908897f70de48174bcf8aaa1a7a5d8c47b206515e65c383088a9301dc26185790a921be25b1c7cb0e8a2d8a044cbb10f962e04867850b1e9a153c10e808897631f2c393915313b2433c10e8f4c8a571f2c3a587f9170614ac62f4b91802e121477146978d2e003251fc4b5172230ba498c551032e00323b4c3691c69191e00b825c869f426422940db96762c9c58e89751c0634bc82940cf8c8e2ec45798acd0dba162c3df80cf150a036c3958f010e7a2dbc3a48b3b166a394c1e38c430e2612244bf88d512060d3c2d9865b164e21342b38bcf14d2176c781434f816a035492082f281b7033c17586ed095e036c59d87cb188e194c7c38bfb1e99036e37781e1019e2a143238acd0b16036c5348bcf15c20d1402d86270b660354065893081b72b341e387dd0dde07840678a850f7e191c5d88af306960bc402d88d711aa189c432897f0b661f8c06d80611262029417c8c4b12e90be64218847166a316457040db8dde1bb41758207069e0be406d8c46819f191c566858b12fa2adc3b486ed0dde12bc25381e1040207dc033865d019e16cc31386671676016c51f8c728ed325f455b864717622bcc56686dd0e563c0439e8b6f16762cd41e38c4312fe260c46a86a50ed2) (ReplayFast.packedGroup 6 0x33347f740038ba218a468d893b127224645f888cb00053aee3d98acc9ccb078462a454583c24b0a276c4f109da151472fc541187939462568f6c9c6720ac7e74e1598fa2aea233c04108ce37a269dc7c91a75277669192c2912316f42f9889093ab17cc4ee48fb8fa62b32467c5eb13360e043e68b8b0ca63fd47c3928d1cfe0fe41408d99049a01147c7439395762a245658b5b12fe006c56489830d4a240c1e786a70dba22fc56385670e0a233c3af86f9186612ec55083930f6a2dcc5668a5300fa275468c48bf957625fc00d8ac912321a9c47d8ac10c5622fc6d3869316e62af247dc07d159a369473748bf92fe006c56489830d4a24643158da7157a2dcc448ca5303521abc398c677157d11ce0df836508e515ae4488acc8583174438284950e620b0445f895919b513263e591db2472018c28084c882c30b6c1874003934a18a42c987e502c216443f08517143a09cc4398ca7113e180423c800280e3126c47d856a8007180c3008003026601c427c4e13a1b207f40a64dcf844e00da6aec4951fed34ee41385871d061a5c40e4d299a521f4459c405580aa3faa694c8031f49342e85f869e9a0b208c3e4881a998f089c65ac14d0f55304e609859299372c942b38b328f63316463e8a7a8c7f171c31f41ff994a07fa326c4470c99121e00b84868ed71d943d8429f8ed60a7a222c14d088924761a2891c99330b6c8ac44e3829a138a62dc7771e0900e65c98038986b0d1c64d4c1b80fa27225ecc77712f52d5e60d8b3c933715fc780465d8cba3bea2c2c2d71335140e2c28502932315fc4c849ff9a7622124e2c2df17b126ae3bb89fe8cbb488c1ef4583a18e1ae20a6c58102990346068865c827b04f432e414382861972065c0cb0cb90326064865c8293052432e40b181621972053c0a70cb905362c1865c8147028c32e40ad815a197204dc09b0cb9005600a814c8027004c0a640f9802603e24d1c35113450a4e1498ad4931b34a4847498b94c629545268ed114a525b6314926a85171f4404280810d3e0a2a470c7d1106a0f0674183c091572c7455b8b0315c218c41988cc891432a445828a5b017e2f82402cb1b164a19dc587468581fe1a123c1c6770ace414c359862b0d1d1c663698f14884303fc53140cf827e2c743a28b3b0e561c644f285e70842033a38ccb3b160618c451984011c55139695c84e515f100ae5498b1b15562b544d5802a8d471f444178dc3103220743be842f00191a3e5928adf0352299a343c82f17651a166638ada81f7405407d465f81aa17ac09045878fa23a0c21e896c89c7197c2224417880e0fc2174ce5f14aa29c419f8aa2842b385455d41df9ca239a432e413f83be04ec0528f090fae01f43a48b6f0e7a08548e2841705d200e41b98beb0f8a3c1c1ef865d1afe14245ab813f131a17dc01a8e650d4606340bb811e85d304ec0ef807d0e8a1cf4052884d180e377a0efc13b0fae3c2c16b8d7f0b0e161432e81fd044e077a146ccd7164d08563eb857f042a3944347413f8fae16148e6413b89c60a342bf87491e1208541718fc7014a1f5c03e8b6f1ede1eac20b878305d204fc8df813b0d45138e146857f0e923c2410a8f0b05c71f5c7b28d2b0cb90a363a280a51e12006c14682e3166e2b245918a9b15fe299431d925916190b8e03e874500ae1cac3a28f09014a0a3427182e322d62af45448a53186a1f82171c72b1e121d14052828d09c61a14171897e8d0b310c85c8a8e85c71cac03e8f09051a0b8c33f87b314b61cac03e8f09051a0b8c33f87b31522246403e80a50e8a1cac784828d09c63aa4341c63b1de519fe5668b0314d22a1454f834b1a090b8e3a280a500fa1cf4146852505c617da292c7c51d761efa171c07d0e7a1d143a48f09082e47bc0068b571bbe08841718e3289c72b0c54a8b2514be2be462183c7017e25fc25b88d5065e0d2c19a92c70f8a29ec55681e1169a3f4c27185f6851b01f43a2873d014a13041468524898301f478683599e1e0b56950884c851b0a3400d807d0e8a1cf4784872b06b22cdc5988b3915922a6c57f8a8115de18ec38985d105a90d6614687450e7a029478487d70e922dbc3958359082e09c400682ab054a4584159850923ad105e3eb85070ef22d1430b435981fe00d403e81af00ae0d645668a9f1bbe0f1c1b680f5196a27121acc05716921ecc8bc8abf152229dc572871305ab159c69e88051ef50a3600d807d0e8a1cf4052872b09820a3402b413b96de04ec3eb8db30c3e1c6493986f8851b1d14116810100fa1cf40528f090bfa2dbc0aa872b23be25fc4c1891911aa1a941468a09166a2ce45668b2719ae2c0c4e486b7252e16f45888c17109a2bcc7948489088e159c68586f124e21ad4341867f03c2229c4558bb7173a227c4708359026a105c878428d814a0cdc03e8ea90e561d1478480a50e7a477c4c186a512f221ac4c08d6712fe246411681010bfa2dbc0aa898b166228045208ac9051a2bbc5ab80450f6a2acc1b480e123de185417182d4883747bc30a428d8c7617442b38d1b1e521ad4343868511421d8420d878d051a470a450cb55176e2284206813521f5262e31d872b0e8a3c24052873d23be03fc94b898b0f662b924c5c7490eaa260c352807d1e121f5c68d8675239a097436cc2211bbd130654c8a9d15362a5454792972172)) (q (ReplayFast.packedGroup 6 0x3bdc53741c5974e2a2405d8abd1fa2071437742b781762af400485991b0212243768ac483f302ec55e8ba7151202fc004891911aa16646c08489158a3f4437881c58a8a2a82082cac308c22b2c05d8abd0b5242bc54440bb8012269450e89df038a2a240fc8a5314862ae41a3839314de04142308acb22be18b456181a911d225fc4c18985112e1a944348ccb1c7e0adc1c285bd0bce1ad43578abb0ac202ec0c2438594862ae41c98a6f03f2294c0e28a89068e04143168ac308c22b2c8af800911d226144348ccb056e38fc4c186a512fe225c0d48047070a269450e89df1b762b3420a856b15761a4c68c8f350ac220da2b5c7bf095a30f43cb84f0820b0e140fc8a53038a2a245218ab9068e00242b58ac321ca2b2c659915f12fe235408284ad107e1b5c32d4105872629bc5218ab9158e0b0c1c2856b158643940fc8a53038a2a241a38acb22be0024659898510d2114c4bf88d513022aec364810505e515ae56381f90726011c537838514862ae452980090d4e360c55d869308d331f4364893c8727290c0fc839308c22afc3db8aa1194a0884619836b00921b0a1c9ca43157207e452981c515120024565915f08d22b0c0d488e91306261435288691c7e0e4c56388bf0b7a1abc55f86810cee15aa45fc97d1b762e621c9cacb0012290c55c81c5151211a456188e913061a941c281f914a6385463e8abb08ea39ea1c2c385072611a62f18bed12fa48da1c9ca43038a11a4565838515122ae40048ac311d20e4c6528dd487272b2c5628393117e343a234c38503f22afc3db8aa1194a0dac0248385038a1f044118f0115423acc7368bcb1a550e166ea81c51a4607e45378a89158a294c5218ab9068e11a41c288db1b7e2b2c8af82f0870b089c0a681c5148626144a18e1108c22b1c70a87cb0f560c644f283850f8511a62348985128638448728461158e290c55c81f914a600245618c7d183138565218ab903f2294c00485e30bce38545614e1194862ae40e28a89001223a45654469838a2a245218ab91b7e11a44718ac69b7f230c0fc8a5314862ae42308ac718b2306655d8ba9104623ea521c12f183234d45638a4317de2b0c0fc8a53038a002453780471b062aec8c68dd50d2600fc2b38d7b159a2afc2d2805f044e24ec7748903091213626c1c5e709db12b42764bef8bc62fba521ca43158e34d67e88dd4986308444714a43948630666e088fa94872b145378707038a2a24565872d00121ec68d087e083f317ac6a981f8870b2a245628abb231a2b1c55f8a6f00122ae41a282c308d220e44118ac3159a159c2e386810d5a1f2c49d893d117a359c1c292b519b608443af872b1f6a1c02234ce91159507e65b98a6f038a2a240048aa1066607e49508ab908d22b2c625915f158a30fc0f08c1888d307e45d48aa110463c020fccaa103f20e6c78041f995762dcc53781c515122a8419985eb00122ae40fc8ac308d22b2c625915f0f6a30fc6598ac5159a07844c08dbb0dde359c563918d1b0511a65b98e6f159a117e411834283f32a842f587b517da2b320e2cdd503f207142d58c40838b0d844f281250092294c0fc807305ae002418590f5050a31042de85e30fea07146788355193a117c15141c595762b1c561856703c20a142448a6f231a082478184af1212241470688c3127a1ec455c412586c2279416b8b730bd63b0c06b8ed51ffe00d4092828516c234d407a806708d2071441c8f3e83f30d8452185eb1d86035c2dc81f90b69290e16b8abf0fea05343d98e0f159906561b082d7064a2e840ca8e108feb0d8416b8227148507e616b87a5029a168c663830b21ea36fc3fa81f91eb1290e1928ba10b1f065407c4009957e002455e858f0bc62fb475d482d8d4203422c7c58f11f517763898d068b1f002455e8ac300fa2b043158acb10461f241e582be8abb1f5c17188550a1207047ad869e840f074c10344a5a3de4b62004c0090c523c2a209c58323a9058e35c91d480132b0c00481630bda31045f6923682c72b0c0b18f0d00322b2a0b1cac30012189c0b18bc506ee33c42f886bd1072012456585dd0c622b043eb83df10aa0b6c3d5416395762afc2e0858b15722b0c00482ad158e29bc8c682c302c62fec2528a53007e0d44364891b0b1e165405a841318b208e40f08211171e38a43784413855a2b1c5378bfb14a61b244c088f106a200fc16189a5143a277c46088bd120e256c78184d50aba158c25d86f920661d7c1b082d7180e0c2c41c882d077633f45658acd08961cd4209458f80122b0c1568ac7157217045378bfb14a61b2444c8351007e163c08480eb1542290c60346c986a200fc43286c91db631620b1cabf15722b0c0b18a43905a3aea0b1cac5092a2b0c00482ad158e29bc1618abf0b82290c529803f06a2058c07180eb15420d8416b8ba10422089c11c89f91f5a22ea0b1c0091e322afc2e084951586290c529803f06a2039c1568ac7143602d40b18f1d1862316278eca1d13be0784005847705b642846ea4f198c4e190c6f48aca81cf039c05b8a1b8b2a286c084400995862afc78f85f114a63c6455d85c10b163c7456588390f8200241b58dd4801320e429580089e3f3ee45658f1d8c622b0403e8eba9e3317b47dc8acb1e1b18c4785cac11e1301f447d4f0590722542780c7b515993bee4218fae999b) (q (ReplayFast.packedGroup 6 0x205a067c5ed09be033c3df44df9df617b47dc84df1bbe3efc52344df8bda137a067c5ed019e137e54f81bd9882377a067c84715c217b47dc8b3b037a28cc0678a690dda30f437784891606078461a88d917a23fdc58841bd8bda3ee459d884715c20f3c3e2832f150a3bec59a82c3156e06f40018b99196e352c6c341bd9df617b47dc8b3b150a2adc19982eb1f5e211c5708a470dba1f14369838316062e0458e88ab0c62078436886ef0de202d427e8b6f094240cc0de8ef909be02b4090454f8e421c9c2a7850a9a1f0b7c3ec8d711cd205347c282631c4a142c4388431876210cc218800c99af17cc5cf90730be636ec5708cd7249a2a7a66bcdbb164e118419883cf1eda315425681e119ae30fa16acba905aa334e5d489e5109a0df40238d8299a3226c4b04ccb913623ca2e6c5cd06d6160c6f248b786ce13a445b84c3084e1ae48bf8325064e373c0064cbf86ce1ab42ac84e9116e12ec26184270b761ae475f4c45988a1bea645c7d5010a020434f8f8888ab2c945198a670b96201458084eb08aa408449d8943153a24644348593016a1d641dd8ee1150617341aa4c639b223b646824c458bce39ec256814d03a61bc260ccae5161e2bd46cb8b0891370d4401f87130352176c2b3889b120e1a940868f0318fa02d46684acb8e261be437d84bb04222b2a607c36d216d2f3637881d31dd12dae2a88d9096c322144304acb89ae2ebc68446e7909a1efa08cc945178e04643734ac78c561f8433d8c0f13052b162f18c1e957b2b543158ade94070de42f58b611d9111ce05a83bb0eb111be3b2872086cb39b42ae42818f5216ba0dfc42b06ca06fc239846f05021fb4169905b064a1e9c900485780fa3b8a188c30d040a280c2da830b094e0b6a186c30d157a0c423c3c7870f2209b41488856958719dc3408b6a80030314000926890c31f6c4308b8095830aac6ad879c957f3ba437886ed03a61e4c37d475985ae1d6255ecc6305b51d6e4cf83f50cce267c5b882050eb60c3c16d84a70de51d6e4cf82050cce2dc42d686f28cd71f3c3ad82d9157a267c32987f1040a19ac3794abd85b21f3c3ad8e13188a1d3c689884e957729b45528c2f15452ae63ed83b895431edc5484a89953e291e59d8ae1165e291c59a4a5394a62cd2537cb3b165e10fc58e86312045294e59d8ae1165e2adc8588a84893b20e424e416982d202a2523ce911509290e0ba83ae93bb1edc53b49a58e5a334a4cec81924021a5a47dc7ab13f206ec05390dd1f5114ae1a88ee4800f001c295433fa466293c19f8a86844b169445f8085010208948ec84d111d311ec77448bf9dae169244bc34b20bd224652e80bf15ed20de76f80031006015c7528eab0e5a310c3d9897f133a29da3e9cfd919be09ec51347a185be35c43ec8025029a3e141318659237600344b48dcc8f2f2bac5398acf139a2a32398c35f1ff91b3681a87e48d87320c36646938bd61efa2ccc697103115ae11086fc8ac31dbc03c86fc8a8b20ac645876d18c22fcc3cc843d0a8e456a232c36100e510a61b38c08884f109c214800c87b70b5c8e9418f8d2e207a05dc8330eda109467140a98152063c00940a98152063c00a401191c61c2c5134009879e423a001c0031ba62a84082800900220f6c5658d0f0fc2260c3528f09158202ec56188fb08ca35ec3e28891157102ee05d83db1596002400881051a1e1f844bf88d51ba62a840018a3314a62af42f68faf108e25f46208ab91512348c61a43db80061c0c7858ac307b6119605d8abd1ba62a840018a3314a617f4008832f06c20dac5448d23148e02fc5e643db958617f46e98aa1000628cc52987c117be208c55c8e950022374c55080bb157a002408085d50352245c3578a8912760b5c1b087f51232475423285928023000c6e98aa1020a02ec55e80091466294c0088545104620e441d8acd15860f6c55c8a891e1232fc560454592a2004600187d3159a00440018dd315421f4c5668d7b157201f45608acb1466294c05d8abd158617542a28c411512152605f8d848a8b000c6e98aa10fa62b346bd8ab900fa2b0456580bb157a002444881f9157d000e47d89d100fa2b0455d8105158e02ec55e8ac30a8a2b2c39880028a8b374c55088230f92136e7e4842b057d10564b283f7827e0b8c2b786ee87b728cc63982d706c21e8401d8f07008e018c1fb854909b50e4e8ea841324ae0b8416b80491d650b761be87c483f3413c49c41c58be23ee202fd04f1272017a082c1c51a6a2ae45cf8dbb020a2b3452987b5038a354c55041c583f202ec0e280090be6294c2f68ac3157a041455c8ba715123bcc48f88db1fa24b044ee8aa083f302ec0e280090be6294c2f68ac3157a041455c8ba715123bcc48c897f108a118456582dd0e56477a0e2c0bb157607142f88abf03f22b141c2893f10563aea1c2c8450d7507e65618461159602ec55e84950b9224644bf81f9056f0dfc5d241f988c22b2c00485a922e507162308acb01762af40048a53009207141568a89157e3fbc48f88db03f23a3c3668ab922be30d476583da83f307141568a890012294c05d8abd157e3fbc48c897f123e236c2308acb1a6a2ae48af8c351a961fa20e2ca53157616f40828ab903f225fc05d8abd174e2a2405f884508c22b2c8ef872b056e246c48f8b7511b6071456287651fca) (ReplayFast.packedGroup 6 0x2bcc0678b27150a258446c8105166a1c4c06d8cdd0fae04fc3af8f90820b138c542804b14d20d2c175873d18aa3db40f089d9094e12bc5ce81050fb2153c2bf8d712595138e542804b14d20d2c579803f1622033c5978c8703de138c35e86d3118208de61882368da72bcc5888a85019e012c5348b2f190e07bc27186bd201e00fc59385c7120e135c2ac86d30e562c443db8ab70eca3f4463b879d208a2b0416880650dc51b4e5798a85190e012c5348b11019e2cbc0f784e30d7a2a140f7804b14d20d2c579803f11c6084411b88bb128a349a35ecb3b069600fc59385c7166a159c3968ce501b6000c321890709b2135c24484bb13d22d82321c72d03de252c372457795e62c9c5428ae119a239d2271cb2708c204bc59a8ae118b21b844608f811135012e0258dde899b16042d985af01aa21043fb44b1964e2c0c146884d099a3a7220acb0316222bcc5938b351c962cec1468e9d209e24e468d8e95042f2e043eb813f2489012e0678c0f00960adc5818b1115e62c9c59a8e4b16760a3474e904f1272346c74a8b810829012e0678b2715e6303c57084b1166a159c1b68b110b8e2a142718b3b0f96396459785770c4e041c5c082170e56464c0258642842f2cbc3898b031a0e256c4ac803d042e2a7a321c7cb16062bcc54287ff09920eec5078a9e8aef303c57084b1150a033c5938af316220db42718b3b0f962cd42b3871316062cbc21f8be31b722c7448d891f1702359c48288db000639d46178cf31d321cac3af84bb153e1c846778f57168e0b5c65787d313f244b406444e38fba3b72258c0cf08c22cec1468465153e0f3c258897f0fc912c654f8af3019e246401e8c1708ef1224239cbcd0b490c4606b831085f31d1c5b78e0d019a44d2147c003037b0f1c6a141b985861c4c59385db16760a346a4872d08d22cba0d2d08f08e6422a090c0b50eb103ae6a28a9e81cf06a41a8810a819f048459a862d02422cd442187bf150a033c57985f114d200fc58885bd1606048459a8461167629244e38a090f362a7c70280bf069616940de8bcd123e2464244888311b625fc0738a1b01d62adc7e8822715c2475c1e781a5186a11dc0f08f2d0dde190c39587e88243033c5798a8503722cbc1418b3b051e211c57081210b7a178c2f887bd0d7a1b1c5818a690d92246c0de82f913961bb424491030b2218c458e87d707be18720decb11153e16947fb848917990486147884715c206e459782831676033c5798a850e26048400b81bd153e138c2bb872b0e8e12c45e690a30c131d7c37d4577837a04840dc8b2f019e1bbc0e985a489c706e40de8a9f165e1c643e241bd824206e459782f906a504860de812085f30a3c4238ae103722cbc1418b3b019e2bcc542872b16de02945fd819f163a29a458185d70c621b2480f4121950a0a3c4238ae1058606e459782831676033c5798713153e0f3c090872b16de1d2427191d71dd237c423d8dfc82430a3c4238ae1150a2a7c1a282c303722cbc1418b3b05f215dc36981210dd22c745c086090ead04860dc8b2f05060a3c542884715c20b0c54f834505f21b4c3ec80cf16760f3c01a8121016a350a304c7d9170219248c980ca82430f3c1a282c3123a32cc202898510d2114c0ce812902420db44a486090ddd1b4e59d884715c22a7c1e786d30ddd1ba631386311606053425380cb0b651b4e0f08d8724ae2e622bbc1b90dda2cba17cc1b9165e0a0c59d828f108e2b8454f83cf150a0d140678af314d215dc37981e105f22e8c45d457794d206e4597828316760a3c4238ae1153e0f3c0678af30aee173c0a6867f894e3be22e7cb03170202fc2eb898d163915de24481b9165e0a0c59d828f108e2b8454f83cf150a0d142bb8b031fe22c422bbc1b91e2a2cba147cbbf019e0a3c0dc8b2f1c862b846ef8b1115e62c0c53485d7150a301c2d286c9153e2f3448d84891fed0a3e7608dde850720e400341b9819e2bcc54281b9167620e424e80190cc6000c5708a9f03de3a6446b886518b229a47278dde8373033c579872d0dba06e41418b03162235ac3188b1d0fae0a3c33f852d9bbe108e1b082d70fea23ea147c7850dba1f740678af3150a1c4c39681b905062c0c5888d6b0c622c743eb843f00063ab45708a4714a60f0c8748a9f0dd21d7c0f08cdf0e1e447a141c1b900061e143ee86dd0bc60a0c5238a5318822a7a141c5e30372000c5428c1f1f7e3f0454f923319c906e6067878515e61cb41418b1108460a3c3bd81b8851f1f643ee86dd245a0a3c16c86d303be39a4031806104c61d742a7428f8bc61f7436e8a9f148e211c7df8fc10f862adc147897f0fc61f841dd86270b7216bc7a88817029906e60678af30ef2003458881b908472c0c5c087711ad506e63af82830f0a1f640678af3150a1c4c39685e303722a7c16c8c1f03be2b8413182c31bee0eec2188bf88373178c3ee86dd019e291c4238fbf1f82108c0dc87c3156e15dc147819312fe30943f0814d21cd0a0e0678af3150a1c4c3ee86dd05062c0c5c08a6e85071e1406787dd0dba32dc1418263029a033c3ec8d8b1af21de411590f30dfd0a0e06786dd196e3e3c3ec921d0ef21c9c00685cf0a5a1d7414185811ac22a7c5238847037236ba65bc7d90dba09843bd921c8da70b640ef89b109be13f60c8801289bf0b640ef826311ce)))) (q (q (ReplayFast.packedGroup 6 0x36cc28480b28aef45fc8b8832681d703ac566452d802e153a260c7d70dde15bc2bf916f094112ae2bf807d0f56075c75a8f870dcd128603e8dde833f02840cf43fb8f6e2aaa050c3730f8a17cc04e83fb0ef2377c21380a087f70dcc3e286f909ba138445b8dde85f31ed461442c78bda307a0fdc8471f5d027604e808900ad027606f81b3009602745c0813b2542000c37786ed03c212243d98ddf1d522a4453b8a5b17720f1c1a58847143e469204ec0df013a06ce1b98f07020a1f140d990330986137417c86ec836704141b981c3040a49743e281b30dda22dc27082c70a8106ce1b98f07095612847068067019a1d6204ec0df00964a846ef8bb906ce211c525809d00061ecc7548a9114ee296c44b8b04813b1f64604809d07461d1c8e040df9bbe0e3c0dc808909822e043eb813b07ee0fec37786ed01be0f7c4ec81fb22a612ac6768de700ce186c30984dd0ef605ec69681b30c2913061c780890096130400180571dbe263c20687b31d522a445828a770c622472260c0891bbe06e41c78e67009635c416f87d90b120274774872b16de128409e89c50c2a10cc1d983bb0f663aa45878a9112d6296a04ec6ef013a1bb21a9c13f06a619421c7c089033f377c05ecc071c5e310204ec9d9095612842a74089813a02f404487cf030f36643a289d90dda033e5ee87268113022405ec09d009625547888b810006263c20687b31bbe28cc91e409d83aa49940ea80898f9636643a291530dda12f425584a1010a03a42a7404b950a033c593804b013a061c59a84e3160614b437784c112a220ec044924d03aa473c5348003020e0e3a044ca85030e2cd4025809d0982254441d8ae1058614b437781e10dda128425580cf09c62a7c04480bd00060ef46c38b991466067a260c09d0096061c29686ef03c21bb425084ab019e138c5428b3b051a15dc54f89d9098229a41a5805b00062e043ec854e8983138c59d86ef03c228cc26092a1115515de025924d0aed19463eb83df0f5515de067804b013a061c2718b03164e29a42ea852d0dda128425586ef040a019c0fe80cd16760a342448591123225fc3f283bb0eb24b2a296c0cf009602740c384e316062c9c3958745027e0d6459d828d14d22f542ea897f13062c4474a8919124a1a943418c1725022a7c2448c07197e2132271c2d509931d1461e4187813a061c07e8a9e830f061c57082ef9fa24b2a0c3c4611676027402584cb019e0f3c728828d196625fc15e8a6919ae4a6205ec34506962b844ea8a68816f107c0c3409d950a2cbc04e8a9f019e02dc57080bd08c22cec177828d186d0bbe06780b7017a118459d8ae1013a2a7c5978a8511c60bbc2bf814d12ea089c6258ab685df012c05e8c770986033c05b84611676027454f8a8515c20d1459781ef1df2000c02d8ddf05c625d205ec04b017a1f2c17789e509921eac6ef916f063237aa264c2ef017a02dc0678b3515c2012c04e8a9f165e2c9c54287a9029a377c519822714d2185c2648003077a288c74c44c98f96098c3d087eb08610bbe05b80cf013a2a14025819f037328cc6ef419f966a2b8454f8b2714d2067c5c08003077a0af44778ee0833f2c9c74a8107225102f605b809d151102de0258a85165e027454f80cf016e41cc4ea8513166a2cec14687070e5a1ec205bca85165e027454f81ef0096033c5938a69069602dc2308cf91676287c58140b7950a027454f8a6906962cbc0f780cf016e04bc4e18d0c816f2cd4542809d153e0d2c597804b1676339400180b70bce27945d4845d08c637ec0a687d90096033c69690330f56130c44240b78e5a1c1c6568b02813b2cbc02580cf164e2a1452489c71412493453481051622067c2e582f506e62e9c59d89e5166a1cb4581828d0e0e1f844bf89811232359c2c98c17016a02f405b91b10396027480d86fb0ebe3dfa0cfc04b249a033c965836108ca301c4f2884d0f96108a082c2d71b360b6a025c105153e2a14067804b0372067c643837300e61054057c37300e62c9c5798b350ace2cbc588812f16761cb406d857f0fae1eac84f82db0a120bbc62491b3015d0bbe3eb86270ca234f43af8c0a833f0dcc3e2819f0bed06e60828a9f009629a40678af3150a2b8417784c901fa2cd40dc819f833e0dc2264c0cf05de2cec5708105153e012c5348af3164e2a145978c87099216a459a86e10e5a3e042bb44c9964e2c0c146879b1d390bbe5708105153e012c53480cf164e2bcc542846103aa2cd43e582ef165e1b8474a852d15e62a145938b3515c22cbc37086750f961c4c7c086530aee18743958f8f09910bbe0828a9f03aa1d145ac819f06dd04165428af3009629a401f80cf164e2c442e382eb069604145818e05017e043457081a91826041c1468b8116b104361c28414820b2a140258a6906960bac579803f019e2c9c58885c709c6041459d8461025e1d1459a8ae10da606a44848883118621a40868c5905de3b82082c4e3150a012c534834b05d62bcc01f86bd0e561b4c480890911a6230c0828b350e261694377821119fd1b4e0258a69019e2c9c5798b110b8e2a143748b350e26159c82b8f028d7b1f7427182eb150a2bcc0258a69019e2c4435e89070da61cf4374cc551eda276425787650dc631da369cb270b8e2cd4389856701b63c0c09f90568d7b1f7427182eb1622) (ReplayFast.packedGroup 6 0x2c5a037c8d317e21f141978c431a962e7200fc47105a6416c04280811855000613b800117de056c4c7400182c6056c0008ad710063f446ef400182c600047328163000209dc1e388d305e20bdc00f86dd17e21f946218519126a2f043c2858b02b6200c2cc88b10e72099c2ad826b083a10641cc812b013e04d44518889018a0d2c0378ad51fa22aaa037cf6d094e15fc3eb91bf05c62a8c6f78a6c80032fc41e387e51886146449a81630f0a056c2cc88b100022b644dd88450e72156c20c8bb9155d00065f88c43078e1f9428c89351782058c13b815b0b321cdc03789b315aa21ec42e88451192222c00081e103de149453c40018b1622c446983c705e20bdc000833506962aac7e78a7880df2fc462183c70fca189c395816304ee234c1c6857f20021f5c03782f7016a16dc2d985e709663e3c14f913b00c6019430e8f231eb615542cd8265243901be3eb8bf118861cac1e387e50c4e400413b857f0e6e146449a8bc102b6166445881e1004207bc0f4887b10ba232445282950f6a0a3c695809b026a01bc20e825323850a3e551852514d9058e5f883c702c645345908bc110ae2c5a0b1cbf10fba310c39583c70fca09dc0ad838d02c62b5c56c84c11579058e5f883c70fca189c621872b04ee058c5e0828f162a15fc80082e322a10a3e76f8277078e234c5f887dd1006310c39586ef03c20bc419787c505ee007c16a87e50c820e345e085190b16166445883d50e662174462888b00020d2c37684a704ba16744018ddf04420fdc53c416397e2310c39588d3078e2c7c37786ed0a2607842538a5f05e20d2c19a8a7b02c62ab213bc8d317e20f1c175838d052609dc1478e2d05a2421c58f8c430e561f5c37686ef03c2454c17b910325422df2168c28f04ee2fc48a682f3108a2fc4147914d05a20bce3ee91771a890b461498bf100230e34621872b0eca1f5c0088de6851f09dc1758847051e0b4457d81fb17ee2ee411242d1851e09dc4698bf105d61b748a68afd1d5a1b0c150ca590c9e0d2c53a428f84ee234c2ff83c7065e0df41bf8367173a0bcc32781e1017e298437881fb0ca909de149815b11a62fc45e383c70fba0bac1c6827715a20a848a68adb10860b443e3832f05e6281c05f8a71051e2952168c5ed0be22b3c5698d5d14a90a864698bf1078e0e3456c8c430e561bb437787d703c2454c1789103065e4a3a149c15b17e21f7415082931a890a865f882a111a60f1c42382d11d5a17fc197837d06ce2e740f0864f072a1bc47d78655971e005c5d8464f878e0bcc5ce82eb140e3bc486645ff908e1f021cacbf1211e2bea168c84711a63ab41e38891184e0bca150c7dd09d635120adc8b117e22d6c2068cb30e56470c127815b081a111c3ee876511c631dc391839509021b8c71b8065135a1474150879905a2210c12084eb13ca12d2237c7d708dd056e5f88cb311621034629815b16b614648e1855b1006166446983c70c9e007c04f887b10e622d4464889f0caa1af45ae85ff05e20d141a387b314ee45746ef8a5b0be225f22ffc1cf0bfe07ca35ecafd196210822ffccb302b6103476f8ed11e7223ac0378761130e04d42ff8caa8cab2fc45ad8cb30a3222c42068c5302b6156c2cc83c711a6470c327801f10ee222443d88b5013e1cac401858b018a0d1c5ce81e1039e195474c86ef1d4919560f9872d1dc5193e17982f7068a0d1c01081cf084221ec5ae86bc8b332fc400d8a410972292429d89d1185a28d2292ce5b06fa0b3c2f585e72379140e1e38029146a2f0462187e514621cac313857f0fae40048b744b98f6628b2166cdc30b310b2692b8dde851f2e5475680ff0e5a47f2102d02f141903ae03e89f2812b01f46ef807d0096369407587d700fa012c1b580951702306c8f782211cda104c3e086c722de12e4281912d0ed217da075c09500fa012c59a836b165e189c3298fc70c92303c6528b3b0f822bcc024884d059209340f08d8e812b189c03e80950ee22cec3d8804b1f9e25f4363813f1fd61bb42d380ea814b05241db409580fa0a3c6c9807d009602543278201014a1bba04ac07d15c2012c9568b3b040a2a7c1e787bd0c4e2c9c2928095059a2c0c60d8c85187e17cc07581e1171e1e4c378847b0df10b367e386550599025603e820500964ab459d80950f7d149603e8b27040a012c9568b3b109a149404ac7c10d6e04fc04a8c850bce2c0a102c07d00964ab41028cf101fa2132147c07d051e08143d8804b13520bbc02a8414840b193c102870e851f01f414782ef1b250a3e03e87d30fd20a3c3298fc71b26334c025837d00922d9a147c07d153e1f4c53487bd0c4e2c0c05f828f1386364a147c07d1676364c5c0828e8fd301f400d8b392056012a3e9c07d0fa6012c73b47d380fa1f4c5b98d928fa71ec403e8ead25424b0420a47bd827e01f43e98a9f0fd2189c377820111ee193c7e38b3b01d61ef459c40eb80fa1bb45c0848901d625fc48c8c168fd3012c542834d16711f4e197807d0f7a2ce402587c1178a1b1c0398feb255a00e442647bd8f721ec603e8d928ee301f4956804b1b2519e62af86790d591d5e16b835b13221eaa30ecf5b0d3e187238cc28d19651c3e09f86ee8dd3384c3ad8bbc8dcf1f2c23346d38cfa25b235ec8b503e51a0e3ec91ed0ff1186e4ba87e51675184e1ef817902ea)) (q (ReplayFast.packedGroup 6 0x12e11689d9142a012c0678f6d1479033e50a822d13b2012c04a8a45011e024400d8a411dd21bb45e681d70e561bec30b875f0ef61c5c006878d12b22fc400087e3143a0eec0da404b83c21bac04a8a45021a006c520822d0122012c51880cf065e0d2c3e287c1216628342de8847007242dc51a8a2d1452413c49c85d2809701f43eb804b16d21c9c0fb857f013a440a0fbc2e30f6a2862067ca31019e1f443ec8039143a2e7402d87b511aa18c450c897f0a0628a2086c7651bce1c8c28f8dbc812b043451c895103ee288441d8829012a29020fbc447045a043451c80af025b25443a28d990f961184141882303ee061c4ec812d16d212ac06f8e5883ef1d143768d990f9607549328ce6825b1d146cc87cb030e27643908b690ef604b40e98c0507be0b8a096c7450dda1bfc26e85a4821b1f2c116801b14820834510810d065e0d141a88339204e1f1450a8a0d143217cc16b8a25006a1eac4b2812c821b006c520820d144207dc51e87070f96023c046823d03aa037450e8a3504021144937840d0776043429d4201811e022c47788f1117a359c100410d83aa2874047808d01220934395879112b6258c45e88691e3611440f08407021909360ea8a1d011a02443ff87fb0c4e208c01c867b081a1ac47c591dc847b006c520820d144207dc51e87070dba1f2c116808f012228542d888bb10ca22f446988f112b63a6493787911f5628741dd872b0ebe32543ff86f90e3e23dc6ee420d97be04bc00c89c305ea0cbc1bf8a29146a28c450a86db141908067d589a7047107de23080ae825b28d40488a31025a28841a88a0d140628a45f18a2c825b1f2c1f7812f14fe20ec8488c7f02ee39aa086ccdf1431041e51a85d10bb628a49518a0c81bb20e433140af8036290204ac7ad149101fe3d58483096a152c4f080dc80ab23a493a404b9b2600e601c81070bda02bc0258c8315c201fc59d8095079e2c0c60d8b1d211e25fc15e8054812b012c08380390bda0252083c039009602bc083812d1086043454f8bc517f634ba086c039009626d4086902f14d1043601c812d108e2b84083810d16760f3c0578b1116062bcc05f83470b9e2b3425b8c6f1fe104b60258fcf1bbd04367828038820f00e402583931bbd02be01c85e3015d036e4be8dde801f00e406d8b2f001e012c01c86490dde07dc100844481b700e4916857f0c92178c36e8f8f22c61f5c9468f5b196e0032062c26d0f0e0b144668ca710fe13e4096867d0c0900e601c80af9392012a04acbc5153d01566608a688073012c58880c5009626d402591ef0072179c2f5805500924b646ef4055809600e42f382ef015e2a7c02a8094815f012c1be80390bce17ac02482eb015e1b6404340af815e00e4177804b166a0df45ef85e715e62c4406d86ed0dde129c11e825c81b71cac09f80da815f00e4025837d0bce17ac0248c9d1bbd025636080ae807b1e6c4268cf0807300e40258b1108264a0201cc039007a0adc20a4039807a012c1d28049009600f45818b3b012a043454f80391fd5025659d8af3164e012c597809501ca2cd204ac37d108a0b3c5ed8cf1049a074c106403d8bee00f4146893b1232012c54f8377160616f4593826b0f360a5425881070b221adc646843e807b2b8401e893b12fe025438c8b3a812b2c445798b03164e012c2308b350ace349458e80950eaa15746ef403d95e62c0c2de8b270096246401e810d16762d645c08745020e110a146c28d153e2bcc59385f702022c4414a8b1d020e414c3cd8420852b012c04a8b810f3612c43aa87cb23de1eac16d85091eb6121a146ca9f04d70dec025410d84d616f43ee8b03051a0a5455b810d15c20f3c659833105a325fc61f8919063d0a563ee826b06d63f3c14a884d169a2f2c6198e6d22de0a7e3c9847b0dd90a567e8841484d72c9c3ee85e70be62c0c1468b1114d249649218e2b159a245448c8b81115e25fc58e8e950c06186c940812b07761f642fa425380023e9400d829f17e20f1c135800104a61f946218519138201f458c86370b322cc41ea887515ba0a542058a0108122d54299872d16561cac5bd84bd13550a7e000825315ba0a542038ab31f460d1c540870914c90a565f8826b0002094c03e8c4316621cb459587d115ba1cac04d88b12386314c127812b0e421c9c3be877f097a00345bd83471682259c5324253813620d43e883c104a50a4e3e8828f906a1ddc1664277a42a3502135c09b10621f443b3899d04a5099e3e88c0284a700044d7413580362c6204dc07d00022fc41e387e500363a4a000c00100de2fc4621813513a222c4395815b01361cb458f8c2d1629056e3e889d1105615ec3b3881b080a06648e1824f0e46153434a413580fa00060378001165e2fc409a914d166904d6588804b018b3694940406f818a01f4000806f1d8a234c1e387dd026a178c2f58a6902b62adc19a8b9d03c21c3a0adc07d009602541b2413580962c0c14685f120564a1a062cbf11a8a056c0628aab078e0004037813513a21f743db878e83d33f24351816383823b620adc3c7000201bc09a89d1018a3b143159284826b2fc45e387dd163a186c2f185f1160618c471540c580de00045f883c70fba031458e861b211e178c58140c580de2fc41e387dd13a2310c3f2872b09d61f4437684a70b3a45ba04dcb21185a) (q (ReplayFast.packedGroup 6 0xa0e08089eb0506275c1b9925d0bee1f12088c4cb020201244f789eb0b8200b40178447022227ec14189d701fa14344fe89d30d9222640738287850227da141c02d005e02fc0848a1b112a122446986f103c2347a088c10113de27ac2e084cb005a00bc24a8a1b017e275c08889d3178a17dc140c9d104db1ecc504411193d612544f785c1099600c401680330e1a13544808909178e230c71d8d09022227f2135c89b11810936016803301fa27f4389856713a60ff4269423d80362802118c68b0cee00e44e889f6841b2bd43148b06818f25cc22082b1018d082e5b18a948273098c12d8143027213fc03342058102020c21882ca83f32c5c2308b188367395c60541618e5a2b1a09eccf70fc100ae015816107021ddc37d821b0df21f448f78f7900fe1ea409e402b82c204043bb838125ba10846e08c3316e6050403e89d109d61be43e88f79036638646db8e5713561cac10081e1226207e401542018de211ec5c741f980fa27443bb8dc1186605845b9814109d60e047bc8b4925ba040421081b30fa238646db86f91cae26ac39581f90fc2260c352928520a61afa0fccb0715a62aa45828af51522380c19883cf05a106ce5a4807d09d644c460c8b490f6e2a9c4df8aae82c31ddc0a08c3322621ddc619807d193e05844e887771b8230cc0d98c2915462ab4554862b0352172c357893917e2232c30084f31c061cac4d541b39b8206cc0fbc7b715a506ce4e887ef02c20cec4e887771b8247bc3e8862b0f6e06cc0fb883d0cea16346308405161631f4572861508720fc400141f78c561edc49c894317e221a46598d011522000c1bb8b9305b22c2c36a8d1d161106ce0d4833b0df6086c37c85bd0bb6292c5e28ae5196a2a4426183cf0d9a2214203800282c31ddc619885b14b5050637c8b6b18c504f63bb86fb0df21f4403e87ab1cf2054c72b8721020f019451340af8f6a00e2025c4b914921ddc0258a11145a1edc6198a18812b1d6c2db84af094e2eac0b0409184060c2463a82da811f04f4033408b8b06465a036d0190d7101ae2c185de80d30bf40fa814c80a31ae424f8280809f0b7c83d404d86c22d92025c22d012a2914025804d009e02bc047809106e623d42d4925d0f8a28f42de8051127624f44818d670f221cac3968a3903661bb42448fc480a316f451a8a491d6e1a04516404f809a012c0278a4124ba07da027c7af145901360578a21012a012c522808f00da01ac0348051009a0244027808b146a16a451e81f7020e2204396879112b22fc44d28d1d143a28c416c8860820f022c0fb8095148a012c2d48a3d146a28841168141144a00d408381f914520dc45018063141a0d44234820124de477431583c3080a28c42988a1c83f30254522804b011605045128107146a18ec7038939209e28b20a0c5a9028228d20fbc095148a012c2d48a3d146a1c1c3898a39144a05069268a0d145a172c0468a290c7607e4703408d988a1ddc271408b8096288411689d1055a28f4046808b0e0e1c4c51c8a25071e17b4182408d865e0d44102408b80960ab451e89d11492288404a8a45040249bc8ee83bb078610142088a1d1bf628647fd87d903be1d6492b92471a6d012e04a8a45011e01b4035806900a20134048804f011628f402588810e5a1c1c3c88095148a28540458a3d009e0144034806b00da013402588810e0e1cb40fb404b809602545228a15011e02340a083bb0036290410586ef041a09ec3958b6f0df6289c1ee8a210fc60d141a74141828202bc105c08b147a012c04a8a45142a023c048820b0dde1d7c395813f14621e344ac8bf116b640dc7018a2114522fbc51a420b80961bbc09f81530e521f4425c8a488283022c51e804b142a0254522822d011e0234155820d0df607640a0822b14420f3c1a2845311da08042cc87110e2628745208a250416311460880de841b012c71041418556012c11681d9045605043ec825b0bea082c3bc871b055e1bd40a1813908fd082e37c820b16de04f409c84c70019082e3ec86f50e3e11ec28f81491cad05060ec82650e921bba045c04b0116315451c408b8416050450a8095148a08b447182ab04220764115808b046228841e7820c8463025452288e30422022c45d8599143a0b7c3ec841f0bea006c520886106ce2114604820f9c3a02a2106c86511e20d14937420b8282012c50a806d00d601a4028804d009e3154440820b0556116a105c27b045a238c1558a2703b208ac04a8a450776238c108808b11762fc400d8a4110c228c43f1908f0e561e8451441418eca285404a8a4500da01ac0348051009a013c0678881041605041068c31011508361dd808f011a22ec432859911e228743ec899711ce10141ee8a21068a1122105c04f00a201a4035806d009a033c4408095148a1e9c63b88e31712120410888850116287412988ba8283013c028806900d601b402680cf11021d9450a8095148a238c108808b1176166450e87d9076e2e2439089930282054a045c1ef011e022c1188235068a0d341a5870d1442290450690731449012e50a822d00da01ac0348051009a013c4ec804b1102082c10781d300ca0a1c1068a3d0eca1b8c37e420d812a291404780910e5a1c1c37d875f0f1607de7f3895a8097078404a8a45142a023c046804b14420f3c1a28d5f08a5033e39e810d1ed9) (ReplayFast.packedGroup 6 0x5342c0866d04c6054c1ba87771c45110e4d8814c8137327c582844315ee111425684a70136303c52e409b8d7210cc0d8803910562c5c4e882f723aa45bc04d8a78888b110c57b8433036200e44158b1713a22c4c4118b1b0dda1bc4607872b03c229745ad8347035225fc4c288d510d22e7494d8863000619a453c4443886606c401c882316360bac4e88b130c7632cc4bf8919215e36e452e848914661c24239444193b234fa21fc14d1add10ee8ea82df16b110ce20a8431960a10763d9803881372c4c40187c91b622c6c04d88ed253510563e884151975106647a8bf70832204c37c86fb24e611ec5e644199af623d43df8bf71b86169445f88c7179a16743d5441582c63f221fecad5077a29e4511852881030214040869e86c71f441fe401f885611b41b1801e882320a43e483fd99763f24212922107e315342a88c5a87df243437743e994ba19dc52f43dd86d62f2a075c2e101d50f0696a8bfe877f20ac5c28575074b151c0a7439f85b2098c65a439985a2203c4088556872b17ac1bc80d685ff0bfc187438f80ca0e7a1c6c2d70e610c4621a92bf1821035e06b8311210205321c3cd7f0fea0532186c30d15590dd63bc872886cb021404091d8869f20ec1c1434d8fe2459c420433b98ce2c2a19ac0850f56231c30b432994b62b4c6288ae4863f3acc6528048861b2abc5518ab114a229b461486e115490c1617b916e82cf1a7c0b3800c843f087c35942fd800610347b0898a85f716e42da899f243e0532034c7a900d10bde0a682271a610bce572871316150bbe5748a7b0e262c8210dc21b0c8d023632d808c85ab080c5e283771ab216ac18642d3970e3722168c43b05f50b3e75085b6859739fc37942c981aa05ea141c1a30505051e0a3857f0fb60fa42848f5b1f8e096c89982892079051e0a382c90fb646fc03e88851fda10cc6ef42c9910a15fc3ed8199032e183c7ad87db028e0ecc7f68501184a184c03342c78afe19fa162c7db07be052431140c596462c345bb867700fa2c62025c2d5013900b6016804b01890af60258738856f012c74f42b1805a0efa0d0c02d03410abe025802d10bd0a56016804b20350a36025802d0c7d00160168004850f012c4364283805a012c5cd4281809600b48f9426d80963e0a005c02d0096002a013c02d0096009a0c2c02d03090936016804b1dd908f60168bb6846b00b442c4231805a214a100c04b005a21fa029c04b00a5063e0258874823b012c43941138ebe201a085cad715862b4a078c003138639cc2308a87070e233c8be40eb8652163c19240738ece3a0c2c3818e80bf064c5e7403397423f6421e80f880631ca42a68e22805f2bdc33b8af8805b08f4017803313de00b4490803113ee017c4f585bf00e5017e01889f7005a24844f7802f0066017c504807d13e608c42dd85cb0f6e273c60789da80630a044f7402d8062279c4f7802d005e224c07589e301e2320c16385ed17de3ab44e989d71f7e27ac4e79233017e171408440f181d6278c48a803113ce27dc078807d11ea20bc4f989d7175227ac7fc89cf06fe382a078c26d13dd03ae4f7820112f200c44f380eb01e227442f68fb9188225f450289d71df602745ad89fd0e5a27ea078c0eb13d6111c449803113ce27bc016802f13ee16fc07889d7249a0d844e780e713a6173401e81d503fd03c607589eb112600c44f3802f022628cc4e740eb912600c44f389ef005a00bc65285e7181e274c62089cf13ae03ac4fb85cb01cd03ae01889e713ca0cbc4e988d112f23bec38189fd140a3a441e78cb313f6189c41f403193de09b40758031099627bc016802f006601f44e889f313ee08c42e385bb124e24a448288831d721c1438989fb13a609345b98dc113ae273c4f183471ddd03ae01889ef005a00bc01989fd08c218b450289f70b8e017c504807d10564b744f98693065e08c44e785bb124624a4441810b0352278c1b980bb13ae00044ef405f8f6627ba018c9ef050e27ac01889fb092a27bc2e0802f0066017c4fe8461140a172448a892100e716ec3d9823101d5017e0198567023a33ca018c073139e27bc4f585c10062278c1bf8ba51d5a27f44fb856700bd00c603989cf13de111c49f803113fa20ac136403180e6273c01889f713a20b22018c78500e6273c223893f01e2275c4f789eb0b8200b401986a70ace00c44e9811d09a6122437682350e8a213211ac9ef00e6273c38482018f6e276a08ec905127a1ecc69280eb81d62822018c4cb006200b41618345023903c603989cf13de27ac2e084cb006200b407e8bfb06f227f44fb856700be278c04380f113a60b0c08ec71304722ebc75c405f93d627bc5ef90b3140a282431d805e822324e435640f180e6273c5fd89f701fa27f44f789eb0b82132c018802d088e021c4e982c306721c4c4ed8eb9009a24240f088c30469021e1bc87c518ba2fec07e83750a1a35647f58203191a1e9c16c811d22063d1410080f1109901ce26581010092044419780730f8a1f042fb8843108e278c1a8834713a614344eb407382220cbc2658101009227ec03989d7068e0d2c19a89e313a6276c110808680e727ac24a8111065e27bc2e0802d006601cc146411193de27ac2e084cb005a00bc019811113c60a0c4fd8495143602fc4eb8373174a0a364fe870509aa24043db811913b5))))) (q (q (q (ReplayFast.packedGroup 6 0x132c1a8803514060fa21acc22302ee02940008e9510560cec0858eb11d22082c3e887dd0cea33643c783590ebe208420283a509060ce41a88c2907d209a409243a5814a3a5412b810a86b302943ee878f044605dc0008e9510560cec0858e9104161c1c1618df704af0a7412b433b86762c820b4c1690eb10a761dd83c30eb2000c0b4c435182205a45ff4223814a00ac74a40df90560dac83c822112fa173496c8049022a30cc407832a814b01f46ef810b00fa00e40528003081a00043ee884d0cea037c0bb87d708ca1dac3b288e304164114113800d07be36ac313889d186e093c0678b3e81bf00043ee807d1b4a2132052c07d00021f744268b810cea35dc3a1825b08dd000633a80df0af63a54000800317021efc2f380a48003037c33a857b0216377c33a857b0072103474a8c07041600044768fcf02ee0d143d9886320fe2c1c15a86a9186e31b409d8b3e830b1f54111417794f6092c53b40df8cea037c7208e9481bf0a74125833b02ee000c0c2810b00fa00e406f8b3f081a0f0c3e0832f1e82120c52d86b714ed0a7633a83371c8200e212bc7b71851037e09f86ed0dde1efc06f87c0849304fc260417782ee08fe03e87db170215fc7d841778cea05da0c2c6750e560924590872d163e1f043df86ef0dda061406fc25700fa1f5c26091532206037c26e823e84af19d414e42498e56042c33a833b0e5a092c58482490f821bbc376832f04ae0a7674a87d11032454c3be84bc84af000c3ee807d0fae130401c915322ba440c1ac8f4914b5092e3408677007201f400f42498cea06163ec81f9030a3a520fccb810afe27fc6b740a5828e15fc3ed8d7700b21dbc3a1825b1be627fc39180a51aea1e7a0c2c81d103210e43be816682ef3a543ea8d6882cb4194216842f001a31e47e68ba51d12116451f415b8ace33748b684d882a319944cf86530f9e433c0a88256829f15c42784135849209fc12540e78eda05940a74041826a007e0ad8b17086629e400f8ad5058610c44e88b13030a2c6c3e4882301ce2c540bb846707ce01045498003077607bc1a283fd1b0e29742038ec3155505de21889d1030a2c6c3e48823053a1ff463f817703f22a4c3ac8c9e83f3061458d84310f92208c14e87fd13a231fc0b6801f15aa039c58a81f902b62c5c2198a7905861fec39581ef068a0e941de800318220d0a14ec15b162e10cc53c801f15aa0b0c218818516361f2441181f901ce2c541dd829d0e561d2c5d58a9303de0d141d2cfe111de256c267429d886227440c28b1b0f92079641181e50ae5007e218818516361f2441189bd003e3a8449681e5970626aa00fc431160a061458d8823137a0f2c0ad87c913a21fec63f874d02e6007c1fd4185886206140f288f51525079621889d10fba07942758af7030a2c140ad8b1701ce2c5414e800324b235ac52e8ae70be6338214ec431217a06120f2c431030a20bc0ad8b17086629e40738b151d7a297402f8a930696339485e800280bf1a8c41787d106e6017c7e4842f07e2342a0c2c15b162e10cc53c8ad50586039c58a872d086227443ee81f9162626cc0f28af709d62f544c08983130a359c352886919fa341c2b28185074a29720c2c3511a4212ac7f18f9507a2063c14e8184874b10c44e88b1302b62c5c0738b1503ca2bdc0728ae7086629e456a8e91249a2a4a0f2c43314f2039c58a8ad502b62c5c7488a93254610cc53c80e7162a056c58b8e9115260b0c21887d10e5a27440fc8b130f7229740f2875f074a336c6d084ab0786000c23f8b05129a2dd443489811f2a1f84202862710421edc1da8bff155512ae83787e288ff0b6473483bb0dca078418780d901a2137c27e8dfa874b0b0c4ac896317e221a44d28f950006101416c89b103bd079616190e919fa37c4001896307760b644348e691f2a10141d983b11bf6028c12d81e480bf20bc4e88be916a6017c249415b886629e423f8a9309622b5425580e7162a118458d8431105607e43b3857b02b6000c51d83a51b95056e1a28a07139a2344395886b02b512c62188785088e2c1425587b70c0d12ae3e8843088ff11842d48b1a83f310cc07387b91a662c5c0fc8b1b08fe039c2198d33162e10c453c8b150e1a2b9c90c8a5d25ba0cbc61d89d10f7207e42758af718d22c4a107c3671812107c10785f489071cb484e447f8b522a4a239cdfb206605342618ef888db0b7c0ea87cf0f4232d43a6822704c642d2219c02b08610c7e1b58e6d179634ac18f41b1905e1072073c43301ce2b54417843081cf10cc3dc81b100722744415809b1526039c573924d08da011c2398da109d911ce0d8803913a22c4c57b843310462c6c582904f01ce2b9c0d8803913a22c4c04d8a93249a297457b8433104613ac2368a7910562c5c47689390692348420286750b1911b604d8a9301ce2b9c0d88039086620ac2238bc50406143427386f084d70d840268f0703c205341358c5881cf06c401c89d11626026c549846d072a29742ed84cb009210cc4158b170ace111c2868a79007e0d443648acb1132203c07380e317fe25ba236c4cb01362a4c21981b1007220ac58b89d11626208c2238af709d617442248a7908da11a452e446d836200e404d8a930996116c37691031355116e1bc87d10e921d1c0a987770df636dc5a244498a1a021c024444585ce) (ReplayFast.packedGroup 6 0x1bb20e4d1f70faa4a743bb8e18838b0cdc593858b038a17dc58387b718822ab20e2c07d1626162c2728a5f152a15242fb8ad70fde20bc5d98aac82bb05bc0e440dd80a205744e8803901ba3aaa0ddceab007105760dd805102ba07148728b58838b01440ae90e513a200e40e281d907261ecc6ca41d993a2377a0e9c7bb14e506ee24e8050836740ac5f7822482bb1c0c0284143970200bc0cf8836827f050c1d9413b892e18ba050d1d505c23aca017cb8106d6028411087c11b4a47541c991ef005e121c426819702c62fd209bc1951931020e16f804f0fb2331a02bd1d518662d3414f86b880a3014402b404b83f6362416e804a80a3020c0288a33252e047603e87770fa21bec37c84c50986388c067c2a70e4901460418051019e179c6209130819f274404180cf10562c3c417868f15be2ccc03e8455226101464e8807d161e047431384eb0eee020c2f386fb0f6e2ad40288227029a383a08ec9d1164a299c58785cb00fa2014067882f0d1e2b7c4158b3301061abc898893b0b9a115445e8a83008e360c5968cf522721ddc63289a2819f020c4e88b2500fa2ea42758b01100a2c3c08e8a670f6e2ad46038a9d2042033a08ecf0f0105042e21a89b081071f4404140a59af620ac4e8876d18f241142ba84c7026d020e0158083105602940b28bf325ba257c22c8e30814b020c4e8876d18c202041df40838216020c0528b2d1666274403e802b100a37d2085c82f0eee1f4440d842b2261020e0418adf01fb20bc644408393a22ccc2238af1193601f407e8b73010617ac5418035165a323c5018a9d22721ddc3e88d8b0216341c39589ab0e4204743e8877713a201f4290866f0366394c38081d9029904762d785b9029a160406a81d904b2019c38084fb0969042e59283451936256c4b088d50d4a201458785c70d5a189c5bc85b881fb03f40158a8281fb2bc44e88b251602174403e84eb1666326c00f80fd20a62c3a07ecaf10e2624ec49e89191ace16441808c6f1a0d0296599802b15062bc44e88b2500fa299c2ed80a515be020c2758468814b20bc4e886bb010700ac5418af116661c4c4e88c9b01062a745928b0f0b4a171c1088bcd09120294533803f06963c0c48488c30f6e342455a80cf9af62b7a052cb0f181e44ba041c02b15062bc44e88b2511ea03f456f8b3301060e54533826b2261020e07e8b3311ea2b7c0158a8315e22744592807d003e13ac58085d108d2299c587895d0ebe1be40ab845b0fa249cc5a886ec802302044104001800219d43518e9500721f5c008857f014a04fc38781f90ade45bc6ef40118cea00043518e950fae00e45c08003010621143cd876518ee238c105870b144e033c5c48b3f00221424283897f096a235483992c102ee0a843d98ca914b5020e33a80010d463a545c087d70072020c085813b0dde1bb48a99103013a01ac17c410b800219d435180391d2a2e0404187dd005e20dc17c80a19cda0b8a041c33b0cea00043518e951702000c01c87d70fba0dcc08582db06a62cfc39680a107760fb470687e30a0225e4435811d0c423744041916902560f6c6f08c28823b19d400086a31d2a1f7408582db06a600e40508e0d0a0219443eb87ab06e62e049488a2f22a61c9c0dd83f30f6a36d4614410b97021f5c01788dd10aa04fc66786ec814b200c74a87d70afe1eac367800110063a543eb80a50afe042c3ee883716e60c7c17c410b8b524b0467c8c771fa24aa419a84b4814b200c74a8675170235dc2bf825b0fae3be4284837522c246ba050c0010fba19d403e879b17020dcc3eb802f05b60c243d5865103ea074c0508d30805f14fc42a40018fba042c00080a51d2a20ac1118177067600bc4bf815d0f1e04747588e910e5a0954105411d83da029400f815d0c5626dc3ee878f0d121a3466c86370c6a00bc4bf88ef0216088c0bb80011d2a20ac19d82c304160f3c1a283d516b6112c08e872b0402103c2048c291a1e000a0f6c0a502ba1f743c7802f12fe042c74a81ed04ab095c3f141ed844605dc08580a50fba05743c78cd9072a0fa41a8801f0c5626dc344868d0c6e18d401788ef00023a54415833b05861cd43ef811d08961f441008405081e1024614800305ae0e7c1e0415d805e25fc1118001014a3a54415833b003e19d40ae8d1d02ae3ac20aec0a51d2a00bc4bf810b1966082c58382570fc900be0528e95044619d401781578fa21ddc2c682550df21bec70c8e570e3e278439485a11d9e09a4115402f814a3a543e8810b044605dc000882b06760b0c33a8eb11d221cb4383820b06b21f844c089851ace21a46f18d070ebe2084202802f160e1aac2278451053a0ce4614402f814a3a543e88675044605dc000882b06763ac4396810b06b21f844c08d671bc61d7c410840505862614434897910d607b401783d302ba113c19c8157185209a41cb800283db088c0bb8001014a3a54415833b1d621cb408583590fc226046b387071a0e1444811402f814a007c34686770216000474a882b06763ac4396822302ee1c1c1ac87e11302359c68382c30a6e378c4a38d15074a00bc6b58569121e2444100818f052e0f440f68274874b029400f86771d2a1f4433a822302ee0004415833b1d621cb408583590fc226046b38de30ebe208420287071a0e0b0c29b8e910416251c1d288490906)) (q (ReplayFast.packedGroup 6 0x3f40818a9901562b6a081c00913a200e43d980f381e62a4207ec00913a206e2079cb0914ee3a4456940e78012274420e40bd978a067a055ccb312fe246446a809f1fde30d458481ef14ed027e2108a4d0ada2982048cefb001101ee6fd826309fa0eda008c5350a7a34f2004c0910b16002403d807d0fa21ddc008800b0df50246015807a802301f400886fb0456231c826407190562fca005c1db02bd002603d8071001210d4408881509b5002603d800b00e20244619800b00f601c4048836d00120b7c87585768013002c519807100f6027c404882f105600041b6807d003e002431d858b01561f8490491730e562eb416b80f317fd02ae01a858b16922024040897f12f2260c48c88af0d4a164c30086af016a13cc0ce812918b624c4330409f9f9201ea048c80d1d4501c603d877700f60244168826700f60244215826900160db450b800100fa007c004863b1056037c038897f12f2260c48c88af0d4a1804279800b00f620ac07f8009000218ec68d880b087a0b44215840506da01f42c5897b169200d45678a730b261abc356891d016a06742ac8a8d023e0e6416b87ab175a131c056409180f609a4005800106da01f400f80090c76162c40f8821105620bc3d287a707ba01c45198577064e0c944bf89791692089c48c88af0b22472c3008489098e0faa038c07d02ae4822005c07b00fa007c004863b0016423c3f083bb0e5601c40a58cdf02d203a43e8895280e3002431d807b1af6002c038807d003e1f84395908f07761f7434280fd22e634741b58a2b1ece3cc2038c7e10e5616a42a287d522e5002e4c186a50b1601ec6bd8a4b000201f400f80090c761f7441e800b09961e0c2fb8dbb0121002e2c5807b1af6002c36e80090c76260c3528a4b000201f400f8979115e1804356853512fe24642c884790a1e01c43c280aa8017002431d858b149600044c186a50d5a156403d800b012220ac71980e68017002431d89830d4a162c5258001107a1ab42ac86af00f601f400f897f1232164c4bc88af0c060564300859108f2143c244809f124a251c2b3800b0352040c56780bd0b75002e5308a570e5a17346b68a4d00161b9205ec4bb0b9a13a2055c0ab017903f6847917307760b7c21a92db182102f631d908f12fe25e44c18919115e1a942c886010cf2145468d84791d5d02ae1dd800100f601f400f80090c76024468d80ab1ff20f3c52a8a33159d02ae05585d51a42164c0908a8a815702ac2df8593016a1d645468a33149d02ae52d8a3315c902462108d2115b501ee03d80ab0122002431d80391bbe3f443d9858b000227c45488a771966245c61b897f14b63a9c48c8a331d462afc5a48d4e8157377c6d2807a8123377c232807b8b16002431d80391bbe0004055807b0fba024442687bf1d462d5c2fb809d02861a1409e89830d4a1ecc41e40919bbe1f742c58039015601ec1b387c50b7a024404e92a102861ecc58588a10e5a2c22048cddf0b16002400083670f8a16f42fb809101fd01ee3ee836b0f8a08843e0884d00f6325c19585830c2e072407a811519d60032055cddf06f6162c3ee819f169200040048ee3012300e43ee858b0c761ecc60c8ae51a3624ec82a8938807b2a3405f8a568013024401c9235007a002407e858b012202743ee8fcf00d62132048c009023a01f400f8091152a00242c58a331af62df456b8a4b1b09024600480ab023a00f400480fd0b161f740cf8cf104060ddc048884d1c3e3832055c00901fa162c3ee80ab033e01ac05e40ab8b16002401e8361000231042de80fd249a297c36e8b21099626dc03e88f5003e336456b829d211e25fc4c08979130a246445788690b2202ac300860308f2143c05a809f02b2126c87a912511f223f40f08a7b113e014c16183510e6a31c413a845303020e44099403d81fa2c8458f872d0012162c0c28cd9038a32442f98a5f007a2a542008fee807b03f45908b1f0e5a162c0c28cd90012071464885f30f6e2ab42de87dd05ae301c1b087f50fc225fc48c80ab016a1d644fc85cd06aa115c01e41c5960e107458f80fd164200240e28c410b9a2a5453d8e910d0e2b5a0e2c009023b00ac08e418581fa1f7403e80390b1600240a1923481fb002407e8337164e20ac3df8c7909c2039c2e6928481fb1fbc0c2400980120cdc59380fd038907b603e841c830b3f44556404f892620bc1b38185009e30242aa8cbc839317dc4be40098b162b5c0e48a95001213945be81f517024adc46c8bd103da18342ca41f58b16361400f400983da072454a80091642026c4158ad7079e1adc58f8a9515ae29ec1a28bc315d107b60e48009164207b404d882b127d07b60e4858b09ca297c54a8ad70b1607b45c08549003d07b654a8ad714be0d1c5be858b00064adc25b88d90e562f4477e86ec8393162c04d807d003e0724590882b25ba1efc1bc85f681370cdc01c400995ae2ba42c58a9500122c7c306870516ba1cb48bd4009952a2b5c3c2858b0fba002404d807d170200e442680030f82094c4768f7714f60dac91a4009866e2c9c56b81c9152a00244bf81ed11aa24640e2863103ea162c5a484770b2107d666087090b7a164455684891a9a26520f6cb1f1d2200ac53d41c98c622ba42c581c9163e18346a341c9838a0cdc59386310bfa162c5a481c912fe24642c8848908b6) (q (ReplayFast.packedGroup 6 0x32c5588aa5010a02040558aad0ace001c52885db021200bc536833f150e1c4c01f89a1185216941088bcd0912129c26c91d912022424482853317e2230c49e83d504720ae41264109825e2ad2042c0811552017c6eb408183b204240658103156a00bc003830d0f961854042877b054a0aac13884d105663c94394872109860204030815311ee0f7c30c8be68213032c0178103025a2ad2081caad005e001c1748aa31562011c5368a5100122a9c0818d83154a00fc2ed856708d22b2c315875f003e2aec2bf8cd08207002455387dd155a2ac40038aaf024e04244268ba88197118455a85a901e2032c55440f1908a07a46ef40cb805e001c1c192dd1bad00be0158dde800f001c2f5802f0f89001e0658007155e03c43e185f3154a2a9c0048ab508c22ac406e8aad0ace2aa45f184a1003d03c655380091c2e2ad2003caa700122ad400388231bb1001e5538009156a1adc00340cb954e002455a83811bb2208c0658007155d032e5538009156a128455580dd08c22ac455680cb154a159c5f18aa881972a9c0048ab51bb2208c787402f870229b41bf8aa306f22a1c2f587bf01e22ad4094807d005e21340658627027a2abc0818132827b0de454385eb133615fc1c0832f0ea604f41738002827b3bac02d402f80fa2adc4218ab11d222abc01e802f000504a62f5812917da377a094c38114da0de4543837f154603c455a813d15623a445578aab079e17ac3df832f155a213431587e512fe260446a8d67025220fc1c7808c82532a8c5368ab105862a943898cdb0e561f442228c4681e317ac7738dde819717ac3df837f00fa266c065884d0702264c09440cb8bd615fc2d9807d07020de419787cd17160d341dd90010196016407882491842149a09ec461156a00245538b7314da17ac5558671216e1efc551832f06f2210c5438aad0c56332473281ef155d04ce2308ab500122a9c2f58671154642dc1bc8a87079e1efc4218aad065e2dcc53681ef02662aac3158c3e8267118455a8009154e17ac85b867115460de454383cf154a2dcc536870d03de244c395812991c6033c2374127954a1c1439687850d4e2a8c0048aa70fba2684093801f00fa15fc426812914a206a40998a6d19e22a1c5ad8aa917e20a32099c56711362584683412980122a9c5b992a314da3a4454341278ace1cb45518009154e18ac68e89811306359c35285dd18fa414c5368a511e663302084caa314a2274455681a900fa2aac3158009154e2abc61d8ab11a3a260c3528c291cba2aa2081c009154e4a8455185e7198229b40808aaf0f8a0de461b8a0a81fb12bc37440f7887210dc0068773086a1cfc5bf854d0e460e741e240e79afa1db45f9856b0aa20b42071ca7900fa2a1206dc7e10fca41dc13985170579007600e80210475031e0c69003038e018c0b781730bd6431205ec7a7059902765b880d505f5024606a8b6e80df1f641318dfb10e214b201ec06f1d0d00be163922c801300f4004925d01b602f401e809101fa0d840738b0b16122b94017872d0e0a125400f90370c6225fc4a389191e2648a42cb402f81fa036c01e8091001227442c587dd170200bc01a836113a2031c3eb84230be20272063c2d70fae031c32882271fb1036e07e803d00122fec01e836105ae02442c580bd0892002435387c5038616f40f080e3003e036c45d80e716162b4c6498a5b18b229da071c36113960b5c32840db807a2f1c5f881a4817b00f41568008813b06dc07a8126807b0244004858b0fba027407e80db007a210c7e780bd003e18c409480f715d629848ca8a7d007e02fc1a58fd707fe000c48f8919110625fc0848cb301c610a456c40f7825202f400f8631007a03f400488431f9e036c04e80910b1603dc4bf891903a6040c52b8fef0ee9040e93b8cfb186e24ca07bc01f0c6202446a28cb3211e000c1dd87d9041e03da05ec03d0012210c048858b017900f604e800913a200e42c587dd020600f45c08836807b027404881031902036c07e8009003e04cc576803d15d61cb43cb8be1108e16f45d94133803e18c408180db013a02442c58133232a175c5278a4d13121082099c01f0c62040c06d809d012200244e881331c7a365c75341338c622a5c6cb8a988207024406d804901fa027405040db81fa00242f8897d001203f4760884301fe17c47df809d020502f65c087d70eca238c63b870b144e34e45c4409d81fa002404e9257017a274401c812901b6263c1a3826e8253002408fc9d10375036e00f86310012274401c87b313e2296c1e78672817b02442c58216815706cc04ec847177102462c5800913a217b40488b9f01b60272048c0910fba162c00489d10bda02f401c8eab0fba162c00489d10bda02f4055811f22be000c08e8cc10012274401c826f025200244e880bf02660d1c25b872d1d4d04ce56c897d0e5a38d480e4129801204864e88ee2823f1f742c5800913a217b405e80ab1906047641b80388157002405580fd0bda3efa07ec1d9001102ae3ee858b001227442f68efb017a2e0400f8631015603f409e897f123223540908cc1003e047408f4121801227444be8d64823f25f4928411d879e047452d897d12562aa208ec6310012274401c8fef0f6a0e4c52840fd96162a6407f8a63199a2b6a055c00913a21f742c58efb0bda02f45c0801f0c62) (ReplayFast.packedGroup 6 0x1184682869d0af902de6828dde816b20846ef40a78052124c6ef40a38b5e395429780d080b3005c4d8843e809f098412d87d9028e35dc7e3800d0a9a328416283ad20d100c600b89b10fb200c402792931109013e3ec8e6902922ae2018c01713621f64018804f1cd2028c1dc404f809e00c400b89b1029a1f6416c88850e5211f42d785eb21863d44521404f806202d400b87d90052001c31386cb0b5a01640338e45051221041d883af00a219bc16c8f5113a21ca47e08143007100c6027803100b314bc29087228063005c3ec804f0d9600c2027c017136205343ec85b30b6e179c33f921c8063005c4d8814d0fb2019c77c8f250c9639242db85b50bc619ba00bc7d9002e0ea465a8029006210946ef4031802e0eac3ec80590afe0ea473484fd00c6153c0c88029016e388c018827d0af6013c09440178fb200a408d805904c6005c7128e4d1bbd005e0148007024e046c40b87eb0fb2098c00b80a7047e100c0488e4d0efa00c42bd8129a58a00ac0ab411b8fb204cc73483a7025200a40a5811b0e51052e09985051bda02420a1c0411d5613cc368862d230e2b6456d8ad30e5a1a2c71c4133829a3be2094c029000e049e21280ae814f1f6416c8e69024e0f6489a8817014e20b2093c7d90052427c0a6881707c6137c08dc0b70872377a05bce612105024601c802900df1ed4003402985be02dc01487db0afe39a4171404f90460f9a014c0b70122013c01487d5086a274405b82df019637ec1318b96809f00a421a804f0faa0b7c08d8127021637ec61282631cc205ac4b48bff080601ba093c0b7012300a43ea82df1969020e5b9831e80530b7c05b8029087d01ee53b8ae5185e2c2a014c02900a21f3c05b801700f6007c182407b816e00a40938050805302dc16f8029003e0bdc6b74029816e00a41b38082805302dc16f80290fb2331c471402981221f74014807b0d09024601487dd016e1194048884d1d861f641c34029807200a40948ea480f71f6403d4129816e178c4be801f18820bdc17340298fb202dc014862d1dc500a636e80b70052178c620807b8f0a1f7405b82df0f421eac962814d080601ea05bc0b700a200247548b81016e01444e884eb0012013c5688129001232cc3f2829d151d04a605b805113a200040048af517021f640948afd009e2be427580410c1625e44c18985115e1a94434860320a604ac5718c1114660eec80b4129886a01c205bc13317021f7406e80b703aa01040a080391d2a050c51987b305762c1c569812915e905063bb814082871f7406e8b8108c20104401813d9d2a1ecc09ccb0b160e2c2457a820d1aa22b92099c7cf03aa182c5c0818682532a441068916824f182c236411b90461a0a08bc0031591043e2038cc51e9e43ea084c039167102562db8095095e1bac8ed410586be0b5c5d585850af102a616c835f086a161460880a9064d040e1f387f11282391207bc767104a03dc40d40d7884a163206ac8291aad0346290871e8197199c0a840bd8eee1f447078dff03ba386c4a740b38bca0d7c06b4073906201ca04ecd730299023e130825b0272003427d8505011d024620f8090812f20d43d380bd198609da048cbe5137202a45af408d86b60b5c213846b02e206241ed40858d2e2142040c235115901de03e8040803f01dc00f80851cf501de025801f187a160c1228c32809730f439e8c3d0e8a007c73d85e9008e01dc2f385d9095a1b5c3788c3d009604140fe8e0f06e2091442580d90b6e3a840b9816d061602cc37d831d02be1fb4238838880ef007c2ec84ad187a01dc73885430a81012e25686d70de2081c77481d7003e30f412286fa803f12b436b804b0102007c04885b9011a26ba048c081010b179c4d7401f88ea12b436b86f1003e081c471408188ea12b436b86f1003e081c37d87650f520214197804b08ea12b436b86f1003e081c6e389d90afe05343d281e1187a020402380910bce17841c58427065a03e44b487452202006c7498a9b00b62b22048c4ad0dae16e432d8f72810311d425686d70de2007c10386fb181e452a025cc3d01221ea461e8475095a1b5c378801f040e1bec2cf8081009602142d180b51b8e27640a687a5008e025c7a884f102ea0edc72f809d21ca41441c5409d865e1cac3bb8fa50072014400184b71d55020625687530f2a0354651404b8b3e11d4256801f187a012c04e8081135d012e2cf8475095a30f402580cb1ee5012e2cf801f08ea30f44d789d1009627941c1811b022e043c32f8b6e8197024402340899e0e03440174085a19212b436b86f1187a08841138207029a35fc73d85e9008e00bc06c80d10e2a019a017c2cf0b85007e256814d03fa1bc2003c1d9005e007c3c28ddf000e040c22f8ab4800f377c003842f079102064f2834f1751007e0658ab0800f007c5538009156a020400382f5150d001e554801f154e002406e8c29000e29445568081156a270c4b8883b01962ac40178a6d1fde247c5e388db1272346c5528ca9155e02243e481670f02050200fc0810196001c0178047003e07ec4f28ba906e6118c22e883b105e360c239811c803f007c0ec8aac803f032c0408aa5010a04240178a6d000e0cfc5438ab1024e2abc67280030e26294401f86a70bb6159c32189070d4a3c0c26b8489097630a477a862b003e15fc4f48ef8824f)))) (q (q (ReplayFast.packedGroup 6 0x12c04dc41d1522296c5698a770f462c22041c057006600ac01e8017000601f4020808314662ea40258e6710460144342915f000218ac72380f312f2261445788691eba39f404d92cf1515026e00b800300ae00cc723898510d2457c015809b14d63b84527409b807a00cc00b915f00ae000c723898510d239f44c186a512fe2354733802b187e027c5da8e6303e2172c20481a08123024404d8a5a810700f417b80828123171c048408380fa005c14587771c1e02f437c8fb3045d015e02b882b0829015e230805100123aa401c87b5000e015c2308051006600ac00b8003181e1ecc4f88a9114ee296c12988ed1ee9015e01c846100a2002401987b30f6a001c7e78af500ae020a04dc5db15c902462e58a56810f00f4004801700062b445fe89830d4a00ac52c81a914960004357407b834e0a0a019c09b007a005c3dc80c70066021c53b8ad30056026c2308b0b007a005c0018803081a0c5c1b082d700f6296c3fa80a50692010474a88f30d4a1f2c65a8af5041a348203dc09b002e49349518b59005600cc04d8ad3010e0c5c03d8959249a00f49518b4915ea118453b82f315ca0d845848495023101ee2308a77249a0bcc572801725462c2c161807b19b61d7c39587cb16b21c846bf8caf016e337c5d68d111755021e04d801706ee33c44118039010e07fc0374087806602bc04d8cf110462f140158461007a17dc04380d30272024402040d399e2208c01c8e9701231d540488dde815f026c678882300722f142de8461006600ac9519117043602bc33a8e970f9a194c0ef885505b502be569802b1616005c0018329126e261c3da8cab000e1d7c619409b806600ac01e80170006014400480af15ca2bd456980012546026c1e18a5b1616176c194893912862fc443489a51dc22c2416a8a76815f49340288009006600ac01e801700062bd45698a5b13ca2ea404d832f06c22134003807d082e0102019c02b007a005c001803303da0104069805109d600242d48ad115fa0f0c5fe8983130a1a94434905315c6493420e9017015e380206fc7b301bb050408440d3807a005c3dc87b3018f01c408440b79cda1e9416b924d06f2005c72c89f901a6032442084851722454c1fa8cde814b2644048c7cd1afd00ce01980678f6e001a019d2a305ae1fd40a68e0f083900ae019802b06c200f4942402b807a2c1c20e8017000600f456b8a95077a00cc015806702020e0c0488b2114f60d4402380b7014a360c05a82f70632383a052c07d15f200248d2805109121f2405240b7802e000c54a83bd05862c7c0f78e911b0e014420288231f91029677485891a55026e23085a900a1024601e803301220d849424091807a1184028800915f22c1c20e8c3b006600ac0338101014a0e0a019c03d01360244033803d15ae00ac53d8351002e000c58392dd13ca2c841778ae9007e00cc1088d0911764a0c113814d0f82208c0288253182a2a52019c03d0122279457492dd16422c1c0158a7b00ce040456b801700061edc00380b5163e00cc54a8e9903de0c8205ac25d032a1692048c03d15f20024802805080672e840198136805700ac04840af86d6037c3e0406780ce0244053c8230f9200f400b82be812300f404d40718f92208c15f4067807a297c56b805100122be42f5807100ce23b40488d53000d028e6728b1e812329ec0048af90bd6005c0018b4f184501c601e8a5f00a200245b98af880cf00f452f800915f217ac00b800304a6307454a403d805218b42f189d1007200f44be806e80ab00e4041806e807b274401c87b300e227447718a77002e000c06e806713a200e402a803d152101c62f18c4103b1019e4e88059931e00e202ac9d113e2048402a8017000603744e88039081a0f0c3d98a7709062c2202ac9d113e2274401c9225002e03744e880390fba0ce41a88007106e0494137404f87de16941b2822a806b24fc1c187c08053274401c80dd001238b200bc035009e01440048017005225dc003404f809e005c5c087d903ca0242027c017009e1a0c10e87eb108200a40b680550fb20edc38d809109260d0a02ac0551082013c341816d0fd61c6c1d78da30121015602787d9005200c46718d91074e284c6f6404f9046024200bc0170eee024201ac02903b100c60378038802f016444287d9002e367c38f4017806201641d68885002e26c40278261029a1f64014811b001a00d423d805521ca341408188410d3a16dc093816f01f6066a02ac059110a00d423d803104c2046c00680a7075a0b6400b89b1009e096c0a687d90052019c2db85af0bc617ac07d90c302ba066c031869d00e200ac02a875c80cf0164442803508f600c4130811b001a0eb416c80171362013c12d814d0fb200a432d852f0146019c2f5817301f6066c34e80710056015491740358062098408d800d0e3a029c02c83ad0742221400b89b1009e096c0a687d900523b1c27a849f0946019c05b8d8b016a196c2d38173006a03ec3df819b10561a7201ac00716e600d432f8197015d02d605a81af059102d607d80b50f7e2e7c2d9882b02de1a740cd40b58bc616ac0bd80c7016902de00b8029016d049e2f584cc8237005c3ec8029000e046c2a880af904202ba08dc0310e3a016444280171362013c3ec80291d8e13d424f84a302361f746c58ddf1056338a08dc05101ba) (q (ReplayFast.packedGroup 6 0xbc72884ef15fe2cf4018802b048e2cdc0148833125e21f456e89191306036c2c840318fa21d9c39e871f00fa14742a18d62805f1f443b3873d06061c7a015c73d0ece20943cc4029800201f402080c5166e3a4c30040198faa02ec969879c802f221409f400f8e42023c38f400b84d243044708801181900260008ce3010a2082003c0011f9202142c64003a20200063dc802b0002000c003805f0211001e037802b000604bc0288007008200049518019158a00d426582d70fea475465a802f0fa200e400480331616296c0b08b088013000c00092a30fea0b5c65a87d1007200ac5628336800f001c01a8003099601f4037800e800f000400192a300561f5c3ab40038056000c0288009000e20bc024400780562fac000400380560bd4000c001005200ac001803900161ed45dd80068017000c000803c8007000c0008035099600ac6e08031000e002c0288009151e29d4199822500ad002e3e4802b01aa00c46e0882f00fa00043bb8fc90d8a002c8c481668007000c000803509960e140154003806a132c01580ab00021184028800900563ab452c8035009629d401f8a8f0696005c001825311762bec866870d046d012e815802a8093107457a4001809a00ac0008dc100a90006000801980563f440784001809a00ac000812f0f72005c76f810913a22c8403e804101fe014431591a2800300ac00c832f013200640158001152a2c1c53d834b083a0e6c52f4001806a00ac2b3812f009a00d4265802b002e000c3dc8051106e0004084807d00820e6c315809100b100660268035002e000c3dc80190b7a178c025804900a220dc000810900fa010402785670c5601667468e46809f028c54a404b8bc616f401a802b14d629ec0bb8567025e013400b800300a204747bd807d0c56010200cc04d0056005c025804f13a2006408e404f809a29dc53580350056005c53d81770ace013c02080e3138620da027c0350b8e005c00180490105012e015812f009e013401a801700061ee40288ce50e5a2a4408f8837152a042403e804121b618ac025404f809a00ac00b812f023a1a1c7a9404d805601344178039006a132c0558337005600d426580ab009a20ec028882f00721ed400383670f8a16f417b8001108a005c001804f15222c2c2b38f7b07ee1e3a027c02b036201360158035099602ac5fb87bf177216f42d28007179a1224253804f0e56377c3db84191e6629dc58381651a0600fc179815b1e2d012e49c9052806b012c01a8031000d00d601a804d0095015e00b805100122ca2026c04d02820142026c00912ed012e01a8ddf00560d9c5ef803d80a200247544035806a00f401c802b19f2005c00f8ba913ca20ec1be8373106d0126097802a807b00ac4178ba8806b2b940338033883a00c66bd802a805f1fd40a6802b05ae0d9c7458ba5016a0b4c6bf804d06de08a425790d3005e148c04483071d8e131c046402b8092001c0fb80310f72012c08480710056040402c805100122dcc57a402b80e200ac02b8033002e000c024803d0f72012c084807d1e2e010401a83bd000e101c52d923d1c7e06a447688f3021e094c352805110462ea40488ae518be0ca2038c04900cd016641180310d6e296a025c04900dd00d6024800700662a82018c0310096012402b80330056005c03e80411e2e016436e801f006a16944118bcd00a2129c8af862b009e1cac86d88ed127208548298a9100e22b4a02cc0170006015c01980491e2e001c02c8a8b14e22b641998ce5010d016602b803300923c5c00392b1013e2a5c5358059010d027e02b80170006012478b8007077a027c4f689dc813f005c001804911da094c043c45f00a1012e025808700a1012e018807d00960102043c0310092117a025c00900962b42038c017000601240038331077a101c02b802b04a618ac20b86cd11be23b43688c3f223a10840d189ed1b3a073c0e681f3062a22cc44680ee80b3012400380170006101c019915f0905012e0248007002e000c2038057006600ac004862b15fa2a3c48e8a74806300c4024c02b009201c457a824b00b2015c01e81451692012c00b8087014a026e3e884da810f01247548071809200f402c80570066005c004805100e20db407f80870072026c110897d186610ec0508115169a0cac2a984b502c6444409e8040813700e4019801700061ecc096809e810f0024053805080e3012401e800900a2005c0388033007a005c0018039131e1ecc9304059809228cc02c804100fa00e4716800900a2104c096809a80b317f4024803d0f72016427580df04190166024803d1466292c2fe804b00ae00ac00b80030f72016457e8ad115ea3a6c52c83bd03521ecc35781091286173491d4059946601240438051007a17f4019802b015e208c01c8e9500b21ecc6ed40af946601240258fcf007a292c3dc808700a202bc4c780dc815f00ac00b80030f7200cc7338057015e23bc17e80dc815f0ef448c88d50b22193476d82f080970124019803d002e2a3c004805100e200cc0dd4049809632945b9804906d6015c25240a5802e000c03e80411046020e7be80508097015c019802b002e020c01c804b181e0bdc20e8a9114b62b945698a771616332c17e409f95222b4c53b8b0924fa3dda04dc017006600e4015809b0005012e0418039006600ac00b80031466) (ReplayFast.packedGroup 6 0xec0268713019900ee01e80af015a01bc639803b00c604140178059008e195c2448f7080c300c40628060819b219c82940ad85ae42ea03ec7771fd61c8406786fa80c301f40438035010e0a2c03e82d70f9201dc02087771afe018407787f30e9a21041328729090a02b40668bd305fd01f616b808700820f9421a807d0229031604380c3904e198a045c6391a2d0226619800080db18cc6fc403f807e0a6a02fc221011501760328347011201cc017804500e10106036801f00da01043a28124808301b4264801b021201d4037805d00da1cec02f80c3022e010433d87450f96042401c80650eca3d8c074871f03c235d40624041818601d4036873b0082017a061c07500da1cec061805e818b10341de82f11b0e234415a898702261e72061c06d0e9e046c7b18751003e01743e78119219e22143ff899f018a4aac13f8279088203546e2827d0ac101063a7811b0dda3d8c3a8801f01ba038c06f87ff0c220a140b5810d0eca01049398a270df902a6098919880db017404380ff003601940368031068a0276803807080db021c00c80750036017404380ff00ca02a408b80c311da22ec01587c900aa00c43bb828b013a401c0388ed117ae1014108858d214e4624049806d0f520cb204ec1ef013a01c2073c4091f75030e02e808701fe006c03280a9022e00ac3e4807511a63a640388031013b01e43bb828b214e027403640a9810e02a40a68777021600c205dc0ff065e00c41a28079018502a66b88030814b1cbc66a406d9a5601b43d54075806234ec043404586d20112034c0e70e51017600d80950dce01741f287f3010e34ec030405d812a017469d812680bb025416b806500d203ac02e80bb0f960b5c03a8055071a00bc03781a900ce1ffc6d4872b0e9a0364187830b06ba3f7c0578071000242b410482c301521a8408b80a5069223c46b3860919f903ae04a87cb0dce03ac02f40bb8176383a075c73f0ffe02ec6bf40a5880a44fc410875f0f120ac410f4095823a015a02ec75b0f92017404a80a501b22dc48ed87ff095e0b2a034c01b0062019403480fd005e0d4403891250406459406c8e85175501a601882d7065e049c07980711a260534034821901d503ce032803105ae0cbc1168351005e3b541c6828501e60822093c04b0f66042207dc0fb06820192092c777060626aa08fc0510072045c1e380771782047a090d05300950446028804d00aa01bc05780830ace18ac86d8110823f0a4c037411d8f6e012a01bcdad186608845a686ed0f0211ec5c682d10d7200dc196411b894e1bb207ec0fd020904663e782f71af104561f28a371332491c185830f06ba32ba083c34b005d03a601c808900e630cc038403381fe1ddc822872b13561ddc00c87d1006601848608435001e266407440618fa21ddc39089ab00320b5c03b809b01d21eac242806105a211340738107227d01863e887770e4226ac16b854d1faa13ec32c8ecf23b6077c03085fa81d3013c0478801187100ce39587d10eee1c844d5801905ae0a3c01990f70d2e001c00682690a96196476780e90e0209ec18d8308821f006c02a4103a3de001a019c777104e42940198fc881ff006c01c40fb867a015c19c807081ef0b5c86440f3844e4322010c0210f2103c63ec84de801f031c00740959c26025206dc82501b5004e2fe8012802b17f400a40ef8bfa1622073c5fd0a15010630f804081c7194c02040e187be010206fc57f008103763e68040805b30243ea85f508c63a02010c0210059007600e828681530b7c188400f8fb2003a04ac75b012901f603e80a881b71f2407340d5836a0812069c835037d02961f280a48047008c14a400580460012068c7d118b5032e3148da6818f1f645b640c585ca032a05ec7490c4902ee32e814c816f006c03340b5803601c2022c0450442160c64e813505463792000c0010d3502be00080c48157000420840a780020d8a052c0010cd5028e0008d2881430004254409f80021a4204cc001031502460008698811f0004907408d800246b2044c0011681021e0008fa4810b0004895408380022d0a03cc00101c101ce0008fa280e30004540406f80022c8a033c001138101960008adc80bf00044274059800217e202bc001156501560008b3080a3000459b404f80022142026c00115dd012e0008b0c8093000459e403d80022bfa01cc001153500be0008a6480570004595402580023e9400cc02b0ece26ac18180010056012401287670fa22db44d5803d088e00e4017807d18f631ac37c8bd9098637b425e8e57110a005c41089ad10e2147400c8931031a090c12081df029e17e40648e08809300ac4d587670fa21c8403e8c6b144e01946de402b8fa201f43a1802b02a6238c5138b888057006c0008039166e01f4020802b0e5600bc01e8b231c0625e4457897f11aa3a4c5958741135e01246d283bb07c22a044fa8a9a8093000403e8041018a26bc8768602807b00043b387d100362b7484989ae80731d9c3e888250e7e315c674803901a224b201cc82518ae00e43e880f70ece05e41fc827b1e4900e639f88250fa21d9c3fd8de901a22eaa01ac7d1057d00be000802e80671f4403e8cbb03321a5c03c82a9214e45842408e22806300044d7402b800200ac017c073135d00ae00d800113821f443b3873d0e3e13cc36e807d0f0a))) (q (ReplayFast.packedGroup 6 0x48a014c0330036000c0438077005601bc68e8979115e00c400d80250eee1f44020809b051600a4408803709e6011c49880d0802300443bb8c33006100ee00d80330a560192019c025021d004600d810900220c5a00cc777003200d402f4027806a35540a6802700661d1c01d8b6e809f1f6400580e1044e014201dc03b009d017e96b800680bb1f5403b803500661ddc65a80431362017421c801280671f5401a8777018e32d2004c00900650016059800480bb03c4002405b97d2001202cc0c900090156713800480a342ac002404fa21e0012024c9b90009011e5f28004808b0d6c002403b81b2001201cc2d7000900d616c8004805b0f64002402783fa0012011c35f000900860d6818302fe180a00fc0050fa201f200ec00500ee1ddc3e880bd1c321bec37c8a27098a130c0344011800a08841ae80f6801f102c824400b9afe0012004c2eb000b006c0028039001201cc038803100ca0d1c0178709010d0026018801b0016042403b802500aa00ec002808d00ca00e4033800f0012045c12980a311da039c025801f007a423c318801d0fce25e40de805b005e21ac45780b90e1202a403882c303c6114c00886a7035a229c10082310d1213dc300401fa00e013a008c01b001604240028025006e00d2007c005003601940128055007200ec015800b02123a4404e400b9006021a004c2df086a1ddc3e88005004a4b5c0044005804a006c0108031000a021c04b8cb900e2034c0284005804200c400d8039004a021c005806b000a009a005c0af00de00ec03b862b00aa013404180170ace1cac7bd89ab0eee045c007800a800b021c018800519160b7c6da8bd8800b111c00d8039004a015400886dd010e01dc08084cb003e012401e802100621c24038804b015e01bc01d862b00ce045c0228f7b1f1a25fc4c089790aca157c48c88af0b9218f48458f290c06180423c82ed0262001411e82b7042609440e84011803601bc012803100aa00ec015872d010e01dc3158d1d12fe25e44c18947115e1a9402580170052414c00885831971004601d802500aa00ac39680230b1600e403880011dfe0044023402780a201c2010c0870526021c01080d7038200c4049869f032600b2010c01b0076009401c8021007a0074043877700ee01bc315805500ce111c08b804504a60f1c02d81bd12fe24e45e480b91232016402686fb006202bc02490d700f205f401340598c56159c2e88d1b09221ad42c8867d056e06ac24581e7010100860438777004201640184021803601bc01280550042007c026808700ee00ec3158039022e094c49c812080b31f6420f84431af101461ab81070071013e00f82f71a561eac4438ee8804f00ec315803900ce045c042825300b6417c7c6897f127207ac15b891901150086043802100321ddc04480308043006c037803b010e01dc01c802b00420194769807100ee00ec00c8055006e1cb400b80270069008600d806f010e00ac223803b00ee00e400c80550e5a34744bf8981128e359c6938071009e0084026806b006100863968d1d12fe251c3728979115e26046b3862b2046337466d82910041013e3158c0100221bda023c50f08f2242c24c40218ace02942468020802f005c0884045802e047a014c0170051002600b8008800f005c0034043802e4b12020c017011d000e00b80028077005c0284037802e013a013c017083610e40814023802e006c0158051004a01543968023007a01bc31d87e112fe2464072804d0072021c03b8ff9005e009c0328e91006e01c2013c031002e006c011806f007a00ac028802500aa1cb431d87e112fe246401c808700ee3fe40178b4b00e200047f34023804600c41978025004e000402f80a0804f008c00d8027010e20d40534027802e006c0158051004a0154396803900ca01745ae809922f5008e00b801b0056014401280550e5a00f401c808700ee18c43f0897f1232235401380010142028c1478065004600bc01bc0450061009e00b801b0056014401280550e5a00f404380770c621f844bf89470072408c3728281013e40743ea828f0119008e31880bf186a1b7c2cb401d87ae19140608d42802f021c00d80ab0062005c01d80870e8a1ddc01b8f92802f010403a8049010e010400d803d00ea01bc032803b01fe005c05d803100e60d1c05a802f01b601140234017810e01d400d8041007603fc3e4801900ee01bc01e86290056019402a8017117623b449c8031009602bc626905320420074026802f008a000200ec06f00aa18a433c80650da6019c02580af20a6408469286af009a00bc2b2807b008a01c40f7823b003a08cc0218201053221bc1e6818e802f015403b806f0c5200ac0328067178e234c036813b1ff2032c7948591005e0134013848f002e0c4c022807100020b0c136886f111e23fc021804b015e08ec45c88c112421a94369867901da12fc2dd40178056009c469894500ae0164472802307760ef40e5811700c21b94000877708361be421c84c3002d018639587770e42093c632887880b307c41e688e4807700ec020808701860122023c01900aa01dc314802b009a024405080cb0ace0b0448d8bc71232241449c8cf309b21ad425d825f01a21cbc279851a8077021c00c808705d600c4019801b008200f402580c500ee01bc3148061015a01c403280550586) (q (ReplayFast.packedGroup 4 0x359c45788690012019400c80fb0586101421b8ded08721144638853312f6013438985dd19b633f42b18053031e255c4548763007e0082003c087000a10d400380188013006c04a8007800a00b43ec8001009e35e40228049083e17d46048dfb0162005407a83a2800b00c40008087003a1ddc3e880770072002c00280ef00fe1be2002c0250036000c043800700ee000400e80170eee1f4487b8039022e002403283c3002201c40028cb5005e03e46e68405213600ea004c01b004a001c0008087003a01dc1498016800f0004043872b0012007a000c087000200346f68617000600cc00d80250056021c003829300ca0044038800d080a000421a80fb09060eec21c84370eee1f4403b80cf04561c8402a8043002500360128087000e0a4c00080350eee017a003c025003600cc001802b0e5a021c03b800100ba00f431887e112f222bc3bb80310036009403780772182012c01b8c4f0256016a000c0870eee1f4400086fb06063632000c0250006006c0198117010e200c015872d002200040388029052601944d283c321d226044c28d6710d2341c5a785590a72015c003802f06a2003c07382ae800f00cc00d80250eee1f4487b8039002201c41498065058617bc0118ecd000e1a5c0068405098a155c282844f214e33bc0ce832300b2) (ReplayFast.packedGroup 1 0x3003600cc05b801100e200040028087100601dc3bb8027007a18c4003801f0e562dbc3f0815512fe26044bc8985117a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h107 h115 h116 h117 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u115 Z2525 115) 117) 121)
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3973,Z884,Z884⟩,Z1532,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨Z1306,Z4121,Z1306,Z1306⟩,(R u117 Z1886 117),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R u121 Z2098 121),(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3263 u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z933 115),Z3989,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1562,Z2326⟩,⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,(R Z2431 u107 107)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,⟨Z1362,Z4143,Z1362,Z1362⟩,(R u70 Z1940 70),(R u117 (R Z2748 u113 113) 117)⟩,⟨⟨Z746,Z3909,Z746,Z746⟩,Z1459,Z2148,(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z162,Z3306,Z162,Z162⟩,⟨Z982,Z4009,Z982,Z982⟩,Z1584,Z2345⟩,⟨⟨Z440,Z3514,Z440,Z440⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,Z1773,Z2469⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,Z1384,(R u7 Z1978 7),(R u117 Z2782 117)⟩,⟨⟨Z786,Z3933,Z786,Z786⟩,Z1484,Z2225,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1045 117),Z4025,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1624,Z2369⟩,⟨⟨Z472,Z3583,Z472,Z472⟩,⟨(R u121 Z1257 121),Z4101,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1830,Z2560⟩,⟨⟨(R u6 Z650 6),Z3831,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2022,Z2815⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,Z1512,Z2260,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3240,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3977,Z894,Z894⟩,Z1536,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z315,Z3415,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2393⟩,⟨⟨Z551,Z3660,Z551,Z551⟩,⟨(R Z1317 u122 122),(R Z4125 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u117 Z1895 117),Z2661⟩,⟨⟨(R u71 Z717 71),Z3881,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,(R Z2112 u107 107),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3294,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z942 115),Z3993,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1566,Z2330⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),(R Z4067 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,Z2439⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨(R Z1372 u123 123),Z4149,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨Z758,Z3914,Z758,Z758⟩,Z1466,Z2156,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z189,Z3310,Z189,Z189⟩,⟨(R Z1001 u116 116),Z4013,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1608,Z2356⟩,⟨⟨Z450,Z3524,Z450,Z450⟩,⟨Z1200,Z4087,Z1200,Z1200⟩,(R Z1794 u107 107),Z2475⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,Z1388,(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨Z791,Z3938,Z791,Z791⟩,Z1490,Z2229,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3339,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2376⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨Z1263,Z4105,Z1263,Z1263⟩,(R Z1846 u116 116),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3859,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,Z2033,(R u117 Z2835 117)⟩,⟨⟨Z854,Z3956,Z854,Z854⟩,Z1517,Z2264,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3981,Z898,Z898⟩,Z1541,Z2306⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4053 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,Z2411⟩,⟨⟨Z557,Z3690,Z557,Z557⟩,⟨(R Z1321 u122 122),(R Z4131 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1442,(R (R Z2138 u41 41) u58 58),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3298,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3997,Z972,Z972⟩,Z1571,Z2335⟩,⟨⟨(R u65 Z412 65),Z3483,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,(R Z2459 u64 64)⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,⟨Z1376,Z4162,Z1376,Z1376⟩,Z1952,Z2766⟩,⟨⟨Z768,(R Z3920 u107 107),Z768,Z768⟩,Z1476,Z2165,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3316,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1009,Z4017,Z1009,Z1009⟩,(R Z1612 u64 64),Z2360⟩,⟨⟨Z457,Z3563,Z457,Z457⟩,⟨Z1210,Z4091,Z1210,Z1210⟩,Z1820,Z2482⟩,⟨⟨(R Z631 u69 69),Z3817,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,(R u71 Z2002 71),Z2791⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3944,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1496,Z2234,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4035,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1637,Z2380⟩,⟨⟨Z501,Z3617,Z501,Z501⟩,⟨(R (R Z1291 u25 25) u58 58),Z4111,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1851 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2049,(R u115 Z2839 115)⟩,⟨⟨Z863,(R Z3960 u107 107),Z863,Z863⟩,Z1522,Z2268,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3258 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3985,Z926,Z926⟩,Z1547,Z2313⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3436,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4059,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,Z2422⟩,⟨⟨Z566,Z3710,Z566,Z566⟩,⟨Z1350,Z4137,Z1350,Z1350⟩,(R u6 Z1925 6),(R u117 Z2729 117)⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1453 u25 25) u61 61),(R Z2143 u58 58),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4001,Z976,Z976⟩,Z1576,Z2340⟩,⟨⟨Z431,Z3508,Z431,Z431⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,Z1745,Z2464⟩,⟨⟨Z609,Z3759,Z609,Z609⟩,⟨Z1380,Z4166,Z1380,Z1380⟩,(R u7 Z1968 7),(R Z2776 u53 53)⟩,⟨⟨Z775,Z3924,Z775,Z775⟩,Z1480,(R Z2169 u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1037 117),Z4021,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1618,Z2365⟩,⟨⟨Z466,Z3569,Z466,Z466⟩,⟨(R u121 Z1249 121),Z4095,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1825,Z2486⟩,⟨⟨(R u6 Z638 6),Z3827,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1400,Z2011,Z2796⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2240,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4039,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨(R Z522 u107 107),Z3632,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1295 u58 58),Z4115,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z1875 u5 5) u53 53),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3873,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2061,(R u117 (R u115 Z2844 115) 117)⟩,⟨⟨Z876,Z3964,Z876,Z876⟩,Z1528,(R Z2272 u107 107),(R Z3205 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3974,Z886,Z886⟩,Z1533,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2389⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,⟨Z1307,Z4122,Z1307,Z1307⟩,Z1889,Z2658⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1422,(R u121 Z2100 121),(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3291,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3990,Z935,Z935⟩,Z1563,Z2327⟩,⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4064,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,(R Z2433 u107 107)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨Z1365,Z4144,Z1365,Z1365⟩,(R u70 Z1941 70),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z749,Z3910,Z749,Z749⟩,Z1460,Z2150,(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z163,Z3307,Z163,Z163⟩,⟨Z983,Z4010,Z983,Z983⟩,Z1585,Z2346⟩,⟨⟨Z442,Z3515,Z442,Z442⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,(R u115 Z1775 115),Z2471⟩,⟨⟨Z618,Z3764,Z618,Z618⟩,Z1385,(R u71 Z1988 71),(R u117 Z2783 117)⟩,⟨⟨Z787,Z3934,Z787,Z787⟩,Z1485,Z2226,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1048 117),Z4028,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1626,Z2371⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨(R u121 Z1258 121),Z4102,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1834,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3832,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,Z2023,(R (R Z2832 u51 51) u53 53)⟩,⟨⟨Z847,Z3953,Z847,Z847⟩,Z1513,Z2261,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3241,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3978,Z895,Z895⟩,Z1537,Z2303⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3417,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4050,Z1110,Z1110⟩,Z1695,Z2394⟩,⟨⟨Z552,Z3661,Z552,Z552⟩,⟨(R Z1318 u122 122),(R Z4128 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u71 Z720 71),Z3882,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,Z2117,Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3295,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3994,Z945,Z945⟩,Z1567,Z2332⟩,⟨⟨(R u65 Z408 65),Z3471,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,Z2444⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨Z760,Z3916,Z760,Z760⟩,Z1468,Z2158,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3311,Z190,Z190⟩,⟨(R Z1002 u116 116),Z4014,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1609 u64 64),Z2357⟩,⟨⟨Z451,Z3531,Z451,Z451⟩,⟨Z1202,Z4088,Z1202,Z1202⟩,Z1799,Z2477⟩,⟨⟨(R Z627 u69 69),Z3782,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R u71 Z1997 71),(R u117 Z2787 117)⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1491,Z2230,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3341,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2377⟩,⟨⟨Z484,Z3614,Z484,Z484⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,(R Z1848 u116 116),Z2586⟩,⟨⟨(R u70 Z667 70),Z3860,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,Z2034,(R u117 Z2836 117)⟩,⟨⟨Z856,Z3957,Z856,Z856⟩,Z1518,Z2265,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3251,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z3982,Z899,Z899⟩,Z1543,Z2307⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3432,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,Z2412⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1449 u25 25),(R (R Z2140 u41 41) u58 58),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3299,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3998,Z973,Z973⟩,Z1572,Z2336⟩,⟨⟨Z417,Z3488,Z417,Z417⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,Z1742,(R Z2460 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1377,Z4163,Z1377,Z1377⟩,Z1958,Z2767⟩,⟨⟨Z769,Z3921,Z769,Z769⟩,Z1477,(R Z2166 u122 122),(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4018,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1613 u64 64),Z2361⟩,⟨⟨Z459,Z3564,Z459,Z459⟩,⟨Z1212,(R Z4092 u107 107),Z1212,Z1212⟩,Z1821,Z2483⟩,⟨⟨(R Z632 u69 69),Z3820,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1393,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2235,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4036,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,Z2381⟩,⟨⟨Z503,Z3618,Z503,Z503⟩,⟨(R (R Z1292 u25 25) u58 58),Z4112,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2054,Z2840⟩,⟨⟨Z868,Z3961,Z868,Z868⟩,Z1523,Z2269,Z3199⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3259 u123 123),Z35,Z35⟩,⟨(R u115 Z928 115),Z3986,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1549,Z2320⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2424⟩,⟨⟨Z567,Z3712,Z567,Z567⟩,⟨Z1353,Z4138,Z1353,Z1353⟩,Z1926,(R u117 Z2730 117)⟩,⟨⟨Z735,Z3904,Z735,Z735⟩,Z1455,Z2144,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z4002,Z977,Z977⟩,Z1578,Z2341⟩,⟨⟨Z433,Z3509,Z433,Z433⟩,⟨Z1172,Z4078,Z1172,Z1172⟩,Z1746,Z2466⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,⟨Z1381,Z4167,Z1381,Z1381⟩,(R u7 Z1973 7),(R Z2778 u53 53)⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,Z1481,(R Z2192 u41 41),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u117 Z1039 117),(R Z4022 u107 107),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1619,Z2366⟩,⟨⟨Z468,Z3570,Z468,Z468⟩,⟨(R u121 Z1251 121),Z4098,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1826,Z2487⟩,⟨⟨(R u6 Z642 6),Z3828,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1402,Z2016,Z2797⟩,⟨⟨(R u65 Z832 65),Z3949,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,Z2241,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4040,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨(R Z524 u107 107),Z3633,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1296,Z4116,Z1296,Z1296⟩,(R u117 Z1881 117),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z682,Z3874,Z682,Z682⟩,Z1418,Z2062,(R u117 (R u115 Z2845 115) 117)⟩,⟨⟨Z878,Z3965,Z878,Z878⟩,Z1529,(R Z2274 u107 107),(R Z3206 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u59 Z3228 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3975,Z889,Z889⟩,Z1534,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1684 65),Z2390⟩,⟨⟨Z540,Z3656,Z540,Z540⟩,⟨Z1309,(R Z4123 u107 107),Z1309,Z1309⟩,(R u117 Z1890 117),Z2659⟩,⟨⟨(R u7 Z706 7),Z3879,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1423,(R u121 Z2107 121),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3292,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u115 Z937 115),Z3991,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1564,Z2328⟩,⟨⟨(R u65 Z402 65),Z3446,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,(R Z2434 u107 107)⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨(R Z1370 u123 123),Z4145,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),(R u117 Z2750 117)⟩,⟨⟨Z751,Z3911,Z751,Z751⟩,Z1462,Z2152,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z187,Z3308,Z187,Z187⟩,⟨Z989,Z4011,Z989,Z989⟩,Z1586,Z2348⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,⟨Z1184,Z4083,Z1184,Z1184⟩,(R u115 Z1778 115),Z2472⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,Z1386,(R u71 Z1991 71),(R u117 Z2784 117)⟩,⟨⟨Z789,Z3936,Z789,Z789⟩,Z1486,Z2227,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4029,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2372⟩,⟨⟨Z477,Z3591,Z477,Z477⟩,⟨(R u121 Z1260 121),(R Z4103 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1836,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2025,(R u117 (R u115 Z2833 115) 117)⟩,⟨⟨Z849,Z3954,Z849,Z849⟩,Z1514,Z2262,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3979,Z896,Z896⟩,Z1538,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3422,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4051,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2395⟩,⟨⟨Z553,Z3674,Z553,Z553⟩,⟨(R Z1319 u122 122),(R Z4129 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨(R u71 Z721 71),Z3883,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2128,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3296,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,(R Z3995 u107 107),Z951,Z951⟩,Z1569,Z2333⟩,⟨⟨(R u65 Z409 65),Z3472,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,(R Z2456 u64 64)⟩,⟨⟨Z584,Z3735,Z584,Z584⟩,⟨(R Z1374 u123 123),Z4151,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2764⟩,⟨⟨Z761,Z3918,Z761,Z761⟩,Z1471,Z2161,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3314,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1003 u116 116),Z4015,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1610 u64 64),Z2358⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨Z1204,Z4089,Z1204,Z1204⟩,Z1800,Z2479⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R u71 Z1999 71),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2231,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2378⟩,⟨⟨Z495,Z3615,Z495,Z495⟩,⟨Z1283,Z4109,Z1283,Z1283⟩,(R Z1849 u116 116),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3861,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1411,Z2038,(R u115 Z2837 115)⟩,⟨⟨Z858,Z3958,Z858,Z858⟩,Z1519,Z2266,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3253,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z921 u51 51),Z3983,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1544,Z2309⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3433,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,Z2416⟩,⟨⟨Z562,Z3707,Z562,Z562⟩,⟨(R Z1343 u25 25),Z4133,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1923 6),Z2667⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2141 u41 41) u58 58),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3300,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3999,Z974,Z974⟩,Z1573,Z2337⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,Z1743,(R Z2461 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1378,Z4164,Z1378,Z1378⟩,(R u7 Z1962 7),Z2768⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,Z1478,(R Z2167 u122 122),(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u117 Z1034 117),Z4019,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1615,Z2362⟩,⟨⟨Z460,Z3566,Z460,Z460⟩,⟨Z1213,Z4093,Z1213,Z1213⟩,Z1823,Z2484⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,Z1394,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2236,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1079,Z4037,Z1079,Z1079⟩,Z1639,Z2382⟩,⟨⟨Z506,Z3619,Z506,Z506⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4113 u107 107),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1854,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2059,Z2841⟩,⟨⟨Z873,Z3962,Z873,Z873⟩,Z1525,(R Z2270 u107 107),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3260 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3987,Z929,Z929⟩,Z1550,Z2323⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,(R Z2429 u107 107)⟩,⟨⟨Z568,Z3713,Z568,Z568⟩,⟨Z1356,Z4139,Z1356,Z1356⟩,(R u70 Z1935 70),(R u117 Z2736 117)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1456,Z2145,(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z141,Z3304,Z141,Z141⟩,⟨Z978,Z4007,Z978,Z978⟩,Z1579,Z2342⟩,⟨⟨Z434,Z3510,Z434,Z434⟩,⟨Z1174,Z4079,Z1174,Z1174⟩,Z1751,Z2467⟩,⟨⟨Z612,Z3761,Z612,Z612⟩,Z1382,(R u7 Z1974 7),(R u117 Z2780 117)⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,Z1482,Z2223,Z3097⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,Z1620,Z2367⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R u121 Z1252 121),Z4099,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1827,Z2541⟩,⟨⟨(R u6 Z647 6),Z3829,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,Z2017,Z2805⟩,⟨⟨(R u65 Z835 65),Z3950,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,Z2242,Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4041,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨(R Z525 u107 107),Z3641,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1301,Z4119,Z1301,Z1301⟩,Z1883,(R (R u115 (R Z2643 u113 113) 115) u116 116)⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,Z1419,Z2063,(R u117 Z2846 117)⟩,⟨⟨Z880,Z3971,Z880,Z880⟩,Z1530,Z2276,(R Z3207 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3235 u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3976,Z892,Z892⟩,Z1535,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1687 u113 113),Z2392⟩,⟨⟨Z550,Z3658,Z550,Z550⟩,⟨Z1312,(R Z4124 u107 107),Z1312,Z1312⟩,(R u117 Z1892 117),Z2660⟩,⟨⟨(R u71 Z714 71),Z3880,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1425,(R u121 Z2109 121),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3293,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z939 115),Z3992,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1565,Z2329⟩,⟨⟨(R u65 Z403 65),Z3469,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2435⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,⟨(R Z1371 u123 123),Z4146,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1946 70),(R u117 (R Z2751 u113 113) 117)⟩,⟨⟨Z755,Z3912,Z755,Z755⟩,Z1465,Z2154,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z188,Z3309,Z188,Z188⟩,⟨Z998,Z4012,Z998,Z998⟩,Z1587,Z2351⟩,⟨⟨Z446,Z3522,Z446,Z446⟩,⟨Z1194,Z4086,Z1194,Z1194⟩,(R u115 Z1784 115),Z2473⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,Z1387,(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨Z790,Z3937,Z790,Z790⟩,Z1488,Z2228,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3337,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1628,Z2374⟩,⟨⟨Z478,Z3596,Z478,Z478⟩,⟨(R u121 Z1261 121),Z4104,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1840,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3858,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,Z2028,(R u117 Z2834 117)⟩,⟨⟨Z850,Z3955,Z850,Z850⟩,Z1516,Z2263,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3980,Z897,Z897⟩,Z1539,Z2305⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3424,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4052,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2410⟩,⟨⟨Z556,Z3689,Z556,Z556⟩,⟨(R Z1320 u122 122),(R Z4130 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1912 6),Z2664⟩,⟨⟨(R u71 Z723 71),Z3885,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,Z2135,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3297,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z3996 u107 107),Z970,Z970⟩,Z1570,Z2334⟩,⟨⟨(R u65 Z411 65),Z3479,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R Z2458 u64 64)⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,(R u70 Z1951 70),Z2765⟩,⟨⟨Z766,(R Z3919 u107 107),Z766,Z766⟩,Z1475,(R Z2164 u122 122),(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3315,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,(R Z1611 u64 64),Z2359⟩,⟨⟨Z454,Z3546,Z454,Z454⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,Z1801,Z2480⟩,⟨⟨(R Z630 u69 69),Z3816,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1391,(R u71 Z2000 71),Z2790⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2233,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1636,Z2379⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,⟨Z1286,Z4110,Z1286,Z1286⟩,(R Z1850 u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2043,(R u115 Z2838 115)⟩,⟨⟨Z860,(R Z3959 u107 107),Z860,Z860⟩,Z1520,Z2267,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3984,Z925,Z925⟩,Z1545,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3434,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,Z2418⟩,⟨⟨Z565,Z3708,Z565,Z565⟩,⟨Z1349,Z4136,Z1349,Z1349⟩,(R u6 Z1924 6),(R u117 Z2728 117)⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2142 u41 41) u58 58),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z4000,Z975,Z975⟩,Z1575,Z2339⟩,⟨⟨Z425,Z3498,Z425,Z425⟩,⟨Z1168,Z4076,Z1168,Z1168⟩,Z1744,Z2462⟩,⟨⟨Z607,Z3758,Z607,Z607⟩,⟨Z1379,Z4165,Z1379,Z1379⟩,(R u7 Z1967 7),Z2771⟩,⟨⟨Z772,Z3923,Z772,Z772⟩,Z1479,(R Z2168 u122 122),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3320,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4020,Z1035,Z1035⟩,Z1617,Z2363⟩,⟨⟨Z463,Z3568,Z463,Z463⟩,⟨(R u121 Z1246 121),Z4094,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1824,Z2485⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2005,Z2794⟩,⟨⟨(R u65 Z826 65),Z3947,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2238,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),(R Z4038 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2383⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨(R (R Z1294 u25 25) u58 58),Z4114,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1863,(R u115 Z2639 115)⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2060,(R u117 (R u115 Z2843 115) 117)⟩,⟨⟨Z875,Z3963,Z875,Z875⟩,Z1526,(R Z2271 u107 107),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u115 Z931 115),Z3988,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1561,Z2325⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,(R Z2430 u107 107)⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,⟨Z1360,Z4140,Z1360,Z1360⟩,(R u70 Z1938 70),(R u117 (R Z2747 u113 113) 117)⟩,⟨⟨Z745,Z3908,Z745,Z745⟩,Z1457,Z2147,Z2909⟩⟩,⟨⟨⟨Z161,Z3305,Z161,Z161⟩,⟨Z979,Z4008,Z979,Z979⟩,Z1581,Z2343⟩,⟨⟨Z437,Z3512,Z437,Z437⟩,⟨Z1176,(R Z4080 u107 107),Z1176,Z1176⟩,(R Z1769 u51 51),Z2468⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,Z1383,(R u7 Z1976 7),(R u117 Z2781 117)⟩,⟨⟨Z784,Z3932,Z784,Z784⟩,Z1483,Z2224,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u117 Z1043 117),Z4024,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1622,Z2368⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨(R u121 Z1255 121),Z4100,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1829,Z2557⟩,⟨⟨(R u6 Z648 6),Z3830,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2019,Z2806⟩,⟨⟨(R Z840 u113 113),Z3951,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1511,Z2243,Z3178⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),Z2387⟩,⟨⟨(R Z526 u107 107),Z3644,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1303,Z4120,Z1303,Z1303⟩,(R u117 Z1884 117),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R u121 Z2096 121),(R u117 Z2847 117)⟩,⟨⟨Z882,Z3972,Z882,Z882⟩,Z1531,Z2280,(R Z3209 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
