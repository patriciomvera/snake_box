import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203907735787) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 14362402902) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 14832804037)) (node (node (lf 1695919) (lf 1040443) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 10201563160) (lf 128104984289417) (lf 128104984289417)) (lf 106115557105825) (lf 1794139)) (node (node (lf 6715326495144419672198) (lf 3326223) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (lf 963880284776317062) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 136355146301546) (lf 66524279119913) (lf 66524279119913)) (lf 14832738507) (lf 136905372803241))) (node (node (node (lf 172037) (lf 62129789829200) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 122060287959190)) (node (node (lf 10134659219) (lf 141304358887615) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 139649252048936) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 53332555816989)) (node (node (lf 84122774184073) (lf 3195173) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 13422788680) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 53332555800657)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 7449862223) (lf 131407411765419))) (node (node (node (lf 1122313) (lf 141303419314385) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 14362484822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 66526963769429)) (node (node (lf 86321931657363) (lf 141303956250817) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 121510733455565)) (node (node (lf 7969822190145161576596) (lf 3277119) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058213) (lf 128657222615126) (lf 12685058213) (lf 12685058213)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 53328528793625) (lf 14630821978) (lf 53328528793625) (lf 53328528793625)) (lf 4094124075) (lf 53331750395977) (lf 68727060930637))) (node (node (node (lf 1417349) (lf 2039929) (lf 1417349) (lf 1417349)) (node (lf 252224121671548936) (lf 17046683665) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738356260897) (lf 136903762043033)) (node (node (lf 30238650327059) (lf 3178761) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552431766) (lf 131956428636256) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314800843) (lf 15638241477)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311931) (lf 8855378520966094717072) (lf 1080994217999302828)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15301927012) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 990910679573102740)) (node (node (lf 270353) (lf 13946306041454304903226) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 3277077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 136352327729216) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 16107143280) (lf 66524816023577) (lf 66524816023577)) (lf 15906513101) (lf 1117024664621449384))) (node (node (node (lf 1220741) (lf 132507192107241) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 12080783412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148527) (lf 1777753)) (node (node (lf 1220629) (lf 140754603065534) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 53332555767885)) (node (node (lf 101715631349911) (lf 3162407) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 123159530176596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 436900847076114464)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 16040730831) (lf 129758144315562))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107210014896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 15033573472) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 66526426865689)) (node (node (lf 117108525670547) (lf 1157564758855909568) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 1008927827197329564)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 58829040083011) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 15301910628) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 101553310987325458780586000) (lf 110016382146554406048989228))) (node (node (node (lf 1679533) (lf 16712016057) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666468384) (lf 119311307448473)) (node (node (lf 84022336846697872777953286) (lf 3326217) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 47834057990211) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3342685) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 15301656676) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 15369543845)) (node (node (lf 8265006124671490523280) (lf 10201653272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738221977645) (lf 1744981) (lf 69826572574823)))) (node (node (node (node (lf 1335431) (lf 1144046262788374702) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 851282596235411612) (lf 51682952798230)) (node (node (lf 1319057) (lf 68726725247036) (lf 1319057) (lf 1319057)) (node (lf 25841543503907) (lf 119858042454056) (lf 25841543503907) (lf 25841543503907)) (lf 9445602264933595480224) (lf 122060556427418)) (node (node (lf 18143619768329) (lf 3162395) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 117661166649416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120437257) (lf 140202699579599)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 17046683772) (lf 101717107974297) (lf 101717107974297)) (lf 8707854109071898132676) (lf 1925227))) (node (node (node (lf 73735) (lf 141303419363537) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 96114251527134608856825886) (lf 48934106603545)) (node (node (lf 46731190509587) (lf 140203706269886) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 119309428007063) (lf 3195179) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286629) (lf 131955623329876) (lf 33538930286629) (lf 33538930286629)) (lf 114912455598217) (lf 141302345490653)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 14966972615) (lf 68727060930667))) (node (node (node (lf 7379454313395251101828) (lf 9445818463007429755056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800968704134) (lf 1187942) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833775) (lf 123709622509781)) (node (node (lf 6641530511650192507012) (lf 3162371) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 12214648886) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 30790016876566) (lf 128657491050586) (lf 30790016876566) (lf 30790016876566)) (lf 113813212455107) (lf 1876069)) (node (node (lf 88521357631641) (lf 15704563818) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637226) (lf 123709085573321) (lf 132507057873069))) (node (node (node (lf 1302673) (lf 141303956054201) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 3260685) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 105785658228184424395685918)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 15301836900) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 7382818854)) (node (node (lf 11208532131) (lf 12214919222) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 50583441154068) (lf 69826572574767)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 1015815) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 119311441649815)) (node (node (lf 1543675923) (lf 8523604031) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 1810525)) (node (node (lf 3246879172297385738248) (lf 3211553) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 106114751783081) (lf 13422608456) (lf 106114751783081) (lf 106114751783081)) (lf 396360752573235208) (lf 9371954918370892693662)) (node (node (lf 2214846487) (lf 1187973) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 7449747535) (lf 495455339819909162))) (node (node (node (lf 1122439) (lf 132507057856721) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 13422960712) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 66526426882121)) (node (node (lf 46732801155093) (lf 141304358904033) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 55531042086981) (lf 105181121531399715726917660)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (node (lf 30789882642452) (lf 119861129461846) (lf 30789882642452) (lf 30789882642452)) (lf 119311039013001) (lf 141302345474265)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433495704) (lf 1712209) (lf 59930565189677))) (node (node (node (lf 1286289) (lf 1876181) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 16643981329) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588483047582) (lf 136904298930391)) (node (node (lf 47830433718291) (lf 3227907) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 12214829110) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 53332690034719)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 139652607492186) (lf 105015642742935) (lf 105015642742935)) (lf 129206375243971) (lf 6778552356)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 132505178579145) (lf 132507057823917))) (node (node (node (lf 1433735) (lf 1024091) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 10201382936) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 9150593986187843240088)) (node (node (lf 100615985488019) (lf 3211535) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 140202833862875)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 16643981414) (lf 35737953542185) (lf 35737953542185)) (lf 7315497029) (lf 132506789388489)) (node (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 14832836821) (lf 69826438291535))))) (node (node (node (node (node (lf 548883) (lf 132507192090831) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 14630838362) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 876635) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 6376104027)) (node (node (lf 7895918115861830975622) (lf 3178773) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 12885737536) (lf 62125695688745) (lf 62125695688745)) (lf 963883583378350214) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 15704490090) (lf 66524279119897) (lf 66524279119897)) (lf 15906480331) (lf 132506789159081))) (node (node (node (lf 303109) (lf 62129789829168) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956087) (lf 118761685827734)) (node (node (lf 10403094675) (lf 141304358756543) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 100067638165556) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 51133398294605)) (node (node (lf 101715094462613) (lf 3227941) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 139651399532616) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 53332555735073)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 106115288703129) (lf 14027448523) (lf 130857723322570))) (node (node (node (lf 40134926082057) (lf 141303419314353) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 14630469649) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 53332287332377)) (node (node (lf 99516071190675) (lf 141303956119745) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 7969822186296669536392) (lf 3309887) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058197) (lf 131955757547606) (lf 12685058197) (lf 12685058197)) (lf 8560262138234951729288) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 15033171973) (lf 53330676293663) (lf 53330676293663)) (lf 4228341803) (lf 62127843418185) (lf 68727060930605))) (node (node (node (lf 1679493) (lf 17249018089) (lf 1679493) (lf 1679493)) (node (lf 252227970163589128) (lf 17046839422) (lf 252227970163589128) (lf 252227970163589128)) (lf 35738356162593) (lf 123709622493385)) (node (node (lf 47830836371475) (lf 3211529) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465886920854) (lf 136354475212896) (lf 104465886920854) (lf 104465886920854)) (lf 129207314768067) (lf 15638241445)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 8855446076609906966672) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 140203773485263) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 835591) (lf 55528894308389) (lf 55528894308389)) (lf 864795044787683500) (lf 1761367)) (node (node (lf 401425) (lf 8389501021) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 121510733373595)) (node (node (lf 1253401) (lf 3162391) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 12885917760) (lf 62126769446957) (lf 62126769446957)) (lf 48933166964805) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 139654083887216) (lf 66524279021593) (lf 66524279021593)) (lf 14832738501) (lf 1080992018976014504))) (node (node (node (lf 1351813) (lf 141303419363561) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 12214255633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 53332287348821)) (node (node (lf 29138736029715) (lf 140754602934462) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 68725987057749)) (node (node (lf 119307817394327) (lf 3211559) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125705) (lf 436900846807679008)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 13893198023) (lf 130857655943338))) (node (node (node (lf 110512261243017) (lf 8892402629997261095088) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 15301640209) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 66526963769417)) (node (node (lf 99516339658901) (lf 1157564758855778496) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 1008927827197264028)) (node (node (lf 32437539397651) (lf 3227973) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 53330676293657) (lf 835589) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 101553901283135817486237712) (lf 110016824881924623630434348))) (node (node (node (lf 918828892453732484) (lf 16711884985) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 292768064398032928) (lf 136903762026649)) (node (node (lf 84023517438318590189256710) (lf 3178765) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 12483084346) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 69825364418639)) (node (node (lf 837756402579759250) (lf 3162463) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 128658162139236) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 48933972254741) (lf 62129856897103)))) (node (node (node (node (lf 1597575) (lf 1080995317913600174) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 864795044384964764) (lf 48384350666774)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 58826892337187) (lf 123156577386536) (lf 58826892337187) (lf 58826892337187)) (lf 9445602264933327044768) (lf 999920078253801626)) (node (node (lf 48930482233367) (lf 3195163) (lf 48930482233367) (lf 48930482233367)) (node (lf 97318524526761) (lf 119860189937736) (lf 97318524526761) (lf 97318524526761)) (lf 396360752573235268) (lf 140202699579551)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 136901614297269) (lf 1695823) (lf 7449976939))) (node (node (node (lf 188423) (lf 141303419363505) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 12885426193) (lf 56627600613411) (lf 56627600613411)) (lf 96114251522628260181950494) (lf 53332287348809)) (node (node (lf 46732801122323) (lf 141304358969585) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 125356405981236) (lf 3288703019) (lf 3288703019)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 88520954912905) (lf 3309867) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 136353669906516) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906181) (lf 123710025179297)) (node (node (lf 14966579355) (lf 13422362629) (lf 14966579355) (lf 14966579355)) (lf 7084382990303170461848) (lf 16040714439) (lf 62129722712141))) (node (node (node (lf 368669) (lf 2040037) (lf 368669) (lf 368669)) (node (lf 819750800901554310) (lf 15704342545) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833759) (lf 119311441764553)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 128655075131446) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 53332690034775)) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 279253966913847318) (lf 131956025983066) (lf 279253966913847318) (lf 279253966913847318)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 16107044869) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 132505178595529) (lf 130307900350669))) (node (node (node (lf 1433745) (lf 1153058409375531192) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 119856968712216) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389105) (lf 136903761928345)) (node (node (lf 100615985504407) (lf 3293453) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 12483264570) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 105785658223678075989245982)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 139653278580836) (lf 66524816023607) (lf 66524816023607)) (lf 6241787981) (lf 6912786470)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 48384216432660) (lf 69826438324327)))) (node (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 1106044) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 122609976533143)) (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 53332555817045)) (node (node (lf 3246879176145877778440) (lf 3244321) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132503030849705) (lf 128656283091016) (lf 132503030849705) (lf 132503030849705)) (lf 396360752573218824) (lf 1843297)) (node (node (lf 4228128799) (lf 10200743941) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 5302214727) (lf 131407546245323))) (node (node (node (lf 1237127) (lf 132507057856689) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 14227767313) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117051) (lf 48934106505241)) (node (node (lf 46732801187861) (lf 141304358904001) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 97926090784102505085681668) (lf 123709890978005)) (node (node (lf 101715631349897) (lf 3326257) (lf 101715631349897) (lf 101715631349897)) (node (lf 270246767524872212) (lf 123159664394326) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107132035209) (lf 123709890896033)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405299277976) (lf 53331750412361) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 1876149) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 16644186232) (lf 26940786663433) (lf 26940786663433)) (lf 9371806279240076607646) (lf 123709622509721)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 139650191573046) (lf 3288719403) (lf 3288719403)) (lf 8412670172896167501956) (lf 53332690001999)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168998) (lf 125359358771296) (lf 104465954168998) (lf 104465954168998)) (lf 129207314784459) (lf 59380406452260)) (node (node (lf 123705863938201) (lf 1015813) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 132506252353741) (lf 1080994218402152652))) (node (node (node (lf 1695879) (lf 1024059) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 128653061865496) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744817) (lf 9150562459341049888920)) (node (node (lf 118208171532435) (lf 3244303) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 1015910) (lf 35737953542169) (lf 35737953542169)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 24741763391523) (lf 14227767303) (lf 24741763391523) (lf 24741763391523)) (lf 95509714816837451367415836) (lf 121510599237781) (lf 69826438291503))))) (node (node (node (node (node (lf 548899) (lf 132507192090799) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 14832803989)) (node (node (lf 1187857) (lf 876603) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 423388948615217178)) (node (node (lf 7896026202252887867526) (lf 3195157) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (lf 963883583311200390) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 139653681234026) (lf 35737953443865) (lf 35737953443865)) (lf 14027432133) (lf 136904835670185))) (node (node (node (lf 565253) (lf 62129789599792) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956079) (lf 999917878962077846)) (node (node (lf 10403111059) (lf 140203773386943) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 68725718605909)) (node (node (lf 119307280507029) (lf 3309861) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 117661971955796) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 436900847076180048)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 14027448519) (lf 130857723322538))) (node (node (node (lf 79790579942186610048679940) (lf 132506789224625) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 66526426865737)) (node (node (lf 117108257235091) (lf 141303419248833) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 123709890928797)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148056213) (lf 136353804124246) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443769480) (lf 9445746397716005191888)) (node (node (lf 35736342732825) (lf 15033475168) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205571098) (lf 62128917192781) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 17249018073) (lf 1417373) (lf 1417373)) (node (lf 252227970163572744) (lf 92369177608216) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064666533936) (lf 136904298930389)) (node (node (lf 47832446984211) (lf 3227913) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 15033401440) (lf 1515577) (lf 1515577)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 8265006124671624773776) (lf 1105937) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 8855446076609906933904) (lf 62129856929895)))) (node (node (node (node (lf 1597573) (lf 140203773485231) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1106022) (lf 55528894341157) (lf 55528894341157)) (lf 864795044787683484) (lf 52232641372183)) (node (node (lf 663569) (lf 8389500989) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 122610245001371)) (node (node (lf 18143619768341) (lf 3211543) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3342715) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 16644014200) (lf 106115288719541) (lf 106115288719541)) (lf 15906480325) (lf 1117020815994978472))) (node (node (node (lf 1613957) (lf 132507192074449) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 12215001142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 48934106603593)) (node (node (lf 46730922074131) (lf 1153061708313116862) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 101715094462601) (lf 3227943) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497287824) (lf 14227914836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147913) (lf 436899747296051232)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 14966972619) (lf 1941613))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107209818288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 15302008932) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866543) (lf 66526963769369)) (node (node (lf 117108525703317) (lf 1157564758318907584) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 995415378645057692)) (node (node (lf 50029725442067) (lf 3342661) (lf 50029725442067) (lf 50029725442067)) (node (lf 34088619008038) (lf 125358956118106) (lf 34088619008038) (lf 34088619008038)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 87045020344130017658339344) (lf 1089638) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 101553901350691461298487312) (lf 132507057873125))) (node (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 136904298930377)) (node (node (lf 87421443301523) (lf 3195149) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 981871590655615122) (lf 3211615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 51132995510293) (lf 62129856897071)))) (node (node (node (node (lf 1335443) (lf 1144046262788145326) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 423386749323493398)) (node (node (lf 1712273) (lf 8523735135) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 120960977551514)) (node (node (lf 48930482233365) (lf 3277083) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (lf 3246987285079943315464) (lf 8265145767599913156766)) (node (node (lf 8117414157133615939732) (lf 1187845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719529) (lf 5436465223) (lf 61030211084363))) (node (node (node (lf 319495) (lf 132507191877809) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 12886089792) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 66526963769431)) (node (node (lf 29139004497941) (lf 141304358969569) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 12080431156) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 101715631349909) (lf 3178801) (lf 101715631349909) (lf 101715631349909)) (node (lf 32989107363876) (lf 14228095060) (lf 32989107363876) (lf 32989107363876)) (lf 128106595131529) (lf 123710025113761)) (node (node (lf 12819095703) (lf 13422862408) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433594024) (lf 16040845519) (lf 68726792478821))) (node (node (node (lf 630829) (lf 2040021) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 119311441764505)) (node (node (lf 7822230220957683957892) (lf 3195139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 131953610063926) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 53332690034767)) (node (node (lf 10404369013426501156891) (lf 3260743) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015777091751) (lf 136354072559706) (lf 105015777091751) (lf 105015777091751)) (lf 129206509478091) (lf 7248584772)) (node (node (lf 123705863954585) (lf 16107217008) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 132506252353743) (lf 130307900350637))) (node (node (node (lf 1695889) (lf 1040509) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 123155503644696) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 9150593986187843240136)) (node (node (lf 118208171548823) (lf 3326221) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 123710025195735)) (node (node (lf 2214830101) (lf 3178861) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 15704342630) (lf 66524279136297) (lf 66524279136297)) (lf 7315529805) (lf 60480052314150)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 50583239688212) (lf 61030076833871)))) (node (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 122060287959238)) (node (node (lf 1812127763) (lf 69826371108926) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 40686628405315) (lf 53332555817037)) (node (node (lf 3246879176145877762056) (lf 3277089) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 53332690051153)) (node (node (lf 6375612447) (lf 10201636888) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 6375989319) (lf 131407546245291))) (node (node (node (lf 1368199) (lf 141303419347153) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 14228267092) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 66526426882073)) (node (node (lf 83417800140907063963435012) (lf 141304358772929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 12080611380) (lf 4094009381) (lf 4094009381)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090997) (lf 125358687682646) (lf 12685090997) (lf 12685090997)) (lf 8560262142083443769540) (lf 141302345474209)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 62127843434569) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 1745077) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 1015825) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 136903762043081)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 69825498701911)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954168982) (lf 15033221216) (lf 104465954168982) (lf 104465954168982)) (lf 120410416439491) (lf 15906709733)) (node (node (lf 123708011454621) (lf 1089660) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 132506252353737) (lf 1080994218402152620))) (node (node (node (lf 1433759) (lf 1040491) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 131951596797976) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744801) (lf 9150593986187843141784)) (node (node (lf 118209782145171) (lf 3260687) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 119859653066816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3162479) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023605) (lf 17046683750) (lf 66524816023605) (lf 66524816023605)) (lf 14027432139) (lf 128108474212521)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 14564368581) (lf 110621361578709332567638062))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 15301640199) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 14295802005)) (node (node (lf 139273) (lf 745531) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 3227925) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416605737) (lf 131954281152576) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023593) (lf 136355548954736) (lf 66524816023593) (lf 66524816023593)) (lf 14832771277) (lf 1117024664621449416))) (node (node (node (lf 1122437) (lf 62129655382064) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956063) (lf 122060220711062)) (node (node (lf 84672462880915) (lf 140754603065566) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167055019) (lf 105565196386356) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 68725718605901)) (node (node (lf 88520954929289) (lf 3326245) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 119860995244116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 436900847076180000)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 14966989007) (lf 1071986469458493610))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107210014928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 15033171985) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 48933972287513)) (node (node (lf 99516339626131) (lf 1157564758855909600) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 1008927827197329612)) (node (node (lf 7969822190145161560200) (lf 3178821) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 14362312790) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 15301640197) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 62128917192777) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 17249018041) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 123709622493337)) (node (node (lf 47832447049751) (lf 3260681) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 69825364451415)) (node (node (lf 120409073901723) (lf 3277149) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 139653010145376) (lf 35737953558581) (lf 35737953558581)) (lf 1053955576194228418) (lf 15906676901)) (node (node (lf 8265006124671624741008) (lf 1187975) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860085) (lf 8855446076609772716176) (lf 62129856929871)))) (node (node (node (node (lf 1204359) (lf 1144046262788374734) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864795044787617948) (lf 51682952798278)) (node (node (lf 1187977) (lf 8389369917) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 122060556427466)) (node (node (lf 13745439023113) (lf 3277079) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 140202699612319)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (lf 15906611405) (lf 1117024664621220008))) (node (node (node (lf 1105927) (lf 132507192074417) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 66526426882133)) (node (node (lf 29139004465171) (lf 1153061708313116862) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053944579064422562) (lf 119858847760436) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 68725987057741)) (node (node (lf 119307280507017) (lf 3309863) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482805) (lf 128657088397396) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 123710025212121)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 16040714443) (lf 62129722712165))) (node (node (node (lf 7379382255801213173892) (lf 9445818464106941382832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819747502366670982) (lf 835601) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200551866527) (lf 66526426767385)) (node (node (lf 117110136316053) (lf 1157561459784024256) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 125356540198966) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 1008927826794610844)) (node (node (lf 32437673615379) (lf 3162439) (lf 32437673615379) (lf 32437673615379)) (node (lf 34088619008022) (lf 14630568026) (lf 34088619008022) (lf 34088619008022)) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 87046200935750735069642768) (lf 15704342533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 114912858317001) (lf 132507057873101))) (node (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421857) (lf 123709622395033)) (node (node (lf 100615582834835) (lf 3244301) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 105785658228184424664121374)) (node (node (lf 981886983952629915) (lf 3277151) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558569) (lf 136354743648356) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 7382818886)) (node (node (lf 23092294615075) (lf 12080701492) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311917) (lf 50583441154116) (lf 69826572574799)))) (node (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 122610110881943)) (node (node (lf 1204243) (lf 8523735103) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 11275124776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1597507) (lf 122060489179290)) (node (node (lf 3246879176145877778452) (lf 3178785) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (lf 396356904081195016) (lf 9371954918371161129118)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 6376005711) (lf 7449960491))) (node (node (node (lf 581639) (lf 141303419347177) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 53332287348761)) (node (node (lf 46731190542357) (lf 141304358969537) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 119307817394325) (lf 3211569) (lf 119307817394325) (lf 119307817394325)) (node (lf 32989107363860) (lf 139652204838996) (lf 32989107363860) (lf 32989107363860)) (lf 128107668971721) (lf 141302345490593)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433594008) (lf 8781650092566125297862) (lf 59930565189709))) (node (node (node (lf 9887797121271134814212) (lf 2039989) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 16107315312) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 123709622509769)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670170696942895236) (lf 69825498701915)) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 14630748250) (lf 105015777091735) (lf 105015777091735)) (lf 120410282221763) (lf 7248584740)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 123709085556937) (lf 132507057823949))) (node (node (node (lf 1302663) (lf 1024107) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 125354526933016) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 8265118743802991411352)) (node (node (lf 118209782161559) (lf 3162383) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 123710025195727)) (node (node (lf 4093911069) (lf 3195245) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 16107044966) (lf 66524279136281) (lf 66524279136281)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 93469629776035) (lf 12886007872) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 414379549934518292) (lf 61030076833839)))) (node (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 14295127719955) (lf 141304358887647) (lf 14295127719955) (lf 14295127719955)) (node (lf 129204227498147) (lf 11275305000) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 68725987057755)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 136352864600136) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 53332690051105)) (node (node (lf 2080595991) (lf 11274616837) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 7449731143) (lf 130307900137643))) (node (node (node (lf 1630343) (lf 141303419347121) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 14362001425) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 53332287332425)) (node (node (lf 83418980732527781374738436) (lf 141303956250849) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 3211583) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 14362132566) (lf 103915996881045) (lf 103915996881045)) (lf 7969930299079227113608) (lf 141302345441489)) (node (node (lf 35736342749209) (lf 14630469637) (lf 35736342749209) (lf 35736342749209)) (lf 4228358203) (lf 62128917192783) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 136354744402100) (lf 1286277) (lf 1286277)) (node (lf 252227970163589156) (lf 1187964) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356260913) (lf 119311441666201)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 53332690001951)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167352037526) (lf 128657893703776) (lf 101167352037526) (lf 101167352037526)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 8265082710607389065360) (lf 1067481769849749676))) (node (node (node (lf 1695903) (lf 1040475) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 136349643374616) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728441) (lf 9150593986187708924056)) (node (node (lf 118209782210711) (lf 3293455) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (lf 927851487757353094) (lf 140202833862871)) (node (node (lf 6241624093) (lf 3211631) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 131957099724906) (lf 31339638497305) (lf 31339638497305)) (lf 13758980293) (lf 136905372803273)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 14564368533) (lf 110621361574202983892762670))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f661789bb0e6e323c4e98c3d10ba11f44d14c2f986e035c616899b0caa188c26e8737004a007c6178517136530be4e98c3d08fb0db44d3837d135e0d94616899b01ae012c0a2847d06b91cde4e98c3d01ae26544c786290e6e26dc320862f0c8a270c4dd89b3185e267c1ba8381070e269c4d189af189610fc21e808319331bf464bc4fb0c4930be61e8737136e19144d9862f137619044e1862913a60d94616899b01ae012c61747378c52274c61e8c2d13361cdc4dd86350c72270c4d98c95009631ea64ac365187a30b44cd80d7028a050c0ef80cf135e0df44d1473793a630f439b8c7b933e0e0461bc85d13451cde06b86290c4618842d889d306ca30f4616899b132a263c61b87370e02050404180cf13460df41b689af18a7269c5d2c43d174a0d8261bc0d70c52188c31085b113a60d9461e8c2d133626544c7801d1386192c4d984f9009605140a18189035a033c06281e50106268c00d847d048a0db41b089a693a7274c6154c2f828a1cdc31049d3985a266c012802113a618a42f989b70caa19a464789ba93a7009401089d30be631ea4e9cc3d185a266c06b8c37137618bc31a8639136e270c4d980cf185e274c64a81430282012c0ef8c52992b30b44cd83a3074e314e4d78c53133d30be45c8c2e986f30f406b885d136e190461b89c2992718bc6274c918da61c9a647c9b318b3272c012801f1839314e011801f061a099261ec9d719220d9461e8c53004a008443988550c5217cc4db4c3d81ae275c6488365187a26bc64789a306ce269c62c835c9923008c0108c8f0672268a647c85713ad3236117835e98a7276c42989c7004a008c6294c879002302a629cc530eb61eec4e94c538eee322261dc8fd1302250261cc5b90e9530b661689d701ae30e41b2838306ee0e244d189a7135e31c462589ab18a630ea61ccc39004a008c01083390be6268c63dc85d136d316e1d08c5a98870e84621496b931225aa628c02500423142480c97311bf01bc46f890098f3207c3954c2d81ae321c1b28c79134e31ec4d78c711859322e0b4869698c331c46304c899866271a643c857185531ae26e8626988f1b443954c39987218f43188c6a9873035c4dd8c4713ae19243268c38988f035c62389ba990b05a41ec4c838fae01aa635cc6b13ad31e61b58c78988f311c6174c818dc2227261cc9c3187226da63fc22f04c131f62208c4a98f70dec63cc857134531de3f4876e98eb139c3b94c738fd21dc2638c43506b931be22583d298db0bdc0414c6b90aa26da634c6f50c41311e3148855136e190c62389c298cf24d4488c989122131960dc845898c71c4404149139316244a630c8811355317e3dd875698bb0d7423f83d298b70c942494c5993b621ec43a89ab0896277a62bc70718ab158434b4c53887630b2628c6ab0bed313e01280210be5313621d8bba98970e341ae4c498ca2311e37f8620988b1c2c3134c43864a1252620c5630d2d30fe35d8690987b22dc6174c3b9102277a61cc651186f188437f86f5186b277c43f89be98670094011875898631c243134c2f93be21d44ed4c2d935621ec4ed492d930e24b2615cc27134530a603785930105309e0118c2580420ce2611c4cf0a8d3086277860f0b421dba60fc8fb12a7261c4a94c1d89ce145a372c6e509de183a60dc4dd0edd30663298622982f0f9c19a4c1586d20ce2609c4b70eb130463e087c300ad0b6e16d8294981b16cc6064c0f85521eaa606c2fb0105302e45988a69813158c154801a97c32f84603cb5f10ee2d92602c5830d29300e11c87709803113c226808297ff1ebc3aa4bfd81ce03945d94bf9815217c25f0cbe116c92fb6227871311612f865f68be1054e0aa41508a49140a271443a887916ce2d2c2b185610ab6006c041806b17f205a4227819307a52fee1e981b90d212fe65f68be1054e0aa45248a05138a21d443c8b671696158c5f5801b17ef05a43484bf588720f4a5f9c0df069d2fc611c834c97db2f7c5f68be1054e0a845248a05138a2d9443c8b4b02ce05845f58bd900d61a3c5f7c58f0f452fb65f6869717b92fb65f082a717ba29245028bdf17d71c3c386808297cf139c3b74bc7800e08345e34be1940a29245ed8b6717ce2f643d58be116ca21e45a5856101062fa622683d897cf2f6c5b38be1089e0f625f0ca49140a27145f0818517ba059c5f18bd917bd2f8e3d287ab05aa160c0354be1949228145ee816707a22f843d5856116ca020c43a8be297cb0bdc0fb4be3889a2d9a5f0c1b11492281417d808310162f7e5ed8b6697bb2d2c43c8b6497b721d45b24bd9901a202c0414bd780ae073c476898b12312f5647c8bd380ae235e46b88ec97a31f943b84bcf91a602cc468c8d1000d2f362b187a8979702ec5e4c007178f015c4688bc5931223aa5e0cbc111ed2f0e16483d0978326244af4bbf8ac22ef6386868e97770ff41e94bb989ee2ede2ae84a4976b0f343484bb3847a08fc5d8c00700de23544c588f8975f23e40374bad81ae2eae05480a6975312843d14ba78a8a150c2c285e2974b0924041808f0122288c5d1c39b02892e861be8ac2973f2e7c59d864b16212e7e31a863916292e765cd8ac306fa2a8a5cdc36d06e62a9a5cccb3d0c6a2d6a5cacb95172e2c9431a8b28972f19043178b3a972b2ccc5a2862b16c52e4e0b5800900d5) (q (ReplayFast.packedGroup 6 0x355a397c7311aba28d46a98a571a3a1b4434c8091011e033c1d181470e5e19a46a64d478122023c314863d1446033c1d181468e631b2c5208d47149218d43984d4794be347435d887914891cc66ae8a351a261a6439886cb1482354c52b86d100ea01c452487151a861c9c3448a391aca28b43658a411a3a1b4404a8091011e18443078cfd01ae137451186691a8e04fa6b2ca5f145221ec5188d65072e288c63783db0c22043419b4d658882024c048805b00b2124c6b2848a8e6328a46ae8a350d96290468986d10126024403a807100b601641b2836d18b228b439888a314921c5424586350d1235962088d6118b9357634c8a5f1aa6295c68e8d651aba22426b2c7bb1ac721645264d539a261b2c68e807500e2354c39888a311761c543448a5f00b6016442e841307a6355a6b0c0d70c21357e42a8a5a9aab112c4544d538d3234746898d55146a297c6a98d5d87da356e42e8a289ab308e463a4d5594be355421d8d5790f628c26aaca5f0126024424883db1aa70254049889110ee1eb46a8ca55100221326a7c80118c135365248d431471352e20a83db09153526048808f06ca0db41bb8a291446195406781468d971b2c6894d478c0614fa365c6ff00b2017438486ca9a8b1f943b74d438b8e192c3924d3d9a7a11aa6a0c4dd19e934fe69d88229a7b105469dc7e3115134e6048808f06ca0dcc1c48a2d144603dc32a81449a0f19346834d37876a033c1dc4d3584161d5a699c8150f4534c63d68754983f307c0374d2f81720ce2696c63f1a57171c3924d2984160cd22f5c5eb0eb1349e07b8397028934963248c7a9a430244047836507063482691ca570fd22942690ca231a3f03dc0a24d1d9a26017402c86cf0df21b3268dc1750e4d346611e87709a2f28c443d8a5e9a2b21d45314d1394c6344643a8a5e9a1f0fb4105833a9a1b082c3ac4d0b861a098a684c4dd0a7d341e0e587269a0b035c67f8a409a07216c5264d0197e628b267fc62f0c2133f606f861099f70c344114cf98c52025404888b50cda1d2c51c869919ef12dc2f74cf58fc61dba679c4dd0a8133c63f188a699df0e741af4ced83821caa675cbe714a133a62b3869699cf171c4104ce58b8e209a671c38d092933863f1877099bf1f8c3b88a5099bb12d43aa4cdb8956137c28b4cd981be335e20b834e99ab08e43b94cd38f6e12e43aa4cd18c26139c5284ccf93c6265404280ad016e2f22666c007125623564c588d4999707245eacbd500dd33263688726978b015c5e28928998f037c3094cc5857a0adc2364cc381be0d42660c42101ce0d3a65fc1c3084211aa62cc09301220df41b68c59146932f605a8336997702e42f94cb983961caa65bc3dd08cd32d63f18cb3845e1dc2658c37d195f0f7419a4cad83f21eb43ab4cab8c222902654c7af187923ae47580569947082c6094ca18e12290264fca5510ee297a64ec43b0921325661e8a3891a7129c2a048d191a62342647ca511913139c3074c7f857a2f2262ccc59145931ee05c85f098c321dc52a4c598882124a629c0b9066d30f625b875492b326244ac440d894215fc26c440b881a01942054c37872a0d6a61ac8a7115611146064c278b16134a612c58b09b1308e04880951482292432c874c974b016c02e80950fbe21424d9c6210a46189a4d7c443115f202445749a7900e174c427499f888222aa39bc3ab03be051223ec0d7136626bc61e847d133e1cdc1c089a306ea269c63e89df06ca31824e1c66f0e991cde616899b13961cdc61389a713460e444e149b3987a26cc65189a2936726cc61e847d133e0e1c4e589c388fa267c06b8023003e1cdc4d38c7f06bd26ce616899b187a0e444d3847d133e0e1c4e5873788fa267c011801f0472098223ec47d136630f439b89bb0c72316239bcc2d13361cdc314865519391cde61e8c2d01ae26544c787371386268c6118c2506fa0db44d789a70c4618842d88701174a020a612c9c31855308e4e18ca11345270e23e89b3187a21744db8645189d1cde4e180d70c4630f423e89b30c96137423e8c37136511f6616899b193e30944dd8c3d193630b44cd804b18f6268c011802108fa325419c447d9912035c63d89a3194230b44cd804b0286031461e8c2706da269c39b84c108fa150a39bc98f003a1cda23ecc7b134630f461289bb08fa32844e18635185a266c02580d7028a30d44d781bd191e30cc39589c70b72308a39bc737003530d66518c3c984b31ec4d18c2d1336012c61e80d7132a263c32f8c25028a188c31084fb035a020c61a89af194a314a61ac99501ae30b44cd865f009630940a28143031218840d6845d03ca31a437f8c34994f0be41454ca586da309a651c37d184d3286011802106ca0ce2612c365004631ec61289a298f730b44cd8c7b193f18a43348c9d989e26da63dcc3d18f626ec616899b074e012c06b8143019e326e64989b6991f1b444ca898f03a6077c4e186dd13be229c60688aa98f730b44cd80d700960e9c32f8143019e26dc61e8c7b138619046274c7b985a266c06b804b074e197c0a180c3028a075463d8c898efa322263dcc7b0a8a1cd43124c7b932a263c00e84fb09f2020c00d8c2f842a274e12282888e6f091c1af447d88fa26dc39b8c4e88fb274c61e8c7b185a266c23e8669136630bc4dd873718b130de012801f0a2d) (ReplayFast.packedGroup 6 0xce40fc828c9c5f22a445585b50e261bfc6008319091a124c20081e29c5b1e1432e88729c57172c5e0cbc100dd38a6595828503f21d5c713c7bb1669389603e82529c470bfc18c88230fc638865f68c631161387e15483d09c3b0ff442f4e1b87a637e42454e1985e20f425d3cb251b9a2e9c6e44e17864a2cc270ac8ed1242304410880b50671384e1ed8e1183f20cd25d3c77d13fa28f45d388a911561c4c37f871118020c6417c848d09260a2c200812703c52e9e3f98ac710b62aac3be80d713fa22dc45e88bb16662cd41b68351045e2e9c7068d810202383e0d783d29c1b0f6c2418e0c974f2cc44fe8a3d01ea197c0258ba7051622c417f87e317b2208c3d88b2e974f1c4430d8ba69c1b0cd4705c1f9050938262a184a70eb137365958dc9164a27f451e8dcd1c0f22a445587130e122f645938883165d37363f98ac7164a141c22e88bb16622cd43dd875703f238143f188230ee20bfc16e822f1b9a0a12702cb3517da3812700c75710461dc40fc8e009c0b27f451e887710f22cbc5938bd91c071c244584e0185fe37fe11782829bfb21e45934dfb89ba37726fcc1a70302078a6fbc04b03be19bc0a24df596662c943148b950c7a29bc02587369be72cbc43b8b349be321dc5974def894e37762dc853e8fe70e54638835b0fe62ccc51e89fd049237746e44ded8c5218dc31d8b29161e37ae4618de98f0a21ca6eec8b71bcd1fce1ca835b048e092463889fd147a26e443087f30c5237745928b950c7218f45878a6f01de012c6db81df0036051c04184f70ba21514136848b1bbf0ff420080d49bbb18a44fe8a3d137203dc07f80fd14de020c00d864d09fa2ca437e861c8fe7377c592839506b62cb41178ce1072a0d6c1178b2d18e203fc4fe8a3d0492020c6f48b3710c21dc44fe89b9072a0d6c1238c7101fa006c51e824901fe020c59687e90fe62cc459783250abe37743d187cd10bd37a63888de49bcf22a445585b5036e020a6efcddf166e0e541ad8b2d045e31c406b8de39bc6379667088b09bc71b443084ddf872a0d6c596822f1bbe31d45874ddf872a31c46ef87e3165a1fa4598832501ae1e0c6f18de11651378e46285dd109d378636e86109bbb0ff45dd848b07a206bc0c082a10106377403587cf0f45377e1ca8b2d19660d6a6eec5550abe01ac00d840102ba0f4a6edc3d907a206145f14dd986ca0db45558dd787fa122a641cb2d045e320c6398b3699072cb41178c8318ea2c92641c2f905ee22c437f8b290e122c9c3688d430d3e2cd23eec7d919051f6e3ed80690fb9375643a8b349ba727f451e889110f221ec43b8699164e2b84597869102ce2f626e8c30f1b9f01bc6cc89349b9b2be459a88bb16621f8c5878a3b13f63734546877d165a2cac3dd87570eaa1dbc41088230932165415b830f09e224d44a7c989129d373611c8b2c9b9722dc6e4cb351b8f21d459b4dc589ce18526e1c0df0c76184a6e0c6db0e5636fe2ca860e9b7b11fc238835a9b77171c3f287b1104136e631585ee9b6f10fc6dac0f306b936ce2c485de9b63105c1a64daf910e2d42285c50b0a121c926d6c755096e2c4a6d5cab7110a2a92636c03d18d936a6404844d1151369e18d8809109d369631f8cf69b43114c4554c01810630046d04da388a6368638988aa9b3f22145a04d9d942e020a6cdc88515d536664c488f69b2f12842b34d958da6183a6c9c8b1114e10ec467497d931225f26c8c06f01d223f44c0890e9b1f10544584291852207ba6c6c44b06c5362e25b85129b131efc3ab4d65845e1dca6a7c30d104d33e604a808f09ba139c6b24c618f9a3182611c6cb00b2017442a8a5f0d9e34544298a4d10aa28f404a8091116a33e43a64c0994be302452d86cb1a9e1c6c6118d7f916a34526a7cc0914b6016402e88550d9d30265208c091a2534e61b9834e9813297c69c8c0914ae1b2c45c8d4f114d34e652f8c0914ae353c69c4ce9802e02946744d398d96302452b8a5f00b2017436788b1114e105445d8a3510f634e4518844b0bf235a45164c099afe17e46044d7f947a302402c805d14be1b3c32b865b1472288c60486290d32333c5268c7b1a93216c5144ccf8f7630f2604cd6b0d961a6452f8d490c42187407b84dd144629446048a2910ba28f4324885b149a1eec3b987550eae224425c84b103da0af466785f09813188407b8a230c3a137407e8a5f1032016c4cc89e700ba21dc43d8a55146235fc6048d25147a21643f08cf50f4535fe6bf88591a4a28f26c2c7ad0fc61e926bfc05b00ba1f8467a87a49a9329445168d8501ae297c365861d10ea298c6a48c1b0fc635fc4584d498d960254048805900ba35241b986cf146a22f43a64d878756122a6c2c6cb0c41360e03889e70202360605283d29aff10541a74d2b8c6634aa690cd491a4228b26bec6331af7139c6bcc5c70a2535de32285ee9aeb18a467b4d7387ba0cda6b8c34f17fa0d3247dc8fb00dd35be27386129adb035c09e4d6b9aba29126b4cd470c41359e00b816919d1359629f8a389abf1ebc3ab4d5d90f2297a6a6c4c10f0d351e06b834e9a3b306c25247318f761d52365cd1d0d96357a397c1f90ead1b2e52f8d130d9601c44f38d5d146a1cc43978d47145a31f408180a51a99351e68e86cb1482357451a87311a8e1cbc5118d538da233f26a6c4411776))) (q (q (ReplayFast.packedGroup 6 0x23dc69fcb3111763722614c057097623bc4a5c987129523de59281c71b9214761b287f3158e0e84555845d04aa28ec4db88bd166a2ca43dd8e050fc6227c6e9882310420fd41f985c5099b015c476898b126e0c3c217c2df05ba0d3213ac2a707a1071e700832516620c7c17f87f3158e37b46ef8a6f0efa071c28e8a3d1372214c599842f04ea37d40de848f080201ac2668dd50ed62cdc3d68d3e885f141c12a8a3b13f626dc6ef8a6f0a3a37b40e38853166618f43f98ac710b62aac1b580df0efa0d44117828903f20cd41ed848f037a046c02488e1131223dc1a782e31c020c94598831905fe11744fe8a3d1c322cdc6f1842f03ae30a270cca6f10a62ccc31e860b115638e439986789c031fcc5638ded10b62aac6ef8a6f06d614743be81c7091a124c1ed81bd1c0237d44298b329beb18f470c4de787b60f426efc9b9038e377c594804b0fe62b1c6f6885b15561df428e860b13fa28f44298b331bea0db471b8319063e379c71e81d903a601ac04184cd0b9e150426e85b311522cdc36e860e9c7b123c6538e3b87b602a419b4e37891a384e709828c9c4b38945964df792c225264c589489bbf012c6ef8df69c4b224c51d89fb0fc622b436886110c1e039c3b68e35069937d602589b9172a377c6fa4ded965637b41928b3105fe071c59a87bb10ea34fc59b4dff8fc6208a6f6c7f3158e14747128a6f01be071c246849307b60ff40de8aab06d637b4599863d066a0d4470c81f91bfd37b63f98ac714de12341fe8aab06d6124c0de83db01be1e146f68e010082046a712c1c70fe62b1c28e860b1c4a0bfc1928319166238a46f38df71bea2cb45948a3b136e27ec71b8b3718e631dc27784ed17fa378a71bca3b136e27ec45488ab0fc61b4441287710ede16fc2768bfd0c21379e0e38e29009614744fe8a3d1372035c6f38b371bc6377e33781df028e377c2474e298f0a19cc4394e258096071c3f98ac70a3a11741de8a3b13f626e424683db07fa2aac7128b3306da0cd40fc828d05061e0c1178b2d16620d44639834d01ce38da712c7851c493736051818301a9331e0f9822a994f012c09e41c79b921fcc563851d194e331c6e68b2b0632120c6e58b330c1637d442d8aab06da0c94598848905fe11741de8a3b136e27ec44988bd166a2ca47148a6f0cf2037c1a8834f05c638e470c81c7038210c449f8943131625c447688ff182201bc4118599104d38e6449877d077a28ec4fd8b2d1c6220943b785b909ba1512718ce350eda069430a4e2995561df44fe804b027a02a419c81f90512094c713c1f507a13736663832516620c6417f8dcd1b9137660258673028937364fe8a3d166a1eec41187e311622fac6fe4cc78fe62b1c28e8cc70efa216c5558dd907b612146e64e0d8eda2cb2700ce11051937663f98ac7198e216c555877d194e14743058a3b136e28f44dc848b037a372c5998df506da3864146828b03f20884117833506720d440bd80df01ca29bc05f81d9120e01ac4c3856911de015c1f98b34998f1fcc563851d1656331c70083db07fa12145558dcd966a37345998dd9066a38340fc822f051a0d4402580df14dd38065958ca70fe62b1c28e860b091606f46e58b331bea38646e488bb166238045964cc7994e1fcc563851d0c16141c51d89b7147a26e43c28783165a2ccc6fa8b311c4e0f6c1fe8401090a0ffc5558b351bb201ac3dd8337066a15a43aa8891041a05f402b88f111de26044c38909129612ec00184ed198e02fa713c7f3158e14743c28b330c16329c6fa878316622cb424581bd1c3238047138b369c03122c0de88bd166a38045944e198082012c53780df06ee046a700c7bb0eae07e44fe8a3d050638043f188b10da21c9c34f8b271c322faa707c04b0a8d329e3f9851d0c1627f465384831b02383c0844ca78fe62b1c653885b15561df406b851d0c1627f46e58b3306da0d44117828b1c1a012c24581a9020d373645b8dc6994f329c24189fd0a3a182c3f98d81020a012c1928b311656373459b8e27165937367188b2c994f329c59b8dcd1659377e0508dde9c4b012c146828b10ae38926f6c9b91bda215c537804b051a0a2c712c1f104560b4416283d09b9b035c28e8dcd166223044628de29b9b2cac6e687f30a3a182c4fe87e9166a1eec712804b1c01329e59687f30a3a22dc30588bd172a2cac45d8b31166a1eec6e689fd194e012c712c105020e38a400a8e249b9b14743058783165a2cc46e684830502389c7188b369c4f1fa47138e009c631fcc4fe8d81166a04243dd81b71c02388e3f188b09b9b37546e68b369bc7182c5948b951bc137363c2878316622cb43f9851d0c1627f445e8b35172a1eec653804b020a041c6c081b707b6374c4584ca78eae07e406b8283045e378a28ec51d16592e9e11783508a3b2c944fe8a3d174e37343be851d194e372270dc7ad0ed5329e45488ab1c5e1c440258c010632329a28ece1b1b920c94598848906321df44fe8a3d1372388c59a87ad0f622cbc710889f17b2189c31081bb02c613e428e801b042e1daa70dc77d10b62aac3f98ac710a62ccc1b68e311b9229bc3be885316661fcc563885b15560db422e83bd147627ec51e8893117622f45988e1b1c1a08bc1a8834d01b638de3b88e358fd61fb4719c06f187610c2718c65f0096050c0a280a90912) (ReplayFast.packedGroup 6 0x1a46cc8d9000d38d63f48e349b8b18e46e24bfd80662ff25d9c035176530d601f8c34974b024c5d24e338fca2f9a62ec44b18b938a61d88e289bb30ec46ec4db7872e36da4d7c8bb135d31661b28c5881d700cc075431181160c420e6c0890399073e04481ce817f008405f430f81160c3a107c023041d0846011821081d300cc0744243806a090a120c035048113c601b84f089eb00dc27a44f3806e13ca25ec025097912ee01284ba8b9302342e44047803e011a022c01f0089173604685cc8b9702342e54049803e012205ec0210179331e1628cc69b6702546d94c27805a309a612c02d1849179604a85e48a0b00fc2824501807e1402281c03f0a0513fe01f84fe89af00b426b4051807201422f3c0950bcd177e04a85de8bc702542f145e1812a1782068c02901a1034e01480d281ab00a406a432981260ca2193c093064d0cb6049832c83c302440f041e78122079a026c039009907a604881e8809f00e402742db85660b6a0f1c09103c5303601f8c0c820300ec08041038076040a083c03b020d041601d810484a300f4128410980760422269c02d09a50cae049832a845b00ac11641e581220792127c03d049d094e01e8252849b00f412644d9805a136226ac02d09a9136e01684da845700ac11542278056089a114c02b0451089601582249bf302446fc4dcd805237326cbc57f1b2d1036016840c9c63196430e4e2f842a087c1564e258c7a33f2710c1cb06f6119a70cc1930d9e385e03484129c1b012c0a24e058ac21a3a6f6c5610f51377e2e7853e9b331d2c3a281df0cf5354e2b087a29a7716d42d3884e990721242d48850838f071c59a4c6380961512608c5610b6d071e0e3843b1b8d30061b58bf297b3012c0a34ba78f3e1a52492c181091d23b60d983d28fe71f3c3e8806a8a3b366403741c79baa2cdc28e81c7161e34ec3f98b29188e2f623f9c1c7161e2cdc49283ab07422aac3f98ac706ca147469d89fd147a09544768b31174e2f666418b24974f22ac6d48711180123b6537845d147626dc2e38821104a0aec217830f126e262c4768b3513f63042492c51d0fe62b1c6a98b33038e2c3c6ef8aab06da24945948c47164a18e45d382ff1c2e311c592845d18c6208c59a89fd147a1ec459788a917b2372e38288aa98c70ef47124ba793fa28f44dc848d09260f6c0ef833514de013c0fc80df174e0a0a623c6ff115524966a98b330a3a071c58789fd147a192c59a8c470f5a24945988325092606f46318b251bda22b442686d10b721caa631c325092638bc0e988ab1b52318a492c1c7161e147459a871b124a372c5924c47838e2c3c6a98b330c9614746238b3110ee2cbc6fac8011151311e2e38ce510420bfc3f18493115a06f46234ddf9aa62ccc28e81c7161e27f451e83fd1776123424781a705fe0c9418c81bd1662020c6ef8b290e0622aa6efc64b0b8e20943958d3f8fc61b44456451d8a3a34fa5f5c2e705ca0d3228ecdd50a3927ee05a83f5066d14766a98b33038e2c3c5f583ab14de193c3f98ac706ca11741de8a3b13f62cdc45e8b290b8e147459280df069e0d441718ddf0dbe1b6c7194ddf8e5618540e084e31c6514760e38b0f117a2ca42e38beb0756354c33f8b35166629bc3f98ac707422aac1b2845d04aa28ec4db851d1bbe3834412882105762cb46fa8d19047e38125f5cbeb166923ce02b897111e52fae6e381c7161e22f459a8b29124a2c945f58ded8fc6320e5f38b2c97d7354c59981c7161e27f451e88b10da2350c34f8b2717d60c646418dec924b1fcc5638d531666071c5878b290c96171c12a89fd147626dc51e8e0d11621f8c41088250f621eec3e187c105fe2cbc5958bd910b62cb45558d1906da38641ed8335066e0844492897111e6015c35881750e59386624581d30352385633f86209c1b1b443848d431c0f1a7c59347418e822142700c8490b12213a6f1c1ad0925372e6e98b2c9aa7372c59a8d53164a071c5878b2d1b8e374e2738cf51151354e59a8dc71b9627f451e8e0691f3035c1a848f78dea18720e3c25508ba1fcc5638507038e0d941d68b33075629bc1d08aab11ee37241de8a3b136e27ec4498d3b11f218f406f8351069e0b8c5968d190ede13bc2768d53033638ca61dcc3b00dd354e08d8117009202ac47188d591aa001a47cc9fd147a381c59248f79b92071c1b287f3158e0eb459983a115560eac53788f901be0d3c1a8863d11ee11741de88bb117a2cc459a8b291aa62cb406f834f06a20b8c31e82551a3233f44498a3b136e1b4436f88b10862374c49f898b1c0123e60e383ab14de1fcc56383a11556121c1b288f7164a378c12a8b2d11f23722702ce01061e262c49b4df586a21dd406b84dd0c4923e622e88bb117a2cc459a8b2913fa28ec4db89fb147a34643b8822f047e37d444f8dd30f861ec45978bd9032e38044c588f9126e01bc18785bf104938063e18e149ba728ec4db8dd29beb27f451e8e211bdb0bf41538df09bc737246efc7e31c09354e22e8a3b13f6224c45d8b311c622cb247bc1c706ca0eb459987f3158e0e8455583ab14de095447b863d01be0d441a782e31bbe372422e8a3b136e22ec45e8d5316622cd4594889f0f76374e41188211ba617141fa83f311af0c3c02b88d7126d377e06f87e31aa62cdc44d8e0d0c29354e6a988b091ef)) (q (ReplayFast.packedGroup 6 0x1f044104f61811620927afc08d1d113d763e38bd29eb7171c4124f5987ba3ab27abc4dd09493d563ac8b709e973d2c3474f538d5a3d4605d85f09d3f1c9c3928199039a171474f4d2b8c66171c69581790e55170e2e187b310413d3e11c8b5c9e9b010c28b4f4b83661a527a4c1cd11e224727a3c72b0ae61c9a7a2c24b06b53d0e0c180a301a13d0642c8b709e7f128c2d584fe997b0f9465e4f3d808a146279dc7c713ed3ce606481949e6f15d45ea4f358afa177a799c3e10396119a798c4b30a353cbe514800f002600444c64e078c6a2d220cfc6ab1c0d02760cf809d02a53cb62dd84e30a313cae0d0819b02353ca60d286db175d259e35b88dd12cd3c9e008898091eb00444f240e991ea03a2792c0990c213c8e2dd872a985b008400f8c2d02313c8607b81429e3f2ccc42c8b6e9d730cd475c8f1d83fa2f2278dc19b0e4d3c660e68dc09e2f19847634f158b3e183a785c51d1e162eba789c4b917a93c46320851d175e3b4c2f885ef097212c447580b111a93c3e25b85169e1b190428e8baf1da617c405b80ad1e1723ac25688d49e1322045c84f079da63b32782c51d175e23ec46c88eb1da612b2781c1f505553c0607288d09dff02ec05988eb11de234447282331dfb00c41304efb8d323be625385ee9def0f747104ef5961a105c56d4ef3810e022c1324ef185c20b9412f4eef8c82147447d8baf11d63b4c25688d91ddb02cc2f844ad895a17ba775c4b70eb53ba63f489cc9dcf12dc2fb4303904620841818e889dcb0a7c3d24ee387ba3b860e184669dbf02ec19b4edd8026003c01e4edb8086098a76cc7bd0b8a208276bc0bf120e23ea76ac5ad1b2d3b4e35686a917a53b461c08eb89d7f1aa475f4ecf81ee0502766c64318f53b2e3e5805712f53b2632a8ec781ee1882762c23704662ec2761c5b90e493b0628e89469d7f17043924ebd861a119275dc0f706b93ae61f18eb7840e0cd275ac30d10493ace5bf85c716353ac67588b290c5a2c52758c62b0c662c3a757c5bb17a93ab6186837908c93aae48180be9d5313242524ea7920e23ba752c08d01121caa522ca450026003c0088970800f12f4003894c82e7066404e817302a13a8e3dc89f69d43073474fc8dd12393a763548e9b897217ba74ccb270da62c9274bce97070e0df45424e9795160e045534e959d2a0dd41c08aa29d2b2a141b68a8694130f745044e93910221fc57246e79d263a545a586e716753a5636b86dd16713a4e5b38b490da62d62748c29b0f4d3a3e388871300253a362d385b10a893a2e1548dda9d1317142df8bd49d0f21dc5a04e8590ee264a532ca65150e0e2c5344a6586ee0dd45324e8395a61ed45674e81836605b273fc1ad03c539f617a82f903ed39ee15487f30f4939e63f987a29cef02042d687ab14060aaa73ac87b10ee2bb2739c5b10b5a1292738c03f0076188a737c1b7020d17962d385e49cdb16c42824e6b90f239a643b8b509cc7398c733cb850f6a2dca732c1b302d5398e3aa8b729cc31ed43aa4e5f8eaa261a724ce4916fe1ed45b64e5d95422df466a8ada9cb716d440a8e5980fa1c6272bc07b00ee1c6272ac82b106e1e8a729c87b1ca321d457a4e4f836e040a726c4cb0a7d331e71e8cc69c9706dc084404f811e013a724c7b10f762daa723c01505e20aac02d800e9c8b2b3c5098aa29c7b38f459d863d14e9284636586c11421390e07e835c9c8321e471fc87b15c938f631a864d14e138e64f3863513e138de4b8869f13cd331e5b18b450c6e29fa50fcab1155a18d455d4a1b80ce05aa50bc7a314061f824fec1f313f9284e1058c1694231a1c3618a0300d5283647581990a3928261bc8d28940b158c2524a038f460b243d54a0183960e1423649fd858a08924fcc41706de2fc24fbc2090ead27d63168c888037275400d49f1937a27e24f7c9b913ed27ae4d889f493d326a44f849dd93ba27ba4f3c9c513d527964ec89e8938327844f3499393a227924c7c9b5131d26364d2898c931726744c54989939a26224c3c9c9130d26064d0898092ef26b44bb4971938225c2041c999010525964cc896492b7265c4ad4039804e00e2017c991005d251600e894480a300ac663404f804e0142026c02700990126013804e8063021c0184045810e0112023c087009100c60188046808b00c4022404980620122041c9930105004e009808280230044041400f801e020a00dca13003527e6500801a93ef27f400d49f593ee006a4f8c9f1003527be50d801a93d7281400d49e9942e006a4f3ca1f00352796508801a931f27e400d498d93de006a4c5c9e900352626506801a930f282400d498193d6006a4bbc9f5003525c6501801a92cb279c00d495b93ca006a03cc079003501de03b801a807f00fc00d403d807a006a01cc039003500be017801a928b263c00d407b80f6006a01dc03b0035015e4a28056800f2514003493b928a24ea493c945124d23a64a288e880df25c403748f1930223c246ec98111b9236e4c088da92ab26044aa48e79302239a46cc98711b1248e4c38922920f261c48348e5930e2392498c98b12ed24a64c589649243262c4ad490b931624c2482c98b124123fe4c5890491fb262449448f59312242a444c98d111101be47f806e91e323f4037405791ea015a477c8ef00ad23764788056800f237400348db91b6) (ReplayFast.packedGroup 6 0x344ee800d0016002485889e51352372c4d881cb0e360d9c19789971322018402f801d07da27ec20983351c42331420a8417083e10844bb83d107a63cdc3578e3717a6059c5d790a11d093cde0e5864d132e264400e8d0711221cb42cb8f36a17b02e435586430be13c8e36d8f22a17721544f750b997e626f285bce8101060bd41ec50b58172045a859c3ed18a542c642a89b91b9626c4004800b001a27741f689a906ce314a857c7bb11213b9e3238ee6a15b02e480b50ab91821dfc43950a98f02409272fc7b51cbd429e1038bd29b97372c852c9e1214721d484b50a18b26425284fc4b50ae6144a84ec3ab1f3d426e01680270bba195c2a3509985f2094a84bc00d001600244ee43f987f241f646e893ca0f334944dc500197fa18427cfc029004e3e7a6e5c00d001600244ee907d0012002c00689dd20f2372c824870f0e1a020c800887713260a9c1ec854b8d1a1eaa24dc49b0a954006004800b001a400284ac2a7010541e66e59078a12711d43a4509189de1dba78dc6df1e35423e0738610a0ff0f443d283db0f5a224283ec43b1fe141e60058009001a22c421d9001a00e26b26e5c9a920f2111483f8dcb134a0034005800920fa279422289c5212238e484788ab0e1e06cc4b88bbb2001423e4d2845d132e0034005801d001222ec4ee801b10ba216c4dc908f139142464e289a5088a11744cb800d001600740048713115622ec4ee801b10ba216c4dc89c90c82423e35585ef09721eec3ab85f111220af40bd887b211b237449e83f6a0ff0034005800920f2111483f89f10e2627748459045001a002c004887b12ee42060b390810d2d422e43b89d0a1131c3c3475087801a018c3cd8566a10b059c348508382ce1a4c840c7a107b141fe4d4907f20f1372e45e8dcaa0ff0034005800920fa2794222907f133a4204455870f13ba0024006800b208942060e9860b088a224c006800b001222f444f89c51c722774840861101ae06ec43d897702ce4112840c1d306da065c22e800d0016002436986db12e2420406b81bb02ce3fc2840c99713223eb4840834ea0ff0034005800920fa27941b68445032e224c22e8997132218f406f8fad069e41fc45588bd138a277467e86db210323c44a0887b086141fe3688e24a0fb1114006800b001222dc45586d10e0a1c4c0db81ad138a26f483e898b10aa3fbc4dc507d8052009c1d7813ca0f7120c1415079a0f6203483c507b8106202c83cc9d1001a002c004887713b941de1fe83d0a0eb1954080507385de0ca2838c6d111613b8e20d8ee2a047035c07b9022a0df0e0c6294c818d3217c23f7c7ef190141b631785f0a0d711ac0bb8464a0d315c42b985eea0cf05fc233817902ea17c20bfc17f20cb05ec2f850638cbe1882830c23f1399417e1828beb1045417618c82fca0b71be445550598b8e1cb282bc249087a0d8282ad0351301414e35d9046a0a321e44ee504f882e26b2826c23d1399412e15387a4a0930024005800d208f2774822c87912e1044e0de80d70052009c3148113208704fc4ce504188460d3281cc00d0016002481c503f8a82263a81ec5ed067140ee19c87530bed40e6387888312e136166c28992a06f0d3481ac23913994096013802b204940ce2ee8546a06306e40d983d4a05f1c14041502d8da233fa815d00f13e140a606b9027837a04f2812c3250519408e67f89bca04320244038082a03f1a444b84feb9fd6278280ec9e1203721d44ee50199ca6277280bc20b06714056030802700560a2414682eb0655404e6868980a02308e412f500f8052009c790500d8d562712805c3ed1a51402645a8ff2a00f21ec4ee50058c6233f2801c7ad1a69400644389ac9fff051c0a181a903c93ff63158c7a9ff710ec45b88aa9ff31eec00d4ff79dda083410280bb1feb12e42588bc89fe721d44f04ff190f626b27f7c62b19f93fb60d786909fd722044d64fe9991226227f3c5ad0d293f96014802703a603cc09e4fe3836211527f0c4ff0c4d3f7e0f481e10e6606ac4554fdd835a07927edc7c707de22427ecc20d0ead3f5e3ea87d300d53f5603380650fbd3f4e2738dc29fa31dfc2a34bb189da13bc5d84fcf91062e127e6c69b1d993f2e0b086949f9321dc5c24fc7893e14127e2c5dd0e9d3f0e3188c7a9f830f6416384129f7f0f4c16383d89f7b0d3c7d684210a393eee22583d09f7321ec5f08ae69f6f2924008800f13cd3ed63488697032616040354bc7840a2f1a7d9c8bd188d3ec635585f09f5f06bc0804fad869e0b8c1a84fab89be184a7d4c0ab066d3e9e2558bc89f4b1df47d1c04b0a853e86008801300753e7e0ef81469f3b138c3074f9b870234a27ccc32310993e5e05988d89f2b18bc3074ecf872e3b3a7c9c37b18a53e4663b8b7a9f1f147c24f84d49f1b1d243a785a70bc13e2e1058d5e9f13207412f4f61811a3d827c3c091012a30243a54ef39de6082c52546cb9f0e024404a86cb0e9d349e0ef865b1a4d3e1e04880950e993e1601b80330c253e0e2e48f8180ae258a5e7c339179e23aa7bfc2e105ca098a1c2c385039611aa7bec65f1d8d3dee3df88229ef308cc3b84f77894215fc26a4f75877a394c7844f7391ca23ba7b8c725033a1cb27b7c5c50af220827b6c4df0c1d3dae0e4817d0e4d3da64428b849ecf24e418788249ecb0c243e188229ec7)))) (q (q (q (ReplayFast.packedGroup 6 0x26d4473841f206a373c00080e506a2184430986db09ce430c47d4dcf8c6a265c4c88dcf11c643045d74dcf8bd2265c4c888ff21a63c8c6e79058a1a7072423080bf066d416647f85e9001a002c0049059017e429e8538336a0b3014c1f5833708da05f482c8310a06b0cbc6e58255076a0024006800b1d7e25dc473841509be38dc4ce806100be00a4013903501ae04f4868c1e512ab069c4aa50359352372c4d88367206a0d42865c3db07a5239e4d484df138a0034005800913ca372c4d883671c6e2674197805f0052009c1a780d72192239c12a83b5027a42c60de81e50356069c85850c987d6072423348e79b9626c42f4800d0016002485380eb137a26a46e589b106ce137c4e28635069e03942718e37132e264419b8465085e02fc48189090a3a239c860c0451e593afe006800b0012401a075cdcb136226a407589ad082e0f7465b81bd219503ae4d4800d0016002471b899d218219846e589b109be271475f80f5219a26e403e832f00c2017c86481b10366069c0b389710d3603ac21189e1115622c4209806100160f4415690cf9002233a075ce37133a43043308dcb09be3afc07a90cd137218a44d489b106ce2714776832f0052009c09e83b504aa3b7c32f89b5032e182c1a780eb069943266e589b113520d9c71b899d09be3afc07a90cd1372003400580092182198431489c51dbe197c4da81970c160cbc0148027219e10540dc844f03560d3c1a689e1027a0ed443f825512e21a4434c8eed01d743241f480eaa19f0cbc6e5806100be2552858cdcb136226a41b3800d001600242338cb707b642c2860cdcb1c6e267426f8ebf01ea017c01380292181433602f8029004e1954860c13f1fba188275fd0a50012003400590c10e12411a4aac41307a5243e15383d8921b3dcc022451591de13d6491821081d7265c4c8801d01d624344878ed317a6239c4aa85c11d7e12cc256804511aa145411e859d09e9432e30584df138a38dc4ce89a91b9626c41b389970052009c00e834f01ae04fc32a89b9066a0cdc233846521920adc04c81c31da6243407550c989be27146e589b113520d9c23381c308ca182c71b899d065e00a401380d7022604fc09e86610cbe19541da89b51372095477680eb121a0cd41a68905056e07b467b8210a183372c26f805f03ca182c4e28e37133a26a44d88367065e265c030800d0016007400489dd08260fb486090c90c52197c32a89b513721aac7768891066a3b7c1a78467057e070c2f780eb09662f4c48650c99b9626c471b899d13520d9c01480271a8e04fa863c367069d137e030805f065e372c20990a313c20024006800b09be27c437f8e37133a432486390c19b9626c44d48061001a002c0048415082e25dc1e890c11161432632d8029004e075407a813ea18f0024006800b09be27c46e589b113ba38dc4ce865b13520d9c43c89711a8e31a2862c2f10f49430e4968242a16f0a9c3d550a185f61162830cdcb136226a402f800d0016002420a8417115622a44bb87030e0a1be485b4e8180be003400580090e061c1437c8e81010625c44418887132625dc5f4c2a717d1137e26f90a313c222d4006800b0012277443d887710f225dc4c989710df2229c455880b101a113c041504f9b9626c44d4805f001a002c0048415082e25dc45583d31e3b1be474044df9352372c4d8836709c6137c660c41f20c20d32271c3671981137e6e589b113520d9c85089b9001a002c00489e50c5e38dc4ce904f0cde3b7c4da89971322137c4718baf09c6183c309859701ca144c28c84b30952011478e90a706693c764cb8991003a081e1038f1c89bf372c4d889a906ce42844dc800d001600244f2862f1c6e2674827866f1dbe26d44cb8991003a137c47088e50a3a138c30786130b2e039428984b3095223bc46a83e904020cd276fc3eb1dbd137e006800b0012137c853c3ed13b93cc645c88a689bf18bc19b83350166265c4c8801d09be23540fe8201008a3cc226fc997003a12a426f85ef0a26145c2b990a700893e763758f9c9e632f4c8348f30996f0d9c20b8cb6a1830bd4041880b055942fe4d4860b1b9626c41b3800d0016002406b8109035e0d3c0da841721630f4c4bb504f801a002c00489a90c1638dc4ce8dcb13620d9c197806100be00a401389dd08260fb4858813f01ae04240d7834f036a0f4c82750b19c6e26746e589b113520d9c030805f001a002c00481bd03aa119c20a8417084625dc4f083d307a205b437c88b111560bd439e82ad1c0a020a819c02d004e1e0c81950a19c6e2674006800b0012199c4ee8f37213f1aec8224f37805a00a43044e379352372c4d88367001a002c00490b113ca38dc4e28f370d32277485989ef20f226f431e89a91c6e271479b8699001200340058dcb13620d9c4ee90b313de41e44de80df07da3ea419a89fb069e3eb41a8842103da1a6483c89bd132e26440168029003a182442c8663139226d41068fab11aa23645d788ef09c6427a83cc02d005219443044f0f8dea31a4313865709ba3c3c4da4f378012002c00690b113ca41e471b89c5001a002c00489a91b9626c41b38997132200b4014801d1e6e25c435d89dd0c120fb431486630ca221644da89bd1392037c4488fdb066a3ea44fd83511f561f14828c1ed17913cde006800b0012414271bc0090016) (ReplayFast.packedGroup 6 0x12dc28d85170e4616542e64d75801a002c0048d751d1227ba753c9a9046211841a64e8981d621744d24d759aea044a26fc009001600344ee888d09bd33ce0e58d07199b1cb42cb85ca89bf372c4d880090016003407589a513ba0fbc1f8885d137226a40898629046211844cb8991003a137c2f885ef069e0d3425884b9013223bc82688d889bf0024005800d01d626941ed89dd10ba26e435589c509be30f44da44df81d62694014802b0012002c006834712aa27544d484df022618a46e5802d004e195c33785dd137a262c1dc80df0f0633cc309495588c226a4006800b0012044c1188955138a33344c786570cde3a22666c0eb134a3a04006800b001226a40898955138a11841188ccd13de199c3288e89a172262a666c00900160034664cccf13b92556006800b001227746e589b11352044c3148461046203ac4d289971322007442e885b1372272435587bb215e3f6c1f887570eaa17c41a7834d096212e404c905088c30034005800901d626946e589b11352265c4c8801d083e10844ee8cc907e20fbc22f885b1392118400d87bb12aa209c74489c488c303ac4d28cc907b621744dc8009001a002c4d48dcb1362105c4bb842313c210541e88461022618a44ee8061199a271435587270da222c440488010559333666483db1b9626c44d4842313c222e48274cc9801a002c00489dd1d0a33244ea8dcb136226a421189e1082a03ac4d28801115222c445c8ccd1d03216c4e44ccd8012003400580eb134a333471bc85d13dd33364e28dcb136226a421189e119922754400800d0016002420b897713ba1054355889110e221e43d683d312e21a343d14cc9801a002c0048dcb136226a407589a5082e25dc4ee842313c2105442e885b1372272474288e791ce40348574cc190162034841808290e30f6c006800b00122244857887710f21eb44ea899312e22004458870f0e1a020c5f482a70d1a1e9a089c871138a0024006800b1352372c4d881130846278420a80eb134a215c42e885b13ba27944dc89c90d5619046608cc9116220047424cc9801a002c00480eb134a215c4f28871138a21744dc89dd0d56372c4d889a90226108c4f0805f0052009c3688fdd1a0e267443c813f12e21c2472549d1915222ac400902120722742660c009001600344ee89c5082a26c400d88cf215e22ac2308cc890e3372c4d889a90226108c4f08009001a002c20b8977082a03ac4d288711172277400d885d10b626e44e487bb12aa21dc473899292ab0024006800b1352372c4d8841712ee108c4f0841500be0f6c22f83d310461f8c78e88b091cf003400580091d0242bc45886990d4a202c4068971210a020a438c1131352372c4d8842320c22782089c231022517d6381902e846303ac4d28dcb136226a41b9885713b104564cb8991003a1dcc3b8859f175e2f4c25c87550af617bc08a85f48227044c26f89d8822726a41a780d701d626946e589b100be00a4013800d0016002442e885b13ba26e44e48113138a1aac3208fdb046227c431086d11fba341c821423181d6372c4d889a9132e007406f80e520ce36e42f884b91d4e02f2089c0eb134a216c4e4885d13720024005800d13ba26a41a780d7069a372c4d88997132200a400e802b0226119c23583db07e20fbc1a3887912e231a44de80df01ca26741d389810462095c7fa87588227035c0148027001a002c00481bd022604fc4c580df021a27c42748c6912e113a635285f089bf03ac42b89a481d703ac4d48dcb136213a44f0842311cd03ae31480eb137a137c4e284e913c21b746e589b11352108c1b3800d001600244c4889d069a1db430744e99b960cbc26f8009001a002c75f897709d225540148e37133a009c660813d027e19cc1d88981136a21c431489a9136203ac4de8367199a105481b4ccd801a002c00488ab0da23fa24aac06100be07940d5895489d30024006800b1d7e25dc26f8e37133a372c197806100be00a401384e911ce105466090d1027d33066e580eb137a0cbc030805f082642fa473c9a909be38dc4ce8dcb13620d9c02f8029004e0d3c06b90b1027d13a64d480eb137a137c4e2800d001600244f28dcb13620d9c71b899d065e239c4dc84e904aa0ed46608ccd083e08d41a64ccd9b9626c44d4836701d626f426f89c50c6a24c476f84e3132e264400e8baf1dde3b4c5e9823120d20d4481a8724998318d401480270db637048148cfe92630fa475b44e99352372c4d883671982372c4d889a906ce03ac4de84df138a0034005800913ca239c4dc8edf09c624c41a7834d01ca41648268635132e264400e8eef0db6183c5d884e9199a090a82cc3e9066a3c8e15b8464926303ac26f88e70cea141c6e589b113520d9c4de89c5001a002c00489e50c6a26e42718ebf132e264400e84151e4603941a590350c1e26245d884ef175e24c482c88a90fc6346282cc9c5001a002c00489e50c6a26c44ee88cf07da1aac43b8819066a22442f78205040215e43e450358c1a1dcc4e64f239b9626c44d4836701d626f426f89c50c6a3b7c2718997132200741a886110c261b4c79486db122623ec0aa89531b9e3c8c2f78499176613ca791c997003a1c7c76983e9198a0cd26e7c0b3013d239e4d48dcb136203ac4de84df138a0034005800913ca18d41b384e31c6e26744cb89910cd2)) (q (ReplayFast.packedGroup 6 0xd7406b80f7201917360058009001a0d942e689d910ae263407590a313c22e4c4f58441116e0d747f2898b06fe268480f81b711553f960758365001600340048b9313d611041ad88b71fca407c813c8a900163fa280fc0eb06ca002c0068009172627ac220835b116e092445588a90b6a020a5c9c00b001200341b28857131a044c4e4837906f626844ce8b93199221cc7148671136a27744e284b71fd71aac2f74f1d8ac2200c3d14cc991663c725e2c02700560a2411780eb001a002c004801b202a31cc5e24b9382262724006800900161e043c2801b11d333244da45cd822627241b280eb00c2017c014800d0016002401585cd138a23a44d8837d134a0d1c4ee840f0d5621d44f0844b10e123a62e689c511d226741b280eb17263fac0758fe5001a002c00489dd1b0b21dc43c887b10ea264c4b8897713c20f444cc90949a4f0d740754b93801a002c00489dd17260f6c08989c901d6018402f86ab0822224421a88750f7627844ea88bb13a12e4e006800b0012349a474c36500520034005800900560e241c18e8113d5173643085e906ca044c4e480eb00c200a4013800d00160024015901f13aa26242e689eb1726262c1c58383134226941929025068e0a0c3c189dd07fa08bc12489b510ee0aac3b88d851879173608989c913aa1c6c1b28029001a002c004802b06fa0e1c1c489a5134226741a389dd07b6409c3c189b5187a12dc3e2903f0ede144c28b85990b9a01144748962a07f03ac006800b0012137427389f101ee196c311502781d600b4013800d00160024015828d05120bfc18d822f0ee61374234835d01ee03cc4de808309ce175481f446981d600a4013841506b2409c234501f939a044c4e4836501d6018402f8029001a002c004802b203e26c41be89a5068e27741ed840f10ee21d44c989e10896239a80fc8610bd20d94014800d001600240158b9313160e0c740c9a5068e349e4ee83fd1fe12e4e07580271a4e3e7c3378e8082270034005800910a6279442c89b901d6009c08986490c8218bc4ce89c513e2349c5c989b082270034005800913ba044c7f94cc18d1e13a62da87a28227002c006800913ba2e4c4f58113208621644dc885b131a03ac274887710f6264c4bb8cc1203e020c6db8c7b1315407e004800d0016277443b8993208626648224cc1901a0bc483f4b938226410c006800b0012277442d806100be117420990a313c221dc43d899312ee21e41e983d112e2059c17880831333202c38688b089d3044c821885913720024005800d13ba03ac016802b0d321aac35289c512e21be445889990d221a3c17c85af035e421c1ae876b04e20932089c009001600344ee8ff3208603ac1ad836506c60034005800910a627944ee88591372216c4c6811301ee262c05c864909d225c438488ab203e22f485989b09333410c458899900c2017c00680630d221a3c5c985af1982159a80fd04311620034005800913ba216402f80630d9e21ec4bb88771982264a089c00d0016002442989e50226006c82180eb06b626241b180d710b226e40168027137a18bc309861109ba139c368898f11621f8c80f8103072e04c41cd89b10a7e26042dc8eb4a03f0034005800910a6279442c89b90c5e277442d898d01d603cc0d7898b017231ec2748699203d410e20a800d0016002442989e513ba044c00d885b131a410c82a89b106fa0fb48588ebd130142c6030908b01d6009c015901506aa0a1a845c2ed0655410e20a800d00160024075904313d63fae22084351fd5410e006800b0012214c4f289dd0226006c42c89b910b626341be83ed08ca119c18681bd13421df44c489b5208627c484590b31315422e0758029004e03dc8455043801a002c004885313ca21644dc86450226006c4ee885b131a0fb41be8465061a268423381bd01d600a401384e70c26035c821899d21170e6c09e504390b226e4006800b0012214c4f2885b131a0df485989dc8227410c4de800d0016002442989e510b226e43178989005600b4089876b0ef226d464486d113ba03ac43a887b13c225dc841c44b20c322c441588aaa0ab0034005800913ba03ac22084351ca541461cb904f81ee31c2826c0f70cb631a2821c009001600344ee80eb10f221dc43d887512e2264c4bb89e10e12200481cc44b1161044e004800b001a044a81bc45108a6020a81ac363072e040a817c2f7049940a60e590b4a01b35bc4de4fe985f2093278ec8b720293bae075844b1fe13afe11783629d6f09341b14d75917635d2753cd6505053a261ae8c7108823faa740c9b50052009c4de867b0cea139c0ef8d6d9ada184a6e5ccb3050535d622088a8978b11044f049a98c5200340058009137a38e431e909d13392556495824084630b8c11844df83da0cd2230cbc5048108c616e846482271f3411840eb81d626940898e808463422c4ee4113801a00240058113131e08c46e589b108c226a426f846505fe25544ea8ea7045e4154013802b0f060a1a089c1131d1233746ba4e8989be044c1188dcb1362118423282b70ead35d61188dcb1362118426f846502263a9c16e846712aa265c00e8d7502f22f4c49b8e89062226e412b8eea822708c423089a9069a265c6ba857b003a08c46e589b108c2044c31484df08ca0aec233817917a6258449b895505ba3a2418889b904b6) (ReplayFast.packedGroup 6 0x3a22473c38508d226f401590a313c20034005800913ca26d447386d11b8a2732473c0eb0882044c39fc8ab11761e1a234c9b5070a11a4006800b001203ac80689dd10f621d44bb89e1086a14364548fe906b511a608989c9001a002c00490a9003621544ee8ccf137100ae4da838501d6009c006800b001200ac23489a105120924812822f1312006c6398773178a2784273877106ba27c43f180ff01061c444584469870a00a4006800b001200ac74085cd070a11a408989c904160024006800b136a03ac4c4905506b608bc3b9850d04c1145e32a900e88d3044c68689c8870b044c4e4800d001600246b689b908d2006c47489b1001a002c004851708d240544c088e713c20e144de8ff3001a002c004801b061a044c4e4802d004e018c2a085430b72209c75a87ad0f5e1f8c4c989d1191a178c39f88a893a303ac030800b0102169c2d188b10f4e112c1554385801a002c004801b061a00b4013806313a215042a185b90cae197c75a89c50bc6262c3f183850b4e363a4e8c0eb001a002c00484dd09f632344c48d6506b5239e4d8800d0016002428b8469003640544c088e7005a009c2a085b91dd23ad2473c4dd18ee2732438c5b90a8111a643889ad1362002c004800d172626341ee8113139235b44dc85cd01d611a44c788e71bba0d741ad8a09066e268405c824913a226726eec9ad1362002c004800d172626341ee85171dd6279408989c90b9a009c01584151f36268414682ff08c9323681b80ea9727018402f80290056103c1a348e78a2e00340058009005a009c2e9854109ba13ec4de8c8d131121c628b802d0052009c006800b001200ac4388347131a37744f88469131e426c4e288e71726174c27d854091cf35b44dc89b10b9a03ac473835c972703ac2248447010511a628b800d001600246b689b91362044c4e48027005612dc7f889a105120a344c482ff182617cc05c8333133a11a45c94ddd801600240068ddd136a26242738c8c9bbb35b477585171bba3fce26e8c8d13993776006800b0012279430589b901d600b401480270a82150c2ee85d30cf237744e2813d01ae03cc8118de101061b444f08809088e22c2646c0eb0c261dcc06b8c8c91cf03ac006800b0012035c07b9029131521c6006800b001227747f98009001600344ee8113139235b44dc80eb0896239c4e286ab10e12746079808291cf22e42fa4517801a002c004802b0052145c4d2834707b6044c4e489dd10ee264c02f8061081e35b44dc80eb20fe263c43c887512e22784225835b11ce27543c1880113a209344588e550d1a2fa283fc113139212dc61e8d27911617ba28bc5cd001a002c0048113139235b44dc89b11322007469389d520fe26843c189b5131212dc3aa8c13057e08142f980b3017202ec28b85750af612b428d88d111c2011228bc997132200745e988eb11c6234402284e10a2d41fe08989c9001a002c004820b1fe226243ac84b91dff12c408989c90416265c4c8801d067224c405c8efe9fe3044c65189c89a4f3bac08988190f1220642e6800d0016002477589e51ada26e408980eb13121e1c7f88d2706b6407e0758009045e09243b88c730fc6278445886d1036e408c04187111c9d3fc60068009001620644c489b101d601840148027005610548458283045e0d6463989e1089626b41ee8c5308ce26740de8ca69dd70034005800913ba3bac4e28ff3116a3fc42fac0eb089622a41ad88ab05f217d2775c00b0012003408989c91ada26e438d901f133a3f947758673137a26d425b89dd208b1aac6dc501f801600240068857131a35b44dc90bd13b93ffe72788aa9dd7017c01480271ffd35b60058009001a407c6b6905320f135b60068009001635b44ee90451dd63fca822c00d00160024075887513c20d741ad8e4f045e22c43f187711311407e0068009001635b44c5885d131a26c44e281cb203e27742e680eb07da119c20a835ca03f27140068009001635b44c5885d131a26c480f841513ba410e1f68e20a07f112c4bb501f81d60024006800b10ba35b480e89f101fe27746c2c00b00120034030805f0826361280ec00b00120034030805f0c16040c0da81af13ba104c1e98ff09adb35b44e64ea78da618426eec0eb00be04ac0f281ab06b935b60058009001a017c01480271ada051c0a18f370352414c0f24d6d8052009c33386690caa26d44de84e70ee608bc6b680eb00be04ac0f281ab06c11736006800b001217344f7885513ca21744c68ddd06fa26c26eec00d001600242e689ef10aa27941b2885d131a0e0c4ce83811342009c01589891d4e407c141822f0ee637743348655136a139c4de4ddd801a002c00485cd13de21544f2898906ca21744c683811342009c0158383133a3a9c80f8283045e1dcc26e901d138a03ac0168029028e403c79b81bd137a1a64273872d1bba263a80fc029004e0c94244901f028d3a9e006800b001217344f7885513ca0d9442e898d070626741c089a1004e00ac81f86690caa407c4da89bd064a139c753503f8012003400585cd13de21544f2836510ba26341c089a10706267480e89c501d600a40138147201e3cdc0de89bd0d321c9c36886dd133e278280fc113004e00ac3348655136a1e1c4de84e71aca0a2280ec66721394036006800b001222dc80e4fe581d619848074b9381d6))) (q (q (ReplayFast.packedGroup 6 0x26a2089c7350a7d018e08989c9001a002c004825913ca00740318649133a03ac314862f13e2403c1cd8981041617ac1ab425980c6007431480eb001a002c0048385138a09644d0839d04c2263c8198785202a4034439438581d6003400580090c8618ac4ce89f1073e3f9212cc00d0016002412c89dd201221d44f0887b0bea25da130c62901d6003400580090c8e18b4815899c84b3018c075800d001600241cf8399131609644d84063803a18a4006800b001227bc79b89dd213e03ac006800b0012271442a89e51c7219344ce851701ee0e5c866401d803a2732030c5990b91017e1f98334805706bc081401d8012003400580eb0056017c1c7898d00c626c41cd898b003a26e42e690b3212d00b62738d94803b0024006800b208e00744e2800d00160024075802b00be0e3c4c6839b1316018c4d889dd07da388420a806104c226f480e800d0012002c01580eb00be0e6c4c580631362072c016802706c608bc13887730ee213743f185410b721cac36886dd11622782130c9b100160024006898d138a27741f68e21082a03ac6c2865301fe1c2c310406180c626c40058009001a03ac015805f071e263400e89c50736262c4ee83ed1c4210540308d8500fe03fc087c70b1fc101864da80631362002c004800d01d600ac02f838f131a00744e2839b131627741f68e21082a26f480e84e71d7e1dca00ec00d00160024075802b00be0e3c4c6839b1316095403189b10b9a0d244cb8991003a018483c8f37137a198c4da84e70ee61dbc17289dd07da3ea426f8241125624bc46a8fab184232240d1806e80c30034005800920a5017e02f89bd001a002c004898100c626c408989c9005a009c03089c504c217a41c2810f131619e40e589ad131e14343078dfb0e55143600680090016044c4e4898100be26f41308385021e262c4d6898f0bd2018433c89c5005a009c36886dd0da627842b784dd0a7e150c3c48841105a229a1c2c261001a002c0048981005617340758393073e26341c2898a84c30034005800913de2154004800d001627bc4c08063136200ac2e68113139203ac4ee82610722402c4c6430187da0cd2130c8e70055097661d843280c30034005800900c2411a12cc0b911d1045606e86e90c21043e08989c9001a002c004898100c626c401585cd021e03aa030c1131392003400580091302018c4d8802b0b9a03ac33289b900c2043e1c8898d1a6a082c39f406180be26f408989c90d021c6c006800b0012260403189b10b9a262c610856f04b21dc408a80dd060201840ff826104be043c12e85f10d6a2772180c7e30ff61fb44f089d504b71be47984115822627242e6806313620034005800913021c6c340898b04b20c1c02f89bd0ee21f8c2b78c210c221b4412d8301038a04543fd87ed13c23cc44ea4307860e082412f430180be26f408989c9001a002c004898100c626c42e689971322007408b811b016e02b412e846b04be0b9c0ff8bb084bb044c4e4899713220074183830104ba3c4c3ac425b8da203ac006800b001206fc37681a513c2119c458850d207d09662b7805f137a003400580091302308403189b10b9a08dc11980610c2209640df81a50236096c2354259846e08cc03081131392265c4c8801d175e2ec449480ad0be217cc4e88117097209640e286b91eba1d5a030c99713220074030456f80be26f408989c9001a002c00489811842265c4c8801d0c261dcc3b780dd01b208dc7628baf0962127449087550ade1e542a749d1822627242f984b1132e264400e8119023a037406c81c51d8a09841318209060204524d6c4e7096e3d32474c1131392082c006800b001227741f6833a8ccb1aec79b86650cce239e42e83ba80bf017c852473f8eb23fc42bc8efe870b02e41abc113202e272202fd04900be03ac006800b001226042258709070a22c43f190210036018c4d8811313920034005800913ba1eec67d405f935a22044f085cd00c626c44d6850d001a002c004802b01d6260482488e7134a0e444c58113139221744dc805f0e121cfc47489c50cae26d40218f0f06ae03fc455816b0e721a42474c00d001600244c081cb1402119c186841513aa0e1481088b091cf26b408989c900c628244d8473f81d61c2430e862109ba0d5c711876e8a1b0034005800907c22772031c113139200ac075800d001600241c68395131a260469a806321490e16075800b00fa03fc75b408381fe0d8a031c0eb0882044c4e4800d001600244ee87bb0f6a27544c988bb1be9018606e80d9176100ae1c280eb0056428c4f0844106b601840419027045e00b4013800d0016018c00488bb117a26241268773010213742f1854081070e1485189e100c2020c089850d11761e22286c38501d6428c4f08441001601842864083801603ac220835b116e093417c88a880c303ac1c290a313c211041ae802b001201844ec8785199238a47168ffe80c30034004800b070a03ac85189e108822624015808300360d6c117835d0ee61374030877081071e0c81240618fc6044c075824900c200b4013800d0016018c0048819203e1f943f089ef132622c40db808313a21c4429f86691c9d11a612682f9218900ae0158469070a239c0058009001a044c07589dd10f625dc21a887910ea25c44f087090e7d145e28b80ea91cf0e1407588e701ae) (ReplayFast.packedGroup 6 0x29426bfc9e3010a26544e6c305139931863e1830b104519ee6308f0f14be19ec7c188b914ae02446bf8699012a3e7c3a3866f14721a94449871b09ce322430981a30ede278c0428d010fda35726bfcf3d1afe29427c1ca410cb63a2279ec5ef1e1f318445a8a5b0c5218bc7444d7f98c222d452d867b094e35fc67c8e89812a02445208c090dfe1d1a67cc091011e18bc67c85f10c2602a406b813e9aff19ec4f18091011e02144ca86290cb619bc5208a3909ce12a430786130be2035c0d18099015204f461087731d8a2ecc512839b1459318633d810b14be278c04289950d963c3c31486710cde296c51c8e8918c2295c6bb84a90be229442738c890c261b440d180991f0e28b46bf87e30eea346411c8bb311a216f44708f3c9aff1b444534c6194a219ec365866f1472297c6bf8c609d13297c04a80910d323e7c3a54c618126025442687ad187a31845264d7f8cf61b2c3378a391e1e308e2738cf48cf719ec04a80911f061b443a58c2314be19ec6888a631f061b446b58f87145a35fc51186310d021c6c52d83771d113e0e6888a630cf635fc511863114be33f45168f831f0f22ac2258d569f0734445318fd714bd3c561b8901e9abb237c4b986ee9a03168478a467b80e201cc03a8a5f1aba1a9452286b30d6a1a646bf8a230c62182c2f4871b012a0244042899510ea21ec4458a63146222e437c88bd116a295c3a38a3514b619ec1c485071a0222c43f18a511842208c410830b1f053a264f180851d1135766bf8a230c62297c38d89e3010a01cc03880751aba291443a887b14c628c445c86f9117a22d451a8a5b071242cc51485ef094e34047c38a2d1d13037c67e8fad17e60e140d2890192023a227c3c095011e22c43f18a510ee21dbc11784dd09ce0d6c51c838f0a823c4e42d87889a0310542258d009aff297c5208f8714b635fc7894f87a04629347c38c091482297c04a809100e601c403a887910ea291453186f511721d1c52b86570f763252811ca2314be01cc038807520463e1c43a8a63117a28d442d90b31e5d3e1e6048a4114be0254048807300e201d43a586f51f0d409e1f6906ea04b28d445e8d14a047288c1c18d488b2f165c2d08820a0431eb461e501f88462fca80ec5630d1d4056023811ca01f0c342364eeb8dea3baa806c20b1e5d402604b89649fff0aec2324ff786c609c41ae4ff382d20f5a7f8c3e7066d3fa63dd8a569fcf0fd419a4fe587da0cda7ebc07300e201d437c8f869f6b05d47c0cf810b953e864b085ca9f3f01cc03880750d561a9452486f914893e1e43c8a449ebb19042f74ef18da21b4c7784f4d8f6a30f279bc1690d29354604a80930f5a1ed46a84f219002295264ec09301223272789c6590d953c3e52086ff1f0d3bfe249843b08211fc621687f111393bf60a3814501420422778c68f14893bae43f8a449dd315147e385469baf024c0488dd69dbb1f4c26387a30b66129275bc4351d6e060c5dd4eb790b6019421a838d068e0d6c1e883d303ea0604113826709153a2e192884883ff0d4407280df069a06843b884e717d62ec428e81ff11c23bf2744c8990ddd3a063228cf68f9321dc35585ef1dda02ec3e48890801b00341af4e7b85521ea273cc403080a01aa738c8df13092f963cd82d317ca267272bc44d101a22c271bc40102c2065233bc677009a150231dc63b191137ee38581650d2137ae43a8ada9bbb163c0c9806a9bb706040b64d8f8bba198c3a24cdd8f8a33726c2c445115535b622188a8927324e41874d65945a0044007801313d133265858af31b622b62646c5590f5130ee2ee88c50e9d1d6e01280230eb525ee1be83ed0a2e3bb443b83351a4e3b7c3e4c2bf0a1a15e402b897b0f912f8e7f38690978f18ac5084bc594460044009800f13152e4e1b3834c8adf1714354856e94230724356872693c3063c06849d98fca2ada4eaca85156a2a8c55389f9154927465f88b3e939b0c2c5ea405f841a017a4e4c4990c1d00260048fb4938b00247d049bd80123f5a4dcc0091db926d60048e7a936300247454079801201e24d6c0091cad26a60048e78934b00245084077801201da01dc009007501ee004807a807b002401e49a1801239c201fc009007d1f7600487dc933b00246ed47f380121fca035c00900d5265e0048be29323064c0c383d491d33fdc2f848e7894e1d523cac669027d1cfe2bf856486570b34195466585fe0a1a323c2c5055517d60c484908bd70db419a45cd8dda109c44e456f8dba1c9228bc3ed1121143625c84b1178d0d5e03180eb04c20d5a1c2c6130b3a18421abcec5175e097c15d8bd284c308dc778877084b30374308819d022d03ae3ab8063841207fc5e44029840a0ce2013c39506c1007606f8116801b40bc1ae400b8f0221ca004c0eb001a002c004801d00c626940138393072227944c586491c6d009e03189a5003a18a40758029004e0034005800910ae21744f289b90c9218bc4ce8f2113e1018e00e8629001a002c004806306ca09644ec8357133a21544dc8261070a263c4e28f9f13620de44d090330f0a40521abc357137a09644ec800d0016002431890ba86af09644ec83650c520034005800910aa3f944dc898b04c20e141bf837b131e27144d08deb13d509661b2862901d600a4013800d001600241be8381070627ac4d0899d1e42)) (q (ReplayFast.packedGroup 6 0x932650c3f714461d44049808f00b632841cd8f9f0519323e52d8d1114c6316445d8a3507ee288c33d8a4913c6024c047808500e601c44ca807506e633cc44887570d321aac35786b103f21d5451e84a7191e182442e86550cd23cbc5208a391a6a017c10284ab144a23ac14388d1045e03941a84cf39a22298c62c88bb146a296c1b983ed145232847d88a2499430fdc5118093011e0e9c397828c98b3296c6888a6314be31646798ca11469374633d8a490c823bfa650cdd1144a0e1c1fb8a2319420e445168fb199be2942783c67b14921aac77fc85d1479337e11c877309ba08e43b8859f1a22298c4f1808500e601c44ca807510f207fc1a88a451482035c6184ca190f628c46888a631ba228941c389e3010a01cc038899500ea21e45228cdf145a294411c87710ee60d343f1859f082a22b40ff8ca099bf3444531844b06b622a41178cde9ba3327c1fb8a23074e3bfc1b98a2d10f628c43978dd09dff21ec51883f714460e9c33d8a49193e024c048808f0eae07e4141822f1ba228b41a880d7028a04f431480a9019e3ec451e4dd1811e024c141822f1a22298c2258a5119a333844544c598cf6292452f8c9f07ee288c6888a63010a01cc038899500ea3cbc62c8dd1146a0fb43ab8517041a1a6435586af0d62015c46e8755066e28f44a68909094e02a405f8609000602643148655097633445204dd19a22298c03a807300e23cbc52f83f714463bfc1d58dd114493bfe049809100b6016477f84949ba3327c69a4d5b848e0d6a6a8c3a70cd2033c5ec4c9f9a22298c3dd8d5114ad31fe3dd8d3487ef34445318c7f14ae0fdc64f8dd1116622ec52d8d5b146a0e241808a5e9ba3297c6888a631aa21d5a679cd5707fa327264fcc9f14be0fdc63f8a571a22298c33d8a49010a01cc038899500ea215442e8a5b1e5e0e0c105820d13f633cc3e28d5117a622ec49b8a3503960fb4233846d05be0c42679c3830cf6292452b8085132a21ec5188ba5146a072c28b83ed0d5e119c2368bd305be24dc1884ba5900222ec49ec43b11510fde51e8c7f14ae34445318a5f07ee22cc6a890371a22298c3a880950126213c4008ba487ef28f433d8a490d56190c63f8a571a22298c042899514b60fdc3e387c51aa222ec51a80b717a6258467b8cf2816f02dc2f843f78cf6292432186ab18fe02144ca8c3d0eae1d5444884b9057a21ec2f88ecd016e2f4c46e8961127a33cc1fb4c7f8cf6016402e8dd10d9e31fa6e8ca5114be1eec3aa8c5f0cf6292440c89e3010a01cc038807510aa217452d8f2f0c9a41e41c18d35041a233c22e89fb212a3c1c7b785c50aee1fb43f5872d104e07046e84c7f94be317c0fc87bb0126023c039807100ea28f461e8a3918fe405442b886b201a3cbc14690299a6a289280aca5f147a31fc64f867b0f761d5425c8c3d0ea2016c40c805d0fc2042c6888a6300e601c403a8a5b0cf23c1c80a88790fc629143d28a170e1240a263fc67b1492297c52887bb187a28e43558755096212e432184a718be278c04a808f010a265429f84dd0be222443b980ad016e35ac63f500d80e601c403a878510ae403451250798cf6292452f87bb0eaa317c039807100ea3cbc1c1805f040a41e428b86af1e0e12ac83f507980ea01cc0388f2f14be29441c189fb0f7634d402f87551a22298c51a90951e0e15dc43d889114620f6c64e4f0794be29441c189fb00be1eec3aa8085132a015c4a68f0720f21dbc24c84ba9e0f297c3dd8a511a6a19ec524864d070627ec4ca808500be2f4c471804700ae253447588fd18be08143aa89e30fda1fac28e8f07038212ec08d849901b6425e1208772a12b1eec33d8a49010a265466e85c719ca2f4c4108937210f1fb4187507f93c602144ca837b07da3ea44fd8bc8a0f3294433d8a490ee230f441088230b7e0b74783501594a219ec524876f09ba1dc451e8861021602540478757187a1d5441088231ad628e425384b10b7e0adc12b820f0a7e247c33c894f0c1613c2783c67b1492193405c802913c602144ca8d350eae08347838f0d11c6070480a4ef189ba19ec524807300e201d452085050c1e128c778505580321362829ccc50ead412673887fea08f110461b503f812602441ca84350915352e0498091011e05140a380d7191e352c1a750378efe3252819cfd11f8e151236bc67b149201cc03880750da21b5c5229029a0521a42817c57b0aea1cb2815c8cb10993e7e7cf822aa053158c7c34de18c563782812c1f1044d408e3df88eaa03f108c5f84fd787b60f8470f8a309f3f024c047828d03e20a2a7c3c07100b23e1c00a82a902d53e1e039805b12ca05a41554f83894613fa744ccb303ed35ae0f687569a8f195431046cb9a8e189a33dcd1314be02446b580950cf628f43658a390cc63f5c3a34ceb82f2119a647c0a9066e033c51446cb9a22298c7448ceb191e1b2c52f88b91a29348e4be88ea991f1b2c52b8d2314c622d46478a5a9d1319ec51e8a410ca23a22647ca5f191e19ec51e871b010a01cc038899500ea217442c8f2f149a0df41f690af00be21e466e833702fa259a647c6cb204a297a365c67b147a1b2c3288a41012a02446b5874b0cc628e43688629191d35ae33d8a3d0d7635aa33dca5f0cf6345279ec6b3096712cc2f74f0f8122023c02c8147028a028406a467b8cf6) (ReplayFast.packedGroup 6 0x1b5c516823906a20d340d089e3010a21ec64746d787ee293434f8a390ef2295c039807104aa016422083971446297c604887b14aa28c436b847f18de0f44154824d06c63604081896502da13e42618a048daf01d4039807119a23cbc64e83db20de1b5a514c255146a3344049809100e6016c02c8a41049a298c6708a291459338651a83f7149a1a7c51c877914ae01d4039807119a23cbc1c08a5113c6024c048808500b6016411c8351069a10540d0848b08220ef4647ce351805298e1fb8a4d0d3e28e43bc8a5714a221845318f750fd228c4647843519e5323e33d80930122231c2494a4187ee293451a8a411a2e288c03a807300e23344797867b1492323c52f4a41802a29440388cd10d3e28e433d8a490122023c02c866b147a03547878d03027a197c06b810914823784531844106b608bc67090709a07334434f8a390122023c02c85e901aa3c3c09e865f1a0933ce6018a2c99970fb463dc367066931660e18cca98131ec464f469f87ee29344298a5f14b6327c33d8a490c961a7c2538d270daf19ac51e469f8d3e0fdc5268a5f193e1eb43b581f910a6296c03a807300e2216c797809501260c0451a86d714ae214445d8d148daf0fdc5268a5f10a6296c03a807300e2216c797867b1492216451e86ab0d3e327c3d6876b03f20c0451a887b146231ec6048a410a0e20643d88d4314aa1b4436b843b115631641e88cf313f931661fb8a4d193e1eb43b581f907b611fc83785eb144628b407b8c5886030df418046d780e601d453188150f4a1b5c3d14c7b94a219ec52486330c16141c1fb8a4d00e601c403a8cd11e5e214c63d8a5a8d3f0fdc5268cdf0d3e290433d8a490c66141c1fb8a4d00e601c403a8a5110b631ec7974a29888228a467cc44b06b531ee4308a4107ee293433d8a4910b2297c51e86750d5631ec67c8a2299a30fdc6814c958c66322234fc3f7149a1a7c52b87770ef6296c5128c950702352264ac3f7149a352434f8a5707ee29343bb8a5b0cf6292432589e3010a26546688a2d0cd628f452f86ab10f625ec5188a35086a325407b839706b933461fb8a4d1a2e0fdc5268a5714a21dec5128239069a10546888a351a2622ec6684d1187ee293452b877714b629443bd8a2504720d3420a904114c6338433d8a490bd2278c042899511621c2452f819f12f51a7e1fb8a4d0d3e337e4298a5a8d3f344c33d8a490b8e192c66f8d11146a218440c850707ee293452f88cf0f621f0452a869f1a861aac68bc85914791a7e3058c0907ee2934039807100ea1b4445387e314a2209434f8a450d1e1a442b187a11f0630c405287631d12259234fc67b14921a7c36a86d90e5a07246bf4d1194be19ec52488190a0e0fdc52688590ec628f43558d2d10f61b445188d1510c2024c047843b116222ac3f18a510f1e33cc23f8dca99e719ec0498091207e122c1d58d831c29337e64f8a5e99570254047865f0a8d327e1fb8a4d0cf62924042807300e201644ca807500ba19ac51e86cf0d56214c42d8a5b1e5e190443a8a630a2e21ec43c8891146a28c443b8a4507b60fcc1fa843b193a17c452a83d307a222ec05c8f8714ae158c34786d10e123a7c6554c959d9a288a647c6410d5631ea514c411091519ae6b183f79452215452f8a290cd601d40398071193e3cbc64783f7144619ec5248a3d1e1e1aac1d78517146919ae6478a2907ee288c3358673192a28f264fc8571451323e6478c9f14bd323e5148d1114c622cc7f48a5e98b301cc02d835d06be22842258f030f492eb60f9822687f741f41fd44eb89d61dba514cc5907ee288c33d807300e201d452f8a2910321eec4678bad1e5e323c1d59028991f01d40398071175a3cbc62c867b145220644678a5f0f76296c1fb8a231a22298c3a88a49012a024c048808f1a2e10ec24583db11221d5c34c86ab03f2082c3aa8a3d144a129c1468c8f148218d43c38ef10cd214fa647c3f714463aec32a8a2d1a42352a5d6cc590cf628a440c88cf14be0fdc5118d1114c60e8c6ab843b1bad28a662c8a5b1a22298c52b88bb146a28a41c38cf3144928a61fb8a23175a316452b8a5f145220ac64787b514aa20dc3d28e5500e601c403a8cf3144a21e443d8a451462158c1548a511f0e259406180a701de337c5164cf394be295c514878319e53bfe25b81f90bee3746054834699e7297c52b8c8f14722eb452d888b1d023bfa5d6cc5914ae297c514882b1a22298c64787b514aa20dc3d28e55117628d452d807300e2016c02c80751e5e104c1be83ed10f221ec19b8a451462158c1548f8712ca31bc51683d3082a2eb41a74c8f9452296c33d8a4900e601c403a8c8f0c96374451c8f2f0f0640a2647cd1114c6316445d8a3514b621ec5188a29105620dc1fb867b149202140398071132a01d46478f2f06fa0fb402f851710ee21e435586af0d62295419b8a4511ba39543d289090ac60aa480480be991f34445318c59117628d452d887b146228a4415883707ee288c049808f00e6323c516837314a21d5c66f81f9144a0e9c141887704a62954650c2a90f49323e6888a6307ee288c225839111620d7436880d701ee32aa514ca291a22298c04a80930f5a1ed4790884a945334445318c59117628d41fb8a2300e621ec5188c8f145a112c6508a251a6a28a41c88f0706b621dc4488a551fae))))) (q (q (q (ReplayFast.packedGroup 6 0x215459a8857157a2d9458586d106ba2b6452b8b211446296c4358a6315e6105c77b89f915022a7c6ec804b03ca06240a14a6380b20a9c4ce4a5b80b21b440d6870f03662d5c802888715022bcc0a0899d07a60a8452ac18f0825288e2d885a70b5a14f450b858d0f4518ee5268b7b0c76288c45488ab0b6a20044048b8310d61c3c64e4a2394462e0c52a88a705f6201c435844f181129560dc8a5510d61c3464e4a559b523022511c85316e2288c56c8857157a215459a8c87100206e452d886b1b52110c52a8b0a94b71b4442b8abd10aa2cd44298b711a2616b45a387a30f5a27d46554a5595e6321c0dc86d11002117422a808105e61e943d68d35153e1e046d38db3193e33845a34a2388a61144225886b15e6201c453870d19a118ee5bd8a4d16ca2e2452a8a5b15b218ec1ce8a23115222ac1ad835d101606dc4ca4a2399e6288c5a38857157a215459a841508a61104225886b16162bcc40588a71dee1b445408a5714c518ee5bd8a4d16ca2e2452a8a5b15b2215c55e885316e22a7c31d844108962c2c5048af28c7729545bd8a4d16ca2e2452d8ad9144622a445587e3101632cc31d4cf388a2340a511cd13144a22a44068a2294b7214c5b88857157a215459a8a5b168e34146798a9f06d234a2682cd1310ae2af46828a2310d63456222844f16160f745794d05901a34144548af308860f745854cf390a62dc442a8b3510ae2af452d8b471a2634544068d0511522bcc2218cf31615345642b8abd10aa2cd44298b71144621ac222844f161633cc5794d138e22344640588a6944722ac511871310d534162268d03901a22a2679c4171dee2a043308e29164218fc25b85c70a26137430e8ce18e1233464438b5694b718ac66888ab114e105417d880b10d611142278b0b15e6296c54089f9153e38a45908cdf89ce12dc6bc4cd18c561b4430784ef09da1b4452b8b210c5629744ed8cfd0c222a045fe8e290ee22a7c1b4820b1f1234d252bc62b191129564298b7116f62e245268b6510ae2af442a8b3517061ebc52a88a911561b442da881305f2295c5a3863b0c562b6430784e719572c8464fd005150238a469a8a9e94af327c4554a5590a62dc45c48b830f5e2dec3f28a4d16ca215c55e8a5515b2295c5a38ce7164219746368c8f114e327e3848c9d91062d5a647c2fb102531b63888a7989f6187252bc41514ae2c2c21d8c0894af1ebc3f28ce71642296c5408e2914ad296e1b38bf294ab10543d787e50882112c5858af31412339c77b8a9f164238a45404a4d96f6214c5b88857157a215459a88b514622d1c526841514aa229c17d8a5b10d6202c4038b83171229e456c844b181322145794a79980229e45404bb189da35c253ccf8b19522a7c531ce291641296e45a8a55114e1f8c20a8a31168e215c55e844508a606d40d58b0b15b20d9c52d8bf31501296e52d8a5f97ce2c8252dcdd914af300c54f4a558e0606e437c886b16ae1134528c88715e5293645a88a911561c0c38286f916ae21ac4068a4991062e0a435c0590022004c00789dc8c7701643688855168e2dec429835b06c60e744358869073e01345408e4f0c76005c5908a418a0a28f62a185450b0a1362518c8b51462311a51cc87716d528d63d687a31c9128c602c86590dfe1884453861d145b06d46064a29916a229a512c05908a6114403980110026003c4d089c510d60d7a511c711115622c443285b30c39278e025828c9373012c145499585f201c602c8070926301643898e8f0022003c6b2803d00760d8a47cd0bd14f11f2619987c886ff0dfc85648118f723f62407c059030601aa364c80f01022042363c6c700ce1b223e4c0210f91234e7528e9e80c7008c031450d804614323b4c03717611b5e01a8ec48aa3154476e469f81123d2233dc379126119ae3198f2c8c8f16d473b43f7872a415a112c2f11e0502560f98646812702947d7409180b2004400780131311023e43d8ae0810b0164008800f002627aa015c0a5005501d606280a680e701646364071802226e202ec6411fd5016e59a8b911bc22d1a02cc075132a01c4039808513c619ec52483f7149a1a7c51c8cd11e5e0164429885914be296c51e8c9f07da1aac1be86410f5a21ec43a830103f20afc2f880bb0f9217bc3e084a717a623bc3b5893f12961df425e8a2514a212641868cd50ee611b42328237038610ca02cc3f7149a337c1fb8a4d1a2e28d402d8a2514be19ec524864107ee293434f8a390efa01d4039807119a23cbc0498091011e327c35587ad00b20174516809514460eac146828b03f208bc19c80a911f2329a04ac07500e601c46688f2f07ee293405c8d2f0bee07e4253876a80bb01d4039807119a23cbc43d8a3107ee293434f8a390efa024c04783951c2640fa02cc67b14921aac03a807300e23344797805d00b217a4367864107ee293434f8a390efa025404783650706288c787865f1de2234c2f7405b80ea01cc0388cd11e5e19ec52483810dae297c3358a3d0c8219ec5248c9f0f5a19ac51e86ab04aa0fdc526805b1df21daa02dc66b147a334434f8a3907ee293404a808f00b601d40fc8769044a150400c8a29144632ac2824a2980ea01cc0388cd11a5e3cba36bcd130dae297a4b2c6db0c1d1b5e1fb8a4d0d3e28e43bc8a5700ea01cc0388cd11e5e0e045288a351452) (q (ReplayFast.packedGroup 6 0x345c43b86bb177e2ada80ac05908e62a946c98abd10be21dc55b8879155e2efc2b086bf137a1e8a806c87b15793a26551847315762af47448b9aa0130fbc185846499d70fc467588909faf23ac82f851c9d1310ec7444faf83be1d327c3cabd05f621ec552844f1e5e202c7224f07957a3c1c4008e449e0f2af4783844f1d113c1e55e8fd71e5e2af47c38ab31c8a1f343d185611e0d3e1e55e84730ea2217c02c8877156e21e45578561177e1b0c4d44f83900e229a790c78310a13c0e07d8076944706d4053447390ae2af47c38ab708e6288c55c8c871e413386819805904fa0132512c3b117b1288e40c88571f0e2adc55e885310f621d443c8aa5157e2abc511844f089a3cbc4058bbf0ac21e8c2c78a169447215c55e8879155e21d455f887b154a11cc7c38ab7116242044cc8a231e5d03b6076807688e7215c55e8f87156e11cc51185b51e5e21d47d78abe94472034790467780b21cd40ee87f3109911ce42b8abd1e42215c7c38ab7157a288c45988a903724024554900d0f5a1f3c51284730cee3cbc6d48e888cef215c55e8f830e1a3382239c0590efe06e44598f0310ae3e1c55b885510a610ec2218f2f0b62169c69d864708e60c9400c887309b219cc33b500d8372215c7c38ab70f461e942d682f31e5d402642b8a23116622a455a81b90da23e1c55b88551556214c55989f5155a1c4479782f320421e92511c8571e062ac47c186d110aa2aac55c8a231a5a2aa2511c857157a288c0dc90090e1a3c1a804c8571fd32af47978fd7889a3a22512c857144a2af2511c857157a3c0c454886310ca288c512c7091e0d288e42988571f0e2adc5118ab10da221545558aad144a18ac3d18a170b12163429e8fb189ba183a7d7c70f1e0d3e7e32e8f3e9f1703ec0b280a69f133c8455e4f8390ae2af442a8aab0d563e0a7c3c85710ee2af27c1cf0315613d260f8905d04593cb602c816902c2059c2b0855b0ac63cbc035898d054a3c3c3d282fb1cfa0b441e84f2190ea2afa787c0590ac6156c0b0816900d62f9403c4f0390ae2af47818abf0df23c1e43c8aae9e07215c43a8abc9df301643bf85dd0cda42ac3a283af075a01347e88545093e3092778c77f0cda14f2722c877156d384e2c085669b972bbc5748c7f151135fe574820b15112a1e7228a8686f30d9c1bc8a86949306d422a4a358d2e1a3c0c3816a944b1034690853d09461412433c85510a6215c30e8621145a218c6e58d051a9628d42d58f3f0946151c70988b1036a01cc5128d6905e60bb443380f1009626840fb822d00d20b4c6bf856690cf016430e84a30b561884516886710c621544298857149201340498015050a1a4411585811dbb01943674e8990f62a92709c61d0c4228b46e58a35094616ac45b863b10ae2284709807d035e204c34887a10d320f6474488531d8b21ec74fcaef0f762ba2744c87b1cef2a9428b8adc9c2b21ec56e4e139ad2203417a856700ce01a42c084130d220f446ebc0a502d528b602c88ab145a229a6e5c8550c7629344298857116e345a6c1caa71546299c5528371082e3cca6bfc8b10f4a06d41798d689a2f33846bc87bb1a2d35e643c8b529ad3016400789c49aaf0bcc3d54d1790f22d32670c879155e145c57e48f9965a2ad447c8b5c93b32ae44ec8ab4949b067c59486a51695292602c89c51342292408045218a42149c2c84a49944a3d1251ac0590c42218c45b863b10aa214c42b8d051a961a5c34781af014a061c34c8e190d9e05ac2c78a351492151c27d84f91af22712524c059116e18ec42a885310ae292443b8b6b0f4639ec72b85b30026261a524ca49166230f458e4a3580b2392451a8e7b1cae16cc00989a094931eec5248ccf1556145c57c4a499552145c57b463b90aa214c5b88b7b166a29345b2863b116621945c48a4919c22c8431f84b70b8e345c5a3861d09ba144a670c855149a18ec4598b7b14922d944318865116e2c2c5c48ce116ae352c4298d0516e2215c29e85471aae16ac25185050c42360c34881af014a21ac01c8d7f00ce01a40b584131ad135fe0d7886b014a159c40688b11afe11343f0806502d5360e4328621116e2c2c4598b6510ae2af442a88530b021b3c2b380650fc235fc450880d0f4226444358af301fe03d41ee8ad91502105c7104d7f91621e940da82f310d5355e26e8b7b16162d9455e8b350d2e1a3c34c8e19030e1b3c2c78d570b661e8c6a28b829aaf355c31084f9035e0294435816b1af300e46b4c44d1ac70a8c1e84d57968e18ac0208a5d14323b342f88db91dda2a0405d850d00962a7c186837904c9352e69086970d1e061c6a4c5870d9d34862d1857d0bc5345e3158cde9a0b103434b868f030e162c3674ce190ae2af442a8b350d36338430e8b470da627d4590862b1b72129c761853c99c313746828ad919c22d1c3158d9499c31a6c7638ce09a0b13741b38d411162105468286d31a2d341620a83671a0a345e6b48b469a0b18ac3074a5b81ea1882524c8b3116e219443388631146227c52d87110e121c4c4358a4916ad33867668a809493221c5798a631491296e3688b6510aa2cd45a3862b1ac2296a64fc24906b5296e42a8b3516ca2e243688a57164218ac1ae8ad914b62e0c3f2888318062d5c54f870f193e3764655ccfd1501327e0f281e70312012c0a14a5b90a6) (ReplayFast.packedGroup 6 0x1ddc26b51cd8ec247328eacb91166e3fac5b351cd84fe006425384d9081a135c03485850f0647328e9c87d1701472e8e58abea3a321d45bd51cfa3922e428e6ce7b01021a5434783cd0dee1c342da91cd03ee07e48dc8f54a39b094421a902a952f2a5c6868b68a3972a846868b72a0570c9c81551c995422dcc73391c79a6a2afa8ddcb2123762e228e2cb71153e343455e51c397222d1c36e8b64a3832a845b98c7f157d46fe5c58b430dba2d828decb1b09ce2d028ddcb47170638cc5bd4b1d96ee139c58e51a9a3522d228dcc8751f9109fe3b0827ea3532d9c8228b3684ff09fc8dc8561094e46a48cd51b984fe129c8dbce7b236b46a48d64b9997322dba703cb671c0e2e3a8d9c6ab16b546c643a8b72a35f21d45c751ad972246ae43e8b82a35321d473151a7967a2d0c5ff8b4084ff09fc429827f10aa1c34206868ea34b21dc5ba427f8ec209fa5dacbb503ed36ee5628ad515a62b446dd8acca347391455e51a186fa2fc28cfc877170109fe13f83c917c509fe13f870d0d1e16bc453519d90ee1d545b5427f8e1a10ec225807f00320054467868f0aa616ac2d1840d09aa2f8c331861d10ba181c29a83cd02c21d1c084806b03c2050c1da827f04f20b5a8cdcb8917062ffc5b851999702465e43b8b8ca32b1d8426c519386ca0db41af8d64a32305840c783d6a31f003c8c6c87b12ed462e5d9834ca31321d460f5187983e461643a886aa30701ac2ad89a8a3031e943e787f322ff39e4819517d836a06bc1ec517b85ee11628bcc1af014a04228bbcb7b0d4a2d3a8bac06700d210428b9c8c51f5d45c6320862f16ce1bd45a4516f885210ac5d7516d84460e841a3516b83821c9c0d1811aa2d308dc3fb8770a2531c0437e8c1f802244a20ffc2390ee2167c0ff8351069a2fac27881a1183d459e5f18d970d29459640188051ad1458e25f854122c315f4252515f80fa01fc40949c38bba270a8aec6d30c6a183a8adc0fb0c4d45661868ce4a2af087c1a3490d8392072c4865155926a0c3a8a9c943086545460ba869e9d7b0e1c75e514f881a15028a6c0f1014d452e2298705116145263298a78a28f09241b15145840a23428a1c45108a6004a8a0c24906c144e61cd9138a27f0c64141513d802613f4889513b88a603e41b1513988a603cc1b051378ac61e8a041c453010544d61f68466a2670e6c027813ea257449c895513192a623ba897c43507a544b6176884ca25706e42da82fb2253003c00989c0a24f16d40dc82fb0021449621f8073071a10f46b4835ea247248c47751218ac6428a88fc013001e00444f8511d919e22aa88dc809100e271288cc80b1161445e1c78c9ea22b233c45351139d1e189a888c347027a062c0f24743809e050c09e87430ce9417637d905ca21f201418d884aa21b0eac0ef8140a2170e5c6385109888a22a2883c62f0c2544166d488a9100e35a2881c843106e0b5a203c409080e01aa561c6910d1e05842ad806a94db2b0c536837314d12b0e1c483771585220e442888315c9274656489d1151d4406026853e854b0a9400850ff837a119a87ec8410e9143ee20083ff00d543e643c8b38a1ef2d0c3f28b3ea1eb10d41ad4fff85823ffa791c2bd1e4543ce14e83d0a1e322a445582f50b6a003a877c803100a003a5f2cb630d362d5202cc05917c9377602c8ddc8013016400449c580b227124dec059137926d602c89b4936301644d849a980b226a2008c0590021003e02c800e802701640094e8f80b23a3a3eec0590fb9267602c899c8fe701643f94c3580b230d2026c0590099012602c8048981b0164606406b80b201aa4cbc059132d43b65b890eb90a62e32874c05907a20f4c150816100d5439e19a83390eb205ec2bc88eea1cb08343ab82c10669438e5ab90e190fe2e4268fc39b1a3d437e02c86c30d8201aa6b7c6391add43761ad812906c5436e168822aa1b30dec7d448f580b2004c47a4d9d80b21c343878d9ca1af19ec5e950d5915226541b14f4f9e9e2b3273cc0591cf1434e31a85f10e4e3c940ba810d039a02f447f89189f031c947b58f80a1a31874313865f02013c9e02c80131e4d43362d790c58d2e30c434790c3830e375a860c44d07a20bd445848ed837223b285fc4e50b76146285dc6c10d2942e6211889ca16b2774859c875138142c636e8cfca15b42a45c8887916b142a643a887f16ad42965c488751715428e3d487a305ea0aaa7bdc30b1ef5427e02c8011001e004c4bb509d882e426e1b98d70a12b0bcc155507f910221d421a8af280170eb4460800aa0fb16ac2518564a0f31afc34850718032157c156505d80b2156c03586bf02b61a4282bcbd311aa02c40a5809e9baf06bc6eb5037837240da7c4c9ed1f11362e3228d8aa07f17e4348503783621a42819c16107ad3fa615087a497631e0c4dc49ed9a2e3fa43868aaf13da2a8c2258bb093db345c7f48711155a1c34557847315761c0c50f85930da210544f68b9b08762ec64438aa493db2ad451389a313da2ec430750158fda1da27f4cd1703723fa2806cc211ae13e1e2df88209e0f02c404f4d179a2e112c744d00d1549345e7838ab9157a10542398a2713462a8c7c38ab51d1240345528d93089e113421d8f2f154e402480a885915661eec62f875519d6345c2bb902991de248c1a69021847208f41074d1790b2))) (q (q (ReplayFast.packedGroup 6 0x2c041808ab2a54b0a843d452a3a4b64a34250849f23e64a849518697079a2f348f852a3a4b64a34250849f23e64a840dc91f123a62ea44018012a543113422780130e1a201c2db529f96e62e2c3988b90a0872d9c5868b91157e410c541529d8ef61e0c26a52558372495294dcb7515322fc4569529980224852946c27f0c024a3294bc709251e30344535295968e2af456c929398022a02948c70d10163042947c7090c394a3613f928b8ec23092944d1d305424a1e3d287a90ac22052942cb49250721d45a35281836a35a293fd22d13dd49f643b8b04a4b71d8492d527b8d0e1e8c2da8814a4f31a1c45287a2a4ef26244f2898113d249d61ba8bf0a443005c2b19220a4e72d9c59b8abf1d9a2a0a938c6bf00d5497e03f925e95532aa455c526f880e45b223ac47508ee1d32936c1f700f129c6324862f14e13ebe45e8faea4cf16d4009525ba3d209fc92d8687247a06e43008c250032191c0094ded853e37b4008525b84fe180493349d5a4b6275443d8dcaa4d70f9c1f08aa6a4d3202c9275267881a309400b9220a4cb2b645bd8bf1153d498e43d8af0a4c321ec574512d85f644b292fc08108b549763128dd70d2d496e5798ad916162dec4fc8a9ea4b321ac0098011001e397a92bcb650c6a2d1a910d2210d2d495603f81b11b2e1a5a926c5ef1655492659a8b47171a48b631785eea443061c0d8816a84ff1d8413f50b397ee42d250dc37317e109fe926922d206e286c85992492476488413f9255098242d292ad0371eee1e8c2da9185225549369169037143642cc924923b244209fc25388a50e1a2ea43d18f7710d649344c3525390ea47068e08b8aa16740dc50d922104fe40745fb8079130e01ec43590b304fe488450d8bf7203a01e403d903710d62b0c150901d094e1e9440092518e62006a916ca1b244210343d483cd0d29286e3b08a1aa00f003c803909ea03321ec84f4e059c0a003a50dd24904fe488481b92512032286c323800ea0331a3c2b0922c943709fc9108a1b206e494492984c12031494e7bb869502d601948515251a492488481b8bbf249f427c43d886aa49b004c00787590eaa1eec00d87831302082c925c85d1e5d49268e99220a48f0cdc55f5245971e490e43a8b8ca4834784901d20315e948fe3ac8b6e9a2f2ba443d8b709437103468b923d1436191c3474a1b881a286a91ec2fb0f45486e5fb921b0d1d48ee00785ad1e6d48e67f589eea46f2bc443d8b8ca46b21ec57552338c4e187433080929f933f245c85231972a1bdc009800f223e48be31789eea45b307c440909ea12711dc8494c2d9e122bca316cb230c5a2d224cdcc2d13351ec65c287b1171548ae74289dca4532bec57b8b031c662c1a913cabd07ba41ba912c08108a948868f4827f22ce05a490d9037244247c2911c8cb109a1e1a910c44d177a487e009921d9d0a21aa90dcd97094201ea90ccd7f1549485e56d836d157d48563838013001e2682909c4fd007d484605281029d5b0fb4756520f8a5e16142ef520d84520b5a4d6c9a11359482e007801aa41318fc59d4e5f9326397c4c352079dbe3b2a5d0cba115ae0d9c5844ba197362e8250dc6950026003c50d84d89ed33da4440887d15d93da67b48af4a40b07e414151ef814647ba901c87b172147ee5b98b3716462e447338c3ca3f32c6c3228b2ea3e714bc2c284da89a7147c24f84d684ff09fc81b801123a6134a5f1cb0107da2aca269c4d304fe40dc8f944d384fe40dc26980108ecb39248fd8b7089a7474c17982f709a6129c0fb81f90eb239d47a044d384fe00645f191f90eca47f4900801102ce06e43498d970ab60aa426987a50ef22052900c2f723ff0a8c0fb51fd889a113c00851f997c609fc20691f90d1d47ee5c187af171147e60dc8011089a47d28fbd00514fd47d673d91f0a3e7004422691f1a37246b25f1c76117c547ae5788ae120de29aa8e9c2fb05e61e928dbcaa1171e2afc1c08aa116fa2fc456d4be380321364206806717c546d6462884ca2e345c459b4e63a3a62e3a5f1cbe31a2f06e40d8869297c700548da445788a61144008427f894e09fc8db8d1723d614cc28f84cf08ae15843d191270d1d115e03f808108b6115c00a8be302d647bc0c0885d1f1247c43838e62a3e3005430e8e639cc647c4123839517b2040c1af51f191022bcc5448ae923b62bb28f7c18302d547ae3b091eaa3db2e7c58f8b450c662d8a8f5c07f04fe006400a84d500ce05ac5f14d17a36e09fc253870d177e1a3c2a991eb099e217468b91ed1cea466a8f6c7831cea2dc46868a9ea3d700643b084d495532ad45568ab71c662aa28dbc761236d47a673a8af3110a2e0a6cfcd9f15c5479e0a18145031203528f2cb8917062a7c56c8b7b1e9f1f946014a939e9e2a4a8f1c4412229478672991df91022bca8eec5330a3e18728e6cb1b19122d028d9d1b3165546de13f807f081a005400c84d900ce46d60b5869484ff1d848e6885504fd2a5e3ac8e61156e082c54c427fa39a09fc2538a97236a16b48db51ab90ea46aa8dac27f239a2a5c34785612369476e3da8d34a36b129c8da51d990ea2a7a731ce6317212a5e5f180810032112c3868bbd0aa613543c18251152d475e45c8744952f112c1e68415094e217468b81f703f22a5c3ac8b6f152a2b3c74a8bf0a39b09fc00c91cd0efe) (ReplayFast.packedGroup 6 0x34ca112caf516fa2a8458689f915b5078e112885503c545d643d8dcb9b962a920f1c27f044a416c253876109b2135c269806700d214cc3bf8785251e482445b8857115622a48ba870f20e6123424883af03c5482682d920926ce2b9c5708db915c54d9e9b3936310f636e45a35209a0b64d0c42b920916562a3457c8a09155548269b186ab1fd72dc454f8b0b14122af2758ceb115e62b9c7f58ae09d633ac4588920916494c3e9878b46a6cf21ec59a536597121aac5b052c9a5922dea9b1c87b16c9416e45a905a844b1d841125361910a2cba9afc87b15c248b4571535da51e380c2d984fea6b71f8c98e4d7b96f62d1c5c48b651af62c829acc0f31ad14d5e59a922d168d4d5643d8a8915d6300c56053538dea1a3a9a8c1a1175d4d3e4228492a69b0d6c0918362a69705e4236534997062d7c7f58b2ea4b7496c5c1534780e235a41b05345814a00ea77acef515e94d0e5798ae70d562b8299fc1b7267d4d064408ae0a67f06bc349533d910221d45794cc18ac2330299dc31505ad4ce6152926ca66f0a940fb5335807600f401344e98ac213a2999cabf06fa2c32998c5610dee1a3a936c7a5132a49b440a532f8d221a543868d9689c313845d9532d9f0a1dc4610823f00dd4cae02483b705054ca65a08cfd14f54c9e573888516bd4c9641282bb104129c65388b45166618c453f4a7194e22c9431e8a6ea6472dec52fca5f168d4c860ad806aa63f21ec571531d90f62b7c575931b97ce2b8a568c70f04fe4182564c00f02be4c12562cac515aa2b445698e3315914c6640088aca1af435c5d74925830a249298bc3b5027927465718ac915f6105c4e8523980223edc91c886a8beb063c2fa53078f4a4c1c98ac06502be01e415553139d4a291a8c6d18d13b94c4643d8ae6a61f2cec3558b249bf3123424883ab1bf147ae8f58aa4a61b1d643aa87bf2247448c10752cda59a2b1a985c5f302fa17ba984c0a100754b3620b8af8a5931aac5ae43e18f460bd43d4422587c247a411292c9094e4b32534c36d070629a2964d2b90df22efc964868f0d2214cc297855b0e8e069c0c09307a57e4c16976806a844b08949205303a5d21fa497fc88115dd4ba64408aeaa59b478494f52b585364bfc03c4225a5d20f848f492cd0f0e14bc28f85350a6609fc2539291251e1c3c95a93030c0e217497d92ed0e1e203493587a30f4a22a403c822b0d1a089417488cf014e0a0c61b83ab1cdd4c0e26c840d00ce1a543d1880d257d4c064068e90a5ff09140fb52fd959e2acc1b68336a5f7003c97b52f9a4d601e297bc86b002249444c352f5966a2af465d8a80a5d34ba492052f3842607da978c79502860eac0f252e99a0a18049744ec59d8a2242977c87b15dd4bb6406829b0f494bae0b28076a5d347a496683e10f0e147c29792911a0a132c13f868f0d2222c43f1880d0f42493c0ad816500d601dc973c21325cb07dc117877116f61dc491a52d3a5a64846124835b06c60e6c90852e391624b5c347519b8eca129c206868f0df22e54956919b0eaa46ca970c8c90e96069c0f052d78b5e365a966c3e10f114af656e842315810f861f09240a4d70a943d250dd853e1ea2815cf4b0ab601f474a8691036e1bec05390dd20553a560ad816521ba01aa65bc31705f925de4bb886a94271a3c96b869487c34ad41f04977801e3c9c84f88f51e5e261c9358f9a87c347a4400827f07c222ec45443e192ee09fc8f492e10a66147c947852f257a1e0c29a8801094e4a343d19061081a1c3c346885d0c0e102c1da8a131dfa06547379183014e3b944c683e113d5284e1da81bd03ce050c06b8a1315e22b5c5848cb71575284e74a92cd150e0d3c20b8b011516284c55350dd9dca01da4bbc27f23d24b84299852f257a1e0c5df88011aea4184454870f1caa1e94206868d10ba181c205897723063b9414d8469001e27141b1497780ca065411290dd03cd0f864c0898712ee0f847cd89e4a5c34b2436886f90e124b7e8f692dda5b24b6e43d8fb915be2b8c64a8aeaa5b32d1c5bd8c8916414b5e0d991eea5ab13b430752d3801e27140388362a5a32e6c5d08aa2a59f14cc29787449d072b3c7418754a59b2ba490c8758a597059400752c99eee13542c5868ea58f2bcc20e8b0aa58b082c55e52c3863a2132960c70d0e1e496295fc00f02d54af637c88b90e8a4ae635d8c24a51b2bcc5c68a9f15b22c2c1ba841724c9496e597805d16bd49565908b7b18ea2d1a6c1c41716012ea66c18ab084ff1d8413f8601175148fe36886969753496c9468ba924aa128491f827f0b16136c3bf8785257247c295dc6f70b6d4ae600c844d08764a841968697030e0f341e4806b05ae215c11452b78892111c8c352b58b16180426c52b390ee4ac628b8b04a55f1ddc3bf84d4a47f1d8491f52ab85e60bb416b52679a4a29ea91fd25b251a2ea491f8d4d25552ea625087a923a62ea41e686970372499a956d2ad16562cc45ff8b2ea55b469c926922d17022ffc5c352aba51a09fc2c584db0a6648fc24f8699094e47c494787650eaa2cac59e922d16dd4aa65c492a790ee2dfa951c7650eaa4932950c44d0e1a004a91fd28d0942496c13f92a321be4a9413f92a321be4a3426084a724b6128424f925523e2113421d92a1002621142d386970f1a0f341e482d703f2087c91f8f550eb2)) (q (ReplayFast.packedGroup 6 0x136a994c2c70f51078e0f187070e124ca4138868726e54ce62e38b20a32b4bbc5c44e5ba1f60f520f1ce5b0e1e1c3413f919520b609c434486870b16078c36781930ec2136400983e107a647a20f1ce5b04e2437c387870d04fe1a243438fbf03c6004c98091e89cb74ca413886872672396c3d191f0a6734ca4138868726e94ca613891950eee162c3bf885509b5496e9888b64a41338cc5965195a41246541388699094e4ca492d8b9523324e2c9ab5329a32a1be48f85209a32a48248f4529d9a0e2a02904c27f067a09c28cad19504e21a1c25384e907c2483c90d801324122e54387869923aa21d49245209a32a09c434383e109d2004c3878bcd21be0a84920519584e209fc904858b232a0cf63448fbf21bd09c619e84a104e21a3a914ccfb153d486e383870b0025483e37b86fb002509c619e84a104e2147c3b091f5894e47d28cdd229160944468888b5ea1fb0f44174848c84e30cf4250851f23d209c419e84a10a3e3d2c8f8870d255e004a138c33d094209c43474f4da1fa1d1a6c1c3bb06b93536587864b16512c7e6c18ae884e30cf425082710a3e47a2431caab04162a321a1c0d719fd09c619e84a10a3e218c384876104e235348cd4271867a128434a81610a3e218c38486f91e961c34009920f04fe1d8436884a704e22e541a181f9243612fc96c9389253a2e0458f8f4d16654a767308caaa43701ac14c831705ae39e442f42718ec24b0c7ee88090da2129c26084c523da1e34035831305320bf4117827104e609248bc8607027a49547418877265147e61ff8299267543ce12482fca057191458a4cab96362dd45a091f91911218e19e84a123e2147e7a58cc107c2004a26bc319265d0cf628f833d0d1e1d8494e433da41240ac6558ed51e96147c19e827f21e6486c3868011255e1d84431938710aa0b4426b878504594abe4598da8a43732ac8f850f39daa3cdc915502b9956482413f902b243643cc9cb502b9daa3cdc7a591f10e1a48ac6b180109957147c904827f205632ac5fb868f0d222b0c0b382d1255e218c45552af8afe4abc2b09339216932ae13f9209275e147c2538cab04fe48249d793a30ec2147c94ec855081940ae904827f20564eac347502b84fe482470f851f094e40ac655d05b0e124e7442a8caaa05709fc9048e1f274d147e28f920904fe4e643b0902b253a129c9d0857f275e4e7c9ce9382a53b1d84815827f2412147c9cc93af094e4a7479b9382a53b09fc90493a5273140ae904851f275a40ac94e857f274140ae9d6827f2412147c9cc93af0ec20cf43c6852f20554ebe73d868d251540ae25393a10afe40ac9ce9012a0574e8434683d905420a9c3d0806b0802063c809902b24754eb628f920904fe387c9cc851f241209fc9d68801274a1e8a9d6d3a3275715fc874539fa7421a3494583d905420a9c035818f216a4e7c91d53a9a74a4dc29d3d3a3274b1a341e953a39e6e42d29d0c69507961ea29cfc1b7014d4e76387816917d248ea9ccc51f241209fc253868f0d222b0c2bf856105421d849cc929d07a20a840b38bf705a249b40b38e5725f54e663b0833d0a3e482456182a10d22059c347856104fe129c1e88bf705a2404c4d88e7d00214e3e40088b0a39b47345ba532f848a0bf228fc51f23e14b06123835b04f207da28fd38f0ec2482413f932f02ce147c96087831eee2ef400888090546091418d82fca583147c904938f0ec20cf413f878d0a5e4e649978161094e4b0440482a307a20f6c9618413062e0bf4125939ba38a21dc9c852c3901222ec961539984fe4b8a28fd209271e1d8413f87890f0e14cc28f928f273147de8fb8b44a7334cbc0b392e30e1a004412281612336132c035821327194e3e904921b1daa3cdc4c9938f24121d8490d8ed51e6e01e425392c0a72f1a3c348857f02c201aa9cac03b007a0d941b6836113d14e4e3ac87550f6a4b129c8cb8116d62adc54c8ad3041617aa9c7c87d13814e3614e81f6a71721dc9a45387915622a43868e7d1025404e4c69013130d09a613482fca58b4b1454f4d99918a36629b2d36516614dbe43b8b1b16ea2f9c5a05239a472006a807cb7f160a403c54c528b85520f6219ec85d0679496e38491f0867b4a2c19e85330ec2135a91cce3313250cf642b833ca3eb1d943aa8a38a2231aac5974a3994722dc2655c9ef13ba279c82289f0867b48249b78f37094e47d491c8e7b067a47c2568c01123fe39f4175884c89a7004412591fe867b1d8413f920926de129c79b91f509ae4e1c91c8e7b0a6a134c5de8ad1251e004415183d10d1e0d0c0fc833c86871d649c4433d87fa1b440088b9523fe092c0848343067a444492d887715b232ac5a3525ba4b62e029c4cb9516e246cc926523993ca27bc03c807b00ee279c3209238a70f1d8490484d326de3cdc25393831cf647c4947919aa70701e403d807725f547d6904936f1e6e4e0c8fa90b48d27059c37d8692a70b47fc1229186a7071be4347538196de2cac59e937f8c5e17ca9bec0a90be547fe8ff8010a6f727048ff8c1ea3af1be48eb53799002460a9bbce7b00f64dc29bac6f726e747c49b8c7a307c220529b7c76108194db699f81029cb3020472c536b96f62e2454f8ad926d31fa46014a09a3c22dcc57a8aa1157e28245865367950a300c551520983c64902699c3e11982) (ReplayFast.packedGroup 6 0x82c1c08759096234d47bc867b1f2f439c7cb8338a7e3069c0c081e0a7df015c4e4894d0975363e35d8d8ea7db23142ee86570dea3e649f5d2710e894fa621a83d0a7cf194c30e53e581fa4f8e27c803ea24b449424653e196fe2d7c7598820a7af0d949eb8a64a7bf1bec34853dd8dea187e32b861ea7b71a5c0c389bca7b303bc01d53d781960d1a943c469279e092c94353d18c4e14a4310421b84364f4490153d589ce441a9e9c87b15e94f4610d91e08237068c08d53cf83ea11a208dc19d02351b5e0d286d6a79b2a241ba8ac08ebf1d7c0f1421b8eba086a9e5d0fb225d4f2621b9186a787429443a8b7b15b22c2c3f490b8a6db0d8c1ad839726d94ea61ff8bc2a5c323243a2866f25c14a6e3558b66a457437c3484e27a7922c825dac44f0896113400793be9623159c79b47438ef21dec10d8751253621643b1885b0e861054226844b089e09449e388f527861c345da474383c64184386870f0e862c4400891ff1b520a8c71388bb07b23c7e0b0841296231c3438485030e1e20649158b11117636a491d921e96231be4384870d0da2104c0338161031e062c1ec8695055a159c17880171e3e0d8c06b8b1123da1842588cb47261e2c4278fc6d11c964c5c78f88f9995623e49e593a8a4570f441e982ad02d247de3468ad1894a01e23a1c6f90e121c34281870f0da201a47df85df02d2373434684a524560a740fb93a309a62b4411783b51c961d0c9e68f1f95ae47dc78f53cd995623e43b993cb90ee4ef29e4cb0f0d562c529e3d23b17ed4f0e7b480131aca02447938d69131e00fc6188d5913e14f06404831d05f94efe20a844d089e23d27b4cf69177923d66b2809111ea49d4793529b8ef6086c42c876310b64efc93893c3117638649e0841508963e243b08ba110ee4a6a9e1d2711b524f149e18e1908764184344870f07b2004415653c3a78a4f0420a844b089e47f49e153c58e1a3e0a9e1cda9055a3fcc1eb92770d123e0c00953c187a61a2483053bf80d2398c37c88b920c2229c6d484150896113c416880715a2359c0099276a77b2c842738b46a75321dc5bd8a9f273f335456c50799e4e02445f88d649f3b1124223801093230f6417e81670021086e0f18f9d23e2086c4c893bb138241e4274939f23a606e460f421b9cf60aa49dc855b0ac21e9410d806b102a05848e9928a932347c47ce899109d24e7c8e981b923094e7e27493710ac61a1c2ad939f275126468f88f9d03c6429443a8b7b0fd21dc411793bb20f24ddc4ee855b0ac20aa40fb821b0f4a2b0c035881523a6264283cc169275a2fdc34b928923a6156c2b0806b20f2003a9ddc563094a1e8c2d99370a77339ec15481f70ac21e9417c88149cab05a472a8bf6a76f13e425253b58d221a3c0b0855700d54ece5c193b19a8a2e229d6c16917ee3efc1e9869721be49c40c993ab8b021b3a9d3cfbf27314e969389382a7470ffc713938ca73300241e953838e9614dc3a448f991f22dea8dbcbb900f53e763bd877923e23c748f98f9d183e2df459191b70da21bec3858b6726bf32545a451b790b63c748f98c1f02ce46dc840869107a63efc0c99182a36f105422491b69f3b3e748f887790da24d7c37d870b23da21d496c4f9d9f3a490a83cc1b520f14e0600788f49f3b216c7ce535fa3e63c748c250798322029a7ced1f123e63c743bc877b20f23e745cf92a302ce1a4493882a126bd4a8e0088013001e447c31c898e9f3b2164951819702ce1a4434b86990ac621d44ed8a5d16f62a7c5908abd168e2cd492484e70be2441c77684a901524b647ce80d70dae029c8e1877513ba41743f18ee4a54702440088013001e447c4c78c890dba3edc95187e30f4a0a849bad27115854d7e3d287e3254721d49914275a3a609d2938c6bd24e141e642c87790ef641e4951535790ea2c8283ccf1d20f247cc20a887510d610e42248760a5473c748f98fe102ce1a5c79f861d24bb189c07a867ea3e7474c81551a19e7e189a83cd02b1fc2059c84090791f7e460a815c80514c53f860098d691fc13e3e7a183d883fb07f411981ee9ed3157403d4edd8aba004a731c0691db935366a686412055395634b85811cf229c61e983d705e60ab23bbcf9900d51d865bd8a9f171a2c2c56c91a1157914ce168841284ff1a5c0b4829d053200fc27e82718026059c34b41e3a6ae1d840f1827f0a6609c482d8d0484e34dd49ab82710b161d84299877709b2005c20681e31a0a1a5c35f8f688a674d5c3b082710b163e3c0f1869904fe129c682853327164e6413f82710b164d5c3b084d903c634147c7853327161afc035840d0d2e1a642538167254a39543c4876500d64a8c538885f1cf2087c1d3834701521d549c04e55a70622e445780128a6709c42c593570ec213640f18d050d7e103434b801709b614cc8f98f8f0d32129c9ba816b24ba01fc0d3874d1cc639549b84e63a6be398a9bac2710b164d5c3b081e31a0a1afc035840d26e93da60b5807f1ed14e860c38696a62f013c98b535fa6be49227b4d3711ed14e66924935f24c54e269c48b40a717311c39c928ea4ff23d4008927f223d2c465a28a3f13fe26ec5928b11155a2bec322897aa7132e049168b2ea70f0b3417e5383900e22b442085b6a6eb4a948f853739636192c5af53578c0209c299dc03f007618923bbc7770efe)))) (q (q (q (ReplayFast.packedGroup 6 0x505e4628c42a82b158c2528d411351504e109829f05ad50462b18a02a81f4cec0788620a81b21ec56f53fd82ca3c7495f501b8da2086c119878320361eb43e88a0110ea4fb65b893eb964230f459a501b8436406c48852c78ab639ea877c55b032201aa80dc2330f064b1c9f691d10da2280415093eb0da2280489b8321054201a4a03901b02d24eb47f9869707fe0b442b088cb0bbe213489690ef14461124062825326554fb636894070d7630fc9988bf702ce4f9c80d52c784661e0c36892c727da4ff4561540b93de1aac4f353fd8da2501c9fe82a9054e502c367855b0d2e05a480d540b8322058434b85612036288e9d68a23001d4ff6a0593fd0d9d502e0b0819307ad50269fe917ea80f158c78e91f304e150160358e7903220d1a9ffc1610d2d4ff62ad87a8a2ff45fc03553ed9cc640745fb93ed16322cb49648e80a7db0a849f652c7a3a21b44119878326ea1b441508bcd258e2fdc9f6d01b27d7084c7728cb503ed4f9e8f98010a58f1a6443a8b211d022cd28ecc5db27fd44de20183210542087c16b50e782c21a42848ca1114431c945e9859512c22882817c239172508ce11992429f3326c489b89e49f2f05a49d68c5707b21c2c153800e9efb39ec70f855b21f533b602b8bd312c633b2715c7f9212133b65d785cb19d9289e4e484ba94432ebc2e581c30e5108ce10d82331221280686f8ac293ef158c9db441d954a34d45444233a3e208cc40c841d08ba220443a89db14ba2a7c42e8abd258a0e0469a875921ca0ce419a857902f60fe220ec79110ea276c52e8a9f1616217455e92c5083925d63e7855b0bb2132c360859091370224045846a8f971b449f391c2846708cc8e8467b801e3c9a20ecd35070e0cd433d875907d615e476543fb8b2a1dba15dc55b0bb21642119c21b1222476411982bb105e37541fd82bb043647c43c691e110ea2f6c58586411a623a7420e837507022b6455e843507fa387c1e983d102d2059c15391b710d5107650c89db0f22141c40c87cb07fa107403487cf0ab617642c88e7b0d32089c2f885ef015212c41a3838d15b2225e0ff8cd48f97276c55e92c51a6a43943e5441d883a500c20a8bf115b10fee15d8233043647c43c68d31105e3754a028ef318660e1c22e87910a0e206443a8bdb21ce2af43208a111d3a0fec2138897258e1dbc3e7855b0bb2164434c87250b2a38aa417d3131476190452343fb9102227450087f927ed0aee10d91f10f1a177436e82bb070e0e041fd86fb0dee226a1fdc8750bba1b74585882f15790aee8f8821b0f1a177436e82bb0df61bdc44a83fb11351dde3f98776883b101c20e8bba9137478443a8b0b10d6231487d8677900a0c7421b86770921225643a8a5c87f720646ea845d1de630cc3c891e110ea439c4358abd054e39e496383d117e2111c56c42bb843647c43c6823307f60aec6ea8ef31866177436e8875161620bc7cc8abd0fc63e5a20ec3d102c250021fdc5dd0dba107451342bb9baa11747798c330bba1b743c8881905763cec44a8a008577220422e94051de630cc2ee86dd0f22206443a90e7157a4b1c44e8bf10ff22b6415d8b47224a33fc317906707f62f4c2338199175d225696390e715791bae0e5864d205e1cb42b88754846708cc8e846dd8f9e078c9ff42338466476215dc5dd0cae31a407f91650dba1f4441b93ea84671bac9fe86d1043647c43c6823306ea0e2c43a91c315b23df4540425f8b961cb2119d4051de630cc3c885071032225443a8a5d166a2c2c5b286e10dc61904119851d00a601544fb8209057623843ac826504be12c4018822f047225d41ab8ad9157a02b41c685f106be1c7c06b81168dbb187431084fb09f203f4935933a846750147798c330dba1b843718f11046623ea44ad4051de630cc283887514ba2cd45b286e1113622545008f791e211bae10d878d0bba4ff436891f11a624fb49ff8a2110ea50144178b0b258e0e1c375482f918a101c7cc87e3105e200c4028c0310d62b640eb8ce2a80b08dc3fd8770a58f105496393fb9cf243a2375cef318662804a028b470dd64feaa02c6d10cae187426e88950edd4fee59a8b47224a1bb4317906717a9449659a84b9249228ae2bd87549443177420e8387071628cc9fd8a20883b022c0438263047228ac20e8a33118a0e342038f99105e200c892441d8116022420e846a9f33177446294050fa23e62a02c06b03ba4e92a01c407086a3adc1e89401854201aa9ffc7cf0ab61af42c8441d8116022420a841d08da28bc1ed83d11c3e0f4c150816924e240744ad53ed9de630cc36887911032289c43a8abd166a4b141c08f9721ce34d413087590fc61fe4585857927da25d43768b469de700dc01a8772944f289c1c08ef2a7fb086c48853fb8cde45ca9fcc55b0b21244643a8b7082ab244446881551b9d08ce4a98232a7db23142ee865727da1d143e892709a63129c69881e2a7ef2f4c1fd8ee1175d4fd61628bac94033ffc4fb489b870e1b8c370889b084a3de478888fb13ee082415d82c111ca099450080309e231b8c7884233800a08cc2788772a7e712e43e28754a40f3b4c4bcc1c90e591f2e1c087cb12f223cc05d83389f2f082c1c08759096234d47bc90e51f2d439e10583810eb234d42bc826121ce1fe44ba84271ffe481a4bac3810a3a25d487287caa1cf) (ReplayFast.packedGroup 6 0x2d9c5c88b7d0e66232c6988d0f157e4ccc43b8b85285a4d7c43b8b851646017c66e8a1d13be2984383870b183e0c6c40282a71cce1eb43f987570eaa05c40fc8205095623ac468902b012e0bdc9bd4e67909a3cd43d34d0f96e61e0c591885d0e672e3c5b3864b166e12dc8ea46dd86a608cc645878316462df437a8b49171e18e43688c8886a708cc5c88e5304361e34283823315422e4464586d116e62df45c789df14c21b743998b6706a617a442e8abf239e082c1c08d3512ea1eb43e287c721f6078c3ac942d1a1e2d2470389c918533f9c6144d0f8e0e1c2ca17435399161b4410d823316e62df45c78b3722e21aac69888770e4e2e141a98abf0702500a1a9c3fd11da0d4c0b081690fe65054a0c89c086a70ff4476832f08ba1b4489783d315b6105421b83750472307c1a987070332434c5a447338dba08cc10d878d1722322c37b86fb118a177460f831d1a1e1cca72ec85d238d1cce5508b730e66471a687c31d0f5a399c40291b48e671bdc37d8c1f086e2dcc1fe90fd0e660e3426e8e5c8dbb086c3c6850704662a845c88c8b16e62df45c78819161a0e1c6988f3b0dba2d9c687885d20162afa687c6d113be298459b917127e61aac508872517a625842e5859907f51b765c78b7315422c341c38b911dfe1b74331860910ba02a46878abe8dbb1bdc37d8c1f171e206459b917123721b748e58e791f91472e5b98aa1171e0e1c50e89df14c22afc8e5943712f53f2636e82a707ae45fc34681611d213bfe37b86fb183e1a1c35f92711d223f22645c2331722394c1198b9119163bfc8dc8bf72866407487d89c125371f3c9634eff84662e446458eff166e437c8dc83ff0fa20a84a03929a9dff1a641198eff157e2e44645821b16e62e3c9ca83ff24e22d9ca01838115421e0c7408b22a72b1a641198eff157e2e44645821b16e62df45c7942b16ce34c443b8b852806485c21a912f1c3e061c0b494152729500e5b98b8f0c822afc67b8b230f062a8469a820b111a0cd277fc85d1dfd4a6e94d83d69dff322c1fe8233172250d41198b3719160ff45c8821b16e62e3c34c942b16ce398c3208877170a500c56d943906ca0dd4550878316463bfc60954398466086c5b98b8f28721e0c591943d896e0172a1ccc8b043608cc5c7878d0a0e50e2a01c3fd086a500c8978e1f0b1e05a4a0389c0a8732df45b98aa11e761a6443b8b8527e619041fe832f08ba28744ef8a612872224402e87ad096217c4054943b068e0e3456d81ff1cb950ee11381f3281150e61de89df14c2423434c9064a8572e44a1591b884bf23ac5e9851d12c2070c12f5437841640f29d5c7f50ede16748484c8b8466086c5b98b7d17224eac7298b9107b621dc5c28b8f191628043e882d1059a100ca038abf266650dc5c88877170a28043e8940700d21aec4658337066a02a41058aa10f064a6c34b85610bbe21343f188050ee2307c511822f271a01da94dc68b02d243744e04c8b97220f6c43b8b85171e2cdc64594390f5a0b544489375253550e65c88877170a4074a1bcbf713824214a0c4c8b97220f6c43b8b850d32064c3f99407286e39e42c08e7b19162702a1bcabf26663a0419a8b2304161e0c55053ab84662e44729823327562e44a1ad1b928672fdc80e89c10552387c1eb81b102c21fcca0c53ab97222c345c78fc910f62bd434c8b91143a277c530881928562d9c9d5858f0fa21fcc5008187166e19044bd8abf22fe1e7c34b53aba856501c9d59419285e27042b08c8aa757059c9d5922b28630a841eb53ab82ce0f4c1eb81b505522704053869703224eaaa17d419183e27041538ff2a8571afc93887f328560a844018805183e059c1eb542b8542501c7728ff313814fae819816126af0bcc1e9524385320f42399c4910e66077c0268d310a7d439e873806aa037004c7db4e918fe620147484fcba1f610dc2484fa78742087c1414f999912263a6fdc3dd06fa1192046c08d01121cb2119d1f10466490a51fc9b11f3227943e887f30ac6437c7e549b5882a0d82119c21b04662442238d31f168d08ce8f08a3f26ae4fac80d82330f0621d45bd8b650c9634c4a1692d908e23e5c4ee89b1251620a40b3941888e34d5c51f887516ca192c80d82330f064faca158b7b1a6250b496c8abd082a22743f18471136a27745fb8dfb2476111c21b92d11616232c8728fa6936b0aa460789b50f4a158403287ad14021d5c38581f9244701cc8ff4fa7882a297450c89db012e05a45fb8dfb1e6e315c91d855b0bbe111c8968ad90f5a1fcc5c987551ad605c425a8fa688e32d943c1821b0d32437c39287d106420a8477285b913ba213491184711fe550b62b1941502c21b0c34a542b90ba4faa51fd35727d6406c1198783285221d451f92d8a8531aec37a865126a63cfc30e4a3f8d7618a431c8b4726a63cfc47b4087811a021c51f84e70a314d5e119878326ad509e21a9425a1f643a29f5d3eb24851b762ed86dca7d71e4410d82330f06206443a89db14ba2dc45908b3527d6191425b8c13057e3a04985857b1d95406e80d9242a29b03148a651378fa244da80dd01b23e1508e5fb80690806087c16b829d05321a4434781671dba01ec2b3501ba0364782a10c1810d21506678e94190021507e078867f0c3950760fc8dd0a2430064890541b93d60214a0cc80524d5)) (q (ReplayFast.packedGroup 6 0x41bc4478d2491c325b44b98bd3127615c44109087104d1f2e55f86570756077c025904d028e051456d92170152035c984834f066e0aa420a8de68a772afc4ef8a61161a4ccc1f68517066e15dc0be85ed12cd055610d82330f0e195c37a802517222dcc5c58c5f03f234c43c4815510ba1f2c729853b087210dc53c8c1e8f970e8437a865703be012c0a280f523e2394c4fb940f14f24e120aac32f043608cc3c386570dea00945b98d3117222e2c62f89df14c21e2412a8b0d119221ec42e86dd15ea2cdc73c90b327e61a6493890af1fb60fc48f888ef13ee0a84491861d1fe6083c0f5803e804b086c012891080a701bc7af8f66804b05540128233043649143c48053214a21d45bd8b6523862d1c3f48c730c6a1844013c0271139014e1198155004a086c92287870f12238402990a50f9621f443a8b7b15022af45c187e918e60e0c698889d045e47844fb84151f2e277470f82a907b638440fb47cba3a21fa443a8b6515022af41c1864d18ee13743e58dd5017217cc6978d250ea61c7441048e1843608cc3c48787248a00940aa8053214a238443a8b7b0fd2012c32f8d3118ee227426e91ab23c2105429f89f71f2e16e469090b510421eb473d48e18cbe1b44763887513b6286452e8b7b16ca2af456c87e90dc20db43b8823f047a439463b8f1109ba1f2c59a405380a642948e887e910ea34c444e91ab23c210544fb83fd1f2e387c4ee405392ae23848e883a1065e182c28382550fd221d44ed8a1914ba2d9454086e10dc63b6463b8c73045e25a456c805310ba2cd24b4d07f06b5014e68c823f1e1a23ec0298953261a12c42784957809621748e8865f0da223846988c771a963422470c8751711055610d815512211cce7a186088a770e8437a83fd0e660f4c9d68c8b068d05568e880250466086c92287870f1221d40aa853a9133217455e453b97121fa463b8c73113a137411784150dda4a0c013861119fe18a431e8b35150214ec1d581df00961bec61b8efc804f105411780d70696009c56c46ed8dea3f220aac23310ea2e24012821b0f0e1e2436881550a7714ec33186bb1a6231dc639860909ba08bc42e8c3f0c3a060c4078f43063e0eac0ef804b0506051402882d122f24fa46eb4179848a44fa0aac2331baa21d45c487e914ba28644ed8025043649143c385070f1209543408d3118ee31cc26e8899157a255c94191250c5e1bb430684ed12d22a0405c83831f86045c08c802902f2011c440815511c125a638d83ab03be19bc0258147028a14fc05480a101aa16e48368171264a1ae602b89690d71255e3688fc8913308bc26e86d117121fa49228fc9250618344ab8a81113226d24abc66f12ad26d61d0822f15b243d48f0489986ee22624abc3a103be012c0a3853f019616e42eb882500d60bfc7d3453b8cc61aec26585d70c121d1c42e8c3f03be3d0a213c36d069d04d615481f6804b08cc10d92450f0e1e24012813512224744283825510ea2e244ed8a1914ba2c2c5b287e910ba2af41be8771045e34c476c8c7723be13748d590e50f964f0c44e8415084e109429d92830c6a184471580d70a3a0d8447088eb0736011c7b581c9023a2a0229dc65313ee3e5c4d082a9258104d610d82330f121e1c922802510be474429d86d110ea2e2458587e918e6227411781348a7724446ea887517122c2c5b287e91a6231dc63991df045e14ec02d91c301ae4f0c44e838f136914ee1178b890fd23b643208a5d1432276c283860b026a22743f786e3235627dc29d869917ee2b0c85a821f054207da29dc5f10bde12c4278895112ae253c46f83050476208c46a87bf016223aa09ac41508462b641c7835a804b08cc464821b0f0e1e2401281350da21bd437b86fb10ea21ac8f091ab054e4f0c22392d307b104d633186bb259e4e0c36e87450c1216e42e8853b10ba30fc0c480a301a2069c407816b026a474443a8b8910d61fa41898771104208bc3d6876505062f3e1688274804b08cc10d92450f12009436886f50dee1bec8e88bcf122237549418c331de638ac85288750fd23d845859125157a21ac2e6837d05b2439476f8bd4979f49146ea9283278633fc1c780d7214a478443a8c7310d608bc2238360804b474410d891123c237e4119821b248a1e1c6ea802517ee343c9418c331de642948d588750fd23d8463b8c73203a2c2c8928abd09da08bc85a837d03d60aa40fb90e51dbe07e45e74d0f843608cc3c38025119242ca012d2450d3249c41588d0f250618bc9168025097212c48368ef31c56429443a87e91ec231cc5858abd0b9a3bb405d88eb11a208ec28e489991320d3a6fccdf923a142ce32b87450a4a3f226fccdf923c13f2632b861c9dff29ac43d8a809bf308cc10d92450f0e1e246ea87331a1e4a0c6fc8bf70d1e1a440b0816725c2175c2e8806b1cce1f6ca11856706263b72733d01d256a461a6fcc6990d7a49c48368e7901520d1c1c791ab1cf24fec15083d702ce1a2c8508a169a1f195c30e84dd18ee4292645c16101a51cce10f821524e24ed485946dd8d7a175c3a243539bf20f4a119cc8b043608cc5b98b9106a61e0c36e8d310e66394c5c78b7316fa2e445918b67287a2cdc368935f17221c1c3858c1f086e46e4a1688051f2e26c44e0473384662e44729823304362dcc64586d106a61e0c59186dd171e) (ReplayFast.packedGroup 6 0x27bc4f38989005e25144ad89eb130e00ec01f89e928161904618837313e249fc258900c943700949bc91370772078c3c682bb00d6009440080691dca0a842018bf921d23eec5e6898913d626044f4841514350ee612d802510020ee473188bb174e1e943d18687115a3d9c84a50439176310c1a3848f044e3d9e2229418974f10ec45686891775186622791fd0c310ee61dc8b3504b6009443d8ae11ece019c0c3819321d22fa478e8ba7089e1866009800f13dd0ee612d8e630d32009440083b90f1a186433f904322423bfc7b3819103263c743d287a309fe1a1c9479053042a0d1c1b29061082a3ccc916907f096e345a83fd40d16413cce59d8b4715c63ccc57d5053a12a4182821ce631ece019c0c3819321d245fc5f48c6f089e0aa478e92791fc2004c5e28091001e359488f80df1ade263a788c0851a0e3eda30cce63074e18648908f670322064c0c68347042a09ec0a3813d0cea2716078803a8c330e9c7318f6700ce061c0c88193031a43a4a028be9089e09ec0a3813d1e3a49e433a8619283e27121dcc25b1cc6009440087831e22414c821819103263c743d287a3175a1a1c1a383b920c2115c84a50538f06398c012943b2086019c0c38193280a31bc1dc50439cc64de401250158cf214fa788c78304b6398c01288011e221e943d19379175a1a1c0c88193068e41841b28391082a4a3491a887b15123dc65f88ac09ecf398c9bc4f118f06096c731943b004a20048f98f1d0f4a1e8c9bc82a90d0e158c345819103264e6481c8a23082a113c9eb8d6513122fc44c0492b9d4a30cc79d8c211f01096e012880104b522260478b34829f1d5c102820d0eaa35cc25c84b117a6015c495893712a22224786830f1046209c3f58f5f029e373c07180e109e2425a786c7ed0ee20b744114e6784761dc2725c8d30c2138ae3f6881b1ee22eba6fcc2a117f22f344e0450d816614326e8c199039d35ce3ab850d0ea9343e1b984211ae1322e3268649165131de5528ecd14d52fe61508ff2974f0aa4819493b82d201ea399c2d1059a0a0a119c161174e40ca10dc37d1ae5046e2a985570a09034e33783a70196076c5ec40a18bc614fa012c21b04661e1c3c49245004a2df45b98b8b17221eec0508b670236034c55f853b166e1ccc541864d0eae21ec0fc8af51a6247c43e589b5169224ec4e0816917f243ec2ad90ba97f305a47f983d305e60a8421c90df278d26d64fb89c102d23e5c62b8439086e307a399c025043608cc9228b7317162e445be80a116ce1e243c3811b01a62afc29d8b3713be298462f8d3110f607e457a91f10f961ccc5a48e07184224ec4e0809702d2031405380d701de184456d86df242e25a630984ed12af2ecc1a8493b8ac6129426e860f0ede1b443f188e194062802399c73313ee27023e5c2a903ee08bc123877115b6485c3f1834d082a2672399c169229914ee3dd86ab0c82317c2f883331121034e5b38b8b16e62e4492283a101a61aac3208c5f1ca607e42f883fd1ba1046e01280a116ce08cc5c5821b16e62e443dd8b7d143a277c53092450f0e141c586811b157e4ccc1f68757041a4a7c69885170d321aac35786b1066e2cdc4778bd30152252c30484bb0c5219a4329849920862d24307877305c63ca208dc02501422d9c1198b8b04362dcc5c88b7d248a1e1c3c4825502362a0c29d8b4901a6072c3dd838920a6193462f81f9143a277c53086ab016e4fcc2f88c21215e341c05483db0dbe0d1c7eb838f15b514ee0e587bb0712414c4ef8a610a0e1a0430580d3071219343dd86ab016e4fcc68388eb11de165c4b588e50de60556023916a823700940508b6704362dcc5c88233171649143c483a718be07e442e8b370d56190485783db02272fe41a340d390ba2cda050c71b046600945c5821b16e62e443dd8b7d13be2984922878904aa1e1c340929f18be34c40fc81551692034c55f887b041a2bd429d845d01422a0c1c1863d13f6244461088e1166e1aec331860901523d0c19b825907b61bbc8978e2515b502868f88b4917220eac0ef866f0096051c0a280a102262cdc35d933102361bec7258c1f086a327a08dc6911402059c733411381522afc2f4906d1b9a03544478067066e4f2c90b40d3804a05545a48b9104362dcc1198b8b18be07e492287870f12044c1d0811b150618f48f88e5307fa0d1c42e80a9166e17c434c933101a61b4437d8e25183e2b6c21b911681a72fdc561806501a5046e1d081f9172221740ef866f00962cdc0a381450c5e02a406180d70be233fc8f88e530d321b441fe901d0e8e27042e886911c3e48040b38c1e822700940aa8b491722086c5b98b7d04662e2c62f81f91a621c6c3dd8a1d13be298492287870a0e1e2412a8b0d119221ec42e8af5166e18bc9f98c2123e2044c5418389016e046c308860f01ba03643998c6104064052399c8eb17a614744b087ed0b92208208dc71b0a0e1a04368811b056233140de93a4816f1ad405b411b91d62f4c4b588e30dde011c08d4113874e19bc02587330da2184430780d709ba044c0a247338cde0e9c36e8e79068e02a406180cb0be201ac34c93310e9207547334155843600945b98d31172208cc5c58c5f253e1c6c3dd92450f0e1e2434086f50cae055455f887b041a2bd429d91f113ee1f2c5418911166e1aec3998c3e9223))) (q (q (ReplayFast.packedGroup 6 0x21320c4c025117641e440089e928321aec36190df0eee421c3c185d303121a1c980924e831327a44cf88ad082a110c910818884530aac0638025100209a4532822904661e0c188851f177e229c368870f0df24e74a0c91ed131e506c4ad898d13ce00bc4c3894513e227741be83ed066a0cdc8728cdd1eda08147b58f2517910c4640086bb21be1b048438321109908a601280c7055609a4188883b0a3e1c3ca0c86f90e1a41e440081e310821e0c4bb94190452102c28f8079121a44bc9bc490d8816200495588a890831e342ef884d0636493a41dc80113490c46012905304d30aac0f180c7004a200445c88411fd2102c84b878d06221c3438787091146506441d851f27f2493c03c826900d6057c0648609032a19f409580a684d3210c884829b04d120ee387870d21be1a1c980825a86233fa442081e3004a2004188901d177e1a449fc90b286233fa484b80c7004a22e43c6825508160aac0f1880110321a0436190df05623b94657913710762dec5858af3157a2d941ee837d196250540fc918d2206025c1479061032e1054229846508ce0f1456c842f0392054c63383109077009406381e3055622e47f490970f1a095434c880121be3b94657913700fe0ac483f86c3262248d4930887b0c9630cc66e883b154a2b74a0a851706fa463427f875320c228bc20a913522b6243460e8ae2a26f3c7412d483b90f620ea657c2ab21be3fa40638025081644240fc938f08a24b4489b8b0b15e632bc55e5137a4c21d5c43d888d154a17ac5605097804a031c7f4840b11720aac0f188010f06425c386870f283208a44d2851f12ee25d403c910900d644be0af80c90c12065433481e6a2130a6c8815097855625d47f480251002425c80e8bbf0d2242ce74a9419260d425e01290610556437c01280c71fd2102c3c188011dca08a4881829b2442463478e800f08a6286c9464fe9804a22e4155880104661e0c84b86d10e1e1c24a0c8fe9273a147c4c789e7131232544f84fe99fd2437a84bc8011fd22802119c2ab018e009474b823321be2b0c9ce851f177e1c3ca0d9419131a261c4c0900b13b9421e829870d0bbd41e6033806926f1414e40088a6a08732245bd5025a622325491a451f8ac6147a806c34f1f332b64788c87b158127ae00789dd12b626344f789eb005e25144bd4bad974a009250dc87b243220ee552830115b90aae063885e84b7004c8034233804a20047f44189801e49da063c85d004a200412d82ab106e20ec3f987d114ca2e5406389e9081208cc3c183a1188612340c48443068e085445393c50da20d060078013068108ce40089e9046640941138bad0f561584008854b88864f02119c40913d235d445493c527ae1054221800f20f1031e012825b10020aac41b8a65172a1f3c3e887f310721eb411987830cea286c7cc907f27da40541ed80c70032085428092911152229c3878073266d031e0638a6508e222a445390950da21c3c80680d71e22079c2a581949e230e9c7888142a01b371467f8b2c818f031c509856323193e663e88837100222a445393c50e1e1a1c3d582a521293c4613d834694371e0c400816127f645fc5f482a9112f113c53288a7278a1b44950800f0683447c7cc80908467009412d8801055620dc53287cf0fa21fcc41c87ad0f1a141c11988971436006426c9043251a40541ed8341009a19e4788434181960d04806504391524f1422b5015974e2242806c34706ca0e441dc4ba790f64d0a1a0c1f9175a1eac2b0834114ca2e5445488a708ae1b44346928d032a06f45d38f678e4e4c425d3c7572365286e5328a1b009a19e45d384d91e2314fc5df85049437286c5d3c5630f56425445448979002225c5d687ab0d0e229a532c709114d286e065918d02be029c34880d701e21b445ca9014912f200434c819103260d1c1b283b9072233cc45488a7278a3bfc8a184530da23c421dcd28d246a4984619875510f63bcc5178ae115122b0415dc4b1112d08ce3e787d10fe62004202816127f645fc5f482a90466113c40c8699114e4f143688709254248c4042800f223e21ac0488fb70e4a27bc4c3898124fe17c42b8892a8557096c012880107720aac45d89e928320aec3c18325109a286c0338bbf0bbd286e5d28a1a93d3111438788ac8577009412d82ab03c60ee43c682bb080e27a4532804d174a019489088011ece1e92532c0650746032c0ec904293d30aac0f183b90f1a0aec20380251176096c400877700d616e442285d30a4a14dc772928f172a27a450288bb221235d445488a714ca105422186d124ca003c7db940b0e4927a61d18495091a06f40e9844310d6004c007940b0e5a3eda155c3b904b6009440089e9174e019c03291210f4a0aac3c18d4d201a46340639315231a1a4405386d10e12035c80ac61108e10aae01288010f4a27a45d380652242019c1dc81e304b60aac806804d0f1a01947b3d0951ecd0aae5d38065004a20043d289e92242019c1dc825b05564036a0c870f1d2a1a42155c0cb00ca0aac98a80790d221b4438480a7172a035c077928d0c224c7a7b3c02520c222a47018e6d108240525d3c9e90772009450dd37910023b9478e87a325da158c8c693fd001e1c3c34849e98772096c01288011436019c032840502c24fec8bf8be918de105422787a305524f1c2b0856313ba) (ReplayFast.packedGroup 6 0x20bc779886319a61844836922d18423c942588be10e4e1c940ba81990b960d5c4b08a8510222f4a431caf916522aac43187270e4a20443ac81c90ae24fba547cb3f164a2cec4dd89ff15f62a3c6698a1122d23a8c9d5825e949720bc5254897804a0cec2a488f50df22434387870d13ce1ddc6338da91152004444b48f58eee0cec6148783004a418420a844d0896113c9e2800f11e932be25b87b926161ae2614c0250676279c3bb9061089e4f1463388a6976b2dac5ba8b5f165e2c6c5a08cab09ce12dc6c5871d2711279e3848d6d13cd15260128bb50df200945da870f0e1a0cec3bb8549108336a44354549818e009419d85490f0621042f48507176a1b4443b8c28976b15243c180250eee031c7ef8807176a41822a4c025067621043bb80c70a921be46578b7516362d04678ccf117cd1526012833b1082031c8f685490da2440a2a4c025067621048f68777018e1524657c87716f62dc45908b4717ce1f8c81c90788a932dac5ba8b83156e2c145af8b1b16822f9c1be87e300be22b481c8415239a1b6c7cd433b8eee0ef40638819004a22e42a486d10e120cec197885d172a20bc65785070f0624ac43b89db14322dec5b88b0b166a2d945a39125153e2844308838722d230847518bd326a24fda495cb6b16ea2e0c5828b5f165e2a645a0907527e624ac2f84caf972a32ac1dc87b7995e2c5a19dc0250a921c2436888b9018e206419d8b95105e1edc28387831d2e292c43b89db16f62dc45858b3516ca2af45a39125153e4e4c80b8811184217b47c04a4b97062adc50789cf160a2cbc83a897a8f6f32ac5258e27261e21dc821433b804a152438486d11172031c2f491110a0e1e0c61485070bd2409474b87090da221dc4ed8a5d16162d9455e8b47153e4b1440886351a6a3d543db89c90976253402b83eb1ed60cea614ce9716d62e0c55b8a53139e2d7c54c8b41152e3cec69a820b0c6a27243e28c28a22347b4881d1cd1edb21dc96c47f597ce139c7b68dc50fea425e5fe87728a93009441588b90eee031c81c85490a0e1e0c84b885d2206442481280250f06141c415903910ee276c50c8a5d16f62c2c5a38ad9153e0dcc11c877309da07fa519c89b146544265b58b7514a6283c4e78b05165e2a64569907527120aee1b982baa20740e45f68e0327a211346b484fb21a200545fb8e631ca9425e01280c70eee20ac2a487831fbf40e47ef902510ee2dec55e8ad9153e300c3c98d349fbf2e0c55b89eb960a0fb49c84549804a1ddc4158837108622e4063878d1fbe152442e9423212e27ac81283b9a1664c3c43b83b916c927ae83a89eaa12f2fb470186910d1e11341e68fe10aa645fa2a4c54910bd41d68888b828a9300943bb882b20723f7c5fb80c70d221a3c0b38f3f20ea152483c90248a932dac5c18ab7160a0df402f8548a0eb062430e903920e93f7e01288b9018e1a647ef8d4d212e27aa859c877166a2c8425b9248a12f425c8124a4b9496425c5c18ab714a6283c4e78b0512f62cba525c9c71496281c5b88b2b160225ec559509790ee2cd467b8b209fbf210c415802511721ddc06390df05623f7c42e8548a10f2c2c5b28ad9168e08a4540507990ee276c52e8b7b16422b645a38fe989ce1dcc5f387f50f2635bc3aa84ab17f9152645c91ed105640e483092d1082a11342278fe90a92409643b8b708a9321dc4ed8a1914ba2dec5858b65164221ac56c8abd168e139c864859309c62e4c11f8d710a3a12ac24e854911d53fa65ba8b4118423e6a7efd0df004a2fb47019039082a113442e8fe10b260ac43c692d11f3621dc0128b0b15b22af41a78b9301ae08bc0c486210c4e44f434b865502d24cac109803e9f372dac5ba8b83156e294c50789cf160a2d7c58d8ad3226a33745c9823f18b135b653293d1278a41844049280995f2da46448b3c98cf1f8c4048c1d81222eb6008800f0026447c5f3898e94373b742b349eb96d62cbc7408b1a93cf1c2453293c520c2202441d8fe092ef177437c938323ae19bca108fde921b18a45ca928f0e1228b4310484d88a621aa420c70914ca4f14830880910764a5c3298fe090771c240da81b103121a5a3bbc0c723d10ee65bd8b350c8230845b88cd314ba28644ed8b2127da4b642738be7096e1ee436f877305ca4c2c5ea4229839600720c4d3d12341031e0128801031220dc0638ba5004a27a4453870d1ada493a063c1890fa2009411480c70df24dd2063c025031220dc11487f302c22fa44008a650f5a031c40c83b9172a229c386870f0eee4e74009808510d63cbc008940b0a2d1dde387870d0d32386434383d3181e113495089ea877306243f9822902c20094400883714ca1f443d680c70d8628045df86950da21c3c9ce8563083a3cbc00883b9130e1e0c69a8f26883b11344d8807887733edc048911f002208ce64a898e845308a40c48025100220dc53287ad018e2efc45386d10e1e1be496f8783055621ec119928c855710745744229804a20040c4883714ca1f443f987ad018e1b0c9388471278a229c368870f0452141c3c18e9714360ee4119ccf310d508a69f6902520fd06261148bad004a200411488bb13d2506415580c720f2062428f8bbf114e1be41198783062209a44354311917635b2134c00f213e3cbc793898707ce3e6a119c025117620043c69087064a)) (q (ReplayFast.packedGroup 6 0x23e6221844510d520b601280c70f121e1c19d88cf105620b491a48e1863e122a416c73311621f8c4069019105a4074348908902ca056c2ad87a100ee01ac65992f2905b22c4406901921be1b0418f85e3105a18a471e83ab0096074c0a3848b0c060b54163853f179a1412416d0df063e0ac434c81970fc6117412a8ec507b620b447087ad10f61dc45778a2f15c62b0411f8823265a24e2470c6991d8a0f6c86f831f03c6504c47087a105ae07e49778c5f24c123863f1869702ca347403b482d872a122c0d4835c9057233c221844508f611dc009800f00e200444c380390036481462f47338ca64f448ee928f13ee14b44148e030fc620346b480fb035e4cec348869724560a7c10986990f360c7c16b83db08fe1ccc1178ec50ee22dea414c443107635a219dc33b23d11f5e0258d088f1b2e245b88d5f17051dee35d8c3f0cc647bc304433b818e00944058561067619d450b4743a46a2dea33ac58f0d1d0cee2b0802510161e8a119cb35168e3f0c55e40c7804a08cc33a8b8d018e0cec6ce40c7804a031c33a82330ef6420c3a187d7105220043e6878c8faf031c11980250cea4f143a1c025106e20ac3a1892b0f1b395ca0387a527020aa44864743906e3c744954675a46e08ce063877b0ef2013c012882d11c21b44386870f0e121be45cf88590cea08cc49587430fae1f740b08863068211341e98e7921f6062c0c788f9076a051a1a0c011068108ce3bc87cd0f1a4f9c009911f1f6e003c119809091c3031c416802521061de43bd88e112ee24ac414c7430fae20a46b393bf115925de01280c70ef61de4416908311c24f14495c8370e85238640087cd1cae501c3d28f1d05522384486911f001e02446b2898f1ab22602486c44f275a01da470cbed1fc120b6012882d0df2031c3bc8709173e1b4496e482d804a4184012882d20a647a244bc1a31ab921160d584549083160434b482d804a031c3bd8837117222ec41687791a9a47a440c8f1d23a6216c4f68841109a4a32420cba710f626ac4f98a2f15ba25ec570482d90b2031a1abc6891f7d0cee3c6919e818f031c012833b06ae36748cc878da3e61fcc0b08be88eef3674404844d147e0cf49ce4357804a4184063802506761134227938106ae4f122a4c56105764e845df43b98ac223821abc025018e0cec226844f27022e3441b8f1d233d0cee063923685771fcc78e40c7818e28e419d8025057622ec4f380c707721be43bb843b06ae1e343c1854886af22ec45687e316ea2d041ab8be715321e0c58d478d8df222ec85986991b3220b42ed85d513d222b4347844314350ee615d80250eee10ec19d88bb121a279c06383b911ea21043c685070a921b44386870f105e21dc4ed8a1916f62a7c43588090c1e35d42768ad906ea07fa2a4c8bb10ee2dec2a48a9e908323d421d88bb0f06071c85992c91c4e322469f8be6877322ec40c8b7514a6273c5978b4117062d7c83a9349176a4fcc2f884b70f06308454c8f3b06ae1b443938fb50e490d5e4cf88ad07722b4a19dc2bb004a1ddc21d8357067622ec43b8b7b153e1524386870f108115264cf88ad15b20ee63f18c0286af0cec01282bb1176279c3c18777087621dc5bd8b211ba62d1a19dc025057622ec4f380c716ea2d0419d86f91b1e33c458d433b818e009415d88bb1706279c5a08b6b0bd220644498b5f0c6a0cec3c6850710ba2dd454c8f3b139e294c55b8a970702082c69a8fe704c21f145e9805712fe253425d849918421ff43b7433b804a0aec45d80c713ce2d045af863516ea1e0c58d8be70fc647a421d88ad0da2473215dc897204a225c012877707721be4841833b0a92279c1ab878d0a0e25dc34c82ba90732cd43178b46857721dc4ed8a1914ba2dec5858b35153e2b6415d924886af225c01283b90df21c6c3bb833b06ae15244f380c70d021e0c8598699125618a48eb8839108a176ca1190e6925742cc043887713b62cd459093ed224a32ba043ca4f010e28da44bc0250eee0ee437c9083067615244f380c71032224c5b58b7514a6283c4e78b05165e2d045c18ad30c5e0dcc9f98c21112e2c6c3c1897715321a6411c93890ee612c40ff48978c5e139c5f384b7187a1dcc17287fd26161f1c69143b9804a1ddc19d854913ce24341dc8783112e24ac386870f10c640943688877262623d44ed8a1916f62c2c59a8b65153e449456c8611142245a47518c2101ce2f52495c89707721e0c2a4833b06ae0cbc3bb9025004a420c48689e7077a21dc47a89db143229745bd8b0b166a2d9454f912515b20e1c8b48ea3180630843f188ad082a419c9fb48f590ee2d1a44bc3b90f06141c2a48025067624344f380c71032225c368892a912f0ee43c185070a92009419d89e70eee031c841910887731524012833b13ce031c5da9025018e009419d89e70a920ee45da48638896441486a454990ba0d5e012833b13ce1ddc06388190a9223d4368870d0e1e1be4486882f112e141c3c18a4b06ae2da454a8b0116b62cf455991690c22308443186991b5248ec4e3c0110026261a431cb2b1422281c4e3924d0e4e1c940cc857121ad0d5e40c86f9121a1b445258e970e1e1c341ab86991b5248ec797801100263c9c10589ef207a404a1abc82f151e326c1ab8a0b156a2cb45818b5d0122204466982d92122183a1abce971936) (ReplayFast.packedGroup 6 0x16cc8664189831247a20fdc0a519d21a5c2c08690831307ec3f180530ebe031c012880b101a06243be877b0ec6352c414842b0a0a226450d8b7b10d62a7c4f383c29437203440587e320324d544f3c4531b6e447244cc679220120a64fb93d11ad206bc07d80ff00761a5c12887a103ed10ae80e826d9cc609b21e1cc0315b106260fd8025101a202c3f1805310b20624991805303f60094405880d10b24d6c0c4c3c31fc2398c3478691035e06221e1c0251fc220ec13684ff24ba4d72136c563203a4f6c89041fba3d2014c42c8899004a031c0a58ad904da2a7c1ba8b7b04721e3c5798b6514ba28644ed8b3513ce4a345f88b97168e1174215842906a20394610877322de1da41e1882903de07ec769482984720dd41a880e5085210ac66a83c30ed218340fe90d284db226401280c702962b64029877d105209b442c8b2116f62d1c2738b650c9629744ed8b35220e039c0728d7b208612a436d8bb30ee5226644c91e8940f13ec9474899804a014c063814b0ef622643be89e7172a286c5d3845d26aa21ec7dc8a0713e62bac5778a2f15c63c6c71a4a1b818e2264029877d004a052c46788ad082a281e43d8aeb15124f347b849e784da13ec6a58c10913347a4029875f018e0094414826d0a0628143ae88a71162474c4678445113123a69358ac900f12266008918e84db0094453826d119d20a62b0875d0f451dee42c805284f328bc846426d9c0620a441d844327a23f820a7c5611405052e8f188b080a7031c01288930d021e1c0a580530e361dec13689db143229745bd8b35114e1f8c0a78839168e30843b8876f04f213b44268ad9047e2ff48f48cff101a21ac0cb8d5c8ef71aec61f92cf2706069c3bd40538296031c3c3802504da2e244ed8a1914ba2dec5b88af316ca014c59a88a70fc63b643b8876f04f2213456c8d19047e053c5a384ef09da2ff467f86df07422eba0a7c14f1155014e1368af3018e2e240a5878904aa1e1c01288e90fc609e44268ad90bd22dec5b88b6514ba28644ed85071db21dc43b784dd13ce2d1c27784ed213a2ff411f80530856109c44c405396e2297450c80530a3a1efc4a384bb0ea9213645582fb1099279e329928e91d3052c45380248d73158450b447d888a4062136c025018e1e1c0a588ab114e053c17d87e3082a09e480c844508a609b423e92350ee221ec3b78a2f15c62b04277833b89da2ff213cc80b23d1053e17d883b27a230348668d68829709e45bd8b71004a053c45e8b0b02962cd4063833b0f121e1c4748b47107244946108b7b117a2c2c5798a5d1432276c5c482550d021ae43f188a10ede1dc4276822f213a2b648f4880d10d644e4540835b071e489a35cca5d1432276c38d88b1082a24e456c83732136419c00284b1245a4c3487286b89273452c228886a91d32dec32b928f0c42137406b876f0fc622c420a883b10d6114469c8ad884f348d48f48025029e22f40a5833b018e1e1c3c488e9114209e2207d34701e63fda13cc7e30e36141c207893924c220343f187711a621dbc11784dd140a40641ad8ff7227609e401d81f70f420a7c938933e881f195c60d928e858f265c163840e927321ec7798ae913562bbc5178ae115ba3a7c5718ac11e1a4fcc3aa862f18420dcc258909b0842237c4b185c9104e0c2c22f8fd70d6a3b12474c025029e22f40a5833b018e22c447488b1082a21ec7798ae9135628bc5708add1d3e2b8c3aa862f184212c484d8ac12296114484f48e9882a031c3c3802510764f4406b8d6908a209b643d8add1a722b020a7d1e9018e233c0a5833b0f0e1e24012826d0fc6203445089391712276c50c8a5d16f62dc45798b3516ca21ac3b88ed9032e1dbc698822f186e2b640a78d19047e279c5a384ef09da2ebc5fe83a1a0ae1efc3ab82b71045053e11784dd140a2d9459a864115e61a640a78b47249213bc276906d015208bc0cb8a5d1432276c61b8ad9176623a404b80ad157a01dc54083a1042a25dc025907a829f1a645b28b350c82297450c89db0f221174283825511261a044fb90c50c4e456c61b855b01ea01dc56c86cf150205c40c8819306ee25dc55e814f017240ea49cc0c7029609b4467845d10f624e24f3c691035e4f4249ccae715c24d0c3208ec520ca24e24bfc00f00223fe44c34977874208541a349398fc62ba44d58aef145e2b9c5708c5f1db214ec495c2bd211909b606388cf06760094136892a91d312c4474836d066a0efc6b8426d818e0cec136482d857a20ae0bd908c8a6b156c5f7426d8f12009441588b0829747a419d80c70f0e1e24012814b117a1aec61f868f0ab609b429a8b710e6634c43bd426d8d761a3c80e8c3f0f361e840f1877b20ba059442e80770816084c0fb826d282514d661f85350e6706c445845358cc61aec3bd885d03c614bc29a88b11f121f843a3841500e60b3c16981bd05060d9443d913515b9052e2f4833b018e1e1c283878904aa0094467845d0e6620b45c48b7b15e623e40a586910d1e156c45887e3101a1dc4435822f032e056c61b806b15b20ac4029414b91f22dec3998af3171211742f4850704aa437c158892b0fc620343b8886b045e065c0298c3715b1014e5a38b6516e21dbc27684ef1db21dc452e8a1913b6346411f8bfd1766014c28e814b123e251c04f84bb015e083c7aa492b9162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c55f8ef71619337e5b98b4916fa2d9c66f8b229ae31ebc6734d15914e22ac9e288091fbd338627f8c3098a74f1447c4a258ce6289261ac671076221ca616c3dd1f2530563f6869e972f057c053439390a60e4a4eac5450a8e3f1c2d98b971161270e56c8a9f258a30521d4c8bf0bba0ea44394393872630b431d839393aa0e4c71886590c4221ec4e144758cb2188423a8e309387394423ac8b514590e4e4ea83931186014c43d8aeb1ca22b8c45384750fc6362a422c8c30ce20ebc4394475918619b443983af075a013482d8c35147e110c84984750a86174400992b88727023c1c989d500a621ec5758e5115c6416c45a88a70fc60bec5f38adf0cda270c4228e51116a21cc3a4885708e61a646e58fc3076229aa605c37119b1270e1c989d500a621cc42b839d1412416c20a8d988727275445f8e7706ca023c1c98ef9074a0eb41d789c315d22acc53b83e718a5270e43d8aa51512328c56f43939cee275445f8053072619643108d150bba0ea64e1874d0e8a06340d481e08727275473b808f00a60ea41c9839d073e21ec5748aa51512328c56f866d1ae233821d4c9d51cee0d9443d8ae915ba2b0460583a907622a948058a8898172b8c57588bf00a629ac7e98adf0cda1774670874d20b6302c9e281ab1012427a4e1c8bf0bba270c3a2813b1fa2151424f92b899c322fc2ee874d0e8a063493881e100fe01f46708851109e1f4440b4e7793aa014c43d8aeb117e21cc3368adf0cb22b8c3388a6b1fa62b046b88e528e830c94145828d03e2436c115849505a61d026b8c8bf20b6321c60593c508a2114c56a49d5a48239dc4ea92411cee21ec6b891e89cef39dc31d92409cef215c7db8e769fbf19747f081b1036a468434b4fb7a482321c8f44ad5801e004c51a8ad500ce16040b586909f6b19cc0258d051a96151a7b8c7690c1d3d165c88eb1950642f455f4ead968e3ff45404e9f9d3e3ab43674e9f8b1e3a7a756c193031a125274fc58710a135666ac8b7a9c7b3ee45b24d85a3864b624fccaef13f22dda6b6c01715aa1a5a69ccf7515122b0469c93691ee134e67ba8aea99ef33dc5914c29964628a66738b6680a7014c3a14369882a3002029c05310a60da24eacd8523d121b6453880b109920ee6b4800f23cd0da602988551c7a34e4029924110da0da441d878527a2197430e8a2d116e275241dc83b00a50da671e886d248234e40298a290f0a30a454f8ad9157a0da411c91e91b0a3322614c0530f0a45d2514d24100a634e46148b71166a2c845a38a291af530a6930924100a621ec5718ae115be12dc7588a2997ce1f8c514486da482014c71e8d391ada21b474f905b116a10544538c290f0a3ed46ccd2ef10f62a2456e8ead154930a63f18a5f9b32297a437c00f130d21b6029886d27a2197407e80ff0c3a13ec27c8a2d1ad24cec43784511e8921b60298c291a1221b44558cf31a26114c7f04e9f9d3e1e1473b8fb59fd62bca73bd26125de1eec43d93431ced3a7e74f9261011e4bbc3dd887b187a2b7a7cdc6910d1e3cfc9194f71a5fe2e2a7a6cb21168e3c9c5f34f3b85ee094a793cb890fd22e4278dc8c309193ad61198a809d47163c3f04e9f96e235ec59a4e5796e24b143ab4e3d90ae014a050c03f00f60282614c0531a1221b46144e278022482a41dcd0910da22ac61488a71076344c17d8fe09ba712dc5914d998fc621ec5718d8b97ce2b7a6bdcb65168e18ac59084b71af5361645b88ab114e202c47c49c7801e271a6b8c8b71156229c22184451016427a6b6c8b7133d356643a8b7c9a73014c8f48c871a72480a6a6cd4d1aa722fc3bf8781009e0ebc0ef8671028a1d3477e81b5269d35361cc877f0f02013c0ef8671028a051c7a680ef0d7e035269fc1f10079342668486209a73014c8f48c8723c1348e43d8b7a9a2b19646348d098c3a3cfc60d4ce98d7a154c3474caf96ea326e43b8b7a9853229c45583c3191d306e34790c30d2d30463b4876e97df17c4286c0bb0a19249e493820e97af03941a7405380a648da56ac5af0acd27e65838ad513f22a6a5dacb4117e629ea5d3cc8f11552e7e582837315a508a65738add15822b8c1148a6a972f01fc9124a8f88a222c2527c07f002e15740b58696949716fc2ce8724945715dc5154a1b8722040a029c05323d127b62d985af094a01ea4f3c8bd133d226632d81008ec72bac5778adf15c638cc57641898e721a3a029c1890e36014c063802510b2279c50d875d0ec6216c44c87e3101a27b45c489db14ba2bcc59a8a9f10d62af40cb875f147e0e041588b0b061a3ad41ee8edf104611b42ba906f17ad246648c81ce93db20343f190190ebe28fc196840b05ae1e849e7868f13da1a5c91081af06c64d5251fc8bd1b09286e4058561029e49c434749e780a60624012877d0eba1dec44c87e3101a286c5bd8b2110d6279c51bcbe7168d286e44c802500a61d740c4877d0ef6203480c89e726b527b634b90dd25d5279e41d8c4713ce3cfc34b868f035e1ce463449e78c4e4e2c7f64899804a014c3ae877b10b6062442c88a711621e8c45e91d313da156c2b1889910d624e474a875f036a34549688ee5066e2eac03b4899804a22c480c883b1d2a1d7c0da86911dca023c34c807710f6029c5718829815241b23bdc80b1aa51d7e938905d0d1d10ae406924e8787) (q (ReplayFast.packedGroup 6 0x2e1456d8f4f1541473e43a8a80a39b37ac56c51cb9d0e10744cc8f7b223d472620e89991ef602426c6c0711ad236346b24ea59d4a1c942cc8e719ce21ff2044c3ed0fda022428b881d10361f0c3e084650e4a2f4c7c28f28a38f0fac5e951b59f7e0ab28d9c41f060a11aa8d0c4ed0edd29f653e92af11664f148c98bc4a33f05841ec51938e1e463e22788aa8adf214c2b7518da55e22cc9e286191ffa1c3c4554463904a0c1423186e30dc22ebc90389cc88c7118c395518b83861caa231c89d08c620924bcc97917a545d6410871d1d993d1e0e58f4719d9396618288228adf39644308f810ade2af443a8abf1c8a10743bd91431e5d45a64359143889e3dea437c86f1ef6271c20ec41d02d22fa27bdc16725163ab2437c44d23fa113c009886e9d5b01f4387827112193926226844f010909c62b18270883b2034153841d0ac61eaa3bdc70d133215844058bbd0d2e398c75183cd0f4d186622686188b9b2f9c3b78ed909da12ea2b7ce5910c21dec5a38b6516f62cd458589db1432297431d90ed1e4e2e245c891c3178e18ac30784ef0ade10942e6851d1ef623aa3bdce590ef621d45ef8b37161a2dcc5c586ab07da42ba3bdce5922863ab43bd8e491f7221dc35592b09d5b450c72c88611f023ee443b8ead22ea45a45b59103138d46165a09103223d45d65829103010945a675686ab07da45a28b7cb75220602428b4d0af11222dfc881897ea28739644308f8110ee2cbc88191430ef72efc3bd914d9cc63a8a8a1cead1ff9440e226880d14c53ab638791329cb3440c72c91430b4e16c48b4928308e6440c8a18e590b4e16c48b485ad10c23e048f882bb1e3a05843d686950d3221d45b28b3521da3ab461e914d164145a63688b7d166e2d245b38b910d5627d49398b23229b19cc3bf853d094e36e28a1d1031cb221847c091f1225f15849ff82ba9cb3440c4308f8122861c6472c88ed036606dc0dc8e1907b23efc34a841300ce063c053912ea287440c4308f81226645348999143183d45368c29143a3e244fe8f987d10fe62b0c70c93eaa27307940c593eaa26f2dcc55091c91a6a1eb48f9513380fa059c34886970b02386473186cf07ae0644511912fa25e159c00c82aca25f158c1548076a20711cc4308f81255e22cc31d93c5225e1b44387800f01223ff40098011223e00e48818e6d13ea43743bf8673147944be45992af1156321c8fe844f001e004c742512b892a0bb4247512990ea2b62892c6711df94446146828905d6094a7c0cf81246d44262ca80209f033e04239510597fa2f427c0cf09246d37a61d68de89e133e0478486f9220a44227e2c66d1f8944167c08f090df23dd2869c04d1dd11d061d687410015378e18d90d29a7723041d683251a761c640dc8de29b67213c6d98848a207406c5e290bd10d53c263a18f811e12440c8829109a67a2bd2882cf7522071c3c3869105213e22dc22191029a07110c68151058e1e1c3445b887b10d623e4881c8a9101a47a2880c3af0ce642aa87ecfc31505439e22190e69ffb003c0098ffca1cf22cc40488a8a1cb19cc02587851d1a1c640db81ad1bb135c63f28d70a1bb003c0098011131d3ff600889ee9e133e047fe8f0915e5435e3e691d29e133e047fe8f091f0218ec7fecffd10f64d0c56e83ed10a63b12801c5890bc53ff643d8ae315c24d0c7298ae70da23ff4535870d0e1e22cc84f880911520bb4801885315d1400e4fa8adf0efe38a442490031511434e3c0884897971a6493885f11dda0ac45e550cd8cde07543a44c638cde1774631503b91a2245c4a3903b0ae2171c25e4f519d3a3f645e98ed31ea13f663df8fd89f030e4c578887b07262e32010c0211f012fbe3178beea163012c858440fa22e103a564c1651591424e6b490929e933d2411550c58e16485275bc4051d6d3f5e1a780e701ca462a3adc75b1fad430e44d93f69c9718ac7254ced9d4a33b27c0cea51f0103ae3ad80ea86073d8418150b380264bea3a0c8c50e81288e0b48a22a16319a497840a180720282207c3a7081d2b263bd8ac8a12701c48c94f4980a23d2213cc9ab04f1354e6a98844a12310dc87e4f0f80fa484277cc79f1e1d28c64608ef890cf28c443349318e2224c202cc2a900b115be315856e92ff004c4bf45498e1a1522844c43f186d420e8998140a0f71c2486250798c6e42c2838c37d21913a460328e90883b203420e4a3f8e0a28fa7d3c31f1f4d23de9ce8bf68ca3194447b5065a4424072319c1b9254100b6319802c9de3177477844758dea11d25d0c32f1741418637f9128a0af0204838449b8ada126a821c8a52255376e0d38dda8e7f128439f4ddd85aa377281ecbd311d62ebc73388d093c70eac4f1503b9d9a1c9439686df03993b864758eef11a21b7c96a4d739ede12f220dc41b1dc113ae8728d73040a1ef477788eb0fd613ac468408b81761ab483640898112022c23650258dbe405e0e187269ccf1fb4733500b8fda08c43b84ff991d6256446884ed1fd53fb63f58bae9fd7127430786db0a9d28565c38a59142a2dbc3d78d728ff741647774425884a1fec44e47f78fee3f9e11f87709fa71f241804fd190f62c2a7dbc7cd1e393e7e458835d1012201c9ac4e77a17a0f748378b8c9ca318847cf862690e313744384d998cba18849f2861c99bf2cdc66f8b8a9b17) (ReplayFast.packedGroup 6 0x16dc50286c911820c943c08850801b0034920437984920a2a06ac6ab1dfe072c7b3400d801a15bc06a847310ae214c54284250e0e1c2c1bc883b90762e421bcc87516160de458a442590ae15bc212865d001a327c8f84a8590ae0034212856f0cba47c43fc8a85193d34e69ab83d6987b158c90d8805216d2c565bd8b0b153e407c56c442581aa00342b7847310ae214c8f881fb162a1c1c3858425107744dc60f47f9888e40aa212c87503f72cd45b88b21096e471206ac00d0ade30f442b8425166e2d9c3fc8643172207ec75887070e1603523fcc42516ce2cdc2b7800d187a215c3fc8f44884b10948f840d58cba215c1d8804b10760c6c89c8bb11bb2051c17880f1232203520fdc65d10ae07ec53c861d0c420ec489984f901e235a44d0831b048a2ec2212c56f001a30f432e88570a0e11cc32187f917b6327c385887515022c2c56c842508460aa4a0c8e210fe60f6c8194c9fa27e29e431091331ad11fe632e88570762012c3fc913f14f244cc41d47f980961c1c385883b20560c6c0398bb08c8719741ce8617193e0dbc53c80ff1ad1109640c8b3516f6276c5408abd16162b6450c8643084638841ed83e907d634e43688425113a1fe47a34d398c4234ec99d80fb1f2e48441798ff2987b215c0068d39166e214c5b98b23187a1eb48fd856f162a47cc78e870b183d34e642b8d389b1748cc34b4d399a72214c00691f10f0215bc4308791162a1c1c3858dd51c5e0ec46c58bda9c5f21d48768b2110d612dc815831b00e60a140fc8758962b44fc58a4d8b90ea20644ed8a81157a2dc45858ad9164229746c58423096e1aa43568e2107d23b2c3aa4e13845644426c5ca81157a2dc459080b91dcd34e62b7800d073a0dbc42b8617162a47c264fc617073a33bc3138e5106ba091c34b844900e605a49094617873a0dbc30b8a84962b44bc8998fe09413258c2e54617873a0dbc30b48cd8c3a188469d84fb1c2518fe30e86211e7e33da112c5450a8616142f1400d8c7e282400682250c7e28240068d388c7f282400683930da218fc42b88cd162a2bd477a8d8b16cd2d865738b2915fe29d46168ab0962b4c0c44092bd113923364668e288c7f00344298bdf0c7e480a56fcb5b16c22c546548b5e8c7f38bc9a092e925fe22043f489ab13e628bc56f863f15d128260068c9f10ae214c5044c9f919a15bc00683930e161c1c1ce8853193e461c8f8824906be03dc024835b05e60bb417d91d30f560a0c169868d180938be4408adc801b00348f84e1381261b8e34b8e130d2107ee3108a7903f61b8a64fc39d1c59185e383870b0c2e01c46774a858e0e1c2c94c436f888e327a1b3c36706de2a126c2c2210ed534ee30e8621094633de0498696801b215c0068dc886f74ee413a82d1045900361bd885324a6003266fd14d0d221a3c0b385611df23f8252bc2fb10291b8630e8f3f0d1d0dee00688cd06f638a437046e38c4229e4899810086f700341bd86e194ae2f7a231c2d508250dee00688530ade19841d8846306f61b843d6887516e630f459146e1855239ec3d285611e7e205417d93af0c39118e2b191df229a407434a8f4b2436373489c81410c3628142c684da86f7337c85a400d90a615bc1bd8bdf16e22c2c5bd8abd13b62e4452e8a191712481454f8f271a6a1eb40068a810c86118c590856f23be1b8415493b91cf61e941168561179e2052370c65d216a366486284471f2d003678b80f7073e3aec3838f9d00190dee429856f19ee2f7c4668b7116162dec55e89db1722297450c8b8915023c9c1bd86430396118c5908e2d073a3b649e18ad90dc61b8421191b3175e45d47108fff238d33de1d888cd16e22c2c5bd89db1722297450c8b891c5a3c9c5908bdf0c7f18fc231c5c719ce1ef43df846299bf03c40b4862318ae13fa52bc8751d6115be4308f810ade295c66f843b23962d1a66fca57250929f671793f494af15bc52b88c1103221847c08cdf0876463487393c51156464c04886d11b1a406c4fa8fef21ba440453e4cdfa3e237244308f8117c215bc52b885319be11cc3158d3b0d5646c443a8cf71d9a44045414d3b8c56470c87291011b09337e2b788611f0210d41cc835b06ba509403380690f9e4b1c8c1846922ca1e0469d908094af215c429856f10c23e0466f8a57116e10ec45588a90e1a204c17a92312452301a918c1c715562cac5988b3518fe2a32914c765087618ec1e883db23831aac44850e595b240145404cdf90a615bc4308f8114ae22dc21d88ab0ef610748c991c90da2481c009901b1ffa35a46c6800f13ea3fbc01c90dd178a0ebc33991e694af214c5ef8dc90c56295c355847310ea337c8e090e521f944a669a8aa094af214c6e48bdf0ade21847c08b7b1722470c7938a57164248a489490051502300c54f90e58f0a43947da5229873231c406b805aa44f158434a5225a40e3ab488f522191ea2d0290fc00f2433004490f52158896356a905cb0b24522e227a7cf4f16f94606154920b2302200c008816707ae4a6c73c521182d2116400793c707a6377478e520b900a0a9c8c05207883a00448fe8f7aa40b4dac5c851e18a6a01aa602c7e11d4630128efc5631a664eec1f0927b1a0915be42b856ea3bb1c3c48651d58e4a21dc75951d195b221dc5694a719cf201ac0b08a7093833cdc4e04f4f9716))) (q (q (ReplayFast.packedGroup 6 0x1cf43498ef52142198239ec3d107b20584344868d08c63c521cec39d23e119762d5853c873b214c42b837f073a15bc316865d1dea0bec330c7e105aa285c318cef91a7118b62b793a7275a058487488c108c614cc9dc90b48adf01a435e8ac289b7012c1d891e6873b0dfc26d866d10a6372423984250ade0e7495b85d12662158434c86bd24e2285c9448c0d0f5a18b443a912916e518b63c28545009621d487e8b48873b0dfc21284db10ae4e9c0b08dcd073a18b499885610d7a49c48748463254918b68c382a714c60f444ca8d528adf0dfc21284db0cda214c42b856f256e174499885610d321af49388a17251230343d68e570f0a15140258eb48adf0dfc21284db10a6215c9d38dcd073a395c3d6928706c619841ad439d8cda1e141ce92d310e60d74998873d144a00aa26dcdc90ade136c368862c873f111c53182a7132a32141b1835b073e393a26dd1f106fe214c2b788571316136c280850310ca407226dcf470c621a4c32e8ef509b60a9c3f082d305aa28149008ff3216918c69d68e4310ce016470f89b110ca26543184f479e8e1a4c32e8ef509b60a9c3f082d305aa28147f992b49e8f4eb4721886700b20aa44d8927110ca2654979498b86fe214c2b78857084a016435f92710542219495b898b275a118c29988c124d9219635e88649e3f45943f987a69d3f3a7c7a7499193220f441ec82cd1e3d3c5e78b87ad25121d923c5c8c30cda37a442290d28e6b175c39a90fb0f164fac0354f4585d20f42728c05100d64e8c8fc90b51ca2461a61ecc3d250640148e74f17a4a6395a13ec77f1c5209f45fc884f10a20bd47ea846307a1337e8508cdf08b1355e3bf8e2904fa2fe4402884e8d271af42ad86932142355c22c4f159e6e147c9bb465d88b21bec0b390850cba1d7a77ad1d32512116493886fb158533be677887516922b6c55f8c01150533be5c88cef15b13b9e00980111d63003c7424e9f8eca21d472b4cef9616108c6774e518ba213dc76e92ba9c871bec1384d53a75a020446080790c6347fc1b5c9fd233e14ca021cffd178a447c86e8f2f1aca19ec06f863101720dac0218118875f354c37d83ae8e8322fc3c08741186a0122694cf3d17a90d9e0fd8875161a2dcc56d8abf15420fb41b38d2896071bdc37d918695ef2c0c57d8be715ed328e33d89c721ba3ff46518f2e9c5b490c0354d8b88c6490a69dc07d01020bd44ca83d907a20a1c0b085329a2b0b2423183d699df2d1c9498abc99bf0bb44274c3d966e2d2456d9005150530a63e691f297f3021488f8c1f1aca3c545e2478b862a3f2a140c78b0502124a1d7c3af03be4492542c2a1137a1ea2532cdc90ade18b643a8b7d169218b46448b2293db0e74677807306b926b62b786bd21f6262c21c8437230e219643286b8931749c45fc8e1f10cd01665fb868f26622b0c433801100b209d416893b89183158c80e92711bba4a92433d0b50ac6407435e84db142e28144f6850290cb1f8c43a8b7d16922f9c5914661873e00aa32ed289054237741eb456f9e9a2dea138c27102ce4eb4945807684e301f403f8270884b059c2248fbf24e24f7a1bfc56f00161c241c98ffb10ae0dfc21288b31a2a4a5c4554617887622aa1bfc70910ce15744328a65115611342258c0d06fe3f7a2aec07f17da113c7bd915e884b01fc899437f8b5e362a005c00b24810dee03380650fc109464e78a0f14a62f52005c00b23e1003601f803b0c4d002e212800d0ade094432e800b22020dec383870b187a157430b89a086f7188453c8d3b01260dfc9d3801508720402005c56f04a21974005800d06f61c1c385855d10ae214c8c38437054e298ca12899500d2156c11687a923fe16344fb89ac86f7197430e862109f613e41bf82a922fa215c4299187086e0dec53193a9045a39f21bfd33b26123e5c21b8a2284a3002c212800d0ade214c46082510e0e1c2c61e855d10ae0dfc30bc011086e40aa1bfc9ad0cc20dfa2aec70b0e0e3e5c21b800e86ff27bc4c0898713160dfc4c642518ade3e6c73186170aba00641549181225e08b427f81f7246609440048d388abb15bc2ae855b0f9e362ca03803e918300342b78c29150915762b7855d1f35002e42b91f10ade23043858707001a0eb40e38425001619743c28e2d21562f7c8c3843706320a9c53183d1284a0f644ca83db090a156c6e68285144a4dc40fc87ad238238ba64fcc5f16e5002e2b788c10e161c1c00683ad1852002c1928781187a1984024828b051a01cc7cb8d3e98531c2c3838bdf230e327c21b8a6318524eba460ccdf118247c266fc8530ade00341d684250cba1e1453c90ab0c423ed404993a708724f22460c56f001a0eb42128f9b11822a16429800d0ade2a1466f82a91cf63df43d28561086e2052717cabd15b22a046ecc36b1a5d327e5ef9187086e0a9c7cb90b50ac62f343d58c298f5a1f8c58a887518522e2a58acb8919ce2c82460c8c1064a1e0474f4a858ade3414212800d1f3645349dd90b50c2f3e5c0b48439086e315c7f0455d8d9e058434b8e510ac600ea212c00d086a15bc1cc8c7101fe0d6c2128707268e265453191f0884b1094006843507320d6c8f8942500d2156c561858f1cf611a2212c56f001a0e6463880ff086a390c1ad861706de356c03893350aba13f434b868f02c21b3c2c3858b0b1e) (ReplayFast.packedGroup 6 0x1c3c033806905d621a446188bf076e031448686331d0924361e983d10d1a2b4415648c3809219c406291f71a711fd65bd89db168e2c845c187f515b122fe45f806b117e177c63387b511830c8414682d3109522fe03482eb10d2384c3da486980220a8c8fe83d08bcb21642f248679326006c4f8898f1c6626222f2c5e50e121d8e3b1887b2375179642a87090df247b436885e50d322f848ea91ba8bcb219c2f287e30e121be43b293e110ee46ea433c70f0e1a1c24319844d23fa024488f800f247243722f2c709115217942538765234e1d545b48b6d162e38cc5b545e58e121c3c38685e50d92024488f800f21ba004491c45e590aa1be446787db0eca1c2442e87870bca1c34281886710d234e41ec83db090611fc178805119f20a14439d39110ee395a434c68d02d2164403c90fb1ac5219e252868d0aae43ec1e948659dfe18fc1558ba910f622346bf83348c7f2d94579863f16150abe00a840b055d170683f8e752626276c50c8b65168e2c2c3938725204a07242e08eae855721ec15548458f5e208211ac2350f6b1ed4722423593b6297450c8b6515b22d1c5908b7116162af454f8b93258a1d6483884e3046a12d45ea4841a72221dc56c8b71157a4b142f5483b889a0cf23fcd0df0d821a2414c8e5b119d1ed643b89ea8f17074c6c3478197022dbc3da8b8c8eff2dc45f192fc875b437c360868905320c5c2ef83ad07a91d365c08b5f1a862c6a3a0ca87158117ee00b8169121a041c5fb85fb014d04ee227816702750abe157920c8e7b072c53547359f8e089236ec02b06c51b26386870f002519b6336841d1e5e1a4e386880b077119c60078013007119b603f8eac884b10748ee898d1e5e05a4212431395c62b045f98a6a85370a6c18982fc8cc33f4456e465993922f22318c70d0c61190e5798b0b16ca2a0431fcef7157918c6387924e8c5b003c26dc011243911d664291e8884b1c3462a43b38ac628d21d8c6970d1e061c52743af82ce113c1cf43ad9bba212a1d4c2eb1c322c421cfc07d07250e76585842315b10e6634684a4872746d41ec437f843245fa1b5cab306cf2cf45678c0114ed0d5e15087d10f4907ee0b481fb17ed0bae0338e1684fb2bfc5668b93156107ee4208d6683d334e4511413b820a07a40dd405980260044006404386fe010c23a88b50df2416c1c9844d089e11cc42b88530c7601649e28c8723fa004c4e3800f0276264c34987b51a6a19ea02cc0430c76214c42b847306fe1be41c9905b116a229c2258ffb08ea07ec33680590ba2202c2d787450e9a1a5c34c816922f24fc426d827d15162c0463f8b0684fb0fb413e4059889e11346b4800f00b2136c09d41fb808618ec429847306fe1be445a88a70fc60e4c82d8ffb08ea07ec40585af0eca1a3c57b86990a2d09fe43b8a9884fb1d9444841fb889e113460e413b889e113420a8f2f1b1a447c6008bc480b3113c22684151e5e39246c68091205e19ea021c37f10c211cc0218f090dea0e4a021c85310ae0dfc02186f50cb238c431082810276230c0fd8a7914621b746b4843700b107ee37a862105021b8479f86bd24e243ec13f83d1086a10dc31f8fe103be16943a6413b86fe010c37a86590c42214c0fd813b0efe0ea209dc04306fe196437a81fb14f218841408d6904fa214c42b813b22f6428417682eb119a3a7c3c283b113710bae2b793752512285c03284630c6104ee37a813a8503059c0da93a684fb215c6cc864301fe3e7426989fd06d60f420fdc37f00861bd47188f3f0d2e059c32c86e124e209fc35f862103f63c7c8f841fb86fe010c37a8e311e7e1a5c0b386590dc249c40fd8c0d140647c20fdc6f510ae04ee31691f080870dfc09d88c304fa010c36886f70df607ec3368dc9239a461c39a878b10d2424487d86bd0e9e077c61e41fba792214c42b8a650e82328c81591f0808704ec1bf88c310a6215c021866d1bd228c436e8059087210dc8c385d10e8a3c5c9384059a1f64e9c9d6828107a2059c0b086c90fb63942021c13b04fa215c1bf8059009e07ec1d791f1225e4dd43e8828123e610e402142818ade50920fdc85310ae016492981fa80b304ec429885706fe1d04140843923e226b402c428186fe04ec1d693a702c20a0487d806b063e3c6a140c56f23e109f61bf88c3086a0e64638835b050209f437b86fb268d09f61cc843506fe230c1cf827d03be19bc36e90fb091d0a0617882eb07b2124c0ef802a84fb0e6421a837f1186214c42b93a7073e373442281df0ce2353414081468277214c42b837f073a22fc1b386f70df61cf4212866d0efe17744398ee919be09f41d9813b1f8a0d5c938427d8efe337c6ab827c884b0dfc1b386fb0dee0e74429885708e610940fd88751075109639e837f06ce1bec37b839d117e214c42b87810d2601245fc831b084a198466f917b2142176c1438de305a61f7a330c31b0f02214c42b8d3b0cc23f546f14425884a40aa39ec37f06ce0e7458187f923e10d9e1b391f08cc30c6c69d88491c02362c3ef439fa74e00ac1ae4367873a214c42b837f225e15bc1cf937505421f449528bcd23e610342828ef10cc20d9c349c8bf0f0230d2330d12f17f209c4212c41519dd0e7e429885706fe1fe421280131ad2141426c89ed1de2328a1cec37f073a47c442986fb0dee461c42b839f054e)) (q (ReplayFast.packedGroup 6 0x47b436880350b86142c1a085128b872dec01a88550e121be48f68341246915763aa8d1686831c3c38687090da210741a0451399124c7a285cb2119122d1a1d6c7a70586212a11ac39106b900d61d680350d761a3c79f8651006a08d41d686bb0d1e30fc28589af0a2615744038ad5088a17022aec8bd114d144e4d788bd087605a40b388ad1dba230a285c035075a08d43b182dd917a185a11ac855233247a41d6803505ba217411a42dd987e059c35d868f11720b742ed85d50ace3b7422688ae85bb22e461f86bb23ae1d2c33393f0846b21541d680350d7630fc347816702462e7411a8ac505ba2dd44e78a5316822c6c5bf8ab7160a18e41f683370152138c272866714f62f9c06f90d90fd63eac4ab44e58d7621647bb860885bb21dc11a4123a072112c2d792d7132a0d6c96983630776048c3338608846b0eb401a8b7b16422d1c8dd88b919e100d642a919910ba00d411a90df05621a641d6850b0a26342431486551cea2dec4ed8a5d14322d945908b83157a2bcc5408383197a0b745c488bb18a622aa16ec5c70fca350c2e18f5b1a8a2f443968bd305ba13940ce8bae8a27142c01a83ad0876218c70187e30a261f8c42c867c8a272d945908b831712171c4228f408a1747a411a803521be1a641d6855d0dc2142c42c851310ee4dca289c855018e0eb48d2887716362dac55b8b0515a61ed428b830106421eb43a9851303f21e4a289c7e31c06212c20a85b917261db428947938ede1dc426e822f0fcd142e1d6823521be00d42ae86e110aa1a645bd8b6517062c2c55e837d15b220cc28581f916e231ec1108761153e117c80846e188961b82285cb0b157a0df45908b7b143229744ed860b0562224c3408ad9106607e463d87590eae0fac25a8bd311d625b43c9876f09ca142c7de81a30de520ce56c8abd161621540638833082a1d845c98427064208bc06b8d47265520ce56c8b7b10aa380c45587e310661dbc3b88c0309ba08bc54f87e78c4e187499581310509157642a88cf1b261574455844b191e303494b85af0c4e195467b414b8642087c1464035a3d2217442a83ad046a437c360803510c610ec9d683ff0d3246ec3f3814b1f764f2c86087e310260a7434585b300f63aa433ec7650cf9218e21d85c08fcf1174562885923da1d948dd8aa9234a22447798be110ee0fd45a08b1b16fe3acc6b78c2109ce370c786872d01ce1a7a043c16903f635b434b85a310960b0c1668ff2806b21548f680350fce112c42e88191126216404347e7875a1f9a370c34920723efc404880702ce3632043c6e110c64694043927d173a3bcc43b8b41156e2b4c2718c2117d639c2431cb7b13b629745a38b2117062b647f48b708fcf22c43f186e1a6de4c8a01ac8550bd2233c3708415089a113c225885d23362e743f38ac5006a301c8dd8aa9113646941f69135218e3b9c11f83371c4205d40e180990b263b5a370c3ad115508d61d6868f0d223cfc43182350dc2189c32a80a5035e024c88d903923d1170645d88aa846b47a443185c1075a1a443478bf702ce3b7411a88bb0876230c456423590b22154431885d075a1a3c2e0869102ce3b740b08bf7118640e44338415079a136c2c985531ed201ac1588235042607dc1179255234a1dcc43b91bc921b31d459048c3900e136a433c3ad1161218e2e083ad0d1e3cfc348885510c61b843138655035e35a404985af0295218e8f488550b820eb4347869117ee059c76e8867002216bc6c947e7958a2e4c55445c1875a1a3c79f8691010201f42e084430fce1b8431386551c0622ac049899505ea47a43facdbd1f751f9e8f4885910aa0eb42e089af0eca46ec6c987e30cfb21dc9f045c18b820eb48f4862d9012179622688b08b8302041d68855119e2e9c4534503889a22aa26ac0871396282c58c8b75167e2d745bb8b690b8e1ebc6a18d2b108a209c3958a2b0fce070c4e643ad8bca215406386f90e1a135486f87090e1e0eb445d83230c5a140c6d943ad8bca215406386f909aa437c15886990e1247b4368863305b20eb42e046338e1e1c342ef43ad8df21c34404844d075913568f4885509aa4662316c80911760c746d945df8d9218b226ac5e50e121c3c38684d5117610ec6d488a90a07024488f8c2321b913562818ed522ce3cdc42c885d02c2179442a80c70e121be4387870d09aa0d24225886325a6363444f86330bbe230c0354633894e131417588692025135625385e510aa031c38486f923da1c3c38686d118ce4c4c3fa86330bbe01ac26a86c9062e212c3d6919c8c67129c26282eb10d2397a281c8590df21c2442a885d0bca031c38685030e1e18cc1a488631b1a227c33e85df0fbe0194461c317118519f603482eb117d18ce37c870910aa21742f280c723da1c34281870f0da24c4c3fa8c670c66182433e890d0bbe1f7c03288c31fba0c5c1908d69262d1f7e386806b0fbe058442588470d2a228c2b383d905d21b22486c70f0e1a01a41758869117e1b2475848bf8e1a1c3c434844d1a7205a448646338e121c3438788550bca1be442e8c67018e18cc2ef898900d622fc4618321076926263868161031e1a5469c86c90acd22fe2ef86d123da4c4c3fa806b117e013c19088c31012004433848c39b66212c4518463178518ce368870910aa1be48f685e526261fd4063870d0a06) (ReplayFast.packedGroup 6 0xb7409185fb2331048e76481228bf72e7490f90c107b60cdc8d145df8ba216ac3a381330a7d088611082848aaf16ac25186e2805700ac8f44513a2be1cca272c3ab1c19133620a8bf2805721740154259889a490a015c8590055034600980a0815700d43298669002a17ea015c8552332034401a88550056437c36086011b2602ac22593ad1156233c87d81071f76204c14e91b68157215401a80d1005617e46c990df0fc61d9415886990a0e17a412c80ab119a331c2664259806a034401585f90c0221546c985130aae204a055c76517062e244ed8a5d14322d945b88abd15022dec56c87e514d219343b8882117fe08fc2df85c52766126425d8947129e139428e84f101560962266c8911c8a145c1fa8a6917c221dc4cd8a5316fe2dac56988231db234d426645138b6616a42894557806a00ac34c86c10cd202042f190df053211343b285571bce22422abc7651cae2dec3eb93b28057034401a88550d1e1a445fb81671b2616bc96b89950bbe3d0c30486530056204c64790c111560d8c1ed88cf21f6468c2ab8a6900f2384473e45df81a21a440b388551b261a3c2d7899525ae2fdc01a86690c12204c64790c111564d341ed88cf07fe4ed403c8e7d03f20dc443b8ab70bd62b4a1b8cabd0bd62b6200ec1cb06e20072068c85901a111d6228836281a321548cc870f0e1a177c42e80d1114a11d419e91e88f271dbc5bd447581a20bd4452847523ea1e4c8f4459b8b36126a3c9c0d105ea22941e883db07b2058434687650e1e1c344ca87e30e12468c335876f09ba129403c8e7d03f214cc2f5875726da2b3a335cc9b22dd0346068870d0e1e19ac3b1c00f107647a2335c70f0e1a19ac3a9c6c909b519ae06891e910aa11343fc88a88c67128c73645778aee15c439246158eaa2e622f3c03510aa0d8c823802b09ae348434a40d181a247a2290ce6d0a2714f429f804b0f11142e5678b1f06cd13963c68a1916e2451455e44d78f1201342a040d18c662174068411b97122dec5b887e510890346272844d01a243ec083d3eb1c59034622688a909ca1c3c384803500d2132c06886950aae046c45f83d907b611fc15182f100f209fc8d1835b020e2eac534833684ff0314334860881a3113427280691e9200d426588a910aa1d943ed870f0e1a1c24368868d02d2034425288bf00f20f6c1e584d309ae21ca068c4cb0b22019c3b284dd0a4a1484291860901a2144c5cc8a1f1a6a179c1e8847f0a160dbc13f45e78eca0bc4174828704ff09fc72b45138a26442c9a680d7045e18543b98b3e8a271d9428583d105e20ba41438e570c1e3a1a285c47f090a3bf2272c855089a233c454442b8fca2f4441182b72041043e221880d115900d642a810f171a00d49314341901a144c88a4035821e00d442a841d0d260b3e8a19380821f0d0401a810f059e200479842cf90b20d0408780350d762efc61f82cf2852450c0d888b10fc64c7499142cf90ba043c35d8035177e142c21588550682043c35d868f187e142c8f784e50cce012401a901d0f0e156c5df88b100e60b3c474924e859f1eb43f082cf05a60a1c2e1c2ab1cad142e42a8787021e50a401a83410d7640745df8a01083a142c47b9207084a21bc6c682a100e2024486e8671223e25fc4ad894500360db463f87570cf607e414390b317ce0b3425587eb07a210547eb410f90ba043c2e18855018e00d440083410bce380c832875309fe19ac0da8c308ea720045df85610d86437c83d87f30b4a0eb2335c0350682200470190651a12195427f8fe118621144049903e8bcf00d408788010682179c4584651a03a1a3c348855b02b61fcc74a45e7806a043c4008855018e170c42c85e700fe0d0420a9065088a06ac0d88453036a48ac3288b9d0fa23b940279277076a2194062813c8bcf00d40878549006a0d0408785e70b86200445888a71f1222ec80c841508a2474c5ce87ad10f64c4496d8add0a2e1c7c89a45e790aa47b45bd8b21168e139c2f380350682043c5bd8855018e20043b98733045e01fc01a834116f6200434b922b0ca2158c3e88ee5153e01dc11c913b15b1194634b922b1e6a1f44190884a8bcf215401a8341021e2dec2e18af316ca031c7a08b2109ce1dcc11785e70a9221aa2f3cb21143229744ed8abd135e2c2c65881f9258a0c6c1438285008201241cd8cdb0cd6427456c45c3806a0d041abc80106ae2802285c035083a1a4c8b443b19c06229c22288ce821f142c1a080350b860ec4684810f10163f842fc85d5a03a1a4427f81af1861043e1d885c306823424087850b006a380c2228fe10bf22efa1d8c5c307621f8c52f85c30e850ec62e183b1021e0d04285924f088a22c2280c77317fa35ba1d8c341006a2efc2b083b10d8214042f39290821f170c1a0803510aa233c2ea880b0ca21d4c4559065036a043a3a9c5c320fe170c2ea87430fc61d4c43d931a8ea7170c2ea87430fc628da328c50b0b8600d493485d590aa233c1a088a68b8700d428585d50b861f8c40591431ad2004c6708bac8bab00d42e1880b228602422e1c34110aa364a285c341006a20342858513888622c2285c855006a0d044069114822328645b28b21168e2e245f384e71b8a34ac2e387eb0a321cac0cc81110d3d0d0628980350da21c2442a86f923da170c28583412819144e37c88550e12)))) (q (q (q (ReplayFast.packedGroup 6 0xf6c17582a300a20bc43ef83630b7214e41db91112722048c5ad8a7719722c02083c709006a02d430486691c9e1134387870d10aa041c9698d82820f00a4386870f016a182442a844d1012041c03c886905460f6c4c882451081041e01a866910aa0edc3468029018e11344048019094a148c2958165049e04e40b0810700d60f2c65b41659182384a05ac0b51e86278469c40b5889a033405a8fc11a7102d606685ff01521c3c3868709005200d442a80c7233202d403c8e6d10d2150c1ed85330096134c9c8877f024721dc9628370816b1a3400c84a509ba1134387870d024602d49a6412389ba2154384868d019a17fc3879139089a00a440480350246093c69b8efd0a4e04e4083806b07964e1a09cc5910f5a1ed472b4123805221540638709019a17fc226870f0e1a00d418d804b1dd217640838533050e02d611787730cd5028618d90f2805710eca124029805600a437c86bb0d1e156c01a8859187e2efc33180a102be23dc05181650c124afc25382130f5a1572050c85d005600a437c8c3f006a216435d8bbf203a028442a8663016a129c97b91430ebe01dc81b81a7035e0a7c3a387490b7214c445e860711621e543f192e70776048a05ac02b00521be461f803510b21aec5df901d01422154331860901523d0c05a914303aa28fc0d881af0e8e22c462485b900a61f8c2828543009604e4091c35d251a27e493087bb104102d67978d69270221ac0089093007200fc2a18fe50f121cdc04240a180fa203414d812280532174014802b10aa028405a860106822efc965869084272b24976922a816b028401a80290996133c01588550e121c3438785e3001e107440685fd0c0e285c34680a7042603bc05a878921a5084e26785fd0996178c737827f094e34c4109804b1dd109ce1a8874115b1084e3aa875904264b1410587bb1571084e54f87bb1535028601a80290996130426784a70056215405082730c0217f430383410d1e1a4497b914300ee084c81b81a7035e014c14f88b1115618843f1879b119e1cd413d92e7009909ee0a08db709ca0d9423f848705ae07e43a18f551b96305c9b342738d260c4a109d3212455078e3aa850b1565028601a80290982133c253802b10aa1c24386870f0c0217f405081e30c62203414d827b0f12013439a41e390aa00ac01484a7006a133c26080a10c0e17f4387870d0e12078c39a803900220a9440687a50f5a1d5413f41e38996130426781e30f121f841698065256a35a485840d18e1e1c34139801081431c3c386841d240e21bc928886a805300ac01480a10d82437c01a82130bf2181406880170792014c208880b0bc6003c29e8f8b0a0910460158855222a22c40a78445001d034642a802b005202842fc82130d8200d406880530626178c29e84dd082227dc99d801107ca0ec2208c0a10bf200ac01486c10426034402980350626178c29e84dd21be1414a0883e58fc60b721e4c6932286003a196cb4715022af456c838319850c4e03f856114690b763b7874281a300ac01a8693240e450c0684213805621541a0416b876e0a12050c85d0141048e03e841d02d502860148691005621541a080a102ca3812050c03500521a440508f430c12194c42a802b068221643478d210ab640745df812300a614142a084d7007200440ad81b100d622c4109829f0fc64b9213fd2611e81048e01a80290d2202847a186090ca618a442a802b06822164347901d177e1e4450081671b2636349038f2d230a21bc158938110d6406c5e287e3194a0ddc017801b0f76048c04888210dbe3c344fd8f5e814300d4348868f1a4200ac2ad901d177e19a413f8609014203349038dd70c42014c0c0c5050a7900a60148181005618c4139c80d134908a65d08b9d157500a642e81810e1e1c349278855006a00ac384818110b208a4387870d101a09cc16e8015002e39b4014845119e602d446784d70bce400c23440298e1239bc5cb8028816b09246799047119d00a673f80970056203442a8709198e1c3c3688e6f014e1a3450183e1142e1eac20887ad0ad20bcc17490f1119e122c1b2923718564c4c7448eff1f3200a405a8313171228645b88b471fb21d543ab82050cb100a619b8eff1f320ce415e8029062721ec7128ae2805328645b88af3168e1d5401483e50cb10b7614d8e6504f61a543c4804d1a4218cc2a0429b80ce019450b87e10ac64be213dce650d2a158c2ad807900d6084c122933684e700ac40688550e1200d40c0885904521c3c38685ff1426158c2ad8d210c6614fc29e84d704f609cc99b930900f20784064806b053610547c484430c860abe5d0887b062508a633486091426158c690852083c311448a3401d973a00741148ff1210d0606387870d0e121b440158855083a481c6ce86c9001e447c80d8e390036251401781238056481c091885d0cd9048e015841d10d6363401a85070bd2216443790b318be08142bb89c90976251c7808610803b2ac45338aa3155a0074553402b806a00ac35d86f90cc630fc42c868f0fb6048c2658d9703c601fc04085d10b561d143a38545117a06040f0806b10ba012c19692e305ba0abc0b542dd8eca1f6c1e683c905ae1cbc51c412380561be435d8035187e198c30481230a2647ba091c03500561aec37c86630d1e182461f885d1e86177c054885502ce) (ReplayFast.packedGroup 6 0xa203ac0350052021c4ba80750d86041a03ac85d010e107403e801d0d2240740148801151e00d44d7808100ea129c26780d1173a02543298e030c42105417b80d7014a01e499b81f91eaa21ec1a78ac081a3021c20e8855246d025601a8075099e129c42a8029003a1a44043901d10022a3c06389af083a01f404089750bfa041c47488a7116201940af87ad107a0bdc03c89d5266e08b402581e280eb021c20e807d003a1a448f7802910022a3c4d7803510aa069c3048653024622c200ec0870e121c34387801d00ea1b2488f8e6d012902d61918848812b00a403a8801249600a46ba8d6510aa00d406388bb012a129c26789c70eaa1d643d6820b1d1619ea04ac0110ce200d42a18669178a0da44544075805222ec681401d90ba021c0148075003a437c3438e9080eb0254318401d805202542058035003a133c25388550e121b44063808712ea200403a80b501a2033445482ed05e6474c42787ab0f5a16e43468195037a18543aa872b16b503460148087100200d44ba8855018e01d405a8cf3012a102c00e84c1099e1c3c0f383b704fa01e4a0c87ad0b86369c18d82450a620a2a05ac7f300d60c5c4244075805202542058035003a1304387870d010e25d44008607020e01d40f3827d032a01e434682a50f5501d604a8855246e00a4043803512ea041c03288010272007430380950816130426788550e1e1c3438486d1018e02d4a0c884b11d21e9403c822b0b7214c40ca80751c8e06f406b80ef050e2e741398a9313a218d439540b58052021c01a8975020e01944008139003a181c45180950816133c42a80c70f5a02d400a815f04fa029c115869501ae049c09480ef0f3e0a345ce82fd045e09ca05ac0350982133c42a80290e1e1c344008079054a4cbc125827e812b00d400e84c1099e129c387870d0e121b4442a8029010e1e443408777083a481c1e4886f084a38e46c6901b10d6447c0488085128a00bc4ad8b9b07da1d5419b85eb0f8a1f1c7b58f25040a3fe200ec70f0e1a215401480c7010e200405a801d0d86437c06888590d0e1fcca088e910f4e3674038886b0ce20254161828704d1007605a870f0e1a493c00e8029016a1c2442a8087034e33cc6fa8123882a190c1578f88803b02d4387870d249e00a401a808712ea0074083c7f3260900763878087034e079c01488010272228c05a840b0e122154063885904fa040c091824f076e331c205801d0152065434687ab07c20bc43d6810704ff0aac946427d82be3ce20d3c029006a19a430480cd0fe64bb49bc4139907e0ba43d240b58e1e1c3438486d110aa00d401480c7010e1ddc20e920707921b2480d80850ce238e401f85410a8616e43348cb91789021e42e80b5010e47a443180288157012c3ca4087a3d200d405584c1016a00a404392d71012201c34b81fb02ce136a043c0350156132c26784a710aa00a405a80c72072069c36190df0c0607940438139053e09f44584087a07200a401a827f089a35a48a4917902123454043427fa0724eb47018108834f02d481c80350156133c25388550052031c34786911b2e16ac0b381610ba645248bc81a725c609f620a827d15762d1453f8ad717422fca13ecb9d06d64a547418e611769069e33481390a8a02a402591c523322a5c3bf413b8aae1a5a055d1e9016a00a442c886304fe02d442a8029018e069c13e86c321be1b8414f80ab053a201c09d9218853b215401a8029018e02d413e90df0dc202ac0d3829f04fe079414e40ab805200d405582d6853b0edc86f86c30d32031c90c85d3053a0c8442587ad08c60b4c16483d1050a3e241178410853b01342a084f7007e0a741888abb16de1e0469a8a9c862321041ed87b507a210543b0427d84fe02d4347869117ee059c13e85af243109f601a802910aa031c05a827f0622194c314869102c2059c5fb868f034e141c2f490391162486420a8f89079a174c2a98f690b562e8403585410562013419092f3109608bc3d6841104fa2d1453f8bf315ad09f61b3827d065a266c35886af234a1dcc3aa849909762534519805688234664959832c834f02d442a80350052031c33482d7034e059c22781e50d2e22ac2ab88310a790b5e0fd816905ae1a5a0d3c0b5005200d442a80c704fe19a418890df0dc21b0c34c81a683cb113c45841a78cd2079490c85d30a8e012c0d39149076a02a40848140834f069c3bf87b513862af2188c68f0d222fdc0b38edd05ae00442b3803f0ce2176472642d78ba6197213fc27f23d10a7e01a8653119904e60f2866902710a6e3348fa284ff00a405a862c834f2aec5c687810a2e2c2205ac85d034e02d4386870f0ec509ee025828682471144091424f95762bc45a28b0915ae29fc5d08cd8834f1c3405a870f001e47a400b8029006a05a479b844d07a6159c2ec858325860baa05ac85d0e1e1c3401a80b5094e133c0d392588497114412582fc834f00a44048311016a00d42608079034e47a2109c45104960d8a0d3c8550052202401a84cf094e1c3c386844d10d20a8c1ed8991049609149cd416582821e5402583b4816b1c3c386875310b202d48f44139a1620ed40a040b5907600a44048311016a47a2091c1e11b05041e142805105f902d642a91990052215401a80b50c12031c38486691c9e18a422688090da2041c69c8fbf07b2)) (q (ReplayFast.packedGroup 6 0x171412d832f034e183c2768c2119fe048c04a425b95b2276c52e8abd06da3d4c1a688eb077e08041b840eb803a2222044c035083a19843848035083a11c400e86d10e120b6401a841d172a3e04044824b069209fc3a1825b1032059401b84dd09de13b467f80d7042600744178c4f08a209a41498a1110f6035c3c88273222e216c54f836316e20e1c1178e9d060e3b2c075427381ae0d2416c8abd04e639dc7718d908527107492d425b95ce4d0c6838a2f13e6059427785f119fe409412d427f803a00d420e888884972224238866110320b64125874302ca00dc27784ed189e20bc13f424b95ce27cc5178aeb15e64d0c0b284ef09ce4114812872511be15dc5044089972a0b644678cf30e86092c0b2803708e213bc2768661189e20bc044827fa13a09f643d8ad88113313c5738aef15e64d0c5089045204a1c942bb8f5f01121f0c80a424b964a092c570427386ca450474b4269812e3c9403c85f3094e281212dcf251b21093e01b8b5d159a13bc276909c809b19e40268a3c84972be451d89b7158e4b341b9834d069e08f407280e71ee108b61b9834c806b007402191990e124884384801d172a00d416c86d1045a202445d831d018e35d442785b91be6092c5af90750e49092e22e8cff1f0a183c43b824596f62d9456c84ef0e4a1cac67e80e70d5a1a7a116c709003a2e5401a844305b21b4409c92a903cf11740f38a0f16be2dd483a85f119fe183c393810d09de06648a841e799fe183c41781e381ae313c43b8b7b17a23afc043cb7b010e2b620d3c6ad1a3617c209cc01d1be5041e5bf90750e9900d600e8043006902263558a11204a14741f788ea806b47a48cc87092442007401a81a70a0e1c245ca88190da2022442d844d1be60b64627860f19fe3e14417810710ee2d7c5828b6b20ea28449f98fdb1441041e06b82d917062c2c5bd8b6516e228442778cd3020e2b640f0835d06c62a7c1b28391045e0c1c6768a80820f13bc07280e7175e1da45e987b9020d022600e86d1006a20643848b951be6069c28382d90c1e33fc7c2882f17c2022435590450e4a1c9c2bb85950b9606645e040898e1200d400e86d110322e546f98c4f0c1e3e144178be119fe035c26e81a70a0e0b645c18abd16162dec5e384ef09da078c5b8813915b203940738bfd011104e6386844d042604e41b1807905e2130c1cc83d883c7334c408805717a6258c5d785cb2315069e8cc801d0da21c245ca8cab0e121b447b641658c1e11c209cc017003a05a41d48d38806b0074021803480eb0c3454f4035a33201d442d8034812b33f407380e5175e23fc4a480bd0be615dc25e408798420cec5e840358e1200745ca86d1105e00d459f89bb164a2cec5a08b4321ee2bec59e91a71ae228446a288451db21ebc25885bf104613c41859130806b00743688709172a20bc03a832f05b21c3401a8087189e183c67f8f8509ba035c04a8b7f16be2c145ba8b6b1422308474e812315a611441ae911707221e2433c804d0449048e27680e701ca40f43b487bf020f080c3ab4095816a00743848b950da201d4197808719fe035c3078c4f105e02545b48c2109da2f445fe822f08ea2b3a04ac01d0e122e543688075065e021c67f80d70c1e137462782d9006a20bc5ff84a709620254083845106ba07841c887890cf201342a14107910a2bac0838ac0812b1c2400e8b950e1e1c34226887701ae2dec04a810798424412043cb29165e2be45988b2d16561ebc6af8bff0fca2f442e68cfb104635ac4a6830b124d00d6417802923361edc26a8cab186600d43078cff1422334c6108b1d09da1ebc3f28bd119f6208c6b58bfd0616118203ac01d0e122e540438b8116c62aec5848f81077a007459986d10e122d145e382d90d02183c03a887721d501d65c38b6f0f5e2de43f28a5913ae28544088cd30002015c479895d12660a5403a4087810e4aa2044c0a50ed22ebc1498088816b21dc5c440a589de2f1c27180e50ed22ebc0f7820101133b4c5e990690e49021e38480871b3e021c00e870901124c9c3688b95189e183c7c2882f1b561b4467f82d9014a2c145ba8aed06fa0f7427784ed185a106c19b909d01663642052c6d119fe035c6cd8bd109de13b4442822f17fa11d45604089a6c22b82043c44d003a1c24368882f010e2aac4d189d9156a2ab48d0876f0ee213bc67f822f17fa035c1b18aa2810f00743688709172a0b640438b2f16be2d045828b7501160df45af8a0f139e41d45c18725204a02246308f5e810f1c2447a801d0e122e5404386d119fe035c3078c4f105e1134387870d10ee326c5e884ef09da2ff404ac8cf21aa2b62043c01d0da220bc2268709136e2c9459687e517a2351427791a1045e184406b8bfd06c62b1a03ac7990b361d5201acb2516624824587402995be2ca200ec0350052007437c88b91b1d007601480871002215406380a50d86437c3f9801d117602d200ec85d014a437c014808710021b0c3f98ee5282201d400e8855006a02540838077246e048c32980fb0c41048e45884150356114c5248b9d0246190c8068eff1e66037c78841238cd203140b24107810e215401a8029018e007403a80a5012a200486f86c30fe6041c772825a820f174c2b083ac81a310ec80c40a5810e2efc03a801d00522004328886b2032021c00e809586ae) (ReplayFast.packedGroup 6 0x41142f8887714a62dac4bd8e9d1fb612dc01080b1052b419c18340b186e61aac7ed8e9d14a617c4139841f1e52094449080b10529079e1b98033189e32bc1de92a9006a29745b28b8316e20b5c1398cd30fee2ebc28e81e703c60c6c40388b1082a419c23290c3056e1ee43ab431b80aa00d44358317875e059c00c86e2860f3a747ed88dd12120d3c5f980e501790bbe8f49221003a2e5440c88cf1be632bc0978c4f05de294c5af907517062c145698b9f05ae4094183841520ce402418887ed04a212b484d4311a342426a183c03511550bbe5f082b390ee0acc56c40a585ae09cc627808b04961e5c052823d06961fea052cc4f0ee6183405242d789de2592160c23f083e0d32159c7e51ec230848d08bd11c66313c139823f17fa2ebc67f890504661ebc6af8f5108550abe4e6846484ff3d846278823104241a44e6423581e608d2019c0370066184c4ff42138a3a23440728384825f00dc019910713fd015600e8043006a01540978443116220348cc412f80aa2e3401a812f089a498a097c8ab1162202446740b5802e02d202ac01d025e084c160827f055e203402a803508e2380c86b82b285832b843208ae6842709fc157880d00aa04bc2388e0321ae00d4097827f055e01542388213056721ec4068e0300a6419417682f7082a26bc547808115b22dc4585928d06e60d3c06b8c310c4213fc2958523050e32b48874213806a203454789af1c061054075801d0e86014c40c89ab13e628bc579934315ba2b04574837327e63f6c4bd82130f5a33ac814875684272b9c176807d0102506491e884b04263cd42dc89b30e5a03c439e42af806a0d0413fc12f23d1084e03e83b300f105965738acd082e2bfa097c055083a113409788091c064882097c44d083a015403e8081006a488470188ab132a0bd446787f5083a4aa45f08035089a007402a841d02ca488445588cf1c060bbc040807d132a1f8c9d682130c823d8413f812f1706216c5698e45020f007483a803506da3bb44e7801d0ede1dc426e8c3121a2035c0838b1b069e1674155c1a509c104be9d688771a8a479426e885b18621874080812f075604ac141848b03f20f6c1b8427f8eca1dbc26e90d10cfa2c52109cac7038e300c5464165883a32ba05ac4f921a1015600e860b00aa3e0420e919880ab182c00e8b95006a1a0405a8213111209fc40489af151e1d0c02a887b101221dc57687cd23a622c202ac60b05b229744ed8a1916ca2bcc56c8b0b06e6105c6058db1069e09cc833823d01ca1da40b286db0a3a23c402a891511d6027604e8110853f0db412bc85b1579092e883876d06a1084e01a80b50c1600745ca82d911261a0412b827f103220244d78a8f23d21e44125874304260a767dc92611c2a411425c84b70d5617c47c286df0db6313c43d8fdb145e2b0412f88df06e602c44ae829584b625a2109ca5d13b628645b28af315b22c2c36d86df1ce2084a13fc035016a0d048f44279a7e6317c29d82bd10f609e212bc0eb016b00d422680b5101222c20f3ccd31022022c5e941e3989e05fc47582c1057a1d5a05ac01d006a1074226827f04ae1d443058b9505b232bc14a8be1016a2dfc582841d003a294c7c28c4f0ea200d422682d9184217943f191a117ce08cc0f340b5995e02d461087e51c6635148d081e2852b00d4226845d2239078e7c28c4f1ec208cc0f1861084af0ef43058b9505b21d946278caf17c20a5422e825714a64d2483a8b8316fe2dac25c88910eae14ec0bf892a84af02d462787e517a221dc12b8b70852b113488e4293a4fa2c2a13fc41d027109ce36f908e84b71b7c30680e50ee6096c5d942579ec2357c3d78cd303da208c12b82b7061e235c49b808b04d32414107425b89623faa127cf85189e2d745238ae7049e183c8838c21112d09161ad8a1b06c508ce36f88df175e25346b9922d0e3a4c947694213a34242720d3cd21229d048e27684ef200104461ef846505660f1202ac8f11212015435485f11e1602f40f68cb0806b0074021870f0e1a00d400886c9001e406c384911f003a1b446ce886b281604346c69018821b024400e8ffd0022003c01f895b128a00bc01c810d0112006c063862b13ea17bc86e84a71d861502044c62b1a8617bc4e485770be233fc3078cfd1e4a1c9c07384ef02ea1a7c0448e67000d0436048862b0022003c01f895b128a00bc01c85f1208a33fc4fa860f1e4a28443929025094e27242bb90dd09de16e42a080c70036022400384bd1cce3b02044c0e509de13b40738bb30c563a7409187ed0ee100d600e8043006a10743848471006a04441a4827f083a1c2400e8f81172a0b643688e3d01121aac43d85f10c1e33fc7c2882f0e4e2bac79284ef033204346c840898da200d400e8709172a022420e8f8104fe044471e880d1aea117416c8b8914ba2dec4ed8a1915e6183c67f84dd09de13b406b821318fa0fdc1348abd153e3d4c1c08ed1034e1aa475c8ee1078207f20d3c9db0466234a088c035083a1c24238827f006a1074384801d1f02022422e8b95101a0b643688e3d022222ec18e80c7109e16e43078cff1f0a1c9435582448223117416c80950d5621ec4f98aeb158217c43078cff19fa1c9c27780e722a102565c48a5d16f6276c50c8af315b20444283860f19fe30842768bfd01ca039c12287690a3a))) (q (q (ReplayFast.packedGroup 6 0x35409c89f71c061f8c6a5845d032e1d0c44482dd006e13748ad907b188a135c006855b01ae06bc34886990d9e05c40c9819112ee053c8ca887b1ec2276c5b28ad916e238bc55e836d1f5a3bb4275414f95ce2bbc5748af304f247aa09cc01d0cfe342206ad143003a03d40528c310baa13fc7318ea322410276045803500aa013402c914304b606d461884dd0e8633d400e804d006a015402c808b04b606c434886970ab61b3c0b8914320ca06d461884ff014a29b4310862901d61d0c283869909ba0ec440c813901aa027209cc04d006a015402c808b04b606d4310914320ca30c427f80a514da00740d886911dfe1a5c2ad86cf03221054295805326c604e47e8887b251a053c10a863e829f0a540e5822f0cca11aa09cd0651f16003206ac99b1dfe2b9c4f98a2f15ba2ba457980d50dd61dcc7ed85a105ca097a052c0f520c502763b78aea812b1dbc691408b811647a2014d2a90eca00a49f0882110ee4ce2046c1b5036204ec6184059801e0162045c04d00aa00d40fd831700b1013600e80a51f0200d404680a5009a202c4cc856100fe053c3d59095002a28d2026c01d014a023402a8035009a022c04a8441049e22c43f18471172a22240298743013a4c44355887b213e04e45358fc302a504e61cb8db4813b2d94579886b171204e442d809c82733de43b88a9f045e422204ecabd1ea6065c50c89db14ba1d4404e86a91b6e2a0497a8383017241bc69784a702720f8c0fc8e1b060502766db8eb4812b00d402a808d053a022e0528471003a01545ca808d014a0274026809508fa00745ca808d014a013404e8095006a22243a18fb910f6093c22e8ac115de388c35589f313561d4468c91a10116054e42d8aa4812b00d400e888908ba23e412780350e862d9416b8ad913b629743a888b10fc6468404a829f1fad02565c491a116ca0b5c56c8af31432276c52e842917ce08cc04a409d811a013400e80a5172a015401a868108e222243a1825b08aa065c04e8fb910f610543a189ab13e628bc56e8ac106e6216c7c481e707da2f5c8388335047e08f479182d71e0902765b28b0b15e62b641b9809c809b0294046801d00aa00d40a982ef0882093c45887e308e21d0c444845d00a6078c43d8b9510d62dc43c98d7b0ee213741178165211236dc02641e383c62b9a177c03500aa02340a9829d814a096c832845708a6401a12dc8b1219e22aa0a9c01d014a02343c8805511261a040a9825b088a406447c425b814a11c400e8035011a1a0444980550f2202940a9824f01d6117471e81e310f600745ca80a50e8638f40f182d7189e04bc01a808d0f221a0452e8b8915b22dc41398e9d04fa025446f8baf12ba096c88384ed1c4634641d0427d8fda3f9a0f1caf32686078c836424f91764c620f1cae91d8a2bbc0bd827882a72e5423887431112054c330888903c602741b9827c813b313c13e803305ae09cc20b8db11136419c1a7823f047a2ebc0728913013a3c120a9c1531599078e57389ab13e628bc57993431582427c57481970be248b425c8fdb05ae0bbc127841f175e14745e981e3142242bc14e42ef8a763f4a14ac22d04f9093e57389ab145e2bcc9a18ac115d20dcc14a85f083cf2e74664834d1e21059680e8efb1409054e5ae8aff02ca093c1b981e682230d3c07288db042624540a98110814b023402a8035003a029417782ce814b023402a8035003a0434052922505df202c2b08bbd0d2e398c0b091e0821b0d24225899904e23632052c08d006a029440585491b250296052844f0876105400e803500aa02345ca886b1aca003c0098011203602447248945005e256ca05810d0db60bbc6c987e306210bbe227886b003a186421d8e4906e6105483385f1001e0044009895b005e251440c8fd31e5e0c1c42d886e856714d436740a5806a4eb40468271003a01545ca91c9133222c44558ffd10d63594009801120361f8c4008945005e006ca05895b119e48b422e906d1ede468468c80a50ea2022c42d8f2e814b00747fe886b077a21bc4bf8c5f0a7620b4448408da33247a4052808d006a267c45d84411162457c9d682b3045e1f8c16dc771195d0ace220903519f1023604691e88527278c0f88252811b488400e8035172a02946f9843b052602342e092a6811b00745ca80a51be60a4c22e8be10566216c355887718a241b46578e4500660b5c0468ad3017602cc044836d04e625a4306876f0ee61fb411e8f050f860fcc44842b38d5620643b292ad20da21dc8d2889105ae2b4c5b5817b04e63c3462f84b9057a0942149c43b006a28645b28b8316f60acc2e08b88842723bc47588d9042603947d64139866e0ce41f185148117022c776903b0bdd029605291988163114c11a40a5a3d202941a48055006a40e422588ab119e201c6c68167274d02968f4922123a200745ca82ef02720a4c05892a9006602945f086ab011a21dc627897b056b216c55b41e7847e0d32052cb8316f6079c1b98b6504e60b5c52e8033189e0ef401a86810fee2ebc485892106361054190906d0be61a64769849b17ee3da47ff81eb056a1e640528256856b0b6c15a846486430dcc83382d704e61fdc5d788ff189e426c5f980032342029405e431b900e22c20f3c055006a21ac0b3844f274d02c614991d1195e1a0401981e706e6313c6108be10d56) (ReplayFast.packedGroup 6 0x2c4560408d805222f4045804d0df202340758b7501260d945cf8cf9196a40e2049c01d165e2d04317802911722dfc45e8b0514a6273c2c986f90e36224c34081030eca1eec3e187c11a4e2234805811b020e23bc4758ad3129625ac81c80930fc604a68d084bc82372c1476f82b482072d0403f80290df20274569844b20724eb43f1877119f608bc54c8cf906c60e6c081409d803a2cbc3178a53141e273c2c9807f20be046c34c86b50d66223c9e38f69020e02740f5900904961084072834b0ed21dca08dd05f14a6273c44883f107de041c83484ad104e117c7eb410794a6283c4e788eb04a2039c7de409393ea024c6b740eb90ee022a049c1a30ddd023601488b90116013437c881303ca3b9a045c04d00521be404580eb188e229c0468059181a16bc94b83c318621a5c32d844b012503ae8f4804d011603ac8c993c510d503ae01486f90c2e03aa045c04d00521be445c88bd01d60254289886b23d200a437c851302d2022c080c44b207216bc2d9938b26a5022e04584dd010d03ae5c18c0917122e0c5bd87e5003a1dc41178b0b168e2cd441c876f09da46ec50c89db14ba00a437c871b0d0203ac56c844b207233e49d6881322be0d8c2d4824502062af41cd866f02522a7c90587471ef21ecc5e540eb8ee213b427787f70246426c210890081ab311c17d88a6813b468468c8c610c5e208444890690d6a308484d8421042501368f4804d00521be4281404d809a466204ac0290df21a4409d87390c3901368f48095009a00a437c8a8f05ea1f8c45c8fbb07b6027495380291172007402680950df2114454787e305ea3eec1ed809d209a22f443b8b2f160a29ec4888ab7222e216c54c876519f50276014904d0df2007459a8b8317122a045bd876f09ba187432b8b2119522dc442d906f157902568f4804d005201f437c844d275a380c3f1808709ba02543b78b74812b00a445c86f900fa013422693ad010e137443b808b97064ec45bd408780521be461888990c3901368f480290df2013454782f905ea1f8c22888bd117201f49d68fbb19f20d8c1ec824507b60d9406b81491e1e466400e80871d0e00746f882d90c5e184c64991a3234a18446e7887714a6403c54c819d1ef21da2043cb3514ba2d1c4ed8b7b16162e2441c8abd153e1dbc6e784ef09da1dc430886d71d7901368cc91e92442474400e80290e3622e445e8df301161be43f1804d10b62e7464982d9010e469443b8a53160a2adc2718fe51a3202cc608408780521be4340871b117222f400e808b0fc637cc026862f05b2224c52e89db14322dec585876f09de216c55e877109c63574091404d825e47443178c930eca013486083db112221dc35a86b314a62dfc5b58b05173e2dd463091a11842343c3ad404d8c5e324c52e8b8316f62c2c5c48b7102361e4c6548c2106e6334c043804c80ab0154014408b8052113402ac6f9116101362e48fbd12bd00d63878da0805300740218029246e00a402a8035009a022c04e82ce809b00a40268055003a022c167880b0ac2315c4cc877b181e05840b483cd012a2792045c029170200a48cb403782ce1b8a014c035006e013401483c3003a022c62b8bbf0626057c159408ba3d200a600e8037009a015401a8029021a112c81c88ab100e16bc2d985a9119e1a3c34b8c310c3a1a640b080f70d9e19fc2c5808b10b600d402a810d003a37cc06a8e4510ee499a06aca811a4a2af2045d0390fc6135c16d822f208d00a601b80350052022c04ec80b1f6e364a045c037009a027421d8e03100e4aa4014808b009a00dc03f8035013a10ec9d690d11c06201c00e85af0d1e1a646f9861d0c52216c6578c3101ae1a5c0a491a31b9e1f8c2c98f6117c203546dd8877020d03564ed8ad916424ecc3b884270556350a04ec04d006a00a40458c3101ae00dc04e8e031156201c467409d882a216c7c4842723a1022e01b804d00aa00d400e84fb0b6616ac27e85a51c06364c34786970876031c7318c2702c2022c3ee876b1096085c1934029806e013400e80291016158462b89990ef6303c0b08169079a01ec04ac7f3179900a601b807f009a00d400e8095013a10ec70193ad0fc6201c8688028813b013401a80950c3a30c400e8d05006e01fc02a885f176e022c00a810121a204c409280d50aa61a3c2c3809d0b6d035673c834714fa0dfa04ec7e3100e00a204ac01d006e013402a803509ba16cc2d584fd0b4a380c6c9868f0d2e10ec0638e6302c20f3404586cf0b1e212c193885f042a07dc1178773195d022e02a8035003a01ec5fb8e63055a395470c8ff2806f013402a803500b2022c8a1803701fe30c426e845307ca380a01bc08b006a01540268059003a00dc06a8139006a0134045805500b2450c01b80d5013a1114701805301d6025483d8c450f3606bc348885b0d32496c63b887b150238bc55e81f901721dac25385f6812b013401a805500b2022c00e9143006e02742228e030fc6035407584dd10b60254573934318ed03568a1801d01ea029461885d504da13fa04ec08b006e00d402a804d00b2450c00e825b082a41940da81b118621a4427f885b0d3202940758eff16c218fc7668ba8806f022c01a8055009a016400e809d088a093c06a80370273322c537864114e900de026808b003a00d4682805500b2450c04e8445049e)) (q (ReplayFast.packedGroup 6 0x40e5268ec4812b0eac092865f0cd219bc06b8095068e0ff45ef8e5300b5025606b86290cde19a432f809503f2088c083409582560eac02583250f062ec44f181f101d6101c10a822303f2197c334866f0c52035c081803b097e041c02587830bb202542a04103844607e432f86690cde19cc31480d70756012c07781070f06176404a8102820f4a146e48bdf0c22016c6f08c9f237d040e10a82230a82129c206858d0b16040c192884b21320a2a081d2851b922f7c92291f1245a34cc080ca4d0d362d5a075c0d50516122c1ac825281ab020403e8319051601cc24540d18756012c5ec85450a8607642c2809d880e455c03540958756012c04a80f109f613e407a803b185e35a2045c253010201f4045409589ba035c42b9245250a441c42e8dc8812700ec0848215048e0a22048c40d0b1a428c8f8408b8a0a005c08440878c5e36e48ae8725094e21c202cc0432159015644f88a10375013600d91ac806b09cc5a4402f833606641a7402b90ba485a014c1c318f232fa00ecb371ba62dca00dc01d0086013400d8029012248da014c01b171a498c00d804d083a0b3a00dc04d00521be40438d11009a021c01580290df2006c087802f006a200412789e901a100d601486f9005e043c04e914325dd00be5c488f9049d006e0268087005600bc01486f90036414c977402f80521be40268087003a006c029802b00b21c6c44986811712297450c886d16f62bcc5a3883916162b64946880106e622b483285051816335c6648a8101ce08fc6108c631aba4b6200dc0290df210740869053003500ae02680870d02007401486f900560164017803500aa022c6818a3f203100d66798034811700a437c8059005e2c2c47c88aa80b300a437c8c4701aa01640da81b1012900be015802f08ba00a437c801d0d02015443d8092805f117401486f90e360074449868110da2b64017808b188e035406b8fe3012b31a461886970cae3cfa015c81900521be420e810d003615bc0154087809a00a445c8087012246540268087012200a445e80951c2a0134043809510f603aa07dc5d11c1d03ae0268087012200a437c805301d62a941be804d003a00a40438095117a0204048807f0df2266422a84150ac22a941f68335066e44d475e846523d607e405481bd15120bfc1cd828d050a012c1ac81892105025601480910ac20254097873926a5025604a8029117a2c2c37c880b19d222e41be8abd10b61ae204ac01d005222f4040809100fe1be44cc845516162dec5a3805315e62cd420a8095157a03ae42d80290df233a440588b90d7102561ee8f93066a3d646fd8a8103f22a7c17f839b051a0a14025822f121902462b0880b00521be460793750d2e504449d4087805222e40268091012a021c8ca409d8026389a043c04d0122021c0148095117a0274330408780521be4058808701fe016204ec0290df201340488095003a024c43d801d00521be404a809301622dec5a3883910d600a48a587e308a6007459a8a1914ba1be43b8876f013a08bc26e8419060a08dc89d81651bf62a7c4ee8abd071e356a04ec02922961f8c22981970e36224c3408c210ee235741178cff01ae0d8a049c0b106922b845798ae315d6427c04e914b0fc603ac1be8389012503ae317909f032e28bc4f989ab20ce308413f87c1111a0aba058c80d151d02763178a2f13e6224c20a88b10fc6203484f819718421dc4171825c812b00a437c841d0219024601488bd1172013400d9195005222e445e801b1f3200a445c88bd00361984340801d00521be445c88bd0036015404380d7011621ec00e8029117222f400d86810df201540438aeb06e600a437c8c1b0ac6035c1a78351082a08bc11c8e03151220343d0909f20ba03ec979800c81170dcc66b8af2810f00a437c8c691862195c39c901d09fd015638d8893005e3c4470a887b011e0dcc38d8893135627cc5178ae315d618bc6108055069a0d3c7eb823f01ce13b46ae860e80ab2bac0478ae30c5e28bc4f98c210e36224c20a8421083e357467f834b1bc900be56c8b7b168e20e45858b3514ba276c50c8af3082e0dcc8338cc9069e08fc11e80e701ca1da43078d5d1a02165c8d081110af215ec916401b803a1074903914310d63ff40098d69001e02440428d6512b62514017801b007e0dcc618911f0c5e308404387bb0f82349c446900b011610542108055175e1f8c4a48be70251022e7eb8465103a4682043c62f18420dcc014871b20be021c20a842100aa14743f1895f10422f9c83485c8810f33ac1a69009069e08f407380e5175e3c2c3598bd2809b466402691e8806b00a437c89e7006a0212026c087009a00a437c9193011a022c62388a700b2303494b85af1862196c67b408b810e00a437c80eb0116185c582408b81d6021c026919301622dd45a080290df20234569808b06e64f145bf80950f86027204acb7516fe00745978b410c5e0dcc22e8593012a040c3e0888d0202402c210811b04a10406833834d047e041a04acb7516fe0dcc3b2809c811b112c45540878116013404680eb23d200a445c8b7f003a2cbc04a86f902d2059c02c8101010e2b4c2d985ab09f6380c9a98b1b082a1ce43108ccf01ae2dac21382b4825f00a437c8a071a11040601486f90201023604691e88163004c00780111325024e84f8aa514d6) (ReplayFast.packedGroup 6 0x7c463e833f0116231c67140918212041c04980810016197c334866f0ce618a400683ab0096216c04e80d501de01a42e7828b012a278c2a0910b03e231f40484109801a0eac06581d9194d041e006804b0756074c09e807d0016197c334866f0ce618a406a80ef13c6025419f843f0f1503be06a82ff064a034400d8dc917be35642f984a70be215049b286ab0b723c9c41240958756012c149828a8127002c32f86690cde19cc31483ab0096024c061800f10b6027418c809501ab00940684095801e014c1458073132a0bc404a85d9109616342a0409581a2069c9d691e90cea1e9a049c00b0ce6024c04a801b004a461c006804b075604f418c80d5067e278a04ac00b0cbe19a4337862901a1022e1d5804b0296022c035409380960eac04a800b0cbe19a43378629026e216c04e809301a338f408380eb1d31024e337865f00a619a4339804b0036009404581a7216a12fc34785870a81022e1d5804b064a17645d88541097e00f2005c00d0756012c0a1873701a2139405480cf018606f40e9809301de0254084810f0116006c00580250235022e045811b9dd2150c1128585029601aa087c00d00960eac0a180c3012613940e980ef012a04240de80cf0152034439b803f0946043c08d808b8f0a022a08dc00d09ca012c1d5814301861cdc06880cf012603bc0e98095021200fc251810f1bb6004c1fb83191dd24444145821f067e01cc4ca82f100d60f3c2c487a723d1043e00d800b004a1a3c6a48ee88213189427c933a81df024c0068c9700960eac0068143019e02a4068873701de006c0058025172a042418f806b0b9e151c25385f31b910426006804b0e6e0eac0a180cf0036002c01280c301a20a2c4f181f1007a087c27b916300d503be1978473001a13940de804b0756050c06780a90e6e022e5ca808b1c7a03bc08380eb164a2c9c306915c81df2e540758b328127003427281bd00960eac0a180cf01521cdc36880931d1a16c42d38785004a14fc25380ef0e222e5471e810781d61c9c5268b3481df49146e48bdf0c8217ca049c00d09ca074c02583ab0286030c39b8053012a4f8c025800d09ca074c39b8092812b08540bc80108127188c029c71500361c62006c09301de014c07a80f1001a1e14012809501a205b407b83ab0096041c084831905ee0a0c7d3821500d600ec25f8559276d04266b4845b09f60ff41eb82a1055201ac01d84bf1bbd041e2218c6d1ad103be049800d0f0a0094856843b23d103461d580cb03b22f62049c05301ea03c404a83ab0096024c06884f90a7e458404a83ab01de2f640ec809c81df0eac065811f021d034601d821502f235a427d853f0b4e29e2049c05301ea03c40068785004a02541d5804b01a2047c0ec80931ad2027425f803b042a05e2068c053001a1e1407a8025012a0eac0258bd90196043c25f9309042a05e46b4809398da42b2029c00d0f0a02541d5805301e6217406880a90196047c049810901de129c0838dc9248a4dfc94241098ba2175c6b4843d021d03be0258095001a014c42e80930f0a035c29f84dd01de041e7d784410e06103a049c0d1015221740068785004a035c04940d190ba00343c28025012a035c1d5804b01a22f62080cdfd1669014e42e800d0f0a009404a80d70756012c0298efd01a306f40ef808b972a38f40808b951c7a03440458103a1f22d1a045d1071d4e13745ab8a4d208a37bc396402580360092029c00d0f0a025406b83ab009601fc0e981b717b202a4065808b09ba149428284a30206014c7d780ef9b924914883928480a7014c5ca8c8080a72e5459281c71652014c0774103836a06dc8bc8747267e2e5471e8bbb01d62222045c1b5021e02a43c280d701164c2425f853f0bae161c2be933f01272e54081408b836a043c0db87850efa1e0c06b801901162e54049853f1a42161c99f81039c7a03ac080cb2501df3a9c59340eb820217c2068cb551d4e2d12049cb95003206d48bc80d7094e1034612933f01260f6c1fe810281270f4c4448b950be5022e2eb853f184a1d1a006c0950096003403f80f503a6216c6a8808b00322902045c095075600340e98bd901e6012c1a29110801b025406b83ab009603ac5ec80d110b6077c0ec8857001a35a427d8e8d09ee16cc2d280930a8e0054077911104a607e410f828b00d60c942448479099622b45ca8106801b025406883ab00960c644f1828b042a092404580f109f2186c00640eb812a0eac02580cf0186032c08f8111261203ac2a184f709f235a4084831906f1044600c821510b6274c008809309f628f2075d309097e101c035831f01d5043e20388e100d504362e78540812b04ac32f8125075602540868347021e10ec1e9848b1b0245e40d782670489043e04a83ab0ce619bc09286690cbe04ac025810d068e006c087848b04ee3904043cb8d166a2d1c5b28b570d361b4c043410f8036216c08786c7068e087c4bb88a31142110c222844108f635a48bc80eb032a14dc294806b0b6e15548f4410f821e0d1c10f81f912ee006c24a848f063210ec22284411ad245e4363819500d6173c0888e410f190446323880b0aaa28b42db410f9176310a086c09500360eac42d812b0cbe19a4337862901ae0f6c1fe810d02060c9445d89a71762316c2228072821b006c3c1810382062d1c5b28ea716ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaae4418daf15d90a7e45b893c853b077c4628494852b0c7422184928527212c24188468517097c454428989160a2416183d085133d14194427b803609ea141c879152109ee43a8aa084ef267c51f827684f3077c337874e84ef1c0c007426d9a2633cc6d1800e84cf06e402942518e06094212fc5b500a50976247849505da0ca2128c705001d093e4018805001d09263f5824787f6208209bc07f026d091646a84af17a508de3c1816a846706e4007422b872a31c2112c447121d06c61eb83d103621162067c0cf169d088e389800e843721f45a840c9819201da109d01d17ee01da0fdc2a907ad079e2228443001d06a60d4874683cb425417981e38872003a03dc06700ca1024065916d0fc101e65418adb16922cdc06f8cfe80ef01dc03d8079001d071e2be87a282b7056c34a41a7a1f610e4248418983be19bc2724179966e1a945ac41738ae6353a0b5c27b02d50596161832882a70e4475d40f189f203c20a7c01b05e6474c3d587d320f9052e52e8a811766036c210834e827b18d4393413b801e1c0c688413990f22b2a09bc08108b1033e44e887f0fd22d4a04ac0951f9e2d62042ce8d044901c63f68136807f1b94273850080232154021400f8026004400789dd2312006c09c8a448073004400780130c5226849c0813d0022003c00980391ad2447c9518e390c5e18f44f78bc510ba3cbc01f814b03be19ec3ca80a90672082c42c89c6807f00fc6b280852702447c31e8bc50022004c007813d0c5200e46b48071027e06f44359135084621e460f801b12e101c605490a6807f02149c0911f0c7a2f140088013001e18bc4f792a3027618a401f803900e20e6c1c8867b1e5e21644c3820b0f123822038d381223e18f45e280110026003c31789ef027a18a401c8d6900e205140a18361037a033c20a8f2f226a277209ec6290022004c007803f007235a41b2813d010a0df41c48f2f178a188c0a1911f019e48ba09ec6290022004c007803f1ad204f44c08623029718a40098011001e00e46b4911f1c7218f439b8bc4827b0d9431480110026003c01f80391ad20e2c5e281450c46077c71c413ba70218a40088013001e00fc6b4813b13de190431786452036447c86e93dd267604f4522413b82764e0431480130022003c012814b134238e20a5ca450c520044009800f007e00e40a7815302964a8a0a9c5dd0a7d053e2538a4500260044007885d1e5e053c95187790f06261c686867a829f18a40088013001e052e99d813d90fe418209dd3810276004c008800f21ba192c80d92a30c524cec775906082774e0431480110026003c01f80391ad215142ee901b1c72190460c89ee827321e443541378e4a1c9c7528baf0b8a244c49081730a9a1a12087c10f168d044645388a90e0624e2078c65f00960e9c07a80f1022200fa098cb370d562e42097cddd0326162c250932900d504ae28f89c08253006c5658afd16a62d444008d74824b290c00d8a60821f2a040878ad8823716b4013410fa0f22e42086cb21096e2dc2084cacb08462bf2083cb0b0d4a2be2077c249208d035655e80a916162e3410d8af281a33efc52a83d2813b2c3455f8fe51721025643e887f16a1024e06f86371d4d02465028d412821023e3de9022811720843b785bf0b8e12642784087949a2d5c5b2869b166900f6763835f06ba1c0437e8072804f06dc029400d85160a2418f822a8017009c05483ab001a002c31486730cde19a432f81090096216c65381bd03a600f4048808b03f2023c5b88b3516ca021c00d8759238617b4393408f804e02a401e800d011e006c05381691ca5023e1d580270152216c00586730cde003431486690cbe042465381bd03a600f40488e3d149a023c393816f0da21b9c21d83fd18e243044558489012902460128e3d01222934047872702de1b44373843b07fa0f441a388b12182003c4058a7c807b00341d580270152329c0de800b0cd219cc32f866f0c5200f40128ddb1c7a023c048cb35168e2d5c34d8c90811f293439386e710f2313471f403d801a0eac01380a9194e074c084809d0096216c04581f9042a00f414583250632023c4ee898700f625fc3ab408f897e0244009403d801a0eac01380a9194e074c084809d009600f425f808f00e6024627b810c811f002c339866f001a0eac01380a9194e074c0458267011e0244084809d1896123404a88c705f2176442587cf23e10246005865f0cde003463e809501020be417b80531161023e01380a90116099c00683ab194e074c084809d10b6002c33486730cbe19bc22e83fd08de1214625809501020be40298e01115a372492292851eea078a045c00d0756329c1a3848113c5009e006804b075602440de813d0186002c334865f0cde18a404984dd011e022c6e48bdf1ab217c49b286ab0e3e2e44793805b004e31ca045c10907560c943c18bb10116278c00c8d3e811f002c334866f0c52006c71e808f01d62cd2047ce3d01d6071c04740938122002c33486730cbe19bc3148093003638f40688b3317ca17c2068c0eb164a457459340938cbe19a433786291b924a145ef85f10e3e183a048c00b0cbe19a4337862901221374068801b1b924a145ef85f10c1e1aac8e140918016024409b80c30212041c04980810cbe19a433786730c5200341d5804b01aa03bc145809513c6) (ReplayFast.packedGroup 6 0xfc540863d006a2d5c3e68b8916f6297450c89db137a05c43d68b65064200cc4678b0b03d20e24683869d215a1b9475380dd139a34f44114033806a0c845b28853168e2e3401f8a810c7a2d5c8568ea71c4a035c56c8c7d157a3f34019403f968e1f345c48853171a2dec01a8b57137a00fc5b2832124ae013c038845d03b203a45a38b7b14ba276c6ca86e51d4e4b6427680d717fa0332074cb6514ba28644ed8b35010e0222066c0cd0cd2133c05587950282182454f804106ca1a646018263103e1c92038c04f10a62e3401f9257006a0c845b287cd16ae2d1c5c48b7b14ba28644ed89bd02e21eb43c88b0b10fe36543728ea704e613b484e885900e1038e0fd807680e32d945ab8d9509da1b9452e8a19166a021c038827e809f214c5c6803f24ae00d41908b650f9a042c5ab8b4717121d4456c804f1616038c59a80870bde350c2bb89c9097a03ac7538f25204a03a44a340e3807e214c3e6804f119e1eb401a8321171a495c8568b5701c61f8c454824b88962942071cb8916f6482c410876f0b724b6426e8669099e1df429e404f90a62e3401f8035009d02c6040807d00a602c2027c39724ae2d945a38b57215a3a9c22080d706b900fe5a3803516ae2dec4298b8d0f9a26f43e987ad01c60ca4125804f0cce19bc01f8ad910fe2e440f3c8bd04ed00fe59a8b4716f62c8452e89db007e4b6425486830bdd013e06b845d03b62e2452e8a19009e062454f81e702820d941cb8ad901ce08e4601834d0637221c71a41e79712064443f8b91117a09e42dc85d1104e079c17f85f4809f076c027910d03220c6c45e90e0809f2c842738a9f009e05141cb939e86532d1c31488390c720cb4590424b968e2e3412586670cde2cd49ea8b2084ef33cc13b424b937a076c5a3803516ae092c194887f0c222e4436888bd1f5e1d242e88ddd03ce123a196c0cd0d8a133c304432986ca0e5c1d58ad9153e08e41a8424b968e2e346b78b2081c7076c0b887ad10b22c2c38d810b168e2e245bd8a5d1432276c3a88b3510721b9443f8b9104962b641948cff13ea4b6430780d70cde13b419f8a9f2416353c3f690690b920cb44b081a10332038c19c433f80962e8a19dc6a30bde15b43424339929223fc5e984bd061617cc235837d01790cb667f8baf1b22252479285f30be21a8c25e432995b21b9450c86d10dd20c9e13f87e320722942125cb4710722dec3728b350e36042c52e8a1913b60dcc193827f0fda23ec28e88e5122e073c194824b0dca03943069097000a1dcc1a5868308ce11ac15c8f0a86530dcc5bd8839166a042c5a38a5d13b633fc4fa92d90c1e035c018866f09ba048c6858a9f00963e9409f84a726f90c9e37480e719fd0c865ab8b650da62d1a18fd0bd14e50c6e0ee8f8c862f0e745c843139d1e1872167c2a705f907a65b28b0b03962a0209dc8b503d2113c226813a83d322d445588a9101a09420afd177165904c60988b66814f006c920403580360024920402982be01da004c85300121b4442d89bd02c2006c3ea80290dea49c437d86f7001e0a9c34a85630f3634e44ce822523220f6c0398035171e2afc5a48adb03d201dc05380d719fe085e42c8b3683d347fc03ac1f90bd500d600480290df61bdc4de81610faa49c400786950ac60a9c3cd899d00e61f4c69c90fb07b6464411286f510b61f34368887517122af45c68ad916162e8401a80a700ee47fc10b8075059d00d65a380d719fe00ce42c8b348053006c01491af10b200a400d87cd10b600244de87d30f5a07a4019887516ce04c44484033803600cc01a8875242d00d60b0801b279621d4999403382c2006c0b88033279621d455f83ed161900ce1ed90cb037200cc9138d39001d00ce0dc83db0da2006c34c8d39001e315c5ca8875185600cc4178b8b157e2d9c56d8b49006a350c1f680891fde0bc2188c875112204c45f041e98036371a07bd28b224e303a014c85b0f9a00244de87d30ea22e245b28b8d00523d0459a402994ba286400d8b91157a276c36881710c8207a41888ad906da1fc418986990d5203dc21183e921721fbc7698029175d03de52e89db077a05c458580f7057a0fe207bcabd15b20db47178339015203da189c7270e4a00bc2df8f5f07d20af46ec869e862305840f483db03f61b4418941e98da205840f4831115b20c4e1898c57244e2d1c34c819119fe48b46a180d7094e2c8405391b68623190452e8a1900362e444ed817106da0c448378b0b15020cdc3f880a901ee1a643938725005e16fc34f431382c2089400788ed0892064c1ec879f02b50c461be842318f61fc45c987ef08ce41640f681c31ddd07a694581fb0552449c0dc90fb0f562c2c2d68f9d00e647fc56c81f918f500264de81610faa07a400481fa83d326f40b08c410faa084c18880771bba06440f4431184261584183c697030e05a4035855100ed0bde32b8c9885e710b45f5889c85e318d43078db9027a1c944e481cd0b2a245c4a784f281ef076471b403d81ee00f2176cb8905da4292177c43b091d0bb600d8d7885cb21d45c282e51715043e0878b6485cb2c8c7198b7c812b025400d91f085bb113c00742db9cd632745c14095812a39ac31d42cf88461192161d1cf15050ad643a8b5885671c447c142af9016203400742ad80fe01f440b40f9814e01da01dc0f90075)) (q (ReplayFast.packedGroup 6 0x2b2c3528ac6827704ec184431b85f64a02184c01b1c8218ea16ec8a9114e1134128413b8276025216bca7301722c9a14dc2dd115503c61119149014a003a01cc4f909f6012c31480f10286051404581d5042a274c01c428189f2130414d42238e22088a13bc8c5064a09da13fc025108d09de2ee8f2084db006c8dc41d7917236a412888a6834f075c46288350bb6069a133c70b0e0e003a131c4a71ce5092e8f8801b05b5091e21e843f001d0786191806a83bb094445641db9d6e0e3421a8c71177606fe0df81af002906fe9a281af002d05b639287270aea31620b4c7eb103625e47154163804a1daa0aec5ad04cd055e3c18da682a32bcc082c1052481053e5158e9a82971684170851c82573904579411197a63eb45d74107815203e2082c01b1c8103f63ab8755040a0912061c03b018603e207dc5090a1e17ba075c01b136903a600d812a81c7006c6fc40df80364eea06ec62b05ad0356060839e81a7006c8b840c5836e0a0203bc15d00ed030e0ab80768183058c03b40a381fa01da04dc0c100ed025e06280768117030c03b407b82d201da038c0a300ed015e04b8076802f005c0b6404f802e041200ac01502d901260838afc807f192465d403390a600d43ea89bd0fa61f343d68b89171a2dec019803f1616216459a8049009e1904324864516ca2a045908057153e482c18687e31e4e037420a808b10b61d8202bc1db1616034c0258abd1a3e2b6402b90ad00f61bfc038407b901a202c01c40719162105486380d70c41015e0ed804b01a61c0407a8625027e13e4060818f101e038c06a404f90a62e3401f8b0b00e22dec0198859009200d45ab8b350f9a182c5c48a5d14321eb402b86a3095a013c03d85ef0be2353c41388211642129c54f83050fc63c9c3f587e90efa037406f88a7119e1c6c04d80e901d6065c46f89730de103ae007814f0c3903a62e884fb0a79026e35185ef01be1054253807b1642276c19d888701362bcc5f69039089a2b64007834d01f6052a06fc6d10dfe15dc5b240dd9e4e1f8c06f40578f9a2e244298b7b10b22cd401f8033009200d43d690ad00ae208c3f180dd082a037e71188a90dfe233a06ec7cd1712214c5c68b7b0f5a00fc41187eb0fda1f8c4de8b0b00e200cc52e8a1913b605c4235846501162b6442d8abd07d22834863408b8f9a2e34585826d119e1bfc81c8af31bf6095a038c37d04ad015e3e689bd02e200d45c68b0b171242b45ab8a5d1432276c186830b11de239402b87eb103e273403886d10db2388c0458b6480e31f345c4881f16160c3401a8b5700e22d9437f8e230117105437f81970fc6221c5799039089a2b640078373069e0d3406b80db0eda0bdc02285191641015e4ed8a5d137a05c458587cd17120c2c02b89630f5a00d48568b571432208412389cd0ede1374045807116ca1bfc30e408b8db21a0c2e485090bdd01c634d9016809300d485687cd17122e343148b0b006a2d5c52e8a1913b626f40b887ad0092195c32f8b65010e233c54081e91a0e1cb436886d90daa171445389cd1bfd01263e68b89166a18a4585803516ae297450c89db137a05c43d68b2100f601c402486d10dfe2d940438d2c80e31f8c406880b1042208c00785bd032e2732024c03516ae1f343148b2100f61f543d688a71162233c845865b0092022c038920a81172c2c5c68a8107121f343ea908b082a2e2404581bf08d60c340388a9e81171f345c487eb0fda10545858a5d1432276c4de8171175e27345e9846507d2095a03dc6a3096501c642d87670eba0a341438355076d00fe42c87cd10a62e34019845d0c162e245bd803516ae297450c89bd02e21f4c3d68b35007e2d940438641215a01ec20a80711c461b44393819b063501c632085ef08ba297450c89db1042208c2df82df01161c9c0cd869f1ebe01c41848a9e8117208c16f88210b7e1b6447d8953011501ee3e68b89171a2cd45b28641006a021c5ab8a1913b626f40b887d30f5a01ec0de81d90e4e2a0436886d900e22a7c06e882306120c0a03dc03516ae2e345b287cd137a01ec692825681bb1f8c5c68e2323c649d456c407b8c8217c4054845d171228640b887ad150201ec5908d430b8e339c2d086d9182a1cb203dc65f1d9e2b6403d8abd084e035c93a84e5153d01ee03d9275153d00fe0198035007e033645e90ac80e3192469285f1157a02a4937404f8d4615c42f7403fa15a3ecc68988f8806700cc5a38853171a00fc540863d006a2d5c3e68b8916f626f43d6887f17221b940278ad906ee389406f86d10dd2184c0388b0b117a037442c80cc81bb1f8c26688ac819b07743d68821180616e454f874b0d3237740c8916d1d6901c654080df143205c442c8351166a1db413f404f8f9a2e245bd803516ae214c5c68b47137a00fc43f8b9100662a0431e8a1902e21eb4372804f0c221b4437489e7161621641938b34809f00d45ab804f0496438a027cb47007e2a0406c80dd01ae214c5c6863d006a2d5c5bd86e500661c6c3e68b8914ba28644de81710f5a21fc5c880711042208c0668be70ede183402740cd85b20c1412889e71615013e5d788df1226258c027407196f61b9438d8a5d14321f8c3f68e2302222ebc46f86d104a222f4489896319122c2c0278d4f03c22a7a027c5c90ad615cc342888702a100ce5a38853171a) (ReplayFast.packedGroup 6 0x6c02c8024800f006c0038853000649c435f887702224f4c5c28a8505421a2c2b087a514ae3efa003c01b070a006c4298b8f0036085c00d814b029e2d9c22e8adb16fa1d4434c89df143a1a0409285e90c8221ec7768af51ea604441368c291f6e003c0cb843904e21b4434382670e4a1c9c03c87a9169246a4834810b051e037464489c9000e3a845d9820103dd053e00d92710d7a231419187d910922144641873b27a6069c7e5800e8297006c56d832f1032052c34c8681024a2c341f68859166e010c5c79027029e2a0c5b392710fb217ac0fc876b094e48b45a486f50cb61874634849f138a03d4a0c91f0829f2afc5c88b0d143a02743208fd28297006c42d8abf029e0d9442c8853171e0094999921707062a0c6db811102960c940bb82211096161c3678193031a061c24582470b46169c34b422190b6006c4298b8f26662afc0a5921707062a0c6db824f23e105de1929271118a08847458c831329052e088801b10b62afc4298b8f07062a0c90b9333029e009442c8b3706ca000c938814b1b09044600d8110829f01645508381171d052e25388610d32006c0a7904d0295053e2f4858b00362e4400186cf064a064c0c6848b086a4f4a0a5d22d1691037e0b38bf481733edc614800f087223b4138401d8b7e1b54392400d9ea63fd2001c00308ba2e3c5c58b6714c2277c5c8801d0f76003459b81310c8247043ab887b029e0af42f8853b105500365c58003003a2e443dd845d16ce29844ef800d1646171c42e8abf0286317c69a8cdd0671003642e8b8b000600745c887bb16ce2afc05c8e07001a44a205ccb9117161eec55f81430eae082c55080b901be2d220a1c3f50d62224206fca610f761d5c106825508ba28743aa80df0ae23b642bb88270dbe052c170915481bf095428385e908ba29844ef8a1d11de0ce44a584bb13921b7c7af8f0d16f902e65c88b8b0f762e3c8f8875717221eec43d8af510f22d640fc8755094e03ac3e58b7c801b2e4443d8af510f22d645c7864d1506012c1d5904f15b6485c05c80d706a208bc8f88b7d171e1d4462f802503f21f2c00640b98096194c43d8af510f22d645c7814316fa009462f828103f2025c3e591b8803b2dcc42c8b8b000600745c887b101722d9c59b813116e6216c55f8ecd02ee2e443e187c116ce2e3c5b98b3710b62afc09889df14c23b3454180df0c8211742f880a91c961c9c4698b49037a3a8432f8ecf0336109c56d41778da22e443d68a8327a605dc8568275001e158466092a51cf60c1a13ac43707c207362ad942482ef1b4421c80a504e21b9a06fc6411ea502e600e8b8b00062dcc5c887c30f82037c5b38b8f1646171c3258b731a861cb410b819d08ba29844ef85f102ea237448e81cd01720e1200ecb731722000c5c78b8b16ce29844ef8a1d003a0c440b18b370c8209d459185c71a86470441382b906aa165c39682e1033a05dc6944275972221e44488b591ca646e41ed885b006a2afc13a8ecd15060cec00784e90ac22ee434b8e7b00f50cee06281d302ce10e447681ba8623037c5b94111806a47c200ec01d01bf2164098401d894e2e3c5b3801d1eba2cda00ecb9117162e3c00191b916ce21e45ac803511220f6c72984d1099e43a459182750872350c1aa800f0da21f8c1dc4003961a0dfc0018b73172221ec57a83110709000e5c5801d06fe0e645c88b0d171e2d9c53089df0ea221ec43c8af516b21d5425380030eae145c4488fdb237207e455f83db07e2217459b93f3096217c419d88ef0152398c8a68907068e0444a04859705520e7405e80df00ad0e761b289df14c223bc4728a1d015a018c5508047071e45ac3ad8ada8007129c5868b2317222d9c53089df143a1a6409886ab0d621abc42e8abf26660fb463f8fd911de3f944728907129602a402384bb0c12000c32980bf1692072c7108dc108da3cac4e6439997222e3c5b386290c822cdc42c8b7311ce2c3442e8abf26663f940548517071b1a64304437f97162e443dd8b730f5a2c345c78b6706fe2cdc8568025071a07e41808384871b1dac253805c86ff2e443dd816390b22dca00ecb0d003a2dcc1bf87ad02c60e1642d8abe82c72e3c5c8837d07da38445c78b67172242b442c8b3700ba129c0b1437f803a2dcc5c88b0d10f62bd41bf8abf06230fb442c831086ff007442d8b72803b2e3c5b38b8b0a0e2e4458687510f7633941aa8731094e007425584b518be0dfc18587bb22b2171c3258a6113be28741be83ed0a2e3f9410286990d6202a447588ef0c1223444728fa901322a0c02286550a322d242cf86110dbe27321bfc85d157d056e0c9818f02b6158c07c43798d76059c9ef437180320d821b5c2250892003a1b4c0e9254a437a1b3c99703f50d863d287a90b5e15921afce7d1029016642a805886b30f442248447001d0d5e42a832886ab28a45c54341811603e219dc01b15ea2afc43b8b8506762e2c8c08213067e1a340b087f301d10cee00d8877170a190457a8abf0f761d5c2f881f901520d1c19d81110da21a3c10985612446387a088c3650c8229844ef88ef120e2afc50e8d070e4a1c9c54180bd0b7e070c1c8809902222b6a19fc33b1a721a4434a85ad001d0cee0b38bfa8673208441382b705c2235a196c8a711521134111429b84a20a6a194c13b00b10c9e3f68fec8613))) (q (q (ReplayFast.packedGroup 6 0xe8c21b8d3907a20a6415382a314e201e403d813322c504ae1fe84f909f6003c21b8d3907a20a8c03d405b83a6005c00d885d07462184463812b1a96059427d80a700b6003a0b2c65f0c4a009409385448257005c133801b10c2231c1d180a700b70ff4848401780b6217400d800b0746063409581a71176006c1d183fd189a10ec0ba8925091a074c1918017002a022c03c412b90c22e5400d80870412091c09583fd08760f440b2848b037a1c9c5ee416585d20592123c861172a006c19090f90036021c12382718be202a40a883fd08760d1c1e8885b27e9091e59386d3165108261de81a6831b006c1d181df117a069c0bac3fd05dd016e42e90ad031a091c09c800b0746042c138805b07fa4cf202dcdd5040200ac283845d10c22e541978175261e324c43a8bdb267a470c54f805b0d521ab413982f301ca09d405e85f3139209dc28e869f128e257c475872b097a08246c485ca84ef037c2c98dc1001e06f41364275840200ac48189070a3a246c78c417588ba216c015820110ea2f6c2f785f123862a7c5a389db16e227243938f9504e607fc0ba82f084e300345c8418da15a49040ef818d0cde09c4005885d03ca101c13a800f0ba21d1c34c83a310b609dc0548dc920da4a1213bc34702824fd48bc83d684eb101c06f924084e306341d181df0cde0794203822184da49020c6c6f70df6003c110804d1722220457983fd031909b621b83d105d2122a123c21f15b1088643a800c843f21e4565801b1bd507962eb86bd0e8d04e610f837515b237ac10f837515b2006c09c409d813a0972088c1df07461d240f282790dfa175c0078407225503762ee917301ba1bf4088421f80162a7c13d800b0505085e4d7800e84033bcc50541ef87fa185c848822283cb1c0486641b1932e0aa41634029805203e20d3c1511c8233420c3c8790ede2d3a0bbc2a9054203040ac855900d5058e03e807f06b206c20a5c36306ba0e6c23441318642183a092c7bb169904763598e9a808f00ac00f8f73008d00ae0158895024903a645c81d71b52201c14d40e380ee01aa015c87914b900466668726801b394c8dc90ad001a0474008814b1cf603a407192708023394c8dc800d023a42b4098802b006a2dcc3f981631c3e10d421b8adb183e15849988c0f16fa00443f1817682c70aa43d68ddd132e4cc44ca872f23fd00ae02c90ad237200d4729802b1c3a42b48dc80351ca6003408e87f302c6061c9ba920f031b0a9c21b83d0830f158c03494112752509c3f1904315b61a3c0088b7d02ef300c550416380f60f5c1648c04823b42b435f811c81c70ffc07141318df610e413840b98ac6147c9529270801b00ac59b8f75215a46e4729845d00b22e3c5b380030262190400680b90bde129c2f880a900b2000c856814b1cf603a45be86cf0a6a1f8c127876f0872059c13881b7029f137450280f88297156c87d806b04ea037c6f680e28173394c20091b9215a016400180b9005604c459b8059171e2d9c32085f12372394c8568067284e2b6c200816103f6019422e8f750006003440c8a1d14c22dcc0a58abf22fe4fec78e81e4829719043e48757111a17aa006c059171e19044ef8a1d14c21eb401a87f316e605c43ab85ef238212e415e908d040a0032015d0ad2372394c02c814f0056000c3f986c3023b0584200833e8057394c856837923721aec998800f086e0a9c16c871b02c62a840a58b2300b22e3c0a7803516e61eb42f4845d13be287453087570eaa3374253885d157e00ac541811d171647643f981611cb500ae18c84370d76199c1d581df0c12122c05483db00560cda08ec8790c9e0e0c4fd805f12ce2f4c19c88910b7a14441998baf0232066408e4163a15a46e4729814f006a2dcc3d68e5c8297394c8dc90ad029e1eb40a58aa110b239745b9414f84ea053c2ad856121f6037c007414f9cf60da20a5c163215a46e472980590296000c3c1832512ea43eca13814f087210dc127800f0ba61584425884f181e1eb423b8f3b1c161d5a0a7c97521d1052e85691b91ca6016435d837902964cc460f82a7086e0c6433186bb004a1d5c3aa81f9094e278c304885d1f1d00ae02c8b8f06ca0dbc015414b8f5a1eec13b8b8a81d339ec07441118e02003a075c8bd1a0622f40758a3f1016003a075c8a9114e110c12840dd863a23140ef829d09263774896409d80d201943664079868e00e642d8226801b1904776800d0bdd004600d80110006006c5be825500f22d245c5800716e600445c78025143a1a0409292710d762e4459b87bb01ba19243228a831646413401c8abf242e1d5c3aa8e53237207e428684a70f9603ac04e4039809618a410f83a70072444400c8a3c81bb006c0038b730f762cdc158869913be2874340812518be394c8dc85ef05424fcc2f88891094e024428683db02f6037203cc01b1716001c5b98011171e1a644ef8a1d0d02049403c92710d760ac45c88b370f7618bc9168757094e12e472991b905422fbc448809107b605fc06ec3d7224607ac03d40798022006c001400790a6006c5c78b91000e1a6403c80031ca646e46148fb7183e11240b3827125161b44343833d04ce034c0138b37169246a42f88f95094e02a426e84a501f101e600d92410036001c8f886bf24e22a14150868b0ac20dac1ec4007803601e40038b9080f3) (ReplayFast.packedGroup 6 0xd5c5a58853169a057453981ab1c52369458941ab83562d4c45990ac83572d5c4298b4d0f76016445b8afd0303145c239415d88e62d5c085805902760c7c5a5415b915205743d140e1a15a069c16d8b5715fa2064007815b10c2233c38d8acb06e642b416d85930f222d5c1a780d7169e060462482f702022c4c3228f3d18d60d345a7823d20120d3c4df81870356022c042820712b203842a780df095212720d5cceb103a41aa0c0cacb06e60d3411f834f215226fc59c81d301ce13b40ec8f9510b204020b1cccb155d056e4058acb137e0cb445382dd16721b447dc8853169e2d541b98635069a048c307413f9c820f4c1ed8890821f0f4c720407d810201f402940cd819a24b412040c588961b74637404d96422d94325868106424b6201bc0370032059c03e80c5021e10e49d3804d0725043e00d80c510ba00dc00c816700fe06e462091f080ff059c03e8fbf07a60e4c0ad8412806f0de40b3801b006e01fc348922b1f7e0a840d581b5089210e40b184031bba0b4442a86050bf21e9407c86210fc607dc117813f021e050643a80d4827f050409f826f076903563b88b7c80ff00dc0dc81b7009b0cf41238f4a806f215403f803703720cf47a585670afa059c1ec80d503ea459c47681b70e160de41b1804d0c5247b40128180809b006c38586d1009a4a148e68cfd0585013642e807f0ace0bac2be858304ba1824334801b0e160094156829304b2013212ec85d00fe159c175801b0afa160c38585ff004a18cc156853d052646ec12cc2e52509091e0b383d31f7e156c945815b00d509163f68e58844f01ec34a42219a3204cc3b7421d969e3224589421981be021210bc4b718261d5415f81e08413032c0424201a0421d62015c02b067105a6015820102d105b6100802b02d9081e100802b064d03f6015820101f9023e015808e83ff00ac100824483e700ac100820683e300ac100904883cb08040158ff4811300ac100808883c300ac89141238056048a0ecc201005635720e9c02b1fad06f601588d6831b080401589cc82eb08040158e2a82df00ac8464165840200ac84d4145840200ac0ff4139805608043ad4063840200ac031413380561da2095c2010605049e100869e824308040158f0a823f08047af41118402235206fc20111a10376100802b175d0336100802b11f5032e01582010a39031e100802b11bd02d6100802b11e101be100802b00dd029e01588dc814b00ac479409d805623ba045c02b17a5021601588ea80d308040158e3480cb00ac5fe405b80562eca020c24f135100e60d9825e802f005c01c81df0cbe010437a81e5080e037c37640418746005c01c805b034e0ff4020405b83be197c06e8c3a808303340ef865f10ba002c1d1809d022100e602d803907fa069a01cc05b002e197c00583a300ca00e41a3804109f213ec04580a5026604843108069010a23b43899240810b003c38b88bb052901a6034886104ba231c3898084814b02140e980f5028902160338015001e34e473e82ab054a1eac2c1926a80830e8c01c834700ca005c42e805b0cbe002c43081650c3a188c0908041018e216c51e80850a7e16342bf8789014e449c3d182da810b17643c44041897e458429f403980ca01a4005803903f208740f981f1014a0d14032806700b6005c32f813900160e8c0658015016a0f5c11184430a96047c30d88610cbe1e2410480850916010417f826515362a7c62f8a94823f110c32f814105562034681848905f9032e0e980f5028102960f9806500ce016c00b865f014a29e400a83d7001e490422188b1101a0aaa05ac01507ae4902032c05b002e197c09580b50196047c03281d30e2e3a34093862280cb032c00b865f0c46047c065801700b604ac05a885d0cbe002c1d180f50e2e3a342d381210a7a0d1c0c683a3068e016c03282cb058a06fc24583d724bd047e0658175002d032e00b805b025602d432f83a310c213e427d80cb02de07640358621023e271410c834682df21841d192410c4203d40078437091e122c18e88c681970e8c38b861b03a606e40a0848f0916032c0f088c6816b197c42e83a3016a1c441118713088606f40ec806b062a123445d85e3041213e430d825902de085c099854710b6136210bc347043203e2104c65f0c46049c04241bd8446110c388865f10ba002c1d1848f091622ec18a85e300d6032c0a083470c3614f40c6c85b20aa089a05ac65f10ba002c1d1861d014a02d431084fb001e216c4d7844309b2178c2a3812709160c5483988b08257005c32f800b10c204ac0e9818d037a187478984fb042d06f60ec806b00160e8c4308223062a110c24688bb1e25063602d90ac82cb0d1c08f86228257005c32f83a310c204ac27c84fb0a5a031c0a2814701ea032c007806b062a086424584952556110c41b88c68257016c00b865f001618741d18861215a088c2218f13014f123c421848a80b7005c32f801b00b6029c20380df02560e8c0b28221001d059632f87070c3904ae07a870b0c49037e00d80172482037c09540a780b6218400d800b074601a405388c704ba0ff492040c7811627140a040a780d2005c32f83a310c2031c2ec80a707fa037c136812b04ce14f42c5939680b7016c00b8861018e059405341758cbe18720b2c1d3025605d4133800f0ba605920bac3fd0016)) (q (ReplayFast.packedGroup 6 0x4002823d0eaa1d5c68c877304060d3421082071292036c857819b145602b42f485090975036e1f8845f011615c441340ad8f7600e45aa88210fc6353c54888271ad6008c557887516b2117440c887b15ca02b45658373069a117c42e819a815b0e3c81c844b06de00f445440238f7608143ab400180722d543dd8b4f0eae09247868373137e008c6a78827061602b451590af0a2e117c557820f00020d3c48f8a7301b6032a056c7bb0eae3c341b980fd111e00bc0af80ad04d103f63dd90af0a2e0fc40f0402380722d543dd8b4f0eae09243aa8f0d06e626fc2b88023215e3f6c28b83f103c2022c5f8842101b9008e3dd803916aa2d3c3aa85710eae3c341b9888f005e057c4828929015a2abc0ae819b103e17a423680230e461ada056c7bb04920dcc7ec8fe502fa04e201ec251119d0006038803d0001018e42c8b26808f1d5c02383ed155e018c01e807080c7011c1f68aaf07de0fc45a5803916aa26fc786824910ba2c9c0438ccf0972000425885f1011629cc05688e301ba0e240318154808f011c5578c5f057a217404fcb4b155e027c4df8b27010e12e443d85f102f605ba04fc03916aa1904038c85d164d011e3ab887516b22bf41f38ae5087600e45aa8b4b0a762c9c69a8a9107e60fd41ed89bf066208141998f0d049205e43f28b511c3e027c4138ce50ae2047c5898047010a02740cb888f11fa252c09f84bb092e12649a2807700e21dcc858824114e6193406d8118813f34d418781bd103e24d449b8a2b019603f409f8149013e06640d1872882f3208c7b781bc828f1eec05483330eaa2244253838c817b02f4412876f0b2a037208ed1a10ee21dbc0f681330222138c4aa410f85ea0be411283d103020d8a085c87b16ad02f64128823057e15d4045406184ca3902024ce6b03ce42b2018c6b3245a15e428b400182160cbc15e803916aa26fc3dd8ccf162604740308acb002e012457e83f1010a022c4be88e30062000467d8d4f1a1621dc43a85991efe08e43ff4001823a0af4053890903c2000405e817880c30f6c0fc8391068e02a40bc403d80722d5431486410c5e19245a58b3914e6018456583910079018601c8b550c9229cc3228b130692005c57e89bf07e218bc59c8641169618a415e87bb215a4fcc37f808b12c2043c67d80611a9d043e19782bd137e07840f5940f09f23f2205bc3db00722d546678b130bd22bf405b8aaf039e082c5398a910756012c0bf86290c822d2c0ef8189028e035c6e68427082a043a0bfc33302f3223c2f840b795fa0af401c8b55199e2c4c1a489bf065e005c5398649016e047443d816e80930d2401c8b5506da0ddc1b98aaf14e62bf400b8dac803f00e45aa87bb167221ec572862f02fe04742f48049003e33ec2f885ef0eae1f8c85684b100c640e43688f24809300e45aa87bb167218bc548804907b60fb4557838f111e17c4a0e875680932a4401c8b5510f62b9431785e92382224443a8757169605e41458aaf06fa01220bfc6b502fe42ba146cd010b2e36fc410428b9126112c1c7836f06b609441178de5051103ae0758e6a85132df400d8b4e85072d3400d8b72834b069467f41a9836e06a2140c06f22a509ee145899e84eb0acc6d4800f0446463a122ca9100362a820f7c08b10f226fa0cfc19f0d4e1a944db808a833f26fc59386b30115066e4458245164e1ad435989bf033e00bc0af808b18c20c2c3f588270196257c2e48ccf02e7216c5a6415f840e03744108595030d00be210802f08cd0126593888b215a21ec572808704ca0bb401c8b5502e60b5c13a88bd009217b4837875502be2c9c35a86b3033e26fc122827b0fd60a0415b8cc5033607ba140c9bf164e1acc35a827b0fd62d340fc8a9101160274471895101ba248c0228211000a137c3b9819b05fe207c28d8b1309e21df402584e3051a0e6c184419b88ca066c236427b98c21dc404e81ed09e909d6043826505da42b4735888b0d3202543f1880d1016094400781d518722082132d0ad1cd622e44008094839f00e45aa8911164d05ce4478336803f0e1c186827b070e0c34011801f111633ea011c3f12695007e1c38023061a007c0e7819b111e11b2011c7c102e5007e00f802304c9073e1738387061a067c140806f016a031c0658943123a258c43d80850f860fbc6a7887710ea11b42e481f10866073c11c827485031fac0af427b911e119213cc08b123109de0e7846c84eb0e2c76d427183be0e441fe8435091e2314144426f901a088a10cc2190f4d09b61548e1f05d60dc212ec099069d096606083d2848f18ec02c41ef83de073a10cc561001d07d6063896283df02d448e41bf889626c20c0c185037d05763b88c61204104ee05980bb0431040e08186350275054688c84c11ce504ee7dc92568207040c00d9284820b00e45aa8b57164e2d2c0438641215a21ec138409585ba42b201ccb5700b2041404a8aaf0072069a04ac09516a60574548885318fe2d32082c85500b204ec0438afd012a2d4c4298b4d0f76060201cc3a5116e04ec626861703de00e414f4095812a05745488857155e041457e8853169a082c5ab805911662004454887b02a2112c6658aca820b2d5c02c81f516a22e9408241f590ae2abc0ae8a9110a62d348ed8b5682bb21540ae8329010d05760ae8855164d06ae6678b5282bb) (ReplayFast.packedGroup 6 0x12640c38cd500d900ae4df803916aa00045a580310c82002c7a9808b1dda01748e08335005607cc24c818680630fcc3e191c0800b00e45aa8049155e002c0008b4b002a2c9c43b8b510a762d34856843b010e19042f785f1217a09547a9845d137e02744728923008a001409d8211092e126419a818707b60f4c1e887e31c3e038c03b89bd0f45001604e894b0116001473384bd037a42fc7ad817519c900ae3f58174802b005444680630002011a00ac049155e002c000801504aa00c42f4845d169626fc19b833500fa2244357802b0b8e1c8438e8b1310b22d347ec8755028e0274329894b144e2ce2018c001169601f40a1401f8b8a3d8a00ace6b010608bc1de8a9100c22b2c0248aaf0016000440c8b4b137e00540368f65003e00c48288a7313f604ac03ec8590249007e21a800110ea2d6403e8363003e267a041c3bd152201845e88b51002a1dc4036cacb086a00043f187e916b240e4454806d00fa24c438882a7025101f6058824d19f236f41cb80c480db10d4454903918e20d8c23f824d004601f2030c00b08ba08e41a68351034201a46014049809201845a94047808e1d52030cb5700c22b2c22e885b169a01c40008b4b0f76317c05b91c0809342b40248b51174a069a030c1db034d01263c882da806300045a5803916aa2d4c21a905121ea076c61b836314e60d945578a9101ae19340e0811705ae21645a68c7f16ad008e7dd9039054e088a00ad0ad002a2d3c5ab800b00722d5420a81a7089610ec5658afd24ea0d34548822f026a07e410a8162802b21645a68b4f16ae005485688b10fc620043b88b53045e317c0fc81351c8100560a88e1f251606cc0c28014803f06dc13d4001827e007c011804914e6196c5ab887716a200044588a5b055d00060188acb01d62bf401c8b5501fa008c0858ae5027e2d5c0008b4d082a113422780e080930124557803916aa03ac57e8061204e2d5a024c03101d62bf407e8acb16ae00040b9403196ae21dc5a8887b15ca007c0118b4f10ea2d6481c87e3055e32cc041401f96ae01b401c8b5500c22ce431780eb15fa03f42f4871b137e002c8339009011a2b2c00f8aaf218e00c40e7913500923742046d0ad1cd203f4036800b01d62bf401c8b5500c22ce4317900920ce17a4011871b137e21ec5729039055e065c00f8aaf0062073c13c9134803f03f403080eb15fa007c0b9406d81fa01840758afd16ae01b45a6801f803e0004565406d8ea200e45aa8061167203ac57e80fd012a2d5c317871b011a01b418282e705c620944119069111648b45a791a10eea03ec25e8df70b9102560d081a4811b023407e8819007203ac4648b5700c22d5457e8b39082a18bc01189bf012a41b442d88b1155e2d3c3f1803106023bb405d91a103e6047204acb5701fa023440c803901d6232443d889300c22d5457e8b39021e18bc2f4871b137e222c359828d01ba032c0ec8281122e389435a818d033e0fbc13b408d96ae018401c8b5501d62bf459c862f00461c6c4df887716a239048568875012a02343f182af15962d3c3b78197083e1dc461081d902450186593806101fa2b2c0758afd16ae0004031c85916990186030806305b62d345a78b5301d62bf41a4802316ae1eec43a8f0d16b2092443d8ae520721f8c1578cfb0ee2065c6b580cc804705245ac8251019e04245ab887b15ca298c16d4001815a00040118aae829321d45ab412986b206041ec40cf8da210540a480cf025211340a8c10b15c90526094841500722d5409f88a308a22b2c0a48b130bba055c5489275169d052601c8b55027e1bfc59c86d10a0e18e410e413fa1522d62094c2512159043e0058b56819f033c5ac41098b6a04a40848b5904a2203416d41099d2603ac3f186d1021e042444e410f8b6a1f8c10d810f001e2d3c3b881b71d7d04a617d8232823350041b0411385f606e42da800e820b2314456867703b903f60308b5281d72d5c07590ac81c70a9c1508177001e155482b80e2814f16240e3409f886e078a030c06116ad0126053891c801703f403881a701fa05cc04f803916aa002c539838906ee012457e400b81fa027c082803916aa046456583730016044c57e411981fa027c082828b0569044e0ef83fd1626505c0d5410580722d54548838b070e0dd45398afd04e22b2a04fc0fd06ca00e45aa809f15220e1c57e885d0209027e07e809f02e5002e01c8b5506e60ddc57e800b14e5027e01c8b5516960464593808701fa0d9404f8373071221ec5658a7315ca044c3dd8b53215a112c7cf815306ba1b441a18b38822719048e0875707b607e4089409f969600e408c8b2716aa190404380fd065e2bf409491c10eae17bc15e809e825303f41b287bb16a60c9472090ad07fa10ec45d848c8233217407ec36500722d54557837d07020db41c18afd15222b2c53980fd02322d2c7208e6b10ee42b421a904f016204a46ad835d169e36dc9ec813f02a2003a09fd04f167210d45898d7d1c660ad42538b5101de48546388db7001e4f64739911881fb00e45aa838314e60db4565837d15fa0d9407e904f1c7d046601c8b5506fa2bf41b6804980922b2a07ecb2705b600e45aa8b39070629cc1b68acb07022a441be8afd06ca3904856843501de31c46db80d7001e40b488c40db81ca04ca056c03916aa0dcc4df87bb169e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c69c90e903f62d940148055001e04dc5858c5727b2470c94e40478036490402382a906cd011e00f80310d322e340178b0b008e158462b8697168e1b4437b8b651a0e2a0402e8d6101f1017604b8058808f006c920800f054e265c69c4031803649042b1805d00622d1c2b1801b24823104368804703720f4c0978fb10949011e6208019003649040309411134a49c4023805280c3097c938920f01720a8416a82fb07a900c62b1801900364904030802f18821c2c13382a7044a0f843d58ddd00620f52030c5630036490402ec1610083059c02f804100b9017e0b381610ac6002454283e100d61544007405d9712006c2b1924117222dc40248a05094e162c3aa806b0f5a4a92024c4dd1f2100be00d924100920174017805480bb489c34a809f0399015600f8b3501ae006c9208b8d00aa027c2b08c570d2e40b45a34055803e006c92080d7171a0f64a1282a70b021a5c368826719fe2d1a024c01b24820154017804901521a642f88b34809303e400d924100aa011c04f8c4100920f641538266809301545a3801b248203e46208047013e0f4c0978048808f310400d80470dee13a401a914c80b3007c59a8b8d10522d1a02ac01f003649045c686950ab6158c07c833f01520f6c87d8e7916162af41be833680931b440a7860e808f2e448d58803172246ac85692410102011c2b086970dee2d945a39227134a2cd402480d71bc1012600f8b35215a2e448d592270576064404085610d2e1a649208047168e2e3407c8e73094e48b2023c267225d01161538447014100ae00f8b8d10322a045858389168e18f44ed801b000201145b281e90642341c350869d022a18446e0915d0e5603645bd8c8909da00ac2e58cc512be032c06f823b0521011600d80e9034d010e02a82ae803f2154021801f000100e60ff80dc80174a2c70f8185001500c615790a0805f1b0486f90fb2861007e43c82468023064c209400b88c609b2002c059171d00065ab8b4f1c8242b4735800b00722d540008b4b000a2bf44df802f00221f8c40082af16a6233c22788ab0da209bc4768b3902060f6c4488c612016011a008c02f169e390400f8aaf215a39ac005803916aa00045a5800515fa00440cb8bed089e2ce4081825b11521b4447688cf1a0e39e440c8a730ad232543078725046a13bc56585cb058207d2017c01f155e000442e808680232d3c8568e41001600e45aa80011696001457e89bf00222d4c467832d1152229c59c8103082a112c3689025027a1c948048acb03920b0408f4011803e2abc00880708057022c7d0401190322d3c00f8aaf215a3904005803916aa00045a5800515fa19042f8802f001e164c0158b3910b640945a68e811fb63a74008802105821b44030402f9c8242b473582a7089a2672008c0cb12be03740028afd00022d2c01c8b550c823a047ed8e9d002207240f7402b801600e45aa801f155e42b47358e410e2240e488c8acb082a0d3c06b885b0c4e2d3427d8e811625007e5a7801f005e164c01590ad1cd639046108b3917da440c007401f805e007c4458001169642b473587e310023e1c5a9402f803e222c0008b4b0d5e1ac40028afd215a39ac4df802f0fc620041578b53032e0634411402f9cd6002c0028afd00560fb48568e4100620124022846d226a105416f80cb005e0684565861120722ce48818930808b26fc0008b4b003e1abc3588031008a027448380490d56001457e83ed001600ac19b90ad1c82070c0e580cb017e0b641188f2501322ce41a8822300c10116000801f010e002c022404980022d2c00f86af0d62021c00589bf010a011602f8062806300045a5801f0d5e1ac4005800515fa0fb419a90ad1c8226fc368871f207211b489a8cc5159610bc2108208803f002c0008b4b000a2bf401583ed066a42b443b8e4110ea26fc28b87ad057e012401880451626017400f86d120722b2c0178b4f058202d4037896f13061bcc5f387fd0f8205a200fc02b0092001457e80011696002c28b87ad00620114589805d07da0cd415f90ad1c8226fc0b68b4f003e0b04030d039159501760008b4b215a39042c985bb001e1c945f686db167101260028afd07da002c0008b4b00560cd428b82bf215a39ac43d8875137e1f8c40082af169e2d4c0cb87bb0f82402c0c3877109be292c06580b5123e02144a08211219208e42194045800a2bf41f6800b00022d2c01583350a2e0afc3d68337215a39044df8031008a1054225844f226a43242328e21159629140e1842f172609742c984df0242032c7554045800a2bf401c80010a2e1eb401890ad1cd6011459c822304b50116735800515fa00e40008b4b001600ac28b850707da0cd415f8337008a42b2023c7250c1e16540b6404584b622a436888cf0e4a183c40c8575221100c6735904b1c8100ae8568e6b1c8200045a5803916aa1904325864d02062c9c5898a73220603c200fc03916aa00045a5864b0a0e1b44111821d167100165a7800516ad00560de80bc800b38fc856800516a62e9416d4005807200045aa8049155e11745a58015164e021c3208f53000a171400f87250e5a1fac3f6819d217a049a002c03916aa00045a58049155e005459380310016021c43b8b510c823d4c1de89bf000a0294548893300560f6c43a8b59087617c42f78e1f0666098414b81fd0276) (ReplayFast.packedGroup 6 0x3c585859306e61d5c11681ed0eaa417c1a780d700422d1c073801b00de07c44978cfb0485008600f800110f2069c856832d119e312417b810d0201006e00f8b8d24ea2a7c1b9834f01ae1d5c791905f0eaa08b44ed8bf302ca039c0048a81092e12c425780cb16422cd409c891f012e408405583eb21fd00263aa84ab03a5001e3e887cf0fe6000c00088790f5a00140d390ad000e0d2422590391aea075c5f08009008a24c4015839b06ba004e06b801a8013395c73c8c6f1f76008c0c182a700f209341c880c4800f007c001800110f22b6440c8b71171a42a43c88b7b000e00241ba82390ee61dc42cf82e70ffa260c1a881a100dd0026001800110f21fcc40c81a7215a42a43c88a9f00122c2c20f842100261dcc3b8859f0ffa031c4c240138006069c856841501d22f840008879045e0d2c009801b803e2e345a381031d4d001e00f8003000221e45c68b7b15b21fcc0b887ad000a276c0d390ad24ea2a7c003800916160dcc116823f047a1d5c3aa834f1e46035c00d844d089e003c2c98021168e039c0728038804305c44ed913d00ae01dc07c81e501922cd200dc003034e42b4074800d002709d4458883f059e088a006c01f000221e45c68b470642040c4e4801f171a276c5a3810318420192004c8bb08761004192810506a5001e00f8003000221e456c8b8d034e42b41178ba5045a2c2a002c003000221e40d390ad037e2b644d88ca10066007c00190ad034e10ec0008879171a2c2c1b984150f5a2dc43ab834d03f208bc09a4003803649040028167002601ec15480030f5626746508ef90ac2027c7ce84588007006c9208005002601ec15480030d1600843d44003803e006c920800502ce093c17680250d02004c03d8875000e00340019331001e39f40fc8c5e800f059c0b0800700110096002801b2482004c03d816702c20104014800980120092014c0050082006c9208167049e004c03d81610d02003401287ad0f361a3c2da872f06bd00969638cc100d6003c5e78e7c804300d400d9241000a059c12787e3002601ec0208ea310ea0b4c09a822f01a9004e00f801b248200140b381610d02158c02f800d0026009434780290fc6093c00180b900420a22014d41123c1009600f801b00261a04920800500be00342b181610d12147c3f98003241e0a9c3d58b7d0fc600863d6856300aa01ac3b7858d1ead004e340801b2482001402f800d0ac6058443a80410a3e1eb43f982ed0eaa129c02484a4801b2dc443a8282800b004c00d800d006221d400285630d2a3104368924107b20f4c19e82a7025e034c13384a51f622d22009c01b001a00c443a80050ac61a5434c8c412482044c0dc87ab134a0a9c0698b370026098c2f7400d803e006c9208037004a34e41e983d703f60a8419f927121be00bc0078c57172a00a443a800d004100be0dc81b50d2e43bc07c4021803e006c920802507ae0a840fd833f24e22f8486f869907a634e443a8005000e000c59b8b0d16e6206432085ef096e12e42f88fdb015203e40da800f0b26158491f8020804b007c01b801b248200bc43a8047004a100c73c84050ab606c41138ddd24e2161c465827f0005009600d9241006e00bc43a8047000a0f6c55f80250362018c0c98067043d009600d9241005e21d402382eb007601741099227004a089400781b9036e01fa012d2270426006c43a8abf161a087c012806b031e03e406b81b7001e0a9c1ec8415218d009600f821f244e006c43a8abf161a00143408fbf059a0b4420a903700e600945be9275048a3f94142828701520edc09680f880bb006c0178875157e490401b8047007600141ed80111bba01841508fbf01521e9c20a80f90ac2035c8be800f044a109c10f40478036003201dc01b005e21d4002803b001a4cca01dc01b006e49041fe8e79080a156c0d88535044d00be00f8037003649045c6802f1616011c1c4837d06e62a0455e8ad900c600ec1a04047803600bc01b9241008e100c73c84050ab642ec0d88227166a1a6402e8697005217c40db8106805f00dc00d924107fe43ec2ad8c0f044e01740174047806e006c9208047044a018c01d80f9031e034423183c70892086201dc01f0036490401b8063044a2e349ec803b01462a040078b47244e18f40144063981e4a2c2b08f9c808f007c5858abd171a0f6c01b801b062e2b6402380630362064c033c07500364904945920118ca1a42031c0f900b3035c86340479c762af201bc01f003649043f180470ab615843d0879b07b20f5c8e98415013e0c6c08983db1cf2003c01b844904521a4434c8193002214cc166805901f202a40308875171a2cd42f886451642205412982370ec1018600d924680b3006c920938d045e050400f822f04522e44585904115b1011e34b801f0036490402385b501ee089c34c927121be044c1ec82a704ce4914081802701f202a402c88750be22cda023c2a107ae0b543d44031803649042b18c410d2a00c402e80472821017600f8b8d24e2437c5b286411669011e2da82a1254a0b541ea903105f6004a020c01b248205843458047008201ea02ac755094e0242023c68b003649040b3816117220aa460787a9049e163c5c4806b05a64e341178c7316f500a6018801b248200a403d868b181d00a600f801b248200c434c8b8d008e019c0c986bf0322)) (q (ReplayFast.packedGroup 6 0x3c55e8337034e0abc22780210fc61dc411f87510f121e1c015819713b6096c01a82210c4e2d1a01ac0a91f5202cc5408b3503aa02aa018c6570625003e00f8003215a001440087510f12069c157844f000221e40178ad91fee06bc007402f803e00bc5c6402b8006001400088790fc613743c94007800642b40d38005055e113c003802b1c3e0962015c01f000e00a400181a7000221e4856800516f60abc2278b8d0056004c56c802f86e60db458583fd157900ae1ed80070006069c8568005055e008401580c1079600b60018005000221e45bd87e318061dc454f822f03ee07e410a8335157900ae0148003034e42b400282af089e4a2c02b802704de189a013c003000221e4856800516f6200417682af032e1f8c4ed80268053000c0d3800110f242b40028b7b10020bb4157844f032e1f8c4ed917d035e0aa41e9800f00ae3c0c0108027968e005e13e8220800f007c3a88003215a00140d382af089e001c3d492a500360f2c0078021002e06dc013825b094a313487d84c510bd009e00f8003000221e4856800516f61f8c40081a7055e001c6018a9f101a00641a482530ea228fc19580251cf201440b58285050e04b499540258006000443c90ad000a0abc51f8b7b0fc61dc411e8c0305d60cbc25285690006000443c90ad000a0abc4ed84a7025e161426284bf0352040459086292616085a00bc497000642b40d38005055e113c4069113004606ec0c580168047007c001800110f22d1c856800516f62e3415787e313b61b4438281030c1e1dc427780650c210086001800110f242b40028b7b034e0abc2278ad90026007c00190ad000221e456c83db000a2dec5c6880105da0abc0cb880b0fc6276c44390a9036e03cc07f884d15022d1c31e8771045e36f46108b0b2016032c0378281125e119c75e8241038a023c6b5400f8006000443c90ad000a2dec0d387e306ca003c56c8cb319f1003e00f800f1719006e00190ad000a069c157844f101a0f4c0d781592226005e004806a80271f8c006ccb306c50026001800110f22dec00493bd097e1292004c003000221e400287e30f25001e00190ad000a069c157844f0f420f4400f8559000a1e8400c87510006000443c90ad16f62e3440082ed055e065c40687e3034e0f6c87d8e7916160cac55e90db06fa1dc4117833509be1e4c80592c5041645f48898b47277a13bc0b5834901990016001800110f22dec00f800d000e000c85681a700261e94153822304a2056c368800110f22e345a38be122ba1e8c2d68053089e0a842ac806b004e125c00b800916e200144ed802d277a006c56c8e2500462a0454f801f035a23b40c78e790156217a00dc01f18ba052c01588ce8027001c3d1801f000642b40d38007001a005c000887917d2088c5a38b8d04a2040c5f086d100122dc400289db0b5a1cfc2b28053004e029c227801b22ba13745bd801325b200b42768ad91c4a2a040118a9f009614fc2a086690f06040404382ed00421174044402386ea051200dc8a92159005e0018007000a069c3d280e30f45004e00f835d06c609341158ff704d6212c467400f86e60db45858c4d15790036001800d116242b2006c01f0006001c3d181a70f4a0a9c856844f001e15542af8119000221e481c8ad9171a10ec58583730b56105400280e30d962d1c1a78bf301ae005c5404009800e000c0008879034e42b43d287a3054e0024585800d20722b640098bed1162216c0078415157a16ac02c86268027007c001800110f200245858b8d215a069c006903915b20dcc00387a5000a1e8c07182a700261054227800f0abe155408c885b069e4a5406b8017813603e2009c003215a22c4006c003215a069c00387a5054e088c12887a30b5a014c227873f000221e4004800501c60f4c1ed8257003e000443c8b8d161642b41be833503f21dac01087790099002600181a7000e1e9415390ad001a088c004400d800642b40d3843b1161002600f8003000221e45c681a7215a001c3d280050f46038c6268abd054e002456c836d04a216b4029802711da0f6c87d8559020e0cda004c43b069240e46aa81e718ba24c408d40078006000443c80330f5a000c0d390ad000e00242259039001a298c010400d800642b40d3800110f2079c0ed8be11cae03bc11582230025002600f8003000221e45c6800705da2dc43d681a7215a2b6400d8017004a00a4007802300120db455e8c4d036622c2004c7550006000443c819716f6007c22e800110f22d1c5c689db110e42a47868249016a2504218834d069e2fcc93a800901ae00345408a9f03122c82011c0290006000443c80228053000c0d391032159009600f801b05da000c0008879171a221c0d390ad065a2fb4458800f0dfe0a9c467907708ba2af472b8b7b06da0c6417e822f0ee20d441a681a100d1005e3d680070006000443c8ad9003642b40408017044622c200bc7ad0006000443c8b710eae02043d680070006000443c8ad9003642b40128017117a077200bc01f0006000443c8b4715b22e341768b71034e2f84081809322ba09cc7538a8116f6007c5a38ad9171a276c13e93bd01b6005c1028abc804b000c00088790102008e3d6800715b2006c8568021803e22a401e88b08037007c001800110f22e341768b71000a069c85690a90f221054226844f0876) (ReplayFast.packedGroup 5 0x443c8abd07b642b4002880d001200641298ad916f62e3440082af0fc60cac60185eb0ede2a7c0fc84dd277a4cac07a91128023007c0048003000221e48568005034e0abc0038b7100662dec5c6880110161f8c253873f09861324263812f254a2c84080806b0bc200fc0c58a811aee1dbc04393bd0e0a196c3a3400f8012000c0008879034e00140038b7116f61f8c73c84c70017156468e40098006000443c90ad000a069c157844f000e2dc4406800925160f4c005801115b2003c13788ab0376216c07c848501a100467df83d306c60d74126838f072a104c06880c2801f000c0008879168e069c8568005055e113c004928b00ae2dec0cb87e313b61dc43b78d19047e04ca005c01f0006069c8568005055e113c00483d307b64a2c0008879000e2dc45c680ed1502216c42c8abd20de0402004c003034e42b400282af036606bc0608003215a00140d382af089e22ac00f8003215a069c00282af089e387c0008879000e2dc45bd8b8d10020bb40cb87e313b6216c42c8abd0016040451f847f17c2021c63886410bde2b643b784991dda1dc400e805a800f000c0008879215a00145bd81a7055e113c003879d07a245f41ec83db00262b640178009005a0302004c003034e42b400282af089e001c3ce83d122fa20043a8837b05aa01ac3cd802b101a444c00440078006069c8568005055e113c0038e1f04b2001c00190ad000a00ac0d382af089e0f4415087a10035001e00f8003215a001440087510056001c3c48255000221e45bd8b8d05da069c15781970fc6276c44390a907b6003c010801701ae00a424b8771047a08fc1a7801108ba43ec1fe84310ad22af449f80150221004600f8003000221e485680051002003c0d382af089e00ac01481b722fa1e8415081af00420f6c3a88787101a008c73c8abd0022034419b825b0062007c0148349000642b400288010ea21e1c157800110f2013c013866f016606a459a852f0c11008e00f8029000642b400282af036e008401581a7089e009412d40158ee20cdc2f5823f015e083400a4017803e00ac003800f00420f6c001800110f242b40028b7b171a069c157844f0fc6005c87d83fd157a17ac3b881f9045e04d43c980231156121402183cb191a030200bc01f001e008400190ad000a20043a887870a0e00ac000887916f60bb40d382af089e065c3f189db0ee21dbc011825b006a1c6c1978e790ad2005c30f8b46802f08fc11e801701b613bc27680c7019625344b1891f0b922084992808f0402053478384ba8047000c0008879215a00145bd826f168e13b40114035803e0f6c001800110f242b40028b7b1002))) (q (q (ReplayFast.packedGroup 3 0xc0008879000e2dc442d801f0016000c0008879001242b400281a7055e001c5b88033171a202c55e800f094e1cfc26184c9098e4a94590810100d600fc3228159150207442f785f30d3202a40ca400f8016000c0008879001242b400281a7055e113c5bd87e307a21e8468e400b803e000c0d3800110f22b641ed90ad000a2034004801904a6001c5b88b7b171a20043f1800f157a0044005801321f60cac60185eb153e07e43be816a8027007c0048003000a42b4157800110f22e342ac82eb094a28fc26e84f9168e495c098400b8006000443c800f157a00440d38009000a2dec3f18013001643ea009c01f0006) (ReplayFast.packedGroup 2 0x3e00f8003000221e485681a7000a0abc227800716e200cc004800b10b600645bd8801001e1dac00884690f1e0d8c67c801301e643ec1dd4011803e2e347fb877d01ae03fc5908d6f168d003e1ed8003000221e40028b7b0fc607e46598003000221e485681a7000e2dc4005885b157a33e41b283348017)) (q (ReplayFast.packedGroup 1 0x21e400287e3055e113c5bd800b001a007c001800110f242b40d38005055e113c0038b710012002c5c68b7b01ae06bc07f83d3168e003c6b784c31641) (ReplayFast.packedGroup 0 0x496000c00090ad034e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h115 h122 h126 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2834,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3960,Z850,Z850⟩,Z1510,(R u122 Z2160 122)⟩,⟨⟨(R u71 Z313 71),(R u61 (R u57 Z3118 57) 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,(R Z4030 u126 126),Z996,Z996⟩,Z1627,Z2276⟩,⟨⟨Z521,Z3390,Z521,Z521⟩,⟨Z1168,Z4095,Z1168,Z1168⟩,(R Z1796 u115 115),Z2415⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4159,Z1390,Z1390⟩,(R u70 Z1940 70),Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3979,Z884,Z884⟩,Z1540,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3246,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4047,Z1039,Z1039⟩,(R u65 Z1673 65),Z2333⟩,⟨⟨Z555,Z3489,Z555,Z555⟩,⟨Z1202,(R Z4111 u126 126),Z1202,Z1202⟩,Z1829,Z2446⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u7 Z1978 7),Z2742⟩⟩,⟨⟨⟨Z141,Z2902,Z141,Z141⟩,⟨Z919,Z3996,Z919,Z919⟩,Z1567,Z2235⟩,⟨⟨Z448,Z3308,Z448,Z448⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,Z2360⟩,⟨⟨Z576,Z3610,Z576,Z576⟩,⟨(R u122 Z1313 122),Z4127,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1848,Z2479⟩,⟨⟨Z746,Z3922,Z746,Z746⟩,(R u61 Z1437 61),Z2022,Z2767⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3052,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4013,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1590,Z2259⟩,⟨⟨Z486,Z3351,Z486,Z486⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,Z2390⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,⟨(R Z1373 u123 123),Z4143,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1892,(R u122 Z2581 122)⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1485,Z2060,(R Z2805 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3966,Z858,Z858⟩,Z1519,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 Z3129 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1633,Z2306⟩,⟨⟨Z526,Z3417,Z526,Z526⟩,⟨Z1176,Z4099,Z1176,Z1176⟩,Z1800,Z2420⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,(R Z4163 u126 126),Z1394,Z1394⟩,(R u70 Z1947 70),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3984,Z895,Z895⟩,Z1545,Z2223⟩,⟨⟨Z421,(R (R Z3259 u123 123) u125 125),Z421,Z421⟩,⟨Z1048,Z4051,Z1048,Z1048⟩,Z1695,Z2340⟩,⟨⟨Z559,Z3498,Z559,Z559⟩,⟨Z1212,Z4115,Z1212,Z1212⟩,Z1833,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R u71 Z1994 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2907,Z164,Z164⟩,⟨Z929,Z4000,Z929,Z929⟩,Z1572,Z2239⟩,⟨⟨Z454,(R Z3312 u126 126),Z454,Z454⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,(R Z2378 u126 126)⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,⟨Z1322,Z4131,Z1322,Z1322⟩,Z1858,Z2484⟩,⟨⟨Z755,Z3926,Z755,Z755⟩,Z1457,Z2033,Z2776⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3093 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4017,Z981,Z981⟩,(R (R Z1611 u64 64) u160 160),Z2264⟩,⟨⟨Z495,Z3359,Z495,Z495⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1757,Z2395⟩,⟨⟨Z625,Z3749,Z625,Z625⟩,⟨Z1377,(R Z4147 u115 115),Z1377,Z1377⟩,Z1905,(R u122 Z2587 122)⟩,⟨⟨Z791,Z3944,Z791,Z791⟩,Z1492,Z2117,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2854 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3970,Z868,Z868⟩,(R Z1532 u126 126),(R (R (R Z2193 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1005,Z4039,Z1005,Z1005⟩,Z1637,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z532,Z3441,Z532,Z532⟩,⟨Z1186,Z4103,Z1186,Z1186⟩,Z1812,Z2425⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,(R Z4167 u126 126),Z1404,Z1404⟩,Z1952,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1558,Z2227⟩,⟨⟨Z428,(R (R Z3263 u123 123) u125 125),Z428,Z428⟩,⟨Z1057,Z4055,Z1057,Z1057⟩,Z1701,Z2345⟩,⟨⟨Z563,Z3519,Z563,Z563⟩,⟨Z1280,Z4119,Z1280,Z1280⟩,Z1838,Z2464⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R u71 Z2002 71),Z2755⟩⟩,⟨⟨⟨Z190,Z2911,Z190,Z190⟩,⟨(R Z949 u115 115),(R Z4004 u115 115),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1578,Z2250⟩,⟨⟨Z468,Z3317,Z468,Z468⟩,⟨(R u70 Z1100 70),(R Z4071 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2382⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4135,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1879,Z2541⟩,⟨⟨Z766,Z3930,Z766,Z766⟩,(R (R Z1476 u89 89) u125 125),Z2042,Z2783⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3097,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4022,Z986,Z986⟩,Z1617,Z2268⟩,⟨⟨Z504,Z3376,Z504,Z504⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2407⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,⟨Z1381,(R Z4151 u126 126),Z1381,Z1381⟩,(R u6 Z1918 6),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z821 65),Z3950,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,(R Z3975 u126 126),Z876,Z876⟩,Z1536,Z2205⟩,⟨⟨(R u1 Z370 1),(R u61 Z3227 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨(R Z551 u140 140),Z3470,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1194,(R Z4107 u115 115),Z1194,Z1194⟩,(R (R Z1824 u52 52) u164 164),Z2433⟩,⟨⟨(R u7 Z691 7),Z3902,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u7 Z1968 7),(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3992,Z907,Z907⟩,Z1563,Z2231⟩,⟨⟨Z437,Z3298,Z437,Z437⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1710,Z2353⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4123,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1843,Z2473⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1426,Z2011,Z2760⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4009,Z954,Z954⟩,Z1585,Z2255⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨Z1110,(R Z4075 u126 126),Z1110,Z1110⟩,Z1744,Z2386⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1365,Z4139,Z1365,Z1365⟩,Z1884,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),Z2049,Z2792⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u61 (R u57 Z3111 57) 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,(R Z4026 u115 115),Z992,Z992⟩,Z1621,Z2272⟩,⟨⟨Z512,Z3384,Z512,Z512⟩,⟨(R u71 Z1155 71),Z4091,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,Z2411⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,(R Z4155 u115 115),Z1386,Z1386⟩,(R u6 Z1924 6),Z2685⟩,⟨⟨Z845,Z3956,Z845,Z845⟩,Z1505,(R u122 Z2155 122),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z852,Z3962,Z852,Z852⟩,Z1512,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u61 (R u57 Z3122 57) 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4031,Z998,Z998⟩,Z1628,(R u61 Z2279 61)⟩,⟨⟨Z522,Z3412,Z522,Z522⟩,⟨Z1170,(R Z4096 u115 115),Z1170,Z1170⟩,(R Z1797 u115 115),Z2416⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,(R Z4160 u126 126),Z1391,Z1391⟩,(R u70 Z1941 70),Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3980,Z886,Z886⟩,Z1541,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3247,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4048,Z1041,Z1041⟩,(R u65 Z1679 65),Z2334⟩,⟨⟨Z556,Z3491,Z556,Z556⟩,⟨Z1204,Z4112,Z1204,Z1204⟩,Z1830,Z2450⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1413,(R u71 Z1988 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2903,Z161,Z161⟩,⟨Z921,Z3997,Z921,Z921⟩,Z1569,Z2236⟩,⟨⟨Z450,Z3309,Z450,Z450⟩,⟨(R u70 Z1086 70),Z4064,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2362⟩,⟨⟨Z577,Z3611,Z577,Z577⟩,⟨(R u122 Z1314 122),Z4128,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1849,Z2480⟩,⟨⟨Z749,Z3923,Z749,Z749⟩,(R u61 Z1443 61),Z2023,Z2768⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3089 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4014,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1595,Z2260⟩,⟨⟨Z487,Z3352,Z487,Z487⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,Z2392⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R (R Z1374 u89 89) u123 123),Z4144,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1895,(R u122 Z2582 122)⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,Z1486,Z2061,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2846,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,(R Z3967 u115 115),Z860,Z860⟩,(R Z1529 u126 126),Z2170⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u61 Z3166 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1634,Z2311⟩,⟨⟨Z527,Z3422,Z527,Z527⟩,⟨Z1178,(R Z4100 u126 126),Z1178,Z1178⟩,Z1801,Z2421⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4164,Z1395,Z1395⟩,(R u70 Z1949 70),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2890,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3985,Z896,Z896⟩,Z1546,Z2224⟩,⟨⟨Z424,(R (R Z3260 u123 123) u125 125),Z424,Z424⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2341⟩,⟨⟨Z560,Z3500,Z560,Z560⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,Z1834,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,(R u71 Z1997 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z187,Z2908,Z187,Z187⟩,⟨Z935,Z4001,Z935,Z935⟩,Z1573,Z2240⟩,⟨⟨Z459,(R Z3313 u126 126),Z459,Z459⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,(R Z2379 u126 126)⟩,⟨⟨Z586,Z3635,Z586,Z586⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z758,(R Z3927 u115 115),Z758,Z758⟩,Z1462,Z2034,Z2777⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3094 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4018,Z982,Z982⟩,(R (R Z1612 u64 64) u160 160),Z2265⟩,⟨⟨Z496,Z3372,Z496,Z496⟩,⟨(R u71 Z1142 71),(R Z4084 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,Z2399⟩,⟨⟨(R Z627 u69 69),Z3750,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z4148,Z1378,Z1378⟩,(R u6 Z1909 6),(R Z2590 u113 113)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,Z1493,Z2132,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2855 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3972,Z872,Z872⟩,(R Z1533 u126 126),(R (R (R Z2194 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1011,Z4040,Z1011,Z1011⟩,Z1638,(R Z2326 u125 125)⟩,⟨⟨Z534,Z3443,Z534,Z534⟩,⟨Z1190,Z4104,Z1190,Z1190⟩,(R (R Z1820 u52 52) u164 164),Z2427⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1405,Z1958,(R u61 Z2702 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2894,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3989,Z902,Z902⟩,Z1560,Z2228⟩,⟨⟨Z431,Z3295,Z431,Z431⟩,⟨(R u6 Z1060 6),Z4056,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1704,Z2346⟩,⟨⟨Z564,Z3524,Z564,Z564⟩,⟨Z1286,Z4120,Z1286,Z1286⟩,Z1839,Z2468⟩,⟨⟨(R u71 Z727 71),Z3915,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1422,(R u71 Z2003 71),Z2756⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u115 115),Z4005,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1579,Z2251⟩,⟨⟨Z469,Z3318,Z469,Z469⟩,⟨(R u70 Z1102 70),Z4072,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1741,Z2383⟩,⟨⟨(R Z602 u5 5),Z3645,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4136,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1880,Z2560⟩,⟨⟨Z771,Z3931,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),Z2043,Z2785⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3103 u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z4023,Z987,Z987⟩,Z1618,Z2269⟩,⟨⟨Z506,Z3378,Z506,Z506⟩,⟨(R u71 Z1150 71),(R Z4088 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2408⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,Z4152,Z1382,Z1382⟩,(R u6 Z1920 6),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,(R Z3976 u126 126),Z878,Z878⟩,Z1537,Z2214⟩,⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,(R u1 Z1647 1),Z2330⟩,⟨⟨(R Z552 u140 140),Z3471,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1196,Z4108,Z1196,Z1196⟩,(R (R Z1825 u52 52) u164 164),Z2435⟩,⟨⟨(R u7 Z694 7),Z3903,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,(R u7 Z1971 7),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3993,Z911,Z911⟩,Z1564,Z2232⟩,⟨⟨Z440,Z3299,Z440,Z440⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1715,Z2356⟩,⟨⟨Z570,Z3551,Z570,Z570⟩,⟨(R (R Z1295 u58 58) u154 154),Z4124,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1844,Z2476⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1427,Z2016,Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4010,Z957,Z957⟩,Z1586,Z2256⟩,⟨⟨Z480,Z3323,Z480,Z480⟩,⟨(R u7 Z1113 7),Z4076,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1745,Z2387⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨(R (R Z1370 u89 89) u123 123),Z4140,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1886,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z778,(R Z3935 u126 126),Z778,Z778⟩,Z1481,Z2051,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u61 (R u57 Z3112 57) 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4027,Z993,Z993⟩,Z1622,Z2273⟩,⟨⟨Z513,Z3385,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4092,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,Z2412⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,(R (R Z4156 u115 115) u126 126),Z1387,Z1387⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨Z846,Z3957,Z846,Z846⟩,Z1506,Z2156,Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2836,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3964,Z854,Z854⟩,Z1513,(R u122 Z2162 122)⟩,⟨⟨Z315,(R u61 (R u57 Z3123 57) 61),Z315,Z315⟩,⟨Z999,Z4032,Z999,Z999⟩,Z1629,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z524,Z3413,Z524,Z524⟩,⟨Z1172,Z4097,Z1172,Z1172⟩,(R Z1798 u115 115),Z2418⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4161,Z1392,Z1392⟩,(R u70 Z1944 70),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3982,Z892,Z892⟩,Z1543,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3257,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2335⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,⟨Z1207,Z4113,Z1207,Z1207⟩,Z1831,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,(R u71 Z1991 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z162,Z2904,Z162,Z162⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1570,Z2237⟩,⟨⟨Z451,Z3310,Z451,Z451⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2368⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨(R u122 Z1315 122),Z4129,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1850,Z2482⟩,⟨⟨Z751,Z3924,Z751,Z751⟩,(R (R Z1449 u25 25) u157 157),Z2025,Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3090 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4015,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2261⟩,⟨⟨Z490,Z3353,Z490,Z490⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2393⟩,⟨⟨Z619,Z3743,Z619,Z619⟩,⟨Z1375,(R Z4145 u126 126),Z1375,Z1375⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨Z789,Z3941,Z789,Z789⟩,Z1487,Z2062,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,(R Z3968 u115 115),Z863,Z863⟩,(R Z1530 u126 126),Z2188⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u61 Z3167 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z4037,Z1003,Z1003⟩,Z1635,Z2317⟩,⟨⟨Z528,Z3424,Z528,Z528⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1803,Z2422⟩,⟨⟨(R u70 Z674 70),Z3872,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,(R Z4165 u126 126),Z1402,Z1402⟩,(R u70 Z1950 70),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3986,Z897,Z897⟩,Z1552,Z2225⟩,⟨⟨Z425,(R Z3261 u125 125),Z425,Z425⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2342⟩,⟨⟨Z561,Z3501,Z561,Z561⟩,⟨Z1214,(R Z4117 u115 115),Z1214,Z1214⟩,Z1835,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R u71 Z1999 71),Z2753⟩⟩,⟨⟨⟨Z188,Z2909,Z188,Z188⟩,⟨(R Z947 u115 115),Z4002,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1575,Z2242⟩,⟨⟨Z460,(R Z3314 u126 126),Z460,Z460⟩,⟨(R u70 Z1097 70),Z4069,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,(R Z2380 u126 126)⟩,⟨⟨Z587,Z3641,Z587,Z587⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4133,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨Z760,(R Z3928 u115 115),Z760,Z760⟩,Z1468,Z2035,Z2780⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z4019,Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),Z2266⟩,⟨⟨Z501,Z3373,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2401⟩,⟨⟨(R Z628 u69 69),Z3752,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4149,Z1379,Z1379⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2135,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2857 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3973,Z873,Z873⟩,Z1534,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u61 Z3225 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z540,Z3446,Z540,Z540⟩,⟨Z1191,Z4105,Z1191,Z1191⟩,(R Z1821 u164 164),Z2430⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,Z1406,(R u7 Z1965 7),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3990,Z903,Z903⟩,Z1561,Z2229⟩,⟨⟨Z433,Z3296,Z433,Z433⟩,⟨(R u6 Z1065 6),(R Z4057 u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,Z2348⟩,⟨⟨Z565,Z3545,Z565,Z565⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),(R Z4121 u126 126),(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1841,Z2470⟩,⟨⟨(R u71 Z729 71),Z3916,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1423,(R u71 Z2004 71),Z2758⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2975 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1581,Z2253⟩,⟨⟨Z472,Z3319,Z472,Z472⟩,⟨(R u70 Z1103 70),Z4073,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,Z2384⟩,⟨⟨(R Z604 u5 5),Z3647,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1353,Z4137,Z1353,Z1353⟩,Z1881,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z772,Z3932,Z772,Z772⟩,(R Z1478 u125 125),Z2045,Z2786⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u61 (R u57 Z3106 57) 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z4024,Z989,Z989⟩,Z1619,Z2270⟩,⟨⟨Z507,Z3380,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,Z2409⟩,⟨⟨(R u6 Z644 6),Z3810,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,(R Z4153 u115 115),Z1384,Z1384⟩,(R u6 Z1921 6),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2818⟩⟩⟩,⟨⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z880,Z3977,Z880,Z880⟩,Z1538,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2331⟩,⟨⟨(R Z553 u140 140),Z3472,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,Z1827,Z2437⟩,⟨⟨(R u7 Z695 7),Z3904,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R u7 Z1976 7),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3994,Z913,Z913⟩,Z1565,Z2233⟩,⟨⟨Z442,Z3300,Z442,Z442⟩,⟨(R u6 Z1074 6),(R Z4061 u126 126),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1716,Z2357⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,⟨(R u122 Z1308 122),Z4125,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1846,Z2477⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,Z1428,Z2017,Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2982 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,(R Z4011 u126 126),Z963,Z963⟩,Z1587,Z2257⟩,⟨⟨Z481,Z3327,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4077,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2388⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4141 u115 115),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1889,(R u122 Z2578 122)⟩,⟨⟨Z781,(R Z3936 u126 126),Z781,Z781⟩,Z1482,Z2054,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u61 (R u57 Z3116 57) 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4028,Z994,Z994⟩,Z1623,Z2274⟩,⟨⟨Z516,Z3386,Z516,Z516⟩,⟨Z1158,Z4093,Z1158,Z1158⟩,Z1783,Z2413⟩,⟨⟨(R u6 Z651 6),Z3818,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1388,(R Z4157 u115 115),Z1388,Z1388⟩,(R u70 Z1935 70),Z2689⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,Z1508,(R u122 Z2157 122),Z2830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3965,Z856,Z856⟩,Z1518,(R u122 Z2163 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u61 (R u57 Z3124 57) 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1631,Z2304⟩,⟨⟨Z525,Z3415,Z525,Z525⟩,⟨Z1174,Z4098,Z1174,Z1174⟩,Z1799,Z2419⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1393,Z4162,Z1393,Z1393⟩,(R u70 Z1946 70),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3983,Z894,Z894⟩,Z1544,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3258 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1045,Z4050,Z1045,Z1045⟩,Z1693,Z2337⟩,⟨⟨Z558,Z3496,Z558,Z558⟩,⟨Z1210,Z4114,Z1210,Z1210⟩,Z1832,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u71 Z1993 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z163,Z2906,Z163,Z163⟩,⟨Z926,Z3999,Z926,Z926⟩,Z1571,Z2238⟩,⟨⟨Z453,(R Z3311 u126 126),Z453,Z453⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,(R Z2376 u126 126)⟩,⟨⟨Z579,Z3632,Z579,Z579⟩,⟨(R Z1316 u89 89),(R Z4130 u126 126),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1851,Z2483⟩,⟨⟨Z752,Z3925,Z752,Z752⟩,Z1456,Z2028,Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3091 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4016,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),Z2262⟩,⟨⟨Z493,Z3355,Z493,Z493⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,Z2394⟩,⟨⟨Z622,Z3746,Z622,Z622⟩,⟨Z1376,Z4146,Z1376,Z1376⟩,(R Z1901 u69 69),(R u122 Z2585 122)⟩,⟨⟨Z790,Z3942,Z790,Z790⟩,Z1488,Z2063,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2853 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3969,Z866,Z866⟩,(R Z1531 u126 126),(R (R (R Z2191 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u61 Z3168 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1636,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z529,Z3427,Z529,Z529⟩,⟨Z1184,Z4102,Z1184,Z1184⟩,Z1804,Z2424⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4166,Z1403,Z1403⟩,(R u70 Z1951 70),(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z88,Z2892,Z88,Z88⟩,⟨Z898,Z3987,Z898,Z898⟩,Z1553,Z2226⟩,⟨⟨Z427,(R Z3262 u123 123),Z427,Z427⟩,⟨(R Z1056 u69 69),Z4054,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,Z2343⟩,⟨⟨Z562,Z3505,Z562,Z562⟩,⟨Z1269,Z4118,Z1269,Z1269⟩,Z1837,Z2462⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R u71 Z2000 71),Z2754⟩⟩,⟨⟨⟨Z189,Z2910,Z189,Z189⟩,⟨(R Z948 u115 115),(R Z4003 u115 115),(R Z948 u115 115),(R Z948 u115 115)⟩,Z1576,Z2243⟩,⟨⟨Z463,(R Z3316 u126 126),Z463,Z463⟩,⟨(R u70 Z1099 70),Z4070,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,(R Z2381 u126 126)⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z4134 u115 115),(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R Z1876 u5 5),Z2487⟩,⟨⟨Z761,Z3929,Z761,Z761⟩,(R Z1475 u89 89),Z2038,Z2782⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z4021,Z985,Z985⟩,Z1616,Z2267⟩,⟨⟨Z503,Z3375,Z503,Z503⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2406⟩,⟨⟨(R Z630 u69 69),Z3754,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1380,Z4150,Z1380,Z1380⟩,(R u6 Z1915 6),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3948,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1496,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2858 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3974,Z875,Z875⟩,Z1535,Z2203⟩,⟨⟨Z368,(R u61 Z3226 61),Z368,Z368⟩,⟨(R Z1028 u5 5),(R Z4042 u115 115),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1640,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z550 u140 140),Z3469,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1193,Z4106,Z1193,Z1193⟩,(R (R Z1823 u52 52) u164 164),Z2432⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1407,(R u7 Z1967 7),(R u61 Z2715 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3991,Z905,Z905⟩,Z1562,Z2230⟩,⟨⟨Z434,Z3297,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,Z2351⟩,⟨⟨Z566,Z3546,Z566,Z566⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4122,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1842,Z2471⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1424,Z2005,Z2759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2976 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4008,Z952,Z952⟩,Z1584,Z2254⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,Z1743,Z2385⟩,⟨⟨Z607,Z3651,Z607,Z607⟩,⟨Z1354,(R Z4138 u126 126),Z1354,Z1354⟩,Z1883,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),Z2048,Z2791⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u61 (R u57 Z3110 57) 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z4025,Z990,Z990⟩,Z1620,Z2271⟩,⟨⟨Z510,Z3382,Z510,Z510⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,Z2410⟩,⟨⟨(R u6 Z647 6),Z3811,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,(R Z4154 u115 115),Z1385,Z1385⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3954,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,(R (R Z2143 u58 58) u170 170),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3978,Z882,Z882⟩,Z1539,(R Z2218 u105 105)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3245,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1037,(R Z4046 u126 126),Z1037,Z1037⟩,(R u65 Z1670 65),Z2332⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,⟨Z1200,Z4110,Z1200,Z1200⟩,Z1828,Z2439⟩,⟨⟨(R u7 Z697 7),Z3905,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R u7 Z1977 7),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3995,Z916,Z916⟩,Z1566,Z2234⟩,⟨⟨Z443,Z3307,Z443,Z443⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2359⟩,⟨⟨Z575,Z3608,Z575,Z575⟩,⟨Z1312,(R Z4126 u115 115),Z1312,Z1312⟩,Z1847,Z2478⟩,⟨⟨Z745,Z3921,Z745,Z745⟩,(R u61 Z1432 61),Z2019,Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u122 Z2998 122) u126 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4012 u126 126),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1589,Z2258⟩,⟨⟨Z484,Z3328,Z484,Z484⟩,⟨(R u7 Z1118 7),Z4078,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2389⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,⟨(R (R Z1372 u89 89) u123 123),Z4142,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1890,Z2579⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,Z1483,Z2059,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u61 (R u57 Z3117 57) 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4029,Z995,Z995⟩,Z1626,Z2275⟩,⟨⟨Z519,Z3388,Z519,Z519⟩,⟨Z1163,Z4094,Z1163,Z1163⟩,(R Z1795 u115 115),Z2414⟩,⟨⟨(R u6 Z653 6),Z3820,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4158,Z1389,Z1389⟩,(R u70 Z1938 70),Z2690⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1509,(R u122 Z2159 122),Z2832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
