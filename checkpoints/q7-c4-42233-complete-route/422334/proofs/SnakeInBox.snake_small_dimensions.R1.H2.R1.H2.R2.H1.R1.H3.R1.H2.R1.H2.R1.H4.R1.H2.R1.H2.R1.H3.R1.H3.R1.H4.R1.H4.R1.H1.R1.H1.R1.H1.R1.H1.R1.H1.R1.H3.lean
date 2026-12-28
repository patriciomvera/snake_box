import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825498 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 138551351017536) (lf 141841429446674) (lf 141841429446674)) (lf 1080969475564880040) (lf 122609976533143) (lf 140203773452463)) (node (lf 84628054252200188107210772) (lf 855787295844155546) (lf 9298167940976811344028) (lf 141304358887615)) (node (lf 35736342732825) (lf 106115691421881) (lf 13134568226422339960868) (lf 3522875)) (node (lf 8560118005452542083208) (lf 120410416439491) (lf 129207851638955) (lf 3539327))) (node (node (node (lf 1695903) (lf 126458065109076) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 123709622493337) (lf 132507192074417)) (node (lf 50031738724379) (lf 139101174472891) (lf 123710025162959) (lf 17249050865)) (node (lf 12013838499) (lf 9445602264933595545760) (lf 1892455) (lf 3473751)) (node (lf 837765199746654370) (lf 15906480325) (lf 132507057873125) (lf 98967321215016))) (node (node (node (lf 99516071190675) (lf 128657491050586) (lf 99516071190675) (lf 99516071190675)) (lf 4362543145) (lf 122060556427418) (lf 827477)) (node (lf 1286173) (lf 9298023808194401632412) (lf 1843297) (lf 3383707)) (node (lf 125905692598437) (lf 125908377182403) (lf 1071983720075411622) (lf 3408231)) (node (lf 1433647) (lf 16040714443) (lf 9298240007368016167116) (lf 1474612))) (node (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 139103322218715) (lf 141304224653501)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 8302034753247350751392) (lf 3277089)) (node (lf 127005338427555) (lf 117661570228418) (lf 1080992019110461608) (lf 3449251)) (node (lf 62126769446959) (lf 121510599237829) (lf 69826438291535) (lf 123157785346106)))) (node (node (node (node (lf 13020446866) (lf 1785946) (lf 13020446866) (lf 13020446866)) (lf 12550824099) (lf 122060220711062) (lf 9372026984762365821102)) (node (lf 119307280507017) (lf 35738222026805) (lf 53332690034775) (lf 140754603065534)) (node (lf 10625612834976808796184) (lf 141300197744825) (lf 130307497681093) (lf 3440961)) (node (lf 58827831877675) (lf 981897982156300482) (lf 1062978719843958954) (lf 105563317338136))) (node (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 828761849185206420) (lf 1794139) (lf 141303419314385)) (node (lf 10404368998033204142098) (lf 139100906021037) (lf 122610245099727) (lf 141304224686273)) (node (lf 15235080355) (lf 1597507) (lf 13208364209916567142438) (lf 3391835)) (node (lf 7315234853) (lf 5436465227) (lf 139104127639781) (lf 116559507521576))) (node (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542169) (lf 1810525) (lf 17248887001)) (node (lf 12684861595) (lf 35738356244511) (lf 12986944728738600517664) (lf 3260685)) (node (lf 1026915284316102818) (lf 125358554259650) (lf 62129454243881) (lf 3539303)) (node (lf 11879702699) (lf 8781650092566125297862) (lf 9298226494919463764140) (lf 123157382692916))) (node (node (node (lf 47830836371475) (lf 138554169589866) (lf 47830836371475) (lf 47830836371475)) (lf 105016045559987) (lf 121510733455517) (lf 140754468831420)) (node (lf 14966595743) (lf 140200551866543) (lf 9445746396616225063072) (lf 3375401)) (node (lf 1384489) (lf 1035945575865442498) (lf 61030076604459) (lf 3391869)) (node (lf 97318524526761) (lf 120960776315076) (lf 132507192090799) (lf 131953878499386)))) (node (node (node (node (lf 1376393) (lf 1917034) (lf 1376393) (lf 1376393)) (lf 103916265447603) (lf 53332287348761) (lf 13577312605488510992464)) (node (lf 119309428007061) (lf 35738221977645) (lf 53332690001951) (lf 17249067261)) (node (lf 1008894837821505688) (lf 106115557171377) (lf 130307766132901) (lf 3547567)) (node (lf 129204361732267) (lf 14027432139) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 170428463513638) (lf 1558297154291458074) (lf 9445818464107209818288)) (node (lf 120407060603027) (lf 139101174472885) (lf 140202699612319) (lf 17248821441)) (node (lf 1351717) (lf 15235326147) (lf 128108608413863) (lf 3375457)) (node (lf 15906218155) (lf 7449731143) (lf 139104127639725) (lf 125355600674856))) (node (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 12953526453) (lf 53332555816989) (lf 17181769944)) (node (lf 14832378013) (lf 8523358271) (lf 141302345490653) (lf 3260687)) (node (lf 3154452519) (lf 47834057990211) (lf 128108608659625) (lf 3457387)) (node (lf 11745452199) (lf 1513262256791076940) (lf 69826572574827) (lf 131953475846196))) (node (node (node (lf 118208171548823) (lf 139654889193596) (lf 118208171548823) (lf 118208171548823)) (lf 103916399648923) (lf 139103322218709) (lf 2089087)) (node (lf 12819095703) (lf 1144019871287689374) (lf 15369789603) (lf 3424567)) (node (lf 101716168335525) (lf 58829979607107) (lf 131407546245347) (lf 3506557)) (node (lf 132504104607919) (lf 990910679573102740) (lf 140203907735759) (lf 116561118134336)))) (node (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 103915996995733) (lf 119311441764505) (lf 132507192107241)) (node (lf 7969822186296669536392) (lf 95509714830349899516968988) (lf 123710025195735) (lf 17249067249)) (node (lf 2885984291) (lf 141300197728417) (lf 1062977070778040484) (lf 3178833)) (node (lf 102816082649251) (lf 14027432133) (lf 68727060930661) (lf 128653061865496))) (node (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 122610379350171) (lf 1851570)) (node (lf 120409073901723) (lf 139100905971869) (lf 8265145767599913156766) (lf 3195139)) (node (lf 99517413499043) (lf 1017924579749298371) (lf 1071984270166999238) (lf 3514795)) (node (lf 12684992677) (lf 14966989007) (lf 139104396091597) (lf 138549740404776))) (node (node (node (lf 954862087519248530) (lf 131956697071716) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953526441) (lf 53332555767837) (lf 2072701)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 123709890961617) (lf 3490073)) (node (lf 6912598055) (lf 118211393151171) (lf 16175145189) (lf 3457393)) (node (lf 16040452263) (lf 131956429430990) (lf 69826572574799) (lf 1523770))) (node (node (lf 117658348617879) (lf 105015911211163) (lf 139103053717709) (lf 1720444884026638398)) (node (lf 1318945) (lf 11806208975238779568176) (lf 15772442819) (lf 3359035)) (node (lf 128104447385737) (lf 129206509478091) (lf 130307900137643) (lf 3408255)) (node (lf 132504104607913) (lf 1540279456911376406) (lf 131407411994799) (lf 125357211287616))))) (node (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 12550840499) (lf 122060287959238) (lf 9372026984762366017742)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 9298167940976811278492) (lf 141304358756543)) (node (lf 53328528777241) (lf 141300197744829) (lf 130307766132963) (lf 3309885)) (node (lf 8560118009301034123400) (lf 129206509461699) (lf 1071986469458690250) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 128657088397396) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 14564368537) (lf 141303419363505)) (node (lf 50031738740763) (lf 103916399665325) (lf 123710025162911) (lf 17249050849)) (node (lf 15235063971) (lf 9445602264933595480224) (lf 1612349146718330950) (lf 3490135)) (node (lf 1053937981860438178) (lf 15906611405) (lf 139104396091627) (lf 102265856147496))) (node (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (lf 4362543129) (lf 999920078253801626) (lf 827445)) (node (lf 4093911069) (lf 9298023808193998979228) (lf 53332555800657) (lf 3178765)) (node (lf 125906229469349) (lf 125908377247941) (lf 1908841) (lf 3424615)) (node (lf 3288719399) (lf 14966972615) (lf 9298240007368016167084) (lf 116560312827956))) (node (node (node (lf 2080579607) (lf 138553901154406) (lf 2080579607) (lf 2080579607)) (lf 1414164371881812010) (lf 123709890977949) (lf 141304224522429)) (node (lf 10805829787) (lf 140200686117051) (lf 9445746397716005191840) (lf 3178789)) (node (lf 95668787273890) (lf 126457663250626) (lf 1925227) (lf 3187075)) (node (lf 62125695672361) (lf 121510599237781) (lf 132507192090855) (lf 125356808634426)))) (node (node (node (node (lf 1122313) (lf 1835104) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 1777753) (lf 9372026984762097385646)) (node (lf 119309428007063) (lf 35738222026797) (lf 69825498701915) (lf 140754602934462)) (node (lf 106113677910173) (lf 106115691323553) (lf 130307497681061) (lf 3473729)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 1071985919098699946) (lf 1245208))) (node (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 51133398212635) (lf 9445818464107210014928)) (node (lf 102815008792731) (lf 139100906021021) (lf 140202699612375) (lf 141304224555201)) (node (lf 12013887651) (lf 5033746499) (lf 131407277777123) (lf 3440987)) (node (lf 11879686315) (lf 5436465223) (lf 130307900350669) (lf 117659019165736))) (node (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 35737953443865) (lf 53332555817045) (lf 17248886969)) (node (lf 14832345243) (lf 69823350956091) (lf 12986944728738600452128) (lf 3293453)) (node (lf 1026919682362613922) (lf 1026937276964839618) (lf 62129454227497) (lf 3359083)) (node (lf 11879702695) (lf 1712209) (lf 9298240007367613317292) (lf 125356405981236))) (node (node (node (lf 5838659603) (lf 139653681234026) (lf 5838659603) (lf 5838659603)) (lf 105016045559979) (lf 139103053766861) (lf 140754468700348)) (node (lf 10671579287) (lf 140200551866527) (lf 15504023779) (lf 3522857)) (node (lf 89464347826477860678582308) (lf 1663051) (lf 1630363545496281162) (lf 3416479)) (node (lf 106114751783085) (lf 120960776315028) (lf 140203907735783) (lf 138550948364346)))) (node (node (node (node (lf 147339658756124) (lf 1966192) (lf 147339658756124) (lf 147339658756124)) (lf 101716973740197) (lf 53332287332377) (lf 13577312605488510992432)) (node (lf 119307817394313) (lf 35738221977629) (lf 69825498701855) (lf 141304359002353)) (node (lf 1008911880453079196) (lf 106115557171361) (lf 128108474179749) (lf 3227975)) (node (lf 102815948431523) (lf 13758980293) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 170428463513622) (lf 12765570287955624935450) (lf 9445818464106941382832)) (node (lf 120409073885339) (lf 139101174472877) (lf 140202699579599) (lf 9482770506746634698944)) (node (lf 10773348927599370608674) (lf 13624729795) (lf 131407143526567) (lf 3408225)) (node (lf 11879686309) (lf 100949364644900102929465414) (lf 139104396091621) (lf 126455112319016))) (node (node (node (lf 810733705035423890) (lf 139653010145376) (lf 810733705035423890) (lf 810733705035423890)) (lf 101716973658265) (lf 68725718605909) (lf 17181769912)) (node (lf 12684861589) (lf 69823350956079) (lf 141302345490649) (lf 3293455)) (node (lf 6912548903) (lf 56630687883331) (lf 16175145191) (lf 3285391)) (node (lf 12819226795) (lf 132506252353743) (lf 62129856929839) (lf 138550545711156))) (node (node (lf 118208171532435) (lf 103916399583387) (lf 123709890928797) (lf 210015244632158)) (node (lf 14966579351) (lf 1144019871287591070) (lf 15772475619) (lf 3473719)) (node (lf 128104447402149) (lf 12175328513094859710530) (lf 131407546245323) (lf 3539325)) (node (lf 106114751766697) (lf 1761367) (lf 140203907735727) (lf 117660629778496)))) (node (node (node (node (lf 13691617436) (lf 119860995244116) (lf 13691617436) (lf 13691617436)) (lf 99517816152213) (lf 15101272279) (lf 141303419363565)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 123710025195727) (lf 17249067233)) (node (lf 2886000675) (lf 141300197695649) (lf 1044961022799544484) (lf 3359063)) (node (lf 129204361715875) (lf 14832771277) (lf 62129722662989) (lf 131951596797976))) (node (node (node (lf 801725406134829203) (lf 123159932829786) (lf 801725406134829203) (lf 801725406134829203)) (lf 4362543157) (lf 121510733373595) (lf 1024101)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 9371954918371161194654) (lf 3219847)) (node (lf 125905692565667) (lf 1613893) (lf 1071984270166999206) (lf 3375461)) (node (lf 15906218149) (lf 16040730831) (lf 139104396091565) (lf 139649252048936))) (node (node (node (lf 954862087519273109) (lf 138553766936676) (lf 954862087519273109) (lf 954862087519273109)) (lf 12953526425) (lf 68725987057693) (lf 8389500989)) (node (lf 1302559) (lf 69823216705567) (lf 141302345474209) (lf 3244315)) (node (lf 10847144907794660253730) (lf 127007486173379) (lf 132506789388457) (lf 3482023)) (node (lf 16040583343) (lf 131956429430988) (lf 69826572574767) (lf 116560715481146))) (node (node (lf 117658348609682) (lf 102816351084699) (lf 139103053717661) (lf 1720444884026638398)) (node (lf 35736342749209) (lf 11806208975238779568160) (lf 15772442787) (lf 3391803)) (node (lf 6789194545579406164104) (lf 120410282221763) (lf 131407411962059) (lf 3441023)) (node (lf 864788446912544936) (lf 12617996333166656798742) (lf 140203773485263) (lf 126456722931776))))) (node (node (node (node (node (lf 1597587) (lf 1736788) (lf 1597587) (lf 1597587)) (lf 12148170915) (lf 122060287959190) (lf 9372026984762366017710)) (node (lf 101715094462613) (lf 855786745484361882) (lf 9298167940976408625308) (lf 140203773386943)) (node (lf 53330676293661) (lf 106115691389105) (lf 128108474425541) (lf 3375425)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 1071986469458690218) (lf 98966247473176))) (node (node (node (lf 13825851550) (lf 131955623329876) (lf 13825851550) (lf 13825851550)) (lf 846777897163571364) (lf 15101272217) (lf 141303419347177)) (node (lf 50031738707987) (lf 103916399665309) (lf 140202833862863) (lf 17249050817)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 1612349146718330918) (lf 3539287)) (node (lf 1053944579064422562) (lf 8707854109071898132676) (lf 132507057873101) (lf 105564391079976))) (node (node (node (lf 99516339626131) (lf 138553095848026) (lf 99516339626131) (lf 99516339626131)) (lf 3825541145) (lf 120960977551514) (lf 696373)) (node (lf 10805813403) (lf 1564735) (lf 53332555800609) (lf 3195149)) (node (lf 125906229502117) (lf 116561924366530) (lf 62129454243941) (lf 3457383)) (node (lf 3154468903) (lf 16040714439) (lf 8855504637150434525356) (lf 117659824472116))) (node (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881811994) (lf 121510733455565) (lf 139104127525053)) (node (lf 10805829783) (lf 140200686117039) (lf 9445746397716005126304) (lf 3211559)) (node (lf 126455515512999) (lf 126458200121538) (lf 61030211084363) (lf 3219847)) (node (lf 62126769446957) (lf 119311307415701) (lf 140203907735787) (lf 126456320278586)))) (node (node (node (node (lf 11275534473) (lf 1867876) (lf 11275534473) (lf 11275534473)) (lf 837768498751226002) (lf 53332287348821) (lf 1974385)) (node (lf 101715631349909) (lf 68723839311931) (lf 53332690001999) (lf 1153061708313116862)) (node (lf 123708011454617) (lf 141300197744817) (lf 125909316706469) (lf 3506497)) (node (lf 58827831861283) (lf 5436448843) (lf 1941613) (lf 116558433779736))) (node (node (node (lf 1234000593027235859) (lf 123159664394326) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 846777897163456660) (lf 52232909840411) (lf 9445818464107210014896)) (node (lf 120407194837147) (lf 106115557138605) (lf 122610245099679) (lf 17248952545)) (node (lf 15235113123) (lf 13356277955) (lf 128108608643271) (lf 3490139)) (node (lf 11611234469) (lf 5302214727) (lf 130307900350637) (lf 119858042454056))) (node (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 53332555817037) (lf 17248755897)) (node (lf 10805813397) (lf 4362592303) (lf 12986944728738332016672) (lf 3162383)) (node (lf 1026919682631049378) (lf 125358554316997) (lf 132506789404901) (lf 3391851)) (node (lf 12819243183) (lf 62128917192783) (lf 1957999) (lf 126455917625396))) (node (node (node (lf 5838725143) (lf 138554572243056) (lf 5838725143) (lf 5838725143)) (lf 105016045559963) (lf 139103053766813) (lf 139104060407996)) (node (lf 12819095707) (lf 864796144299262110) (lf 15772459235) (lf 3359031)) (node (lf 89464347826474012186542088) (lf 58829979623499) (lf 1630363545496281130) (lf 3441021)) (node (lf 106114751783081) (lf 118761551593620) (lf 132507192058063) (lf 139650460008506)))) (node (node (node (node (lf 1417373) (lf 2064508) (lf 1417373) (lf 1417373)) (lf 101716973740181) (lf 123709622509781) (lf 13577312605488242360368)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 69825364451415) (lf 141304359002337)) (node (lf 1008911880453079192) (lf 141300197728441) (lf 130307497435301) (lf 3162443)) (node (lf 129204227498147) (lf 14832738507) (lf 62129722712109) (lf 125354526933016))) (node (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 170428060712982) (lf 1558297154224209946) (lf 9445818463007429755056)) (node (lf 102815008776339) (lf 139101174472861) (lf 140202699579551) (lf 3162371)) (node (lf 99517145063587) (lf 15235342531) (lf 127008828350631) (lf 3440993)) (node (lf 12685025453) (lf 14027448523) (lf 132507057823949) (lf 128654135607336))) (node (node (node (lf 954848893111279762) (lf 126459138850916) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622761) (lf 53332555767885) (lf 17181638840)) (node (lf 14832345237) (lf 69823350956063) (lf 123710025179297) (lf 3490067)) (node (lf 56628003266595) (lf 56630687948871) (lf 132506789404841) (lf 3375473)) (node (lf 16040452267) (lf 123159329751244) (lf 69826572574823) (lf 139650057355316))) (node (node (lf 86871620378770) (lf 105015911276715) (lf 139103322218701) (lf 210015244632126)) (node (lf 14966841503) (lf 1144019321196232862) (lf 15504007363) (lf 3506487)) (node (lf 101716705222823) (lf 113813212455107) (lf 131407546245291) (lf 3359103)) (node (lf 132503030833321) (lf 1540282755513507910) (lf 140203773485287) (lf 119859653066816)))) (node (node (node (node (lf 148439304618014) (lf 123159530176596) (lf 148439304618014) (lf 148439304618014)) (lf 103916265447589) (lf 14564384921) (lf 132507192107185)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 140202833862875) (lf 17249067201)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 1062975421309026468) (lf 3408215)) (node (lf 129205167055019) (lf 15906513101) (lf 62129722662957) (lf 138548666662936))) (node (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (lf 3825639465) (lf 122610245001371) (lf 1024085)) (node (lf 837756402579759250) (lf 9298023808194401697964) (lf 9371954918371161129118) (lf 3227907)) (node (lf 125906229436579) (lf 117111747289283) (lf 1044962122311188646) (lf 3424613)) (node (lf 15906349229) (lf 13893198023) (lf 139104127590605) (lf 102266661453876))) (node (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 123709890978005) (lf 1711436585126035516)) (node (lf 2214846487) (lf 8523341855) (lf 141302345441489) (lf 3277083)) (node (lf 127004935774371) (lf 127008023044291) (lf 15638241449) (lf 3228021)) (node (lf 1450033) (lf 1744981) (lf 69826438324327) (lf 117660227125306))) (node (node (lf 18143619768329) (lf 855787295844221098) (lf 9298167940976811344076) (lf 1720444884026638398)) (node (lf 53328528793625) (lf 11806208975238511067168) (lf 8634112179769926238370) (lf 3440955)) (node (lf 8560118009301034123428) (lf 129206375243971) (lf 131407411962027) (lf 3473791)) (node (lf 1080961229026328744) (lf 122610110881991) (lf 140203773485231) (lf 128655746220096))))) (node (node (node (node (node (lf 1597603) (lf 1753174) (lf 1597603) (lf 1597603)) (lf 12148170899) (lf 118761685827734) (lf 8855513644349823500462)) (node (lf 101715631349911) (lf 1548349) (lf 1826911) (lf 140754603065566)) (node (lf 53330676293657) (lf 106115691389089) (lf 128108474425509) (lf 3408193)) (node (lf 1400875) (lf 129207314768067) (lf 1071986469458493610) (lf 102264782405656))) (node (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 846777897163571348) (lf 1008925627905638552) (lf 132507057856689)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 140202833862815) (lf 141304224686305)) (node (lf 12013854883) (lf 9445602263833815416992) (lf 1612345848116068390) (lf 3359067)) (node (lf 1417261) (lf 1695823) (lf 132507057873069) (lf 1376296))) (node (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (lf 35737953542185) (lf 122060489179290) (lf 1675407237814321204)) (node (lf 10537361557) (lf 4362592315) (lf 12986944728738600517712) (lf 3244301)) (node (lf 810742502202319010) (lf 125358017388738) (lf 57731273498665) (lf 3506535)) (node (lf 4228243495) (lf 16040845519) (lf 9298240007368015970476) (lf 119858847760436))) (node (node (node (lf 5838675991) (lf 131957099724906) (lf 5838675991) (lf 5838675991)) (lf 1414164371814563866) (lf 139103053766869) (lf 140754468831452)) (node (lf 12819112095) (lf 140200686117023) (lf 9445746397715736690848) (lf 3309863)) (node (lf 126455515504802) (lf 126458200178887) (lf 59930564976683) (lf 3375485)) (node (lf 62126769446953) (lf 121510330671253) (lf 132507192090831) (lf 128655343566906)))) (node (node (node (node (lf 1245321) (lf 1884262) (lf 1245321) (lf 1245321)) (lf 1482805) (lf 48934106603545) (lf 62129454063665)) (node (lf 119307280490633) (lf 68723570860085) (lf 69825498701911) (lf 140203706269886)) (node (lf 864779649745649816) (lf 141300197744801) (lf 130307766132933) (lf 3522881)) (node (lf 102816082665643) (lf 7315497035) (lf 62129722712165) (lf 117657945423896))) (node (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 1396149973103722518) (lf 1558297154291458122) (lf 8892402629997261095088)) (node (lf 102814874558611) (lf 106115557138589) (lf 140202699612367) (lf 17248952513)) (node (lf 8338730055520019054755) (lf 13624713411) (lf 131407277777095) (lf 3318163)) (node (lf 12684992683) (lf 6375989323) (lf 139104127639757) (lf 123156577386536))) (node (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 68725987057755) (lf 15638143161)) (node (lf 12684894365) (lf 4362592287) (lf 12986944727638820388896) (lf 3211535)) (node (lf 1368103) (lf 1630279) (lf 15638257893) (lf 3441003)) (node (lf 16040468655) (lf 62128917192781) (lf 62129856929895) (lf 128654940913716))) (node (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648939) (lf 123709890928845) (lf 1153060608667254972)) (node (lf 14966579355) (lf 1144019871287689390) (lf 15369789635) (lf 3408183)) (node (lf 97318121824421) (lf 58829979639883) (lf 1630363545428901930) (lf 3473789)) (node (lf 132503030849705) (lf 120960574849172) (lf 132507192058031) (lf 1572928)))) (node (node (node (node (lf 1679517) (lf 2080894) (lf 1679517) (lf 1679517)) (lf 103915996995749) (lf 14564384981) (lf 13577312604388730732592)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 52232909938719) (lf 141304359002305)) (node (lf 1008911880453062808) (lf 141300197728433) (lf 1062977070778040516) (lf 3440975)) (node (lf 129205167038635) (lf 15906480331) (lf 68726792478821) (lf 126454038577176))) (node (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 170428463366166) (lf 122610379350219) (lf 1859763)) (node (lf 120407194820755) (lf 139100905971885) (lf 9371954918371161194702) (lf 3187075)) (node (lf 125905424130211) (lf 15235375299) (lf 131407143297191) (lf 3490145)) (node (lf 15906250925) (lf 14027448519) (lf 132507057823917) (lf 131952670539816))) (node (node (node (lf 954862087250813074) (lf 128658162139236) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622745) (lf 68725987057749) (lf 15571026104)) (node (lf 14832607389) (lf 8523341883) (lf 123710025113761) (lf 3375385)) (node (lf 6912532515) (lf 1468229558850871362) (lf 15638257833) (lf 3441009)) (node (lf 12819226791) (lf 131955422773452) (lf 62129856897071) (lf 105565599039546))) (node (node (lf 117657945956498) (lf 105015911276699) (lf 139103322218653) (lf 210015244501054)) (node (lf 8191210140627843104918) (lf 1581121) (lf 15504007331) (lf 3522871)) (node (lf 101716705222821) (lf 120410416455883) (lf 130307900334251) (lf 3383707)) (node (lf 132504104607917) (lf 1540282755513507862) (lf 131407411994831) (lf 123158187999296)))) (node (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 103916265447573) (lf 15101272277) (lf 141303419363561)) (node (lf 1269787) (lf 106115557187741) (lf 123710025195679) (lf 141304358904001)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 1062977070777794724) (lf 3424599)) (node (lf 129205167022243) (lf 14832738501) (lf 68727060930605) (lf 139648178307096))) (node (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 3825639449) (lf 122060556427466) (lf 1024053)) (node (lf 981871590655615122) (lf 9298023808194401697948) (lf 9371954918370892693662) (lf 3547567)) (node (lf 99517413531813) (lf 125907840311491) (lf 1071984270166769830) (lf 3359079)) (node (lf 8707709976289488486564) (lf 14966972619) (lf 139104127590573) (lf 105565196386356))) (node (node (node (lf 1677910035) (lf 128658296356966) (lf 1677910035) (lf 1677910035)) (lf 864792845361676440) (lf 123709890977997) (lf 141304224653533)) (node (lf 4228112407) (lf 106115691405487) (lf 9445746397716005191888) (lf 3522847)) (node (lf 127005338443943) (lf 127008023109831) (lf 16175145129) (lf 3252619)) (node (lf 62125695688745) (lf 6241820693) (lf 61030076833839) (lf 119859250413626))) (node (node (lf 48929945346057) (lf 855787295844221082) (lf 8265136760400524181660) (lf 141304358887647)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 1876069) (lf 3506491)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 131407411765419) (lf 3506559)) (node (lf 1080969475564880044) (lf 122610110881943) (lf 140203773452495) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p1825498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e41fd4a5d81a2006a35cc6b90001251e4a3827c94b70a843344a598062031c02c4a57824e049413e4a558eea184a529c0670f19294647789b4949f06b413e4a4d8bba19ca525c19f04f929260a18948948f12ac3474a4581c6031408849db801e06124a0c55d0ca51cfe4ed873e912b0e0c19c45c3850a09f406488948b6f16dc4a045c18b8200642e14a438baa1492520c54b136528fe00b80150b8928f6233866b1477110421f81bd0192231c00d42f181e203d447042ef85e2007c1774a3986c20edc1e2862e946f11ec23c801a946b11d423b801a9467005c00c82ba94631a643284a2f845208940698054945b1f9c14687fc94570e741ea49f5856227d2514c241144f0b1c1184a258abe26ba511c3fd126214fa510c5f3143f0ba43444a1d896a12cc0124a1b8ab2147a50cc6450c86207a50bc2e50049285607884088ec7032422246cd8ec61b32509c32f071528460698928941f190c4064a0d882e0faa505c09b013a00bc03d4a098d221a1a3b0c1e70c2d1cf63b0873c940f1a7432a4a058d5e24ba501c25f0cad2806357892c93ff160422349fd8092089a37bc7110ded26ae0028035135527ee01c80bc93f30cd44fbc20d0c7127d615382ec8e171d6438549f3937a19ca3acc75b0eb127c6103863893df13ac0a185510a3527b6165867493d7019c12189b505a226e411949e9846622e411849e78a9a145a4f2c64f0649278e49984c893c326fc11947378e721cda4efc005017626aa4eec387111209ec223471b820e26d4264871b0e611dd63ba89db8eee1d524ecc60b0b05275e101827e93ab013c04e49d38b9e148a4e8c0490455273e27e8638939b15f414249cb883a25724e4c413138f041c26449c582a614924e1c2d112a6270611889bf8ef61bc63b086f0937b1dec3a1c7610e8526ee279858293731c8c39c86f489fb000c00284fc936f095c04e49b580ce0fda4d9c1e70c2526c62e88672935f095432949ad88c219aa4d5c38b088d26a61658906934f1a4c334470f8f020bec35fc6bf0e1d26962ee85229347123c33949a18bba14923b2c2c704651bb62a986a10ca51b5e37687770dad1ae63b286b88d8b1b1400e499f81fe0b3c17e499d84aa0612361c28905f51ade36180128d6b1adc35a499b83120634218842f014202944ccc37106da221a38ac2cb0cf10d2e3b18714857f0cbc1c9834a857b0afc00a82bc932f19ac334847b1251265601b807492070ad44814993873a0e6428b49918bde058429d498d931a263e23a85bd0ccd263648d86670cd211dc481498b918e0e224c4c6870d160b9c46d496586be25924c3c39f0689261629c89838a7a17bc0b14981873e0d2a4bfc8130f4e152c406497d8bde18ca4bcc2b30b7a16fc4bc497b89d6146a2dcc2b30b7616e44bcc8a1003625de15a866a8567199c33482b3114125d641c8417105125ce40785470f4d228623688a092e30f041da863292df0ac4113496d8832101a4b5c2c705f525a60dd801a92cf07cc0c249658bda14e24b1c2d7127525860dc801a92bf0b4433a495d84ae19524adc2570ca525662f288ca92af145c32f83e892ab123c4a9c2d10ced1c7e3b0871e8e371ddc38d494b85720adc4a5495189da18e24a7c049129b02ec01d494b8b72006a4a4c203053608924a3c6370b0925161968362928702ec14249418b6a006a49fc2b10cd51bae35f86ea925316e4494493d8baa148a49dc48f0ced24e625989378bfe1a1a49ac673126723ec398493183ae0092497c5530ca124b612886549257126420249298b76006a36cc7390db1249e37687770e0924961c3844492470a9c13f49218686006a48fc4a9123b0e14223491b8b7e006a48cc557122f096432949158bd61a223b4c76b0ed1244e20d89118d621942487c4170cad243620b865492170944329490985c6220a483c48b0ced24162f9802492070acc00d49018d4a195247fc2550cad23f60a1817c91f71ddc3ba48f98c6e089237cc4ab08111b0636086f891ef1a5c33348f58a9e1942479c5a90cd123c633e88ef8e3e1d843bd48ed84a21abc32947138ebe1c4a475c6ad0ca123a61cf801a91cf035c241839507461622472c69b084a1952471c2ad0035231e1ca88c691c3105c20248df8a3614641d085b70035237628d851907420d1246dc3c5119923661e2802491af067c2c548d58b1e15b2469c15d0aae14f2468c5e30b15233e2cb856a8e971ddc3a548cd83b60092465c6990d0d23262e7884a8dd30e5c222416b82d61cfc3bb86e8918f0e5c33348c584e21102461c18f0501230617582e9004922fe2788638917301b403588b8917b149445dc6f30e8b1d6c3a248b982ae056443ec87d000122de08b80f6916b09fc459c0f5088122c605d8440915f0efc01248ad80ce08ca455c153046122a625888a7895e0092452c4f30c71228e28e85170aba051a450c46b0035227e1558884913b0aac44dc2a90035226610488978416002244ac5850b1606f4449c39700352246348868a911f0dfc00d488d8bfa1b3e2fd80248d8b1b3c35dc0130d761b12445c5cf0a491ad635a8000911313e41c38588910f000400986b50ec61b0a442c5b10b5e006a441c203053609fa440c2d70ce921fe1c0833890fb007435c87650d9d21ee367801c90f30cc4197858290ef0d041f64875809e0fb2439c0c70035) (ReplayFast.packedGroup 6 0xe5400d4baf81d601d25d6c4f5175713dc0044ba987d60fb406b8920955f18dc5574ba7880e0f0c4a24ba5878a25124f3c34313cd2e8e24a882e974307dc3184b9f8d622b5a5cec6a308e20fc427484e307720e641eb4b9b8022026a5ccc4e309ce0e6c1db83d6972f28341f6846f172b0cb41a34b9388ba0faa5c8c2390ca92e3e23b866a95ff091c57f4b8d936220425c5c4a30942009248dc5bd12352e2623883ea970f25e44154aff85962bfc577867695ff0a2457f4b4d8aa6195a125c24b16992e16125810705f92e0e1978b8187260d1a5bfcb5707dd2d261658b4896fb10641f54b7b88ce0faa5bcc3450a392dde30a88128b3f078c2cf861296eb105c5b9c54f0cad2dc604c809b019a044a5b7c7ef05962bae1448aea96db0b2c33b4b6b8d4a1fba5b4ca0d16ae11025adcb5b087d2d9e2d0851696bf147435ec7290b1104262288b5e81bb132426380dd02120f3c35e4b6585962d8e1448a7896c313ec31c4b5f814210c25aecb5708892d6e077844496b30e1c0044b57818e00c40294b55818e0fba5a9c6df0e0d2d460a98860969f16a433642db8e8a14a216cc2db05b221ea5a6c2cb16970a345a4c10705f5298e22b8a62968f113c4044b4581a202725a1c4230f1500a601483f696830cb40044b3f87220f5259ec34107d12b4623386670cd62b4451d4b3b925219a259cc7d10baa1f321ddc3bb07a92cde33586690b7e228259ac48f07ed2cce2ee884c9663213c2e8884c965f13b428c4b2d824a0682595c2c710052ca62048b2789520092592c35f00492c8e2ea87fa96431fe458585590baa1ffa58fc2cb0fdd2c7623689769637184c30881df157d2c6627d81950b092c5e14480ff05f52c560338782962713b42d6851c961f166c1e7861095a30ad448188c70742111458783ee947719ac51d8666959b2b34235846d15a128f644286688ec7119c3358667037a28f43b185a90b7a006c06480d3088a0fbc588c3bf14251d8e233866b0cce06f451e876301a6006c4638445161f00c45544763837a119c1f783a1068e006c1978762961b174444046d38da61e02370c41d0dc12c2e3fc854f0ff52c26243805d11c12c1e334866b08f62212582c4170ca12c0e28d85170376051a580c99307a92bfe0f382f88e5b079c39643738b520dcc51b866695fb054c4d0498b814621f21b9c5bf09da19a40dc81af0a3a16142c483410782262a1a5c37306961ada57dc6fd0e56266c1314af985ae08c257bc4ed0b52199c3348517073e035c23f4af5800e047446e4af3901610344024af191de19ca577c6bf0f012bb62ac851895d7079c12382f895d3153c4074ae785ae08ca572c7790ce52b8e1e2836095c313ac2a7853895bf0d0419c4add89d6145a56dc2db05b21b1256cc5530ca5221e052888695af108c3704ad590222b4e566847b08f22b4644289030cd12b3e424882f091220f2393c1e70e4d1b5636a874b133615b2566c6670cd62b2e15a88848dc3096c32a46bd8d7a1b82564c7c709121f12563cac7159220ec24a882c9593122c247882a958f214c41c8489108d06460c88586958b0fb4196840695870b1c14682f895831e942a587fe8b87067c2e14abf879e0f343624abd80a20abc11343fb80ce0fea55dc0ef017d2ae60748110956f16dc00d83430a392ad60b08540956716942c14ab180460efc557c58b0e5e0682556c0f300f12a9e5528aa69557173c2b54aa981de02f2553c9530fad16662cc88670b2e2162552c2d70ced2a8e25b83c7097a007c079860b0a5e101a550c3c70c162a7e00f84be953b13ec25dc2050c7112de25d8021096d189630f86250b052a6e27c8638953326e411a4a9781e601ea54ac4f50a712326464884c9527081431c812304492a46113822d040a0522547c24104861e0a2ccc5910b32215a546c849089e20f2545c0670f212a26003812b0712162a543ca8509060fa2542c3ed01aa0fa23bbc4650eed2a0e197833d13191dae00182070ed529ee2cc87ca939f005c05e498d8b061cbc2e54729823e1ca24b5c23904ae1e6c083896a927b15143d94777886e11a4397801a8ed701243afc229044e06e40a4475d858e090417c475389da0d0439cc38706711cbe2c181b10b151cb6083824b05fd1ca60d681468e4f0b1c120815304621c8e49382f88e2f1aac4c647118a8a24f2380c1c914f50076397801c8d8f1d4c36346bd8ea61af2323c75f0c8d00063af80008df71dac39446df8ed61bea36ac7770e4d038638880e08da71c44380402d8e7200b2368c7390e591b2639c87228c8f1d7432343b38e2e0eca070c6df01c100b636a802c803b1b4c00e46c78da20072009c6c700251af6364801280031af400048d789f6235a354c039139d16e635485b8948715145214a818aba245a491c2031245264627b899091a313cc46848d389ee234a52dc6a514b529fe1288948949309345244a138726284a53ec55d0cad29ee0d581fe94f3041c12482fa94ef035c2428a7580320b0a539c385087d1dd63ba8674877718b41dd863494e30e1427985f70b051d6e196853c8ea31d6c3a84a6f82820612536c57908891d363b5874c94d703bc13f45a58b4a169c00d4a69832e09f2366c6cd0039299e0d881a28927124c33b4a65823e09f2365c0130e5e1b2a531c44f10352986316839d0c65297e033823f046a)) (q (ReplayFast.packedGroup 6 0x22ec1194d4f837a06ec1164d4d910a161237cc3c1088e1be421f8d4b819633da6a4c4051a8f00bc03a4a6b81ea29aa6a2c6370a7a2a546a1c1d902c53506237847300350ec60f38b850f3a095c2a582f9050e054c1d887eb18ea185e32088268763267c17c80c304620a2c37987590e8a149c29283b10bae2afc43d86170b361aea69fc465088934f6168867a9a7716242c181d5034134e603b80f69a6f160c69b85869567179455985870d1234de27d8d3583a60682699c46b08da2f2c51e4c6f98de199a566c6a5159934c61de8333071134be1bf801b08c602b42204d2d8aae14ea695c6010d1d33de0758cf69a5303340874d278b221f3a691c0f51a4534962a6853a9a4703b42204d2181660a0a68fc5dd0f9d34762f886869a3701cc0044d1981e200ea68bc3b5167d345616b82369a270f5c26f4d1189620092687c0ff157d34360ae81809a17106c2014d0989360092683c38706c134161ca838a9a07103424484c69a0308ec3b24cff8f7e1ef41468c4e99fb03c41764cfb888e10fc06580bc99f300542424cf7806a02f2658c68b19621a1a67ac7bf0f0a1ef4679c243058e2d2a678c545102533be2fe802498a71f4462987cc94c7298c40e8453107533b606982c299d712cc674c5fb0d0d339e2fe868899cb076c3034cb7839a060a658c0f111b5323e0ec802486eb13e41ba4605848632c2301c23f1159120630180230c0911f623e801709010dd61ba8c8e95070cc45414a898c6e2a224f3c5b513cd2ac61e38ab09913177433a4ab589ee2ad2617c4fb19112e262fa8c2e882b10545c44adf89de2b7a596c1d11659325e1de8cb68a13142464b4bf782562fda61cc11f18712ebe01a8bae99c70a843354a2f800604f45174ce1841218e266fc6a50ccd33764ad842699b7123c4d84cd98006014a66bc55911d933561468be099a70ccc21f499d82862672668ca0d005e2382667c12702c52c5e58b8748999b1a743284ccb8d3a2b5a664c11f0291331e153866c998b0b8c3444cc38d2e24fa2ecc5d90c2933060028052997f108c5a64cbd8896132259ac40d166932ee08e81488b3b167435b4c9b85a2151c0a98c9b0a491dd62e88775148132e62458952996f0ccc1b14cb58b46199a541c3411505312e0f08c4a9967153c3294cb185a222b2657c387087d32b647d867699570cd41b14369866a0da2654c6950cd5329e0a7817e994b02ec14140918122016a651c64d0305328625e8404993f254c4f1c10713c5327605d8444993726f433a4c9986620d1a64bc331188d325652b8162992700dc31c4c91809e0faa647c5ab067e160c1e28338991b0a9c101827c970321e45c04c8b8fda2bf43f34b5381aa261c00280548ebb0b1c3ae8b5304c532260cf8588990308a411280d31901321e1018225190b0a8c152801a990708142788229044a146428d80d3074232060de801a98ff155c47f4c7d8166036263dc6d10efd31e620b83e898ef0e8c06b801a98eb080c5e64c73855219a2638c66b0cce0aac4944c6f910a0ae433545938b260db42b54c6d82be14ea635c025096a31a6173868a98cf1a5c632c60105ca1a22631c69d1231318627784f10011317e079807498bb081462dc2070011316610384f3040a00241018aaf072e0cbc19985390a82058c4f785550b95315e0248051017d2f5e5eb844088ab08ec11843cf879e11546154459820a11642644c5581a6014a629c5cf0f9d314662682310466054c0338796989f1e843e687d10f7e1c9c3de4c4d915620c2625c1e50d89312606b80cb0501311e1d08346988b12543394c43872e0e2a620c39307112fde0d78bf6987f06d40ff4c3d819202f261dc2b7146d30e60d681a0986f0ac4068866a986b03341914c3381a20442618c0cb017d30be2798540985b089c1158255029130ae24784c698531a54333408180ce0202613c4f30bf22fca612c5f50d11308e24a89b0984312541fb4c1f883e1a6c32a4c1d892a19da60dc48907ed30663528652982f10fc60ac3c70b05304e2fd84af0d1d187e347861f0d15071e3b487068387071c0e182f898231a644974c0f854e08aa606c40f1369302e356892e9813155429d4c0783b60bca602c19d05d20a12601c23b059e01b411946c384760b1c3614c018ba219d25ffc0e500f52ff62ab865697f7174446a42dd82c61502031c2dd00c608ca180c229060208aa58bc6f704690c1e18384e285930b2458b49898d2e2622061c2fd01860be25fcc6950d0d2fde13781a097eb12743454bf3833a16125f8c2d104612fbe07a80ef05012fb620d8beb8d6224b25f4c07102252f9e0c08185039607fa5f2c41d17c7097432a4be183ce1d724f5c40f13d52f7e04e809901ca044a5eec3610a812f6e171869d0d152f6608980e317a611025ebc3bf08892f5607682ec97a703a40894bd1882a0faa5e7c5ad0b56006a5e6c04f044d172600b80150b9121f61a9835510f92f2e15b82b9003523a63348667056e0ae44744bc98cd2199c28c80d712c12f1e15482ab146e006c1d08666978b1d8c233866b0cce0aa41558bc38742006a5e0c0b308892efe13f81af05092ef614687269777275c14181d314cd2ee60a18518976f08240044297852e040417f4b9d88e2199c33581bd173a006c1ce84df09d20c4c5dac0e9021d2e7606780d317392ece069801a9763) (ReplayFast.packedGroup 6 0xafc0ed8b811c3134de00c8d369c33076c0c88d369c13327400442bf818a0afc7048e191cb70d0470f8dc89c330afc70485051c9e386272cc9bd191138f64588e39087d382e01283bf1939382671e8e090cce0c0c3364e099c7a0afc28980c51c120d041a180091c0a238c4e8c20713a1382670582bf0a0a03142a1854f0aba382424382c51ca9395e31e88149cab205c33b877b0e86394c31e882310422bf43d44e5390d2218c57e87b89ca31024201841d175d322e3f28c8b0f450f6e1ed83c8860f0c241834e4f87260cbc1a24e0b9c7a0afc06282e50a0a382a626cc4d0f553936427884b109a273c3d74e0b9c16229c7044e3d9c7a0bba725c591102138f615f8505018a38f41a08dc90c72392601c80089c7b38f434186671c8f2054722c63d1009382e0108a131c15390e14482649c83380c41386450fa538fe31e88289c7b110421f80ed142638ee01182ec9c1318e4220843f007238e215fc2bf018a38246e44e39865e002215fc2bf1a4637e46e486671bb219245bd4e3784b2158271acda9080d38ce71984429a3f347c3e64e339bb20faa718ca13087d38be19683609c5b1d7c7024e2b87320f52710cb83087d0b762ab82dc9c3f02ec0044e19888a383613b8638939f054c44542bf939e0afc06284451c1302ec13b8dfd80120cc431c49cf857e382c4e782bf088937ee257843e9bb300c46fe49cf86920d3400289ce8583005c00c82c0818b37ec6918025018a38247108dd89c1313c42898e1e9bb303146fd8d23004a3724136866d041207340ed8df51bca001c6ec8e091b121582704c63107320d1a6ecc64b152503166fd8dd91a4600940e681d303b624c40038e0d09e2144c2c2812f1c32284c1028dc9087e382406480c50cda389c55a85590aba192432783271c53205431f8cfe9c4f0ff41b04e2583ce1fe270cc0031b9237f41f545998b32386442d4e238e761404406473b995a1cea706ce0d1c4313ec7084e0d803e001c0018dc9017a005c1a34dd99bf6001c7068dd909e2144c70f8025017203d42218a1306fe0d1270fc20903ae38760cc812e9c370bac0124e1990d2163c4364e178f62215442b8c891c2b26f457e4e138cee19d46f385d51bd538460ed81d30b09185e6eb861710b5383e35f8d8a9c1b001c1a28017072638267048e0b81ea03b42214e09800602f42224dfd818e02f26fdcdfb1bfa0084703c02305e9381640a8e038c7e1f024d0c87110d226844314dfd9bfa37ec0108003095e10fc5eb83c1017a031c1f586490d0d38062a081270c7137f60038dd909e2144c6fe837716f137fe3d987e50ff62bac3e64dfd9bf6008c01082f51bb2144c2788dfb0042001c0018dfd017a005c5bc4dfd895e110a6fdc209117e2f5c136866d1bf320546fbc63b101937d66b98814849f093c5e64df390ae177442a4df182a626826c4c2551b1137be12a82249bdb21c441b848f10a1376e6ed882e9bd7212c24788309bd3217432187d49bcf21bc41a848f109d379627b86389bc721943fd884b10621ecc42f879719b62bbc6c54de190de21844d088669bbf0fdc6eec0670f1505960b2812e9bb7123c4244dd9800e0d226ebc63b0c7a207a207cdd7081e1e34208881c881f103420787929baf20b440c84130f1d375631e88189ba70e641a24dd184062d5a690cc851a41373e04e8a7d00212e3e0a1824d04591c5e3558b8f0e2d37362758407080a0f0c6554dcb87320e7c27445bb856e16ec3344c0f8406303a6e4cbd7142611126e3cc5d045537162338b370cce16a448d80c901a6370e5eb844514260fba2adc6310c5607240d5855b03f5343609a8d0c9b8317d43474dbf98ba18e26dec637045136ee03984089b7313ac2a8813711b936de10382051b51106620c8db3009e0fac1cf8a37179636d609f822c9b67013c6b44d0f9a1e0bf26d8c4eb0aa214ea443c0a1110d0ad615a891a9b5f04441924dad87da2a140294dab825a299a604c5eb181136a61ae80089b4f0a5417d4da586ba15026d1c1cd0c6123361e380f5119936862fc85f70049367e319862b036e07ea6cec3871a75366e06a80549b33060c0c081b303fd365e00d834307d1365627a80089a5f10846a083ea926b127c69744cb926a132a6c9c127024205fa6c8c2050011168e1d186a50b460c8c18f80d104b6006c0d8828104fa2914071820b08c202fa2d1c3a3036e006c0658c4904fe072410481fd0b46068a52ec259063e0c840f98a5c91c70abc4714bc3941a31e40698bc2911f110421f80b3111d363e2b0895a9b1b105c2014a69855229a2654c47119512ed62748bb509bd30ee48d850f01a60fc24a5c997129627ce3348c3b0ccd26862ee89f313412b4e3528ad29b17079c5c24d89826a08926c3c66b1296199a571c53b15c614f20cdc19b004936162388c289b0712e43474d818c021a226bfc28301da02fa14fc29f053a006a6bec89d0cd935ee33586670556246a6bcc36d0d8935de1548a369aeb064c13e4d738c7618fc3e54d71878e00926b7c5e70bd20092618c28304fa03b46184d6d8166006a6b5c46908ca006a6b4c41907d9359e0278d6581a20faa6b1c1b9029935865e586691abf06ec1154d5d890e1a2a6adca370b8d35661d083a307dd355e43782d10ffd35562008aac9aa7054c4254d5185a208ca271c4e309ce0e6c1eb49d393a6))) (q (q (ReplayFast.packedGroup 6 0x2aa401283eb0d5217f477ac6490d11241634484b1095e24126c8ceed1b22205428983430d3a3bd47014ef98e863bde40889cf0f4d3bd6496825111c60f941164d918a0a15642ae86391b2238a2779c7d91de30b1c3f74eef8f4e1c9c3f74d9193e23642776c3491dd714144c38e4f0a262de400b8ecb0c712bce57988069cd739ac4004ee98456089412b80549d9711145ad89fa97eb1a6c5fa4a2982a628a2147c28f1d961ef2773cb6d164619ca72ece53137a39726b8c84b0fc235c43fb4ee58fce21a442687fd0f6a092c3cc4b1f963e1f6267ac67719ea177476e4ee387860d8a770c5910c253b665528ed90fcd3b7e01a80089a4f349c3e84b2b96561fb276ec7e505961fea76dcebf0ce53b664d887e89d5b156c2c24e079d5a27b470387e09ceb01341f54c17870a305a0f5c1eb037d066e0cd8e74982b0e1460a4ed7891e1f72591cb230ffd3a967528dd89dab03244fd4ed3870a126c21f4e758b0a323c73a4ed1888211142578a129d9f20c44da87969d9b20cc4da87988e5b1e343d4872d0fe13b2e14a87d69d931f743f982c7189930d60698c349d6f3b04012468d94263adc257868c9c4b38943d84ec7804a2ad4004487d82b201ac43e4ec589f63ac2761c2c70fe13b062c181d50b113afe75f85d5154a1fa275fcaa50fc93af62c3802303413a9600f860b1d493aee00f860a816f02dc0044eb9827e089274fc1ed063d38867108dc91d3e0faa75bc3c11425342624f8d089d6b0b443eb4eb3880e3ac601780089d5f13ec0cd8584832b13ec0ca85889d4b02b405b8ea500353ab640187f313461fda755c01b1d53011c0044ea7887e3a7c2224ea596320022751c833109a33d449d4e9f81de3762731c2d70fd52ffe04e876b17fe026272ec7eb10c621a42ee88809c1b110c27080e31c6537f65c18347073e10fa6b8c5dd13d933d63f382cb0ff92dde2338980890307c431843cb88ba260217accf50f9103162a182c5018a0e7c17a8e63065e0cb41988d711cbe37f428983410ab2153c70684811cba005474f802505e6296c14e84850936111c1e48279079606fc0ee881716ee3a8675085d50ba2217a5bbc6750efa1d645bb4ea190c217744334e9f9d3232141548e409cbb228400d80d51cc239026fec2f51cc6001c00280c51cba119c40a8dfd040635ca706ce951c193a7612882269cc70bd473185051d1d2c9e5938d8c9c330ba417182011c313a361018e8c9d3715641a34e9983a607340df4e97888e032c2424d7186620cbc2c48e1110f209e422380f51ae13a5617488a69c1b38342234e93832e162270cce190c713a461798e5f81ea397a747c8990c713a36104814a9d1718dc27d8e669d1320dc3e986030f3939861018e609c5738440cb85850b120e143054e1984ea09a40df42f5818a0e7c71585050a260bd47088e1916f2119c1808e049c33001c70c82be9d0f03d40124e6d886e160c1e3860a9c0f268c3ee4cff924e362a50bccff0fa50c36112822d040e0152180c639153a316a15fc005070e0afa17ace2b0a261414062839f060203d41868341142e0bd4703849b08c61184012801b03a607340df8e4111c60bba703c0f51c0d25e6352897885eb001c00280f5093218e473682f511413a164028e838c8a1f02740c8291cff19143ea4e6d890a035406b820d045a09441774e6988c6006a732c0f5095224c401281db0a81285e715830d0682001c00283010a0a1a0c31c820d11d2391a186c30101ea031471585051cda11741f383e1061a153c70380f5095218e41b18407132a0bbc12d86e1061e373a186c0c51cda0f841f384691c56117418080f50a0a12ac34184af0aba19540088a1701ea2f4c73442f585de0bd44bc8903061a074c0df4301818a39941804e7d904620a464488209cf7035406b822a860338ac28980c51cda0f9c2338e7b05de0c047024e7b818a39b42348e2b0a0a397c31c89fb088e284c1e080230d0e1a741764b8f91c62e3a73cc1db0d0d39de4fd84469cdb261c0624301860239b46c84e75825e0022738c69712f139b610383009cd70a24735428f851e0a343df4e6780760022715c0c51cba11747368e6701ea38ac703ce07097d38ae73380f5018a39b472e8d6b07ce0e7c2548931004a076c7158e7105dd39ce47182269ce32e5464c83470a8218e400280070ac2083412c8e6f827e238c1164e2b9cce12a407a80c51cba00940ed845d1c5639b46b58e6f05dd368e0ed8da29cdf1abc5d04e6d818a39741f0845d073e399c07a86830d0a12ac2578e2f126238ac0128655039a18c41a38005000e0cc431c8541041a09542b04e6b8fd62004431886d0e4e1ee2734c6391cd627c401b8e689cd7002403d82051cd3025c12f4e67818a398c732c005065e0afa731c0c5073e0d1a15fc2bf088d397e01080ed1426111a72ec0c5073e0d325c0c6a50dc129ce5e589f6857f032c07680bc818b031415f8a731cbe14147088b810682348c69b8e0b00112e0672e8a73057e393c5c04e61990a08aa72fca731cba0afc5c18b809cbb29cc15f80c5195e34de4588008970323342c38279088929ce5c080c51a460afc2828e111a6e38445394e1981ea34de558802494e729cc0124b819c320afc6918e211a6e001401283c7170134de06282bf1a462e0c22280bd002e005464c8d3a97032e0469b83469c33) (ReplayFast.packedGroup 6 0x15740128b770c4a228415988c30e762414593c8650f7621ac40187ed139e22ec51449059e8a305a39dc7b710c2054c6f046258aba153c2a18c8b102e150c34f877b0e86394c280c63f1e550d260b284671ad60f9c1f08331095a12ac24c8621087210dc243839f018a0cec2a18905172a0d1c64c8b27080e0014760859906923cfc312864b0d66225c6fa88e3045a04c4711863b0a0221c4731873a9c4721743f182d71c453976436863b10b1225e14f82808c4b195403a82571be90d262b08f370c961acc7378df4866305941cf8625112e2284348866905520d240028007066229ca44bce47120a37e2312c165073e1894233889706992e3650c87c30c821f2a159c6a50565225e0b2862508c2228444b8331000e2a7c2338621073e144c2a7855d1cda2e340d28979040206fc5e58e84982b19144024b8d82ca189423386210a9e121c2a184611142225c1988a9f1cda205c2ae8011000a11b421c80c50552248c52d8b3700b22a5c324864b0132378c4098f070ef62e324dbc3230c960c72312c6251bf1225e0b28439018a225a312c62102ca10dc243839f0a0a153c2ae862515422a7c2c189051e3a0d12482c165087203141a08d6b112f0f2c72a8897177d18960b2845d1c8d18860b2839f018a15642af8e9b19320d340088005000e0f8423483e708ce11743128621095a2b1431c8eb7041a280403a8bd3136d189634c89048c4305942ac839f069a11742338d6b07c2157c2a98439018a150c31086251bea280472e46259d6e2efa310c1650ab20e7c1a6845d1ad6157c64c8e9b0aa610dc06288791112305431285cd0c42065c0d784bf01d20c8c40b8e071e8b1dec7a1c6f11e831f643d3880f14521fba79fc1d503a2150279ec4af0962360401248c38552230a72ac20903260a120b2c165000a0cbc1988f391ca93cee2118c909e7319b42228b5b0c7209c461e4e5582ca37e41a08e469917205c76c877b0e86322c16b8e549e6f2f8c03a4f35895212b40124f33868237e2798c3c70c113cbe24f80249e5b115c4054f2b9e261f0278ec331065a001c16e88170d3e1dec30b85431e0e2ba20e4c27d03920c7a593c4ad164d397672e8f1c9e5318ec40a4eb7840637d2527c6730bba293a67accf50ce5226e336833d113530be642827c83d70a740f54c178cee293c4d88d5683d7063c0f54a4f92a61ff2525cb5b182e3ada462c009053a292a0cdc7d10c8a20920b2c3cb033630bc527843f088238f46b688c5142609cc6f281b9004637f4282855d02c9293e617819b0796293c588844504e214ac793ca0f0f813c7e34c8a209aeb15646fa45978b2e2042617c19b079603146178e3d1ada08246ba4c2f96223824104827d025b04b431c419b87963c7c61788b1087e110444788c5017206e41c2800909f6066a617c0c5079630bc7048b83018a0f2c617889712a13c7e1e580c514963c7c69b4f218c16153c5c14f1f818a0f2c5258f211e3e0022791c27b0b113c8606283cb14963c8c7904f258b1209ec31c4f239e4603141e58a4b0a0a153c4ec843d112e09fa791c0c50796292c2ac83cb1e432e0c7044c2f985e10f475e4a4b8412292a75ec2091d793c7e258820b017630147054f1d90ba18ec438469f9d4219ca240c5f30d3e12026b6c43f08820e4c6b64f1b85a21ff278cc0b9050929564d885d114a93c5e1e183c70a81387610484f71c3a05840124f15832604ba6f1c86510c2378c787c2d10ff53af60cf8284949f0f2c06282031d7a3c3c1cf83e71ad632145278e609e1f0f2c6638f0f1bf1385e3fc82d11c2d3c4e10186389e2337940044f0f840614aa127c2030536093a75ec9871d793c3609885009ddb02e424f84429d7b0f2c6638e469c7f38fc4384e1d9c3a0092751cc2f00112dde2c18ec10c150f2e58c83cb16ee199c33686a51d4628cc1a34ea387962c645bb86670c9219b45e583931dda3a9c5bd43cb96323bb41e58df517060d1c00b839f1d96155c78183e50c9e37943af43cb87963bb458c83491d7a3a6c5c1801700320e7c7818417087e11145ad8aa9097e000c35480230bce3c3254fc023153d397672e8e071d462a9c2ee8dea9d7b0f2c7768b1906922e0c1a3801700320e7c7818417087e11145ad8aa1155212fc0018ebd0d513c360d085869e073a9c1f54eeb90c6216c43687b910023a962ea8c9a9cbb39743bd8743191618ec5ec4cdf930221c21e5ceed083e2e4c58c83cb17063a9a5ecc2d71c2d2c661a484ff0a0a15642a7855d00223c0c77584671b8a19b41a1863919be192432586a3050e2f2c1f58eff01a600cc60b801b17b200240298ea501362c64220805d189e3c142e684871e161e8c3f287d702a634f416889bf08a93c2e440877b0de234546808b0b1e13054c68087a49e0f3be44094f058fda219443787bb0e4e200a781c5051b7e38126c8cd9110293c0672e88709dff3a9c6e48a130042376277ec7a114521efa77dcc5d044938ce1eb8021077238ca77ac7fd10be1c9c3da49d99d82305c4ec4d9193023a84703877b0de21d0c7648c8b05ae22b43c549818fda219443787bb177a200a295c5050c710d2606289811b22153c5c183470692005c1cf8ecb1d4e18e41f5852b1de9260634887630cce19a41cf8981114206e42828b789b2303147768d9117060d1c6fe8017073e34fc25884af1d4e)) (q (ReplayFast.packedGroup 6 0x10fc6ec8649084629141b5800909de18e410c821b064214744c08e071eaa16343bc874d15553be67238df909763f540628e6f1fb23fc42a1855d1fc63f9c2328d6b028a3fcc02483e30caa1acc47180091f4602f428e83670b1a2b7c1b5881115563be43a744bb89e212ea7f9c1451b7a353c28e4ff1818a2f3c74b4fef87d23764324868a93a7090c4e94f81840a2a4c31c81291f01281e50388e307c608b27f6c68b0d0e38ec6724feb84a2281a7f4cea10b9e21aa7f3cde70e753f9602480089fc7117420f83e89eab28b43f34e1590ce1edc70a8f54945f08145174fe180f200ea74bc4ed0a3a3a5c09e8f489fbf3ac43af4fdd836606d411546cf8d3a1a2c34382e505ce1b3a7edc92714512ffe027825708462ffa7ecc4171fa13f5e08e80089fa33f442024fd5902a15646fb4fd3800a01d27e8c403192e352a7e7c8390bba20ca68fcd1f0fa93f3640885dd102d37ce6f9885c9f97208c2ee88289f93215431d88629f8f156430b4fc58dee3d027e1c46714751be634386f90d153f062de846b0ccd1be637c8ce49a9710fc6a584468e971d2c3aa4fbf8b7e04ec28e4fbd8fe219143df4fbb87820e2a7dcc7ff14521eda7dbc85f0ffa28a43da4fb5906622b43cc4fb3909a041c3cc4fb1800e13bc4fb4bf997f2118434a843f078233943454faf9062173c41a4fad947e19b271dc0211c7502f60108005070202f42234fab969e11040dc80c900353bd616388ac945b28b477a4f2d878a0f047964fa98042007c3034fa7837a08aa05bc447032a02da37cc3c50df126ae01a89ab088e0e542204fa5835a22227a8c387195e3d446ce4fa38c6e141c1124f9788d235ac5e78b13035a1612757c3850e5d0d561aa88b986a622e2756c7e3051a1fe2739c24d026a08b25d0c24d1ce52ace1d1843e8bcf0bac7af8008890313b42f341a189da17942d08ab31f2e16147578ead174212040d04fa1872a111a7cacc8b0461376622083ef01da37627bdc3851ef51a4e3498f949f3f16942f34b1988722c627cec0050715144e448851282730fbc3af8229027235aa30fc4ab1f22347430f85f3004a12ac7cdc0f101da37842234f9985d2170c0044f979f2a12bc1ea4ab3802e00645594f958bca1a1a525c4f9070e292a4ffc0bb13fe3292737c0151cdd3e4e10a8a9a9f2312ac3434ab39566006a7c7c82d106e1f745a587f29f1b01bc0044ab386fe2aca7c5c4670cd6199c1538bcb07420e5c644cea707dd1c3e3878c889f1322142368f87913e19aa7c2c19719493e0e450865f03e60c7a169c2d3157d3e060dc81b502f53dfe1bf889c9efb01345c941e98b621c040f48d4d0b120f043054f73849a0ac4450813f03e63dcc112820502ce075c0e8831f0cbe06fa536c0b314da348276bc24d0562119c450846d061b04fc1864d719dae35c2699cd3318dd3dee3978f5c9ef3353c6b54f778c76209a78ac63b106d2cfe3188b3f0b0d370e1048f14996b074c13f4a11831e09f24cbc467132e32d43338929142203246e14f75853e0b7c1914f73849a04fc0bd4f7189fa3dbe10586389edb0aa40cb8e930c6e0a0a7b5c807091e202a7b4c2a3027e080c1124f6789f6179c7b380249b3b001c27c8d9c9ecf17a47574e6389f20e1c3974d198416398c68c80249ecb02cc2234d218406348400d4f638176082c731891f050a12b47b0c19d0049170e27d82090b853d7e1058e628bc317841aa85229ebb35ac4474f5b979619b239cc4f90e7133260d68cc89eb301241f74f579eae05144508b4e9eaf06e42d484ed027a2f2c1bf8d3a9eab22043f44f538ea21df27a8c44701962f3a7a7c5110b562f3c4718f4d809608b27a5cf471ad62dfa7a4c9f1001139be0288e6e818b143c0624d578cee19cc6ab85d51e1d3d1e6b584409e573cac40a4f3787163272796c33900113cae7968804920b24146fd4d1d895e347278ec2770702111a783c2a911412bf60a98afd11762fc2652c20b19493a6e663814511413a5e1c383390b060f145bb4e6f9ad60fba289c2030176144c4584e69888210fc059837b0035398e05d88b1177e09fc2238d6b1ca6035c1ca848486931ca41a481469cab31242424bf38bd22fca729c45f1cd1378664b84088bcf0e142f3858299f305147304b19977e35aa482c3810011224600c8cf88a27111c1ca8c850797275c14181d303450d360dc82c2869306e4140416582ca0e7c062854f120a1892198c60905b9069601280b9088d03161e58165073e0d3419880c51ca622440b28e530796378458c833108da0cbc223839f06920acc2ae8005017a007c100800700422284289850516ee069453981be9ca70f2c7234e2385ae2caa6f1c7ab138a20c26f0c3cb066205941cf80c51bc22fd43458e4f0d223a5a6f0c5590a2614141e5833102ca0e7c2a1855d16f200447278005065a111c06580b900363a4c6f08e4108c20acc1548113166e19243258e5114161f046f18807102e388c322881c9c473c1c247877b182d378664282031dd1257e750895e9917054c3d443cb82ca0f2c482c4671bf10f2e0b28d6b066203141a083cb120a02ec00482090a5530be7308203035a30ba482c4471caa2efc1058e388c4b153c1a646218c8a1f221a4c559069906be0d7858886630d2419884ad095212ac3108165087210dc243839f018a150c1a685050a9e) (ReplayFast.packedGroup 6 0x123c5288cda91f31fcc416878f04862d223dec8190fe23bd43c643cd9c8e28ec3518929016e02f445086630cbe1ef41e682572016278c0a288f90a31278e40288231173190442a482390463dac2a2880c879b1ef451d8e470cbe228423580bd079a05147fa43cd8f7a28ec72388a10d4a24a405b80bd079a1f6440b8ea11046203c388c8810ef61d0c378880d14861c440a7834f080619340078f41027e0602411c8250d27190442c43cd88921a8c3528dff0d263a842078efd10460f34320882e879b22043bf87370ef61d0c38f86f1202a123c59a8c2b07ea0f344da87970f2a151445c85249047103c40e88190fe21e34411848f13c6336a77ec84f0ffe1e6c6f389e313d937fe42e864110511ef672388a11476197c23586a5125202dc05e8b8d1ffa3a040cd8ea11bfe1f6c32287bc9bff388c440877b0f021bc435f8dff1f2a191477e4f958fe21f0c11d8f949ffb05047fac5190a3e13bc1a24ff388c22acc4d68667037a3fd47fe82ba94773fcc51d8e469fe7391c05e846b08da22847f98b37123606e45e4851f09de261a7f9ce47125202dc05e8b8d135e2c744bf8dd31c2b2c9c7508f45163f2c7c33a4dd390de21847508e1493d71fe47f987b08e9f11843a749299c8e1a844f58461135a199c7fe892894a71a8459b85b314a6199c27788a1037206d450d8dd30c6927ae72386a1017a1d3c3508a3a8e9f11ac23688a1125219a40da83bb877618d237cc4270ca11a4e3ed87e10fba1f5c3f687870887123c4f540b79c8e02f434886530d2602dc699874e816f391c05e869114121a2c0ed86f9159a0bb4076844308d611b445082bf110a02dc2bd8bc917193ec680387c497f32d8c49386028df3391c05e86910ca21a4c37c865317f240b47f646939c8e16e4719869114121a2c0ed82ed01da1a4a529cfc10b662f224d3ca5310311a4e68e86931476111c7d8846b08da400c1c58929000e0cdc53989a69f37318431c46f98d0e1be43458ceb0bfa3e6a81ec6870d1634742f98f9aa077204c2a487a6a07328a43d74c83827a320a81bc8ef12c540d68068816a0670e7c28b50318d3a1944817c653205b096c2134c4d906220d43d58549189907be0a18255190606140c081ef02cd40ae27685a10a2e146472786bca053403c1218784933b0b1c083806704863bd437a86f10db21c240418d8b05fa002c3dc81dd1339409e27685a10a2e14647278145027a34ea812c13d11b9408e72790219d8230e42c444cf957e133a80fce3b0d1d40760108fa90d1e03b472f8441088e22441ca85c70716406e2778516a033034407b50158fee3bd43c94ec39d861fc43c682432029405e34c868b017a194c46585f112b203b472f8441088e0e541c584ef0c72084c28d4fb18882111c1ca838b1ffe3ec280ac81d10321fc43c68b4b9696404e4938ef584863bd2808c41b0ca1139e27384df01a20394087500f847608fc3c4500d8d3a194a7cdcf9b00493dde428863b1091207e7bb881ea017107432b50098062031c02a4e71883a097432b497395ce1eea396c3a3073618d2186c973101902f605e830d0ec6119c32483eb08820fa40638165110a3bfa186c0bd061a1cb43488a3a8e5b1cb42ac830d017a1a4459b8e71018a22840dc8b131fd9401e32288188e5b1cb45c644438d22282433385730885401641786430f89400e3548ffea0031f2c3d08a410f7d3ffe0028fbb088d1cb618680bd0d2238cc699872d1dae3fb2396c0bd061a1a447198d33163a3fb2186c0bd061a1cb43518461135a199c48d8ffd81921102396c0bd061a25e42ae8559018a150c7fd8fd10c92107459b8ff914760a1c45081b91626313c7828ffd03363a8439687e49ffb3c14627819b1fd21cb43d187d70fce2bf61208afc8e5b22043228781103a1afc3964ffb9d0a25e42ac855d018a150c7fd8813164e35c675088111e861dec60b88811ae13fee2d48e969ff32cdc7e08bca9fef0324067844309ca0e141eb4ff5935a118448188c7087d3fc641086450f990c361868b8c9ee7190c3e04a1994321f2a186c0bd0a862acc7f88ff5061a3dac4074ab38d4611844d6866717960e5c5594ed784aa0acc352893f1dae3dcc450895d011e353a7b5c8170fb20d562ea8af311021dec38f87430a4614947b5880706aa0fda186c255017a3c047e8846b08da228420e8bcb06193fc605e8e3310252c7671982b30d4a094458e82b1127e22846c781bb1a9e3fc41124ff5817a38cc2b047758b1e1dd2752c84910a61ebc75287f69fe721746ed81530482270a719c6a10b7622846c34e0d9c6638327f8c03300a902f605e880e989b378c45d8c4c8e471c8c22a4fef9e861db205ec0bd10293f9e3588425021a096c2718021141502f605e8e029cd739ac3f54f01888210fc64b8e509df3075c0b34ebb90da17544384d9190b2175442e4a0780423aea4c0c3a30b9502f67238df9018a26047f789811bf203147238fd51ad6051458980bd0c961d3e1288fec817b391c6b58df9018a0514589846513023f6425d8e6f0aba3f547f98a070092002427780bd0a3a0d9c2c68adf06d6204c3a78f5510d11d3e5558f430e9d26067238df9018a3f8c737855d1faa150c7ec8ff1130208e412882571b2126067ea8df91c8e03147378fd91fe2150c2ae8fe31fce3fa478084bb1df23d641f483ef0882)))) (q (q (q (ReplayFast.packedGroup 6 0x29b47c2800894db228466385af14d93e561bf8c848dd3172c4c086e89d4712c42f34e9b802e00542e34e9193661e9a46fc015028a237a1aac3551d0a22cc7234e6d939e38ae39f89b29a43095c690437589da16ac1bf8ec116ee27647368375088e02ec7514d21840632146438227028a012c00d48b384063fe41538fb11c5622cc32f846b08da228474d8ee9190e02ec652864b1246063c748851e91670a9c663891b0b7a16fc0598d2112462eec0cc88b305e538ae27685a91d36322e28e81650a3131c645081971d2638ac529c43b05011c5e2e68a531f621c5c4378ea109da16a463847179f62173427f85cf0baa1c5c70084ed18e3160c2c28e4f032e067c4514b1d9692304c7ca494d977e068a3a7c74f18e10d4e1a985228c1f294c72044cd929a002217fc55916390b4e25882eb0d1509261248107099a183c17f82fd05220a4c16a82d2848f1ea41238c8b17e11c2e309870b05fd3e567ca80249f631a4459b8fc111393e664608f07804a12c43454103820613224f4c2d1047627a2602c6671e0e19a25a4cb49041602ec6024f97803e12c47c185e69f2b007c25880b91ebe3af40048f83870e06925a4c5fd033a2d2427c8f7d870e162a7b6cebd00113dae448898096771a84638846b08da227459d4c038f9618ec3e9487d84761bc438f8c0308aa08cc43e83f49e43007c05c8441088e0e5453b8891090a0a0c06a8d191e420e2c00381a29e430e1c0cf80089c373c7c34c8d1d1a221a6478f8e1b0d153c564f586169dff3c544174efd884a282a76ec7c11d16391c3518ff89daf15747a04ed58aba2ee274ac55d11fd22e645c88209d17388c4024e658c761fe2709c14319061b5a5b3c5a91eae02dc062851c8daf06140c081cb02cd020608382431dea1b5c0404b1d89da2d9a1aacc15163a0d52673cce700492c763e08e4713d725e476b8b1c8d2715648134355901e1f641aa8c15000220147098e650f82395c24386931ff602dc4f583df1e8a355a61fc9cf0f4927ae4378fb9137e355a349c355182a2014732864113d50d5660a88051c2639943e08e5706aa09540008a9f1ff6050c641816702fa30fc0ff8225036e18dc5dc4355982a20147098e650d260d5440b4e659cae1a443e08ff91c45389e71087949c4719044064e21936a26e477a4e139cae38cc705ca53171915162a28a410e7e2712703c4610d4616a43334e0190ba16a44354dff8baa204a6f5c2e519cd36e601282e51b131a642f986889ae31c9c3d34d6184ba2502529c55914a528ae0028007041918b63168a2b0c650ec612083b0987719c47094b9d8d462e722d1c5a314b52cbe2d88f6c94770d7461d49cf8a92273a4c7c4f91d15106612984188e2f183459746a7892228ea1b9cdc506e516ee35385bb146a361a355c6ab0e2e263c4814d5b8bea1a6c343849d09e6129434480f51262150401281d30b1638441cb8d3094e738841f441a1913a29ca01fc03f034129b6536801a982f19c460b4d19817634626a2c6711c0d1c8e11d8722973b107c5ce4d3389223e0a681c3c11e41072616f81c88797080c1e5466589ee38022d1c6650b4533c600c8d609777080c5dd4c7789da3e5a617c019185d31061f38efe987713d47324c378cca30ea615c0071b712f0e0038d4496a7112c6814af786e62bda210c4211ef92d262fe8f98965f14847f44b279c1622c215fc2bf195d2ace07a8e94948708146c44a3b837a2f0a4f3c3a31ab50c3e1878c3693c70984711492985ee40a247cc4f11f7d21ee23383e890470f0c71347e787ce2d4a388c4eb13cd175e1388ed4899f0cbc6204491837a31da0cdc6bb0d6e21ec0cd86b4890316a4597440d892203fc264419b8bae05560aa8524807f168424040018fb2391c0008acd017a24a4267819b016e10346998f0111421f9c01f8fd1083a203c05e85d50e211f9e494881283371f644948e4700022b34267840d1fa2107401f819b1fe2175444087bd8f021afc369c80b0fde1f045b2878a899f2b343518461156626b43338a331fee2212206c80f1252391c000803f017a0f3c40987d906ab20346788354879f13b42d485172046146205bc4ed0b523d5c28c403f816e205a000c03f000210747e843cd859627b43698e42800302dc1e68e4714761a8c3528929102e3a8426787e51042212c3fd883110c23b746f5885f110210343bd87790efe1c7c36f8737166a0fd41e7845900da01ac220809f04ca099c145818b031a004c36283510001133e26780bd1c8e02dc4948a3b0d4a1a8c01f8e85102e095c1e687bd028635c23dec43f1c9e146c28f86370b7a3202267ce47125202dc51d86a310450f7e4328b270a921eea01fc3cd1e02391c51d86a3125202dc01f87e70fd900fe05b89e3079a391c51d86a30d4a24a4711803f1c261dec3c0871f0d7e0f7c3de87f3105a1e3c7d888f91b160a1c3d5814304aa133a3dec0b71252391c51d86a30d4a388c01f8e130ef61bc43de871f0de21a8c352878b1dea019c59a87f6899f08b4804844087bf103c41a879b1bce26d201fc40f107220a43cf880310a621bc0838ef504861bd437886d90d921cdc3848081136a0bec17e83df007e124414581e1099d278e1e68f011c8e28ec35180b70d4a24a46ff8ea10fce22043bd86f10f7a19043fc87951dea20ba3f3c40f0fc21f743f487870fce) (ReplayFast.packedGroup 6 0x6842dc85a313c207bc1628acd149a205a2d1c1a106aa168c7368a491bf139b61aa81a10b4639026f0c355193e22447af8e3300ea37842048447001202cc73f832d090a0e8c28b4e338042007c05c81a503460e5444b4df1890a34ce0598b59088d168e12c86a505660a8467186e1114234cc0f98f1483df1a942d18ce2834307bc0008487034237c2705c1530f4937c640b8f45154d35563f090390fed06860d08d551c660d542af8cb504aa003c70986169aab06847058e40996b157c73849ff840618e45278009017627fc2568d55004a00ec10f874e993f13c4670474f996a0a0a0f7c81703422cec3a78e6d03de37c41018639193e39443f7462b8c6a18ac0e781fa9cff0cdc19a8b609ca339444064c9f89de13c464f87ee8a2713c42898c60993f002464f84870a251d3e7368df103422cec3a78487102e1fbc64fc80b1e561e2c66f8c9e9cdb0d546f881a11676107412b8fc70cad39464078fcd1fd137c60d08b3b1c8133fe31f87c896c33944223474f84062a6c54e863913fe00220f7c1ef0342157c3a78616949f08245b0474f8d421d3a307ca4f1e1e19da0f7c3550342157c738800f03de183a66fc80508261e2a638c403080a325c6384bf389da0bfc2d08e4f17e63c9479a844696cf053c4e046238f0a18fc3ce46218c46060a0d0c1a10c4239b45b38ea51be21fb45958865100621bc3dd879f19fe28a25b3c621034237c466f8e8110de2d9c1ef4e6d86aa107431081a11be2337c740886f07be095c32b856116cf13b45b34e5984ae402a6f8c1a10c4200042438f4510392a961198ae71d69207675f8aa51d6a19ea310c621103a003c6fc87c31c8120763598d611bf118860d08001090e37c4745800f1cb218843e1c55d04aa384a310c7c30c4220723e1ce811db21e0435f8e830fe21e343e187db020e1b0a72cc55d079d37c61aa841d04ba29f474548b390ce1dec37886e991661fba369c6d30fb1068637481a1102e37e46f88e41040612ec31c8c610a26121c6ab877b0e86278471ccafd0e75144e1aa85131e01380616889c09be306846fc86b3128209547204d0583460a0264dc4471a0a11020d0c1a11d1531f6291880e949b204440789ab9cb2269242fc85f19361ed24c3c23b04821e82459c2d10f821c5e11d8232848f1de43a6856b1021068637483551166068427784f1130e002463e89ab0176208440e87f10f8620a47e58717090e19cc3bd87810de21afc12380bb0e2e12a425680250f861e342ae8651149a0b4464e8a7907160a1c2de866c930f068427884ef0c6e22cc3748355083a00246f8846b08da22844c3889d12362cdc6528649035a147a6f8c0bb1162327425483ff071600ec00b805a9a7b050428f49ab834213c427788b30dd20d5400480bb0e2e121c4d58c7d04be195c6e6854300ba205c433877b0de237c41688a8f046531f627784f1001201bc6e64c4381a6016a4d5c3550dd2068427784f1001202ec38b84a9095a009424386371166157453e8651047209745268c9d188626aa526c8a10cc6063c65249ab817619b4155805b0076017473f886713561dea433cf9510ce3c3a4d5c6f11aa23ef2433cf95149a3c6a38bc403080a26ac1de844683430d5431c820b041222cc37490230e2e107402b81a1095a045444c8f3510ce246c2368c7c90cf121c79c88a10872230c162881710ce278681d880e83433c0423581a1166e19245818e39068a111c1968e508e2f408c1aa86390416082445986e91ec6121c2548f350e2e228421c88c313c20b1412f86570a86205c433cf950ef61d0c6f8886715fb3bdc40749e186aa1ba481188b30c7208241058f63090e12a44f087178c72082c1048009116613fc79c858d123602cc2228a1306662c0c203854300ba2bf4432880310de1eec70087171cd91cfe39f89ce95fb3a846f88d3d10cf21843db8afd10cd37c63fd87a51be21ff269ecd3d05a21dec3be86f10eb208cc4d9823b0f412786811801106aa18e4105820911663d8c79a84870dd211ac23688a1034210e402c8bd3031e0a046e78097058a08e402e89e11f2a205a79ccf390cda0dec44e4f638012100c2028f63065a0ccc0388b03087e111c235846d034229640898b370c96373a811c3550c72082c459855d2046107402b889920523c042568115205a246c63ec2ab18f940b628b866d067e2272814c46d1142246c813c1410a31408e2ae86390416082453e86510012097402b8f63095a045403a8407065a145c48d86610cbe31f27b1c403080a0ccc638cbaf088d1ba61aa8c7104062a744a88639153629b40048f63017627fc48f84ad004a301c0ce8ca5190a0a8c1bf86e90b0d31c66388b8ca007073c0c14ffd9ede0022161c1bd05853fde0de86e89f133e246024c7198e239024ecc4ed13b23fdc2224c7186ea13b42d4889d18e219b2529ca531d253c5619382e1186527064e08674922f1abc2af891686ab3ff41aa8f152005405642e8d911345401e171869d0542338c2358a5d94ba168a801cb8d1ffb20141aa89791cad3fee1c284449fef02cc5e74ff59f2e00926f7c1431bdd3fc634c8a249fd3326c3d34fd19d4219d2426c849109e21343ba87ae86ab0d547454ea590963a944274fbf90aa216442e87b10a92385a7cacea10cf527fe05d89ff1f2a111a7c2ccc9029206e46524a6d854e)) (q (ReplayFast.packedGroup 6 0x277400445a3801218e45b0827708da111c4ee833303b107ae00081eb0aa62cec7af8a57175a259475d85a30c5d295e0f58b3b1ebe00042a98bad14ca008c2f68df10a720d6c1db8009041205740928a57050a02cc5ec86af0c660c443294bd98aa62f6451c85b70c2d299659d8f5f0002154c53286af0b4608244c88025017209fc329825b062634e22d1c6af16763d7c00085530b462d844488e33004a07c42f7862c94cb00042a9862f000e08244c8802501720a1409283610a7922de03b88b68c5f2cec7af80010aa6168c0048b6114ca0ccc0d284470bde02cc29d848503960e8c1cd862e96c310fc22080b918560ccc00445a39ebe168c69985a494cb2cec44880010aa614f429c85ef191e068c05c8f13118b29dc14041eb80022d844478f5f148a07ac4628a650c2d21fe1ad887e94cb008c448854f1be229945f985190a2e04741cf81a31ca929962fb85c315c20d6c0044a45975a0002462c8c500022d844478f5f03d622445f986170a9e146428b81d9065a0e7c44c8009053e2992462c1eb00022d8444788c51ed6168a462c88f0b462f3c0598c490af2111a447c1ef053b1a9448c41eb96c23a040f5829d1d7e185a14ec0010a9e39fc21f41eb96c222c4000843f088202e4447802503d6226478841eb948a3afc7348333053a0764752827d0a9e3a342e081ea911f2d844588caf118a223a75fc6a519c53aee1048de496c300045b0863709ea13dc00480bb1ebe22c45df88a08b47168c613802483b314f429c81d90c113a962ab815f0a793a7e2e185f900493a5e2798e8108d6277c5d64e81800222c45d64b319662214a736c7bf0c861fe271cc53b02c2049478c80249bc3204440b8ca38ba2204a529c46b113a22842368885032e294a5b0cb610c72080c5c64c958b1e20424eec88513b930ae29e8c8f0a71234e1b088d300112d8600084eb0a9e30ac64f8639041600246d4853d0a722d845e1815f07820e1c3044c2b8002153c2758c2b0d66328c0118df11cfe00042a7865311ea109c21f82571ac229dc64a4ca398561acc7af80010a9e194c47a84eb084e095c6b08ca3000e2c0c31c833f1c71328e27583611bc22372615c0010a9e13ac6518df11cfe008c6158e6d087d39fe1e083bd0a7139b6235889d192937c629d83c50a79328e000854f194637c4000854f09d611ac45086390b7238e61a28e2f178537c627588b1088202cc48d85190a2e40b47178de19fae14f2651c0010a9e30ae2758c2b205222c40048e690b7e40b2472c25711c9257e22380bb04ee3e6a19ac33500111f9e3f3879c90d3218c438886d10021ee4434895f137a273a621c37b07491eee432886f10061f543dd829503ce054c3914c1590c621c440087b91d76261c602c15313812ede3a78ca5176d250e621874e87a71fcc606878885873a6c161430b8416250a0fbc3d3093618cc0fb830b1ca613925ecc1fb035606d413e4b2983760532580c0670f1129263e2863f106d291e0038b02948b22c40cc818f1cd20022000c001182a3b724f5c2591d3d043612d810d1df9224e2dc88930a2d1f9e31d87948d270b8459445b98a3606ec28b45a38a2602e47af8f6c8a27007c0108f8286ab097453e42af8d4611844d68c0519c60aac44e839d118e139426f8eed084a043a000c355034212ac0008bdb055e1a6481e430585c61a2a157c355034212ac0008305055e37e21bac0211e410c16255869114123e2434582d319ca236c1e08b60855f0d540d084ab00023ec464f8f0111220abc182851306ea3fd2289c355034212ac0008fb11e0222441828bf3034637c4630851314ee32921bac951182609dc48f43059f6212ac1748b491ebe2fcc6308df0855f0d540d084ab0002327c7d8855d1ce231c400782af060a008c0b38d990c9a3e441e083c516c10c16255802505d2291c3458c8f039e328a157cc9f00423e5c80e41a1855e0c140d083750b72245c2d18df511da150c40a88170c762f643f145a383420dd42dc8cd71c810dd60d083751bf227ac5c64375860a0abc1aa8001090e06844b8825914fa107400787c31d090abe0d08acd0c2e0c140d082af122e1a4c2ac902a855f13b431c81a1159a0c147208251153a081c1ba80c51d2e2f3c28882af045a03545ac8ea686eb0d540d0830500022b3427686391c820dd41038a9d04a212a432b83fd00120e1c39c8b77067e1454471822d0fce3a9a1bac251201603147a78e96862b0c543a743059492185c1aa81a10b460dd4182848712e21abc37084ad0952327c2ac8cd70ca619441ff809100123cd427782df03e22c0c5808633067e07547ba8a45112d024610580bb004a00ec3a780d3012125c64f088170d3e1dec3a18e38860b06847368a4906ea185c1aa86af0dc23c042ac86531bc20c1417082df0e5a009424289711ec939b652483551e0222441ba85a3034237e464f8bf31be213bc00480bb1ebe111c16f839503460a7c6524df1993e18e410181470a3203144514bf38746171a526ca4f00110dd652483750c2d276616f8f3486eb0d545248c9f17e60dd44a8820b149a12b425481a113b22ca616f802493b30d545248c9f17e60dd44a8820b149a12b425481a1053e00940ce800905020e1c21c89d8949b0d546f88f0094930d540d086a50dc2168c0f782e112f22b347b8807505be29241a78b289493) (ReplayFast.packedGroup 6 0x24401285ff1cfe1a3c4af802500020244230c5ff08bf282430b43ff8fde1e9c707878a87fb193404a4323816629640898096862b109c5014303812200045d682b3801207c446d8d2b004907c62ff835b0a7107ae0488bf50002127434d810d926e2302048c00100b607c427a84f709e6024405c80f508c50246000810d0aa607c402d846103d61abc47686530ca2096c5d6842709520ffc04841eb88c2043459d80010aa607c427984f709ea18dc02d8bad017612b401185ef153e1d3c0f582b30a7e24c422f42b388020ff401d821f0cad07ae53a8a771e6d0436235800103e213ac02d810d0952009416f888f0c2d043600081eb0aae043423581f109d613cc27b84f500b62a7c0048f8514fe390415982a114ce32920f5c46b000207c427984f709ea18dc02d81eb09520c8c00483fd164a02ec32883150cad07ae086846b000207c427984f709ea18dc02d84bf153e00241e183c701762c9c29f894d02c6096448c8c19060622440f5410d88d600040f884eb09ee18dc02d849909361ac448c8011021a01e45d680bb1f0a009401d8a7f128511ae000846b03e211845d680bb09e613dc31b805b095a2a7c3a7800103e213ac5d6852d09e6016c2438617054e227415484d70b46327416288c70c92101c02e88171bc21fbc33d877b0f82220e37887168b4700040f88bad0616061c05d8637177e13cc26b8c9d06d6205c6f087ef10220b4433a8f530add135e4508a7688c3016c24d800103e218dc5d680bb004a1d3c00081f109d6185c3518461113a13564638c9c88d700040f884eb09ee13d431b805b08d613541e18009004a12fc05d840107fa1d3c01d8657043e2e3226ac00103e213cc27b84f50c6e016c1918023001202ec256c2f3129911ae00081f109e613dc27a805b0932126c1b08323864624c42d1853e86470c8c012853f0012117e0e8830a86473cc40ea830b001107c600081f7064607c402d849f095a117a231c01f1945117e3578553205e24ba0f8c00100b60c8c2a9833103e2264401241f183ee000419185530d5e016c1988c2b03e212fc1ae88db1a7211ac00441f186623cbc2f781f112fa298426b8f748647016c191800101ea02e40fb888f11063902191c1f706462b3402d800108c613542a78bb708be235c012445f8002016c0fb8323159a118c26a854f176e0094566854f176e155c22f44d5866230ac61384be88c70004566849b08c6153c5db802488c7126c46d8e9f0936118c797432383ee016c0008323111e3afc16f8439004a3cc44ef83c305ba0cc2191c0010c5e0c8a22fc1631e2d0c8e0008ebb0002016c19888db004a0abc18581cb185607dc0048e8d06661ac422f832309aa194222fc1f7053e117c22282710c712496168880083ef27740fb446b855e0c2a198c3c3078e14e20fbc0011d7600041988f6f03ee016c2438f13135a007c24f84ad017203d400489250c12286416e854f069e0ccc2358b5a924b294c4924a198662016c0fb89ad095a127c0008f6f0012007c78984870c12076429d834f0666058c5ad902908d711ac44e8bef030e205c5798c1714321dec3bc871f0e9a28ec5fd881094770fd441a49ad8002016c7b786391d2e002401289ad097e36a451d8f3f1dba230c14088a11d4a227276ec0011ede10e421e8f39067218961d08624935b1a8c23089ad113a175c752c37b08893a5e0048e8d18561a8c2308333135a175c2224c2786ba3a3a5dbcc270bf206742c5843d070e3fdc5db4e8d897e36a46154e81900e0fd438f877b0ce6205a69cc4bf164a30aa651c899129b253414244638bf206742c5830b16b1072e0e781cb0a750abe0e881d50a7507de02d800100463c5c1e183c70a72155c667863883d7068c652405b800207ac1578ca309ea13dc279805b0aa61ab423181f706eb0dd400441f7801217b40fb8f5e88c713cc27b84f51d2e0abc740405b83d6000465184f309d613dc27a86371d1a1ac448c8e970002008469c8009017622c47c2846314fe00447f3805b1fc13a360008ca309e63a3474bc37517593a360f582af0002328c27b84f51d030084011800905e63d7a72ac7cb105e180c3ca4e3390721f54301879e9a730d7c6854d338172326a68cc1970b4e1612651c1eb055e0cc2242c3610a7107ae00081eb1676328c27b84f3175a02ec4588375088e2244011837709090dd605d83751161338653b844094eb005c53a4ca383d6277659d83319e2639020f5c0010662008c4ee84f509ee13cc00480bb1162111c1ca81eb17b32244242c4850346035c65241eb8662277400084f709ea002405d844711620e542798023004207ac44e8ca514ce296c17948d7870a235a532c5d108d9235e2fb88d693bb33844ee4a57804600841794a45994620424efc20908d6228444e8193050527760f583311ede18e478e80088663000419884f3148a3a0405d83759f42277a198c331000218bc0f5837504120cc400088db05c23c4c790437583d61a4c198800106ea18be2a7861686eb0cc40f5800111b618bc0ec80b91e260dd42238333113118be05c862e91b730ac49888db0a7518be7898441088e29dc1ca8387090a002406a820b0e9e3462198c0011d2e07ac0008ebb0661168e0ed860888db15ac7a9867486633dbc2d1863904ee1104223846d0c5e0024199833103b625960eb85408c5f))) (q (q (ReplayFast.packedGroup 6 0xcc06c49438fd62004428879d0fa62fe441b49418ec60e446fa491d8ec637d21c8c943007e0c2c12a89af0caa250405e84af09620d9c1c88ce6807f0c2c01f8f89163a187e30f8ab30d0d187e2fd88c0807f033c30f803f1239257e211825e923b1d8c714461f92860c2c30f891c928712ac7ec491d8d161a2460984b119dd187e0678e3b06162a741b3861f09da196e3a98f488c3f00fc18580cf0ac219441c88687057e17f46fe82ed19fa376418080ed07c6263a1c8ca9d019e12c434282ed03a60e4430f863197060da42c3461f8e72169e7ac8008872335ac21b877707c6161c31b81bb1f4d00fe70d830b12b21274258803f0bca1a2430f8d1d019e0e440e981cd167e169c2d28d6b06d239bc1f483ef081600f421187ef1ee618c21b4cb830a12162a185c0cf061612bc68e868b0d0e3f0c2e683c1087e35ac1b4895f0cb619ec6fa468d88462f8a33dc2551ed1196e7e1880f0b321fbc409880d0a8a1e9a1b4c30b095e033c68e8fec86170c2c1b486071a221a1a1b4c369084628c44cb8fd48c3f187c582436986163e641b444fd8466249c6d343698616033c1c883691fe23c1c176868501da111c64d8005000e0cdc4fb4369819e0c2c1c883690ab2194c12f8f0705da1a1480b4369819e0c2c4cb8369102a0094258868b017a0b1472f86531bb208e4224846507aa3fbc7a187090fde23242c6863503ba196c17c439191961a2425882ec86170da418589970be636240e6862d0ab20e44211895d1be90e4606783690616265c51085f31f2236240e6862d0abe156440a801f09fa18e43f7867b14e6102c1c885c913f61a3401e870b8c7618c642487950fc6020441743918c5a18c40b283d507de0e44753467b932e247440a44fd932e157c2ac881509fa189433d870b123b112423283d51b4616347f788c98cba18ec756470b87d20fbc753864f066e00241c582c1152519ee4cb8df48c4b14240b2436988ba3f8c24e8e308617033c18586891f220ba43b1836908462f8c4ae8e2886d3073417482c50cf618e431280cf0ec6205448e83690fb119ee16282e90c4a1d8c33d46258ec6033c38584fd102a1f64312836986d2204c4648a2d0b9e3ebc3f7879711af2a3c5a54625801e1f0c701430b819e076c34584ab0616108c31288a7978a21ea312c4230c4a010c4ae865117c6229c31c83670ac203141f4843715be00241048e28914f31842b046258ca22dec1f6862511890c2e45385cd03b6073c0ea830b0d1612ac1b38639111e1a2c067881511ae24741018e02923b223c40a800f1bee24662ae87c31b26083246bc36904060824793800915be0d0421e843707de315414048a78b9a076c0ea830b0cf6223e2338f8b0cd62f1462a83ee8cf720546308df686170c2c3b1867b0e1727c4702468d9da20fba33dc76309fa003c33d87c31c0919ee067876306d1189632880c507d90da63ec881510261fbc1468a8f060f278451685911dde1e5c3d9884b0ff6079c083870a819f1a740678307064b12bc49b43078d3a033c6328380819f235c34e80cf095e2f6c05e890b1c09033e06788d7060e19ec3128ccb0d3a00941728deb0d12073c40a83251216380a192c815114e012470140cf8c4a1a7406784af17b61a32067c325060e19ec3128ccb0d3a00940678369001213c42b0891886d30c9434e8ccb0c4a19ec01282e50d1612ac1b48689039e0c1c06784ef111e24664858f2691af1a748038ad0860f117420f849d17ea0c1c60f43818c4a0092192c6250d3a18e4192800304120e0401284af0d1b1a1c1e08cfa87031a743128325070218e4104876302420814001867b19960b945fa8689039e235c45386511e4e146428d8e9b0d1a0f8476548d7986a014a1c0cdeb004a12bc67443258c72189434e832500720e0446b84af17ae1a1c2328ffe91af1a7431283250c7200e41c0820b0ec600cc4f880050cf6332c0128c9b05ca127434480cf039e229c3288f2716060f846e448a7914e0314462c5c102c9229e1f783ed186627921c0cdeb004a12bc48e43258c4a0c94257800907022f6c67d43258c4a332c4538259183e0094067c2590d3a0b944f581ed0d160c940678ab8914f19ec3128ccb0d3a0094172800917ea1a2c34484ab039e0d9c447890b1e4e0d04581488f8ac22b7c062843707de0fa461a864f1b5d19ee312869d1a3a36e2312c69d096231a22d1c5f918d9135e1b08c2a868b2374581814700320d1224dc6a30ca111863518ff287fb39fc1998c2a87a70004312816486ef1f743ed8c0d0f0d0c8e1e987f0862b17e42c541eb800202440f584b105d60b4c5ed8dc117ea1a4475d80b905d612c400f894d0406110467088911a0907ae0f5809100021a741718bdb1b02229a181c007004a0d843008ab483d70244181800103d6153c257802505d23604348861683d7024418184af0956000418a81eb000a009430082e9061607441b0853e862b13dc10480251182180471c41eb81220c0c257800103d61a4401282e91b0107ae0f58091060612ac03d84af0002009430082e900122a5434484f5066614ec1578f1302be00441bb832306290dde4628444864702cc52c832317a60ff2181c1eb0122000423583770606153c230802486ef0004048846b000602ec4588025088e17fc1c2837714122f62235c2e91a550c0e000830309ee) (ReplayFast.packedGroup 6 0x170215ecd9518550ace2328467193217040b28c2a8403002c0df8b830076193432783e1064a0b4c64e8e2f175a30aa0dfc00b019e0acc0df81c18d32154c2f5814b146106fe159803b0016033c176887b07d20fb42e08d6b038221d412e8043057a1d4c6f2812b024206fc1008023003e0c0a0e0c2ed07da0acc01d800b019e07042ff86831b5a2d5c0028c9a8d07085421ec049076318e46f28d9483830bb41f4844910f60acc7f1803b0016033c25784b10382155c12a86511b5a19fc002802506c2057c29f42ed85663f8c01d800b019e108c326864f064a1d8c2cc814b0c020ec4224802509623764345414b864a1a1c34484b105da075c0a588da876310f440a42b385660ec443d899705660ec41f680cf10f600ec005868304aa37d2082c10505f51a0e12f85e79e2610e60248bac8763002c235803b0c9a179a159c03b056621ec4cb83e9087235ac1f6800b019e0ec42ab82550ca236b4341820b16310ec612f821505461d3c45442b3896212bc005864d0566180445442b3943e009207fc2031cc20a8c0d682828077002c01d80ff09d6153c5b983410c720f846e480390012049c6f88e2f0a7903fe01d800b098e2e0c1d883e107ca2d6c07f843f095e38bc15986530ec62312159c2b306061a443248c2b0c6e38b207fc03b1706002c26383b107c23aec71e8dfb1c5e03fa1d8c6550cae1a4446240ff80163aec5c183e1193a22a430082e900123cf43248a948077002c263803b01fe13ac2a785b90a2e194c6b5869107de171c1cb8ea681ff00ec00584c7183e033c1d880ff0aae2ff4329840b0d22166440a843d08920fbc01e87ef1016201c3c580810fb110f646487730d7e1fbc405878b19e61f6217ac333152903fe00584c701fe0ec401d8c1f019e1c2c32b887b07d2166421e84490fde205406788c90ede1dcc3ac86bf0016131c4bf80cf0bfe307c31f82f50ed6208c3b8801f0d1e03b464d8447000e13d419982dc90470c0c0128cfb0012180469584f506662592385c00b098e03fc1d8803b183e033c205882307de376401e868b0d221c2c4008851106e1fac040879c8e171c2c3f748238076002c26380cf0762307c2248467038316640e047718b9a3a422ffc5ff203d196e27a8360898f1a6456c40ff819e002c1d884af09620acc01d8c1f01fe21ec1f48599089207060e0843d90da10f43ff41c1902a1fbc46487730d7e1e9c66a87d881ff002c1d884af09620acc18184870076307c32d8e6f0ed62aa4454800901fe1a447c540ff801613d430081c10816033c26386491b02075c2a0833301fd131e27a83fd01ff11142248d6b034e1fbc2cc8823102a232440587710e6e132426380ff020a2afa32dc65b1239241631f87be904710f44364753841a002436cc4f50c7100ee0058ebb007613ac2a78b730c723c4c2dc86530846082c5818d6b1e9619fc6d889050962057c012403b8076002c25784b105663aec36c8f130ed6365236cc00b11520ba46c0865b8d2237d2159c55717fa194c33f802502be34b40a5c53f09ea208a01dc00b007600fe2f588ca80770ec4007803f0566002c60f865b00163aec0678f4b0ea61a4401d86910b8200540a586d91b2a386236cc46b0d1e17fc36c80248ea7002c23585e7864a3e62159c00b08d6307c06785570ca61a4434c8d9902ba00ec00482b309ea07c42348b608077001410580bb0bce01e445883e300750ace00484f505660bac36cc0b9116d00fe0058bfd007e196e789861f8ed62eb21d8c42310ea00fe43d8df4801700fc3488815001612ac20b897d18e10c2e1968dfc860f108c1aa400b9bee380c0058c9f007e1a4410188750c7213bc7518c6100f2253a14ac4af0bf60e147bd844709f2387a041c113019a3592005c0cf0fde1f640058941017a108c32b825d007e033c34c869110ea285c7358813101e0a546b8400b92823f644a080bd007e1a64348869b019e0c1c3f5886310da2004428879d106e0b1c083824308223bd403389430dea1bc44ce86d90e12216c04183b100161ee449889de860f033c3f7861f1c0600fc34d8699001e033c3e184bb060e13b41858c1306ce196a185c4ed13e212ec71d83670ea60022183c43d06162a3c7aa85cf0fb20a34183461f807e1a6c34c800f12821a44067861f135a277c6fa49e5800a001c1068a9a93bf1a3c05e825513be007c7d48d99153a059a4efc68f017a277460983c1088e1aa467d49dd804a323c80149ad9bea24c605e82551262007c0768d991e8e3e040b349319c760bb44988cb6928300fc348894112fa20524cbc8751be9264602183ec92fb380c43ac4231922013c12b8f790846095c43a81650cad250606787ef007e1a4440a803f0d36202c3ec803f0d3612ac0678691090e2504007878b19e6090c38486f11dea18fc76487c30f8925063f789410fd621443ce8837082238824a0c80b0fb21e2c67987090de23bd448cc63b105d187e21e830b0fb20a346b8457b801e1f0a21ec79b109e20d43f48391a02633ca185c7970f6620c43f2901319a900fe01f830b1f122c7430f830a807f0c2c0678763072200fc3458687017a17f432882ed01da111c220857b08d20f844498df4807f0c2c25784b119ce1274067803f0d1a12c408a876307220af4007830b0d0a0bb44a081d3039a13b431c87770b0a162c48c8bcf087a)) (q (ReplayFast.packedGroup 6 0x280a516ceb90035287e5778b6294332dec2338b5c9407105c5014a17882e2c1432a868d0aba155c12a8a13805e27ec501cba711c127ee20b89df13ef008407989eb928a36324efcd4700ea0fac0028479068d26b62af86a1160900be1f68dad005e00144cec8e11dc6101a4c8c0670822306a2cec4231321166e2cd859c8b6319ac2d88a3488a3107c24d410388a2040a413ca63108a21442258826932f337c405497d8d4625a63348667055228d24b2c49113e5250e2ab8652928339fc1c54937873e11fa498c637067112e625c800b097d24761d1847e83db057c0f6818291a7238c6da801a9193199c1ce84e891530c1c008889180a2095c2118d6701391d4e35088e882d709040a9816b13891b9e15886a50cd111d635186690cce11d45e546e5905220e44ba8c790cae2dcc06246818fda1f541f98289058e1a0235cc203044e321c02889688bcf13041f98847158e113c38d448d88961c6a0adc8470bce024200ec15b0dca1b9c35c801d091a0d441fa44ab89d6153c6f884aa8d031f54719879f0de21c2453c467f89da16a41e7867f078a14bc3058c971d8119fe27685830b0a0ccc64b8e4f0aa214746df87288c5f049c31b8df10a7617e42b98b5b0049127633f868101ed1186005858b02562abc69a8023003e360a204c403080e12cc25a8037001200942fe8a88870313b45e7851d028a04f45d88d3a864b119c23887df09161f8215fcfa51b39033e6d4840880171184067849d0d36002c0008325057e0e02230c00b0002033c34d849d057e00fc0f58d5b08c22fd45ea862f11221d4a317c00b019e00040f5849d08c218ba448c2b3088d1dde0a285188c0315445dc42bf8c021a1a0e0c4eb1b7d033e00581c1000207ac45480cf1b8213cc15f8dbf1c8117fe31e8776838f0a3466a81c70cb9033e0e0800b000200fc2ff80cf004a002c00088a91192153c15984eb038210fc223889117e602b4819801a8bff002c0f58001064a1a742ff47eb8aae26ba01cc7eb058e00e245bc077116e03dc0688440919322a40058616918b39ec77448a9801600040e086910d1622a407687530a9e13ac59b8fc1088212445e448a9801600040e08691126e033c012486d8d920fe2411c6df1c851536275854d0a711f6e6aa884a824b04940b1474b89ee1d7a385c0c31a1d174e0f285950c2512c62c785d3031626cc3a588d488bf041c3c541d789ee05746f840cf8382002c00081eb1a5618040e988cb14121a1c22f80cf09e61c2c708858b0a9e19247b583970b961014220801519ed033e0e0845f0016000400f860103d634ac0eb84b10d0e282401180cf080a192446d84eb0c2d117e00580010c02070469581d7003e07ac25880230c0234ac0eb84ab08bd1ea62758d248e731f8416387f68963001427a8541095f0ccc67d44ab89d62f720e0c8a90956002c57987a90c7a070400580011126208c61286910d3a362427985fd169212ac243886d106e20043f587b9058e09040f38039095e0d3c1fa87250dee1afc118823315d60bf40a7805d0fa603e429d82570c922e6a257c82300160004612869109e617f425884af15c230ac6fa83d313e21ce476347a9801600040e08823184a1a743f88d89104a224c3d481e716921f6c3488827051a13cc2fe84af09561d740c3858b1bae0e1c1b08ae0912713cc2ab85a29047002c00084f30bfa12bc25581d703a62e24683858a838312bc00581c10be600046c486990aa6073431647778fb63b0c413477195821fe20e0c1c10ea7388c00588048383002c000860103d612c425784ab0a9e13ac57088db038238bc6c083fd0a2e16e434886391d362fcc76541bf837e1f82385c01f0046370427988da877b0ef422346a9806600221dec3bd0666326a347c4eb0c7119967ad8bcb1abd196e0a28b1288d713b42dc437596fe1102185c1f314dd07d60fa813f03090c0e007817e85db13c409d851885bb246c00d866d037214620ccc209004a0664460827c85a71aa461e8fad15510af65e3866a856713ac73f8a130a2e3a6c44942958a1e0592106c65b0a7d08063f78be10f4d06fe51387f6834b13ac0a5c341193e3ff201dc46707dd00e642888370f721fac3ce81e71dea249c5c2400b801600e425588e11b1a0d7c1ae8cb10d2200ec06784f3114a370462e82f111b6153c6fa40cf9a960e2c64d801719ed00ee00584ab1b1a0d741af8ebb00760dd201cc00b019e00e427985f50076069425784b1029600947178f3f15c20da42c241a58bea13cc6e085ff057e0d845c485390cca075c16e414b807200ec00588a50bea13cc25784b10eee0c0c1f78ea700662d6201dc00b114a293c5a4820b052a00244548f828073002c067803b029613ac2a78639034a06fc1a081c10bfe326c71784d7007214f400f88d3199d070625784b109ad06fe2dc851b1ad6084c09083ef006608320d2c00b09d618e42a78ebb1f623c4c1058009068216e428d8517160635ac0b8830707de302474d80528297002c06781a5038206940df803b00160b4c0a5830b1bfa001400384f50c722f0c12a820c829700ec0df82d3034a2e0c00580cf095e12c471782b31e0619340128601029506960058201182206fc5c1803b00160b4c15e846b1bfa13d40f881a4857b00ec0df82d300163aec5c184af096238bc1598c9d05790b4e3258165178a) (ReplayFast.packedGroup 6 0x20a40078d0d129e16ec5a587ec8e97121c4a9854d1fe22a7c25b855304aa1bb402d88ed0e961f9a4a7c4b7040618e427a894f00111d2e3c086bf0ef61bc416884490486041c30282fb1f1e0a1c1018a4314d618e45938d94836711242a6898303662054405800b168d17fe3bd86f10c0906ce22485ff0366154c1f583e90422012400484f513f108461028de48367154c476854d0bfe08440d9880b102e274420b84230e961e243d287f3048a019c24783b1154e1f5c3bd86f115cd0ec610183b08e97105c21188070b4f25543bd86f10c0a1e2a0d9c5ff082e154c224805b0366001c27a8985065a0fbc10d8638836711240d984f7029200641a385a683672b8c65d811d036606ec51c8984842317fc20b805b0aa6084432689ab0446085c0dc875f0e9632ec0038ae2935717fc02d82110c9a1dac5d68553089217fc108864d00b61dac4d582190c7102063cf80810fd926ae1148dbd040a0fbc5a089848423153402d855311da194c10f8211138e26ac6238509000e27e61968984935726ac00c8fdd0775271e2ff844907dd26ae3158399077632640e581fa8bff11242ff89838d42361a46fc73111f632e2435ccb9101114d638f877b0a691ea6157858a8d5b0a0c13e80ed180d17fe02d86168b772cac4f18eb48b6b2a2c415454d8aa61ab4328841f00b616ec30b44af8cea19cc2298495100d114e16887f480b712ec02d40f980a20faa02dc9ab095e0d744d584af065a27bc4fc84eb0aa6145c30d87a902c6007c2db897b0d421a641a788df0d5a23b407c8b4d04ae08741108a9f022a114c02d85ff1029114e579847d102e036404f84531baa20da257c4eb0aa61534435898281f327e435685531356237c213864d15e61a64350800509d623b44f78517130600442db85b50c36012c69087a902c6007c54f807b012a03e42578827158e202c264873111f62a9c71f48df93f21ab434c89ab09d6154c46f88ed0e220d0400d8517150a014473788170c36102c20b864d08460fbc5638ae1089212441a786b9138e2a9a4fcc9ab09d6154c4d7865313060cb44bd89df842618e24e3c77b0efe1c7c39b83f5135b1e3c41689c70fe5114e404849507ea1c7438f86fb0ef610c44a9880108a61fc24c1c4eb130615322f3c8711006214c41c85e70f3d26ae2758f48924f0a3432e48b38d5a4042441c4a308361012435ca250c362ee23adc55f11fd1ba650189450042351a2b2cbbf19da09fa15ec471057914d63b6872b0f7e2a9c33b8673089e10c4217809f0c7a18ec3f887f9164214d41438c850cba0d0c2c685650a2e13b478d4535954e080c33b82c504fd12b64a982d111061dea0cac3eb07da0e7c1a38005065a2b140bdc07500e703cc201406f9bea00ce20b8a170d221a94351806f0cae39c447f823900e605ec0ca847908ce198c019863709ea13dc64c83ed1d623acc470835f097a29ac40b84190da500ce20b8639095a0cc425e80f3080e0d741a383ed006636b2256c4171b1a23841ae8037068e36b220cc70511f61c243788aa716122a920cac17b00de39c450b8691082e195c3518073001e23fc35289ad18f228345c18a19032a075c196835f068e005c00c805319a200cc25e801f03fe05fc29a8638866b305c3bd86f117e208c416b87d683af101c20180f313bd06560b88195068e32643ad4195802e00640298003029905ee0378e71142e1a4420b86a300e6003c47f86a5135a065427583430682075c506817b11c2101c1e18335028204dc7554335868213ac24085191622246c2df8a19008e1a3c25e80091b26007c0ff41d7946e197c813417b9d62351c09b81d702ba007c24086091b6101ce20b806f0cae08e447f8e71142e1a8c3528691135a05ec0ca8341140601cc50681e993ee351a039cbaf00ba28dc331865f02820bb428c8481001218dc03981e90e9e12b20f4c1e91006214c3cf87d50fda041c36189271a0107a67508b1f0ef61bc4552419580de285c63c8a370cbe34f20bdc06f1ce2105c47f8417142501be50b89ad0aba155c0bd84190a861a94348806f146e31e45068a03009a010c02e801b07420cf400481e9032a205a0f4ca4f146619b20cac6e91d421bcc37887450ef6219c2438d8d069e148c787867480df1a4435186a5082e0654203840300ba01bc038848703d222cc40b43258f921fdc168871683d3005444281e902ca21ea0f4c015110a2aec25e83bf165e07a20cac0190d22150c35186a5082e0d3c64b8b950b3a31e443d865f064a06544358816832b065419a8e9290d73a844e986730cea0b443fb848b0fe90c9600c8b9518f2197c64b834f0d22150c3528de903d23a84435800706c60f0c470805d064a1f5c3fe89ab0ff50c96192877b0de21d0c2918f0f0e2e1f32192c67313da0c92435c9f9001107a64f28195001105ee2ab8a170c96150c35186a50d2226b420b89fb18f200bc43d8a370cc6197c33d8eb90c6e05ec4708407090e2a8c1a78c970b06205c7508a3a82f727ec63c8a370aae105c0178a170c96198c75c8637027e003c7c0867b10f62a142a186a30d4a1a444d6805d132a007c07981671b1a05ec1a781e910d61e7c3cb87870f3226ae4f189aa90d721ac7508a3b064a22043bd87430a4620fc245884a94772a9c4e9c77b0e8631f2435c86f100621944358b2b13a527ee2ab855d13f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c207880b0bda20a4423848d0f3d17b62f6881b104a269c2ea876a8bdb110c32087948bcf1e5c2f388648247253c285811f03d6064c66386a10d221a9410182a704aa048c7748017002a17b431c45e790622084221884a8247080c15381bb1992052464682830d5a237c003812301da005c51f82f30b16008c1c4450b8a16064c66385bf0b520a9c08f894f008240241e5800709e228bc09e864b11b9142e1018193198e303c2858638823f064c663894f054e047c48d85bd00a21ae4607864d0a2a0fc208fc5e70326331c462811f129e331c35080f90b8a060e1d083e881f303e4442411f929e1a8435287010082080c153864d0c92089435c800f023e33242d781a303a2060a462c94f0bce064c66386910d4a1a8c10182a7191a0a0c07688c5044e1ae462b8397074210fc63c8a9f05e5231610182830c9a19ee1f483eb074221ca2f3c193198e253c10182a7003200540d885bf0d72237c326887b193218e20c9c94f0d221a8c0208203054e197c4c28c31118a28dc33d8197035a064c11285e70012192c28f863916d613d47288816918b231408f81ad0012260c4aa84ef0c71260e00480550036089c616839f0c96406a4a7c2a70cd6260c4a7800b130b119c0484983854e19a433583a311ae080c0018955147a006c5dd803119e1255600a80d51859253e15386690cd60e8c46b8203186206c451b801b118a035408f8c2c8083080c153825718ea089411381eb0096010446f81ad0036253c33483a30cd5253e10182a704ae089c0258c7503d6010446f8225023e06b43528691129e007c0d18885001213e400d8cc7073e0084350837d0b06182c4aa86490a2e3a2a4aacbfd16e633224a7c203017e1d3c17989d691bf080c15388de92671a4440b49198896201246fcd7f1919235e10182a70cd219ac479891b0b7e032c73d813d07950b9634882510dce0ac466188d705ca1aac2b048d785621b9c12886911b1e0b9e48d85111e990b9617283210d16034455c42e585ce0b946198327036e07f2467c69d1bd633ac63548b7856e19a242ecc951019209e2d484ed16bd15462a884eb0a7906ae0d5817e8faf221433645b192fa227c2d8476b98421254578421d8a3e194c10e8668886f0fa421b83388e971d2c32a403d84aa00f23a5c6570abe1aca376ca0307d918b61e18c708c2f0fb41cf8a0c87f70fec41b4401880203cc615460599861b9c51f891c80e708144ca8da900e5027620b82571122013c2298099013a1a945f445ff89d62b842f7cd430a7917b631b8c851cc221cc141874f0aee36aa2f3c39f045639ec1f3847e835f124406b84f9035d169e24880d709f214740d7c39f065e06bc00d454d86820fbc248851c8a6b28341f68343090512164f884bb1e2600241a083811679115e14a8fe288a7108c44888751b66324421dc39f09050f5620f8b9283f7367c31683d5003207ea214c015090508de4c88794836733cc405403d80b61bb401e861682b73ecc3fe403d8a9a202c65f800f0aa600f40fa8b4d082e1bb4263854d00b623b40d98ac71bda10a46b58919090e123c401879f02b61d2a0d9cb4d082e32fc2a9840b0dda131c0d9854d00b623b421d83fb046e18ec42e43fb87f61e7211bc55311da15340d984c70dda2d342058cbf082e10ec007803d03ea016c11b877b0e3e0ec631d83f700ce1e5211bc20f154e24ec11b84531ad60ec211bccb9046d10ee41c87f3135a24cc4a942ef858a275a01ec553041e23b42a681b3169a131c3768cbf082e00f420585e710162b1c205880905de1fcc46f89ac85df2b1c2d3823790021e2429a89b482731fdc3c98ef50fc100f65a68417197e154c20586ed098e153402d88ed007a04e42e6823709ea18e41018bc30b760d3c17786750ef61bc438f8eff08761fdc30287928877123c1fa43fb88ae2002177c5bb10a6200c43888390f3e235c3f642378ed608da09cc76b027208de10880088273105c00384f5152a14ec196835b1cde04e425c8639040639da09cc01f02c500f602d876b169a105c2a9803d01030bd45d58e7f090900f602d8b8306d61dac5a68417197e154c37684c70a9a23b42e685ed0bde178c09c82ef010200f41f7843b086e22dc01241399706080c09c83e30761020620b840b046e214c4018081107108de20b8d450ef21e043a686bf1dca205446788490ff21e543d8824b0fc506ce02d85530366095447f86ed046e105c30b423783660954376855311fe016c11b84230c2d0ec61018639175a3d645c18c9c846f154c476854d03663fc412a86ed101608dc1fd83b103d6209a1d8c255089219ec0078d0d129e1f5c2ff8801089e1fd445883b08faf11243ce844f0fae1e424a7c449106e113c41587d79cd234da2ffc44908ae113c310815b82b6211c6b683ee88af21c46f685ff12a50fee2a681b31016154c47f840b144a09543768ff100b623b400783fb08ae21c441c879f0e970e443f644578fce115c3ee86218bfe255222bceff12aa26fc77a43fb8f12200c3f987d7091e019c4b1877b0de21c7c1fd8d14846f154c476854d03663fc412a86ed144a202c47f840b090e2ab43a588010f12200c3f9845700ce1fc40078d0d129e16ec553877b0de21c7c11b83fb87f6053c1a786210a7d1d2e556855311da15340d98ff104aa1bb4405874b10e220e43cf84570486) (ReplayFast.packedGroup 6 0x13b42d488f30cce035c00d81b90b4e2de2414c4ed204216a444e847d0cd916be2d78667118e0e7c41344a7894e009237fc265086a1b4636886fe904b001c27b8ae2903713b428b851920421ca440cc4cf07821612316c1a5160517b66f8853d15c638bc52344a98d46199a181c20305050b7e45d89c4833f097418141918e921bdc45541358406064445281348323080c011819d0e9e09f40ed8baf033e08ac1138a4f0c720b7c0a4817d09f2105c00c819103d60e2216fc0230406293c31c8407029205f427c89ff00320e240c8419f84061d3c0188a9b149904d61018135044a089c664827d050603b416f8024826b07e410185ed1992067c115863909f20024758803104fe12a40128cab026912a601084a905e517b613e82830db603b45d78025095312cc675864d08090b7e01880c7201202fc20b84a91a9107e61018a7f05360944664822704fa07e414182df004a00c40639009175e02fc20b84070bda18b23f1c6870d12288474343f987ea0fe42448a8a843f321410f83eb073e0fb2389c04d01ae0faa04cc42304ae013c04c470186be0cc46c646db850609f407682f28db328fc334447d900a07ac23e80351d051ae614f86a514b91ab623480008cf3107c2aa866587d62cf475445e39b32007c4ee45c989ea0d742d1c403094210062038401080515566a08d968763146428b814512410da6028847307d501ce275868f13e201ca0bec1bb029101ce039817c863b13cc1cb8d310b45042e18e810b1c8d07e6170827c82e714e40b9854083b314e479681d883eb14ec6f8860882fb081471a413581ea2852085c31d021504be352890a8217042c0fa83a107463d644f7824d06d2057409a84f7025e05f42e085751a5905f62aa81f902f90da6004810b0db10ce631d83b1206e1f8a0fac24d157a238c516410b849a081410385570012042c18e81f506820e842e488d3009e086c1b441f5863a155c085824d13de17040fc81f507460fbc027821b13b507d618e8557021627bc2e085c9049a234c00d804f001e07d218ec557049a3062085c10b043608140288885009e0124126800906d20c7419c45a38ae614e21b4c3a10673006c0078966863b13cc2d18019072e316419c8537001e0602085c4f30aae168c0858d59049a353c5c78ba10b96178c62c410b8aae09346a784f30b52221456585af146e25bc1168e730d72081c0048c3907de0cb41b4853d0bee05bc647810b01b203b418e40ad815a11122f6c91f070a12a421f80cb0bee13cc538872f1f3e22144c045e78fca1fec77a87968adf18fc3e2450b8f2a152c3c144d39092152c3d7448d9d4e374422240dd98461dfc39b84950ef21bec084874d0dbe174416b826701ba10ac2b740dd81ba16542b6447f823a058a23bcc1d11de308222cc80300161fd2221cb2d0b15104e21f8b5b09a63a32206cd6b19110f7e238866a8797157480643ab804a1294674435785ca242a155c969123611dc155866a85df1a6c32842a7873e2f220d6c41b0935064e321883c824720bc3fc8e270fc5029e71d8689078e1a2a02ac251120101061ef886e806b0a9c101894f00aa000c0028035008201241138c2d0c9a0064022c34707d9010601a8123058a253c5b580450a42024402a86a10d221a94351804104060a9c1d590090e9e18e405382f3004229ac6558dba814f14842f68356806b024401a894f0d461a440228521158e0a9c1018def0d421a944a8881713c2219c409877b0e862bf201ac2a7040606b404880550006253c351863912a2029c01a8031044e19346e640a784060a9c14183cb002a1032022c091129e1a8434886a50d46010410182a70c7201140d684eb12a21fec3cb88651042212c41f8ea1020e104c225848b09921ccc39886fb11f610c433c809f05dd0116053820300aa18e40488003129e1a8c02082a703260eac8048045050610341e584f31171103600c81b108fe331a1d5c09100aa000c4a786a304060a9c6168019002a11fc332419382460154048894f0d221a943518203054e274420b803305e233241798283004600d465040a7812201544a786a10d221a94351804104060a9c05388350fe620e44188193024620bc1628357009227c411384f304aa20cc3ba87aa86af20e4415882d158e103c40c844b135a098665687308327098402a40a7929e015435280a7035a064c3fd826189d627c20d6c055129e080c153804913a2089c0a2864d146e0faa0c9c041129e1a8c3488055014e00140e085e6814f253c351869101222b1c02a86a10d4a010410182a716d6048c16280a710a6211c3cf841103261234414419388220124113864d07d6112438d409180aa0014001894f0d2202444c288b1193a3d645368b10824701540018203054e248c0188c2f1859029e563802704c2048c20780a710761e4c5288c1c814f029c3c884431035048e0028003040601244e88227185a09543268019037606b407f83eb0d5a027c05a844905e6008c1c48587109a048c0c9811f0f35064e66d87790f021bec35f819308621eb20c9c7751b161e52091c799023f104438d40a7983a1dec3bc877f0e3e1bec39b83f507ee269c22c844b16a61034218842f0756029c19586db0e260d5a02ac94f0d42010410182a70326331c08f850b0246089c02a9009147e0a0c2bb863887b712dc1ed45ed8bce)) (q (ReplayFast.packedGroup 6 0x12f41df858287030cfc1098177006a231c34886490cfe25442018407040e317a19fc2130a9e16a40bb841706e62544348833f18f200bc542803507010cfe2a784ed0682280c01b8009025601d42c48585003e340a109c5a90d2a06b4240833f079e105c32b895104260484354889916f6206a1e7c4ed0b52145c24083cf1c9e00d435e433f89da16a428b848106820cfc19788288d9724a480787be8d431574738857a8d2b00cc0674645840e36a4281464186de35e231ac177083e2e7432a462b882e075a0bbc177019e1a844a5460d884a25720ebc403080e075c0798d4707d905de0bb8f268c0316ec3ee882d0f1e1f143f98a1f12a517ce3f6879f1c42200a2f7c2d7115917463fa82cb0fbd16ce20f80ce8b5f1f143e48ac90f7e38843c244d98d1203d434343bb804a12e42f988ca873703d43444311974620f20bbc6a10ab216cc1dd86530cce19a406b81b50622006c1cf839b143605dc31542a7854e199a1ddc5b30d42156431a86510cce136439683ba8b4f1a74662459389c6005c0688d128a2321bc3f48843106a12545b645038bde14e2253c2cb13522bbc5c2447589121c6a22fc66b123a19a21ffc2b90db1033e4028641019e2032191c7c51592123c00587d485fb019c12289b513722b9a10ec5af0b4d033e0678e8482f726f44e240dd89d609540a18601030a06dc1ff40cf9c8e087401a80dd019e153c2ae817b0002004412b89cb083a1a94351869106460bf45a7845f126e0e0222fc04b16890bf627685a90b7618341438bcb1e0a0bf41be837798ba254217ec5830b1217340c38b1f0ef21b7c13187d8819f037409783771cb2003c10e860d019e0bf427584a707fe17fc207c35d1b7d0ffe0a18be685fb037472c812f019e194c348800f006a0f3c3e18322819f09540bd80dd06ee033c00085ff06ba0702067c0dd02f606b401a83cf019e1a4412a880b0b7608743068809102e122c60b83ff0f01033e12a80dd02f600d410e860d1ff2231c20784eb0646033c243821d0c1a00d412a865113c206b422f840b047211d4407821d1de60bf43f74475843a20143d187a50f661e0c3da87ad0b9e041c22584c90e6a1ccc3a186fb0e9a0424469440f93be05ec1bb88c704aa00d446e851b065a17fc10e860d13c23d04379874515f9033e4638035019e28221bbc00709e240920bdc17b09e2081409e8a2f0c96235c15c891b11d214720bdc03502f608e43258251118e103c1bb445f8fb622ec72643778aba2ba477987a70a8608741bb82fd83ce054c45586f30de21d14384888b02b60bf2207c54f0aba05ec32588c704a2150c01a821d0c1a1a5470a4377843a201432087fd1616085e3d28191187d05ee2a7855d0a8605ec27685030dce00d410b82e79f8a1d2210bc80f1dee08720bdc0dd0a9e157401a821d0c1a18e4103800906ee085c3488649102e16ec173867f02f6101a173c21d0c1a0b9a10bc207042e103c10c8d9b0cd5103e116840f0572246c33342178a22085c334440f845a2f2c248833f0a390dde15886a5127e1b9c6cd851104590c8e10e860d0b76205c173cf451fa10a6663d842e8487132422f87ee81bb037412b824305621a9409782e70cd1090e3658671006a16ec23a821d0c1a090c61d877b0de23b5c23a86cb0ce2087430680350b7630ec3bd86f101ba095c7a081431ac20d54709808f1b7a08b43308ed48487037412b86cb0ce211d401a84eb0a9e129c4ad8c8315e61d4c2ff834f0486121c56388a119a60702121caa702731dec38f83f5100d03763658243043a00d423a840f01ba04e424786710b7624ec3bd871f06ee0c8c710878a827319c42dd860d0fee04e43f087030de20d3c3bd8c3b13da173457040dd848611d420786cb0ce200d410e860d0d4a25e44638ac701ba2cc43c987e105ae23c44da40dd8ce22b1c17b840f043a18344028ed90ef61de438f86fb166a0ddc545844b136a3b344cd80dc84871b2c3388475006a0874402863d0c8a20b43ee824305ee1a944bc88c7170e2b1c419844b136217443bc86df0df61d34084842f0b2a164c1b78298848700d43ee86cb05ae087423a882d0f1e103c338860d100a1fcc121800118762b1c415877f08961cdc4d64243806a1f7416b84eb0a9e090c41985a9090202dc28b886da04239fc26742438486041c2e88c0113821e040a786bf1b160bf43d581dd04aa23f2365c9330d951d4e27581430c02246c3308f4c8d971b2c2a788f508ea3372381c79302721bd4033886c8d9711d401a821d0c1a24cc463881710ce1aec1ab80a719ca282407a84b888eb1a8c23a87770572246a35dc55d135d033e34581db014e33f430384eb097627c4067421d90263a2c10e8e4685b3019c54c8990843b3a142d986a10ab21d4c10e42998d760b6436587030532099405188de8b2b16540c4856c91bf1adc3658adb0d9a1c0c0c5829904c5234e2c98523086210bc4cd80a3014a0eb41b888d291af19a4335891b0a2239ea34ac695056e0ae448d88d68d2b1a543bb48d7946a30a2469c56d0b2a066a463c8d70b5231bc47988e901ae0e023bbc6690cd616fc51a44a78b7e1dda252c4a5094d23162758b030bfe0d141ad8e2e9173053c2f648678d22219634586891f5221361e384b8908f1a94540483989da168457643218aba003c70941fd86420c9c0e681fc8b4f) (ReplayFast.packedGroup 6 0x3441d588151e861db43f789270fb10eae128869d03f90e5e5478789048a1e921bac7e10fee1e4c710882c867320dc41887dd0f562ef43f943179016201c3c5871b0fdd0c5634d82d305d60ba41d542f584021f62169c69b0d161a242fe84a4855f138432684e4816302c4085c20312a102c604a8bcf0b5616840678051102e02c412888e3171e08b445489e10a2a0fbc54284730816105c5638edb0ef61c7c3a18ecf0f4e37fc4e240b1819e02545e785a90b42205c2dd810b0d661aec0588417160a143c54241a190c21f9441f87b30f2e1fec42581e7094d042e40b805108e6042c5e887ef101e16ec7a1877b0cea1754288410b84aa0c842128a7c81d31ebc24587ac81633d1461d40958b5a002c169805702c2025405881a0812b058402b82d3001616b45e784ed062a153c05889f1055e0bd4085825112162dcc6418009070e3d44209842700222a5c25f80e901aa025217ac5ad05a60584058854f062a002c2d485a100ae1acc10c86f8816313b405882f4862b13b41bb83871ea20d7479a8f3f06290bd631c84bb18b50abe1c285f7088637c20b0c5a91c0902c61c383410819015e2d68e53179e13b402b8003000a02c42208ed30cf2126424f80010a9e135a02bc5ad1ca613b402b8009195e0e1c68486790002153c157831480af058402b820512a105862d68e530b5613b443983d50002153c317863880af16b47298bcf088a110476989350ae6121c24c802502c20004210805707a9058600381610955015e5e780cd0b5a394c76982d3001616ac2d485a100ae3f8c20f83d71c5e13a457086b1102e1f0476d85bb0ef618fc3788e8885a707ac5e780b30b5a35ac2228387057322644a8409987e6130424480991bcd0ab623d891a81cb013423483ea8133002c421407b809e095c21180111122275404c80e5055a027403d8bff040e0d0c5e689610451027604e89ca855b026412b842313aa03942ce8db300f50a565c18a83188e160a123c00b0d36210c227884e844b0ae4548421991ea35842a784eb0846256c4628af50bd908362118654813b095c20e8c91013a136c4ea41ff842600ea0fbc1f70e023a3c1ae840083e703d446d4049809207ca0faccff10a107ce01d8e0483db238440340498002195c14a83e91ad60fb401d800b0caa07b42ac86b30a861cec02482ad028a3e8c1128949040a02f40048487086e3b641a7877b0e8620444d28ae883db000422b813e83b3013c5ef4185909605ce599885282df105c3ad413f807637e2020c0cf0076002c2ab818103b2102c20b841f001e086401e89af04aa34342e086b303da05bc0c280410536205c40a863b109220bc6ed83388083010410389fc8083073c09f8d6b0016002402081f307de0cb421f8f3102e507ce6b5805107ca006c43f83d9188505be00581f3062e35ac0e781f502de08944e8822d18ba010424641cf8c6e27f45d641cb83fe008c0e7820d0395086601d8df484171efc16887d483b300ec63f8df48303108c12e8bfc8083002c1bd8040825308143224091864e0c7c0738c32810310145e9809680a71a04401403b8076033a020c04105ea2eac4a0404786ba2a52020c3c10c123eec00f8bad07f900ee0bb800b08ce014c3b186a3041621ec63c803b08461924753836b012219b42c68041123616fc02880471e96121c54f8f310102205c75082470d3d01062338053041600ec75380910cda0e5c43d842302ee01045ab83750f4501060bb820b10f6108c00780530ec6192423380910cda00ec75383970b8a06ec32681b7030a25fc2c6836b0d4a002c7ac8c81152607642dd80411ba629944084091841621ec211800f08ce014c01d8ea70ec6193432480910d4a05dc005866105a6147c1e68f591eb608641bd8639001204a46f281811ca201021e6c4671d4e2d5c3d18a3306eb2f5c7ce42d381a606e411182ba8417024402987630d4a119c0bb800b188237245bd8a0d013e108c324864d001e0b4c1a1820b079a2f2c06487c1057606e40da818506e90f3600584671b92082c1a0800f013e310433685091236145431c80b1045a00243e0812703020dd602087d91d420f32169c05308ce37240bb8b8316b610fc169846700a631045bd8b83087e1d8c3518a0d16b612e435284871b92108c324809f07ba05dc19885090cda0a1c00585bb08160dd42f9897486eb305c3bc86df04ca1f62105c46706820d0c2758ae305ba18e409380bb81620022048c05316d61d8a029c4d50d460244233817700161e7c20b8423041600ec1ba8b57153e2f5c25f8d230176014c62a87a3002a0a0464f81a28177119c00180ba8f47014c62a8fac8417119c048820a8f3f119c04883e904173724059820b1e4d1d4e7b987ca8e77002c40b420b8686246c6be41d9801213d4005803b03b20ccc24640bb801602ec10588b117ae2a7c25f8d2312991356005898503d6229c3358423113a1354447473584ba250a086c10d0d151ae63488ce314b60b8c1d186b88e5b0a0c3a781a28e0735ec51b85bf18e51b662ac8a308d7b175470045938a421efc3d087d516720b4460244e39cca2002087c10f01ce138a087c4e30b26043a1e7cb6315d61e0a1c0c84309161cea19fc69502ee13b42d482130a9e0cfc0008381043a1a4432486a3079e19fe2d484ed192e209c5d28582879f100c20380f31546))) (q (q (ReplayFast.packedGroup 6 0x3a3c3ec853b0b56043c0058811102628341f68449073e120c1a38e9b0a3205c43f788150b220a3449387730d7e0bd22d5c4e9148a0eac2e688170b461a44504848d09b224e4511441d8756291420e85ab0b46205a2d5c81504ae380a2d1c6910ca1167620b83d707da1434115450984061a3a1f8c25120190af620f86a30caa11c415e83df07e218d21d5ca4507550b96348810f00760b9412a86bb0c0a330c373868d01210eae27485090b9a205c24682c51412121c348810f0076155c2a783ab143a319c409880910161e9c40687ef0c861f044e583450f16041c6c5870d0c561cdc4cb8593997a20121d5c54f0aae14242e68817091a1a4426c8a09021e12e47938691021e00ec01a83ab00f6181405340978846020c02180968a9b212432187c887ff1f1c3c28991137222b2048ca37092202421d5c0230d22043c01a83ff13ea029c55c866b0cd20eac1288091836e0242296c41f17d5142627485058a9e37e20ecc257084622440ec44e99026203c2e7881089b70f5c28283ec89471a8c2d844a18836342c20384a31fa511be2a78adc87a713cc31c8c5d02520e1c1ae83d31261116622c874f088222bc2224459817222d220ac4ff1616157461f43cd845205145d483ed044e0d0462e422984520f3411644058912123c22c43fd91321a3a1e6c6370a9a317215bca37056e0f321ebc4f10a110f3623d8a37123605141e6822b0c6e31741a0851c879b28dc0a2847b12360f9c28e88f90a110d36343868905d22872177c67105dd0b4e0a0817e827704ec16986a31be90b4e0d6841b069a342c20384a305a6351c322435f99823364759434d869a106c5cb434d960a04ec0d6835f065a2e5437480170a5a0d321afc41b160a04ec0d6802f150a14b41ae834d99b21aa431c413b835a106c09d8b050caa16ac12a846f0ac20b4c1a2c52d081d0b4e20d8d0b080e128c022cd471fa601120d6c41b011a257412b80cf192236cc02784db09a211bc6e78b951b1904ee3518df8811b106c09d86a30caa033c351841b082a11c404684e90b3a31e209dc0051be9021e0878816800b204c20d810f06aa001448981ad0cae194411c82d309d6168c2e4835f0e760d1404384d11a821014038813b1f19021e0d6810f0836195c27585c90b460d7c11c891306aa2834043804d0086128c2aa813b827638743e085bb0fb218fc43888010f7210645754345800a106c1aa82d309d617241a288dd024218e2157c0d30501021e20d8405010e0aba169c1ad12260b4a002c41b06aa001435186b106990e760d88280869b153c169c10f05a618fc177c7bf0f9a261c2c942d3879a30520c7c7bf0f9a1e844c381530d7900162a7841b06aa004432a86e104720b4c49584051106101c6e684a1128a0d8c0128007073a00140468d69019d00162a7810f012e13a406a80bf000a11c46a082ef031e0d3404482c307ad0d362a7851d069a0f5e14082c507f90e761eb839d0032228a169c41b0caa021c2d9848705a516ce08786e108360d542a7805d0caa08e440b84d79aae1dec1eac6f1046a08cc1688e0b1e1d0bbe2dd83d51829043e3ad869b021e16cc30682ef019e38146c28c3719510c564198faf18990b4e5cc8402821f16cc3ad810f17d61aac702410f8eb616cc34d88f50a1e135c18a82d3011213b471d8e11021d135e34d85b30eb623d440787ef0eb616cc177855d0f4e1d6c2d982ef0a86143c408881309ae173c0f3873f8e7e3b823b0c80110c61ee416f8a288eb73c9c4728df709af205426b80ce894b05dc6fa43f1913a0fc404688c8821f1294087473b93260f5a10ec8c704391c6e11e82450f09157e1968b02892f157c3d34065892e01941fb44939f1a020216ac2d509251c2e1cf8c9880df05bc03746f9882e2802086c699021a0ee43f146a186ce008c2f883b71b3d1a064df89628c8b11bc50645978b2e2032001c64501d6000a322cedf01d602fa317cf671f19126e212849a8c13107c60546018d4618d22f9c41f122117160c0807a8b83107c11081450a2a35041f845bf8a320ec40a2813d011d16b654e8fe48b57107c5f58c7906d22ed42cec3990939166e2118cc08a23084c2f6450f8ab223aa284c4ef1fc913966588d8c89af1a6c31a44bf960e259463744b18846195a255c54b03ce267c061870b0d9a166c3b044a7979e0ec224fc0f31b4112761eb83b70942100a246c6910d110cd6365833488eb19c4300440980161022239c6711aad11a60bb886685cb05dc17244638a9612c2230cc5d1fbd10de02c8462816b17d44dd40af9c0e00ea004c0af0011016605a80088087010c0044037806e0022018c0310011009e0138008800b001402c40bf800a02fa001c003017d01d60018074884f1e6c3c4878315d61e1a210c80b09122022209c84510a2122441b43fd982a1eec1fe8b230ff61efc3d2823d18090ff64c383d58c7e164c3e643cd924a21c21e0c8310a921eaa190ca1d0805081e4d987ee80ef324c03b4161902a032640588090f161fbc058c44f0127104423a408982c216b45e78951040a0224067808f88e619e2044c951040602c42d68bcf09da081c12a87c302860c8453e86bb0aba1a840498089011e08b4183851b0192393c23085fd0bf61274012420792a208141038009040602c42d68bcf0b5216842c680cf00a20d041f784490922) (ReplayFast.packedGroup 6 0xb4e0db82d2863705744124267828631fc12a89ef07ca08a205cc0cf056e02e2111c0cf0d2e23dc33481a388f2240a034c36d0b2a266c21580688173246c06780510171036602680d880d31adc56d82670316063436680690d69051627d8588825b033c7ad8343019e0adc1f483ef00a20f5c1d8851d028a04f4111801b1fca19bc1d28adf0c5213741db83d8817302e428a83ee81eb117407a838b076a008426f84e1063634a207ac45d1c1902e602885f8815b007c05c80ad000e04b40d18203129a03d422383370c71068e096803b034637d2170cf35077a3632096c0ad0a260e1c27c8b5b1ad6065c74981bd17dd022e045808507d902b605c80ad0882119c0d18f47001622645df82e1025a065c27e82a31be902b6096889901ea03cc58c80ad16b504b644c80b9004234cc07a8285025a10da056c0b904fe2efc1bf8ebd015a006a0d1c0b9003e327c1ce8d6b1e8e2d6c07a846b07de14041bd83870036068c0698bee8a03327c15c843688d70d0415c8dc8873b02e41ce834111320ae472f8bbe873b327c05c846b177e18dc10185b90aba0d2428e81bd073911ae00580b9004203d4170844108d6119c2a785590aba281c63b8d3310d213bc280446b804216e423584ef1a651f863fc862110911f7e01a87c08bcf179c4184787902e0a4e3c38806820b0a4c082421d95ee157410e47b382d227843d947dd90b205dc42d47db8f4e1f4e12088aa8f77054c3d347b39bfe1e8e0a986730ef61d0c29244e39eee138c77f86210fcd1e7e3108784880b1fdc20287f28f0f1e2c31087ee8ec715642dbc5b707611d6e077884c8c0b002c30243278006101a0fec2b103fa22dc19381b703f9072614d8203060a072450e4527962e149a39dc141146d18ae19187c889fb007c36d44139a6226320b1c1630302033a0b1c55709e617d40b1889318c614ec39d814f0a720d3c087800b0f1613f441b8851108a200420984110c5638843e98f130fb113f63c5810f0aae17d463184f30a720d3c29d814f11261cec00587630fea20ec41585b507221f6427e8f130f8d13f6083875b09fa121c1628dc08ec7318c3f787630ee7043c40547638f16155c449873b089e024c403462b89121d6a0b1c5390c56058a3adc41114bd0c7627985f50a7614e40058639155e0c74698858500322cb239dc4f30bea14e450e8b251b820bc406744fd847613f22fcc2b707de0d0c1a08bcb1b8d15061eb851a854f1a44153451186ba128205bc51109e616a428b8481006a02dc43645118b52120427987290b0a17e423f84f30a21127e279835d0a82100c24f84068abf157c5e1467989f20e1c5258e931ca504de6b582be811f145c28c8343026e0504047801a887704dc0a0867884bb09740278bcd192221d41f6871308751c360a387628e170e1c44c46e589da322a305cea907dd14f612c8a7c86c3107c2874301841e1c6c11f8782833735ac58c8bbf175e2382081c3e707c20f32030c10300c2066a15fcb5b097210fa0b8c5170b72171a0b2c3eb07da06bc1a34147828e35dc58341479f0e199a056c0d701a602b41c38e66817706e45d9405389da322c15f8053001618e409086a916f60fb435981650ca1014e20b80530ec613b46459021070a0afc1b0842306fe002c1fd81470c7e1f040a2813d003602ec7a3414789da322c8108385057e002c54f8c390b0a182c2a78cb30a7a0c040b8825e80a713b4211800f191640841bf838507ba002c359864d0c92119c7ab8fab0c720b743368a9f02422fdc00a8585028e17342f1814f0e161b9402988528e171b2c2dd89c08dd3387c2228f7f08b11aee3cd87ff1dea20d2355c7a50ff62c8c602469b89da12042d487290a2e20642c446458f6e1e6c17e88348c4713ac45c45cf86820ae22d9c3eb07d20134442889a8b63013c1e644e9810a280a1ffc2510d650f0620b8a050df200ba022c4171b1a101c07980448757010c1f543318d460dcc10e431f8ce21f343e287c704161e8460e89bf11550c3e1e08de282231a9412882b1063e0c9c073830f022108be0118e2e810f021c0b041f385d610da0b1ca0903e612320b0c22f100e16c42e683ab09d208bc6f08163102a058427480cf0c7e060403d87c082c316c42e683ab09d208bc6f08163001605820b1c00b1412123434882c501ea194c25c823900460f0c19880a70a7e2b8427b803502c61cd42a6900507fe190c41e87950f8216cc39289908b671bdc30145b1948a0eac11785b12062205a2d8c4e9148a16c463188168b630eac274822f148a16c42d98817101613ac2e6853b15c2094408e8e2f078626242e485cf0c45047628d811d1605173e34e88f50816002c12885cd09d614ec0a78ae1069e201c40485cf0f8118ae1e18a088b9f122452f45b3875616ca2e4c25b096116c652283ab102e0fc4793422f948a0eac11785b1045e17241288e84810f291404345c9875608bc2d9ca45206916c6582869d102d08be1d5822f0b57243c067422f819e16ac27483ab0b9a011c11784eb09ee10747f28df4883b105c506870b07d908be1d58de1083a13a42e680470a7608bc4708a1d0c72057c62e825e845f378427483ab0b9a011c74787d90a76053c2d5810f083a204c11c805d0b623ac40ae878b0fde1e9c0f382c7045e1bc43848ac31b1621422d8c4171bc213a41d585cd008e)) (q (ReplayFast.packedGroup 6 0xd04275845108f628dc1f3865f05da00dc28180970102008471740cb819e13ac05d836b0152032c23d8a3707c2246c32886570a321a940a0825e8197033c05d834309d60b7406586a512ed032e067836b0152032c019825f121d032e1b580a9019e13ac05d834106860b7406081a50c720ef42288ae3029e049c75483eb025a16342d48177010e1f6420585af10261b2c01380cb0d2219ac05383d9050e036c09c83af080a0b1c51387230de607840f287590d9a18441c686b682731fbc3658212825b033c1a182dd002a0ef405481771a760a9c065c817158e0cd205dc36b077a13ac067845102ee145c2dc851b123616f42d48a37010e31e431c83ef150a032c05d840b15be19ac1a78691102e2b1c09c8672823b1d6439040cb819e145c2dc851b123628dc090860a8173033c28c8517027a0d047a440a98152033a013c3b101960dac067802701530adc05c812c804f02a43ec80cf0196150c22883b1023a211c013881703fe0c1c019836b077a2b1c3de8b6c8153032c1b585430762009c067811d077a02a44238307001e06fc0678c9f0296246c32f86648297327c067814b03560fa439d851e835713ac31b83430a1a22743368a3707e2059c0d586da87e33a64508414b8296033a1eac0cf09da16a40a5c14b0a2d0ef6067846700762d6c22289510bae2d3a0dfc0cf0196150c22883b1023a211c0138817060e00cc56383bd0ef606fc3788248837f150c06583b1023a009c40b80cf08a200cc56383bd0f021afc3bf8737060e07fc0df8324877b211c067817708e6305c27585a9034a145a192c79f0f8906fe06780cb0a8611440198ac7102e05dc0df881284931e4c4168067064906fe1d880cf08160c1c124878a8153033c065854308a20ec408e8847004e205c183803302ee37141b98ac7182e1e0435f87030da6205a013c0cb076204740ff8847019e0c1c019854308a205dc00586910b460dcc32987030816021c11c87d9014e204c2d783d50b1a246c1ec80c1003e036c26c860709d60c6c31c8a2b15c6009c0a780a9037e1ce441d83750dde10b441140a9881616bc14483bd075e0b1c391823103c21bbc36386df0dba099421680a887b312e40128e790d150f560678667146e0f8469e43bd881616bc144821305120b1c1de86c314f20be40e1815b0f22079432043bd8e121c1c38286f10dbe3ed4132880908561b52109c40b144e16bc16386f50e461b240f281e11d9a190440441ff908e1fba08ec0cf0196150c0bb83b103fe1a94582865113c213ac2f6811d06860f84481866a83ff033c065854308a205dc1d881ff13c2202c3e084eb016e021c01d87ef04be32cc48786910bda205c563811d0ce61e0435f81a50fb20b2c5b2842683ff033c065854308a205dc1d884230962168c11c881703fe0fcc4f0880b09d6123c2f6814f13861fba0ffc0cb0f82033c2a184510fde202c40387a7019605dc40981e70a86033c21185a3102e0b4425882390762084c0ff80871022202433a89c10f02054435f8105133e0be4148864087633c9c06580cf02ee0ec4019897e876f0edc2a5893c876f1edc2a388608763150c09780cf08a205dc1d8842312fe26bc3488817076b1e2c40587ef0c42201a1d8c80d006a1f642a1812f019e11440bb85a30cae23fc40b82570ee20ed41d8850b10250ed63d5854b10690ec61d8884f0132104432243b18c42134a065c815019637da049c8490ff21f840498817001620f21d2c04f04a6050c114422f9cf6120a065c0cf01960c1c70282670af5047e310811f0faa113c00587c68197205431f854306d6033c065840b083e105c11783a5101627843e08161100e0fc440b82511906123c4d1877b0e3e0fd41a785fe82c3033c27585cd02c214ec2538f13002a110a1d2c8ed0f8108be0658815045e0e9440b40c98192201a1d2c00b019e1fbc2118417083e201c058c80b0f1602c440442478f2e02c441f422f819620541b5822f019e18fc205841f082e108c3e0805b100e202c2478ddf0e3e1dec339860f0b9a02242768582845f150c067841713c218fc3e0824709d6033c28b8519068204f45718503045e11fa123c5430c7e1f044f083a5019e108c2a1863f0f820e5c4f084eb06860d0428a8246874b033c20f86710d66194c2758423082e102c4bd85b904420fbc2248d6b066f2b1c18b40cb8196043c40b850f019e150c2f986570472205431f833713c21f041a1834109d6095c2df85c1048f033c3c587a710261fbc0f382d1048e39840288fe5094e006c0438b671b85091e3f780cf0fb22b0c38484190de23bd440340cb8a86195c32888150c7e033c19b8341019627843e0825704a23174359800b1016091c3d388090fde113c28487d9114a392c0e3424780161e6c42187ff048e024c03988348197202c06788150c7e0cdc1a087c118ba150c32b825700b628c440b86510d5e0d0c06584ed07ae14341f58e61045611243ec85bb050e3d0c074c6fd0e121db41318ee50ace1972065c5430ca21abc518865718ba016c067881704721d8c02883eb1cf61ab4065813d1cce01741ea877b01d23c3c483883e81d3150c32b823907aa1dec1d280e912a61e921d2c15310120e2c3f7439d9e1e08ca1c5ccb9137e2fc219bc5430cae0cdc3e0837b819e0fb454283d70b6d0cde2a180cf13c225ec3e0822107d9) (ReplayFast.packedGroup 6 0x6e4046815506d60ef4067812b158e004c0138177010e157440b869f0ef61d0c40787bb0a4906e632886a502aa205c0bb808d06d60ef4067812b158e004c239877b0e861bc405480270372084e1498248841313b4760858909020f5461c41b982ee0d54409869b15f906de0678c370cc21942095c471083e1a8c2288777186e12a2046c36b015205dc00980cf036e02340bb80cf00260dac05481b7082e00cc0aa8817077a009c095882718f20fb45428087146e246c47c804309de2b7c1ac86390a3a0d3c51587290372082447080710006009446182c513a63f42104cbef097904ae0aa80cf00260dac05481b702ee204c5c084170066205c1de80270682280c02e80711f1a13c445f820902561f642dd8213042a100c24383c7103a162c3bd86f10e86203c7db8c3f130e354210ac17705de13fc1a7867f010e3f44785877b0cae1bc43a182391f6e26941ce4213897a27aa0dbc417005e00dc2958a0313ee26520aac10f10161a440df80cf06e61c0c0db801302aa1a9c102c0a70397043c234869102ee0f6467284d882ab004c407801306d60ef434881b7019e0dcc38181bf050e199c2248811146e06e40d381770152072c019841702aa280c6e6851c82ab033c0ff8487121a08e458287d9002601746278813040a1bcc3a2815508290816784823482ab1c9c16381550f5907fe27288e08397072c009836b077a043c34881b7019e0dcc38187d9037e0a1c2248811146e069c05481770f8a1fcc234882b058a05542438a09014e33920e5c01306d60ef40878691036e033c1b987030fb206fc1438449102228dc0d380a907e611a416288090f821fbc244815595f61d0c0aa84310da2390a0dbc697036d06fe0678669055a19aa0dbc0cf036b088c48d847b12ed05561b68371004e028c44380a10c82177c0aa40f9809e28dc33180f88357054c1c541a3803210a2011c0950dc9004e00980230a9e3c9a0c9c6430f7d04e63e7864310ad047606786690346199a009c023019e004c08e854f0c92107c09c8df913e60446088893f036e28da09cc0230a9e155c08e80130aa6192406784171bf2033c7c584bf13e616340d5411d8026108c06740f984a636d206dcfe507d5032e06784671e05004e011854f1bf2008c2ab8011019e036c32a86a300aa07642a7861f02720dac06580350d2216ec2a98397102e2b1c553877b0de208cc2da87d90d761de437d80f9071e163432c820f07ba18e462e811d0a5e24c419e8bcb1eb6112451b83e70862069c11680a100264084323858f1f6904762c6858310b903e600880cf00aa07641b58193023a17343978583146e03e209cc0cf0c7236dc0eb40db8046154c2ab854f019e192c128825702723e2c25f89f30b1a06ac0eb80db081d06ae06786350327021c08ec78b1026201c404880d0f4e1fbc4058991023a290209cc5050047008c09c8df88247094406784171dfe108c20f81610016205c1fd863b0245058606784171dfe108c20f88150c762a340498794827304e41b580cf09d6016c13380b9002201cc0c9840b083e18e478984bb18ba140c1a0834f0b72146c206821b07de279c0b088170bea1ea418e416180b60dac3388ac702c23a020c9c13909d6195c04ec0cf0c72317410a887680e7027420b8072829717dc2c541418f7218fc3d0413980463812097c7d10c861f7204bc099012e26443218784825b1ec432187a08177033c228854d006e40140938653001e04b411c817704be0c6c594812f0cd606f409c814f01761c3409f4139839605fa097c0cf08ce28dc05d81b7194d04b611c80cf0cce19a423c8467146e240c05d81b9036a329c12f4127a00a153434886a5102e020432181238fc21e5201bcb050066243c352825e804700dc0118f268133064c3e34023819e008c12b84b08047008c01b80db0c7204a401b802301b618e462e82050a060cb401a812f019e11441b580cb01320fa41f7840b042a194c3488817158e0a4c1ba4099806e008c06d8639019e026410a83e30cad0266067844906d6114406580370046036c31c8c5d040a140c196834f025e0fb420580990d220cda04cc035019e12fc0bb80cf146e069c22483970fb20c5c1d78acf080a202c04c8807058e0fe424487210e4a1eb442087590d7e118c2554099813220d206dc0cf0c6e13dc27a861f1fca036c23c8a37068e33c432683ec81b7033c1f583ef0c9a311c33340cb806a033c233803b087e036c2798a9d1561008e01a803706d6033c019831b024e008c233813f087e13cc558402384aa05dc067800f025e049c0118d99074e00d44d786910b76205c47f840b00661f6401b8451158e032c5538375024617342fb85330ef61de431c86f10dbe1bec3a68c5d0d7620244088329100e042446a806908ed049e4d78691102e033c00788ff08160954019812f006a00dc2288177004e0dac06d8ac701962a9c09185e30ef614cc29b873d0c723174498833b067a0f941f08bcb1eb608b42c68f0c81b7119c15f40cb8b76205c20587d9158e2a9c1ba81230ef61de4378871f0dbe1bec3a686bb10120424403847707ea0d3c1d6832b0a7213cc043881100d2235205dc0bb0c861f1c16c878481771e5404b80671531025e11b883c81030c943df4037819e13ac05d83430c72032c21180371cea0b7201bc0cf060e004421186510b92)))) (q (q (q (ReplayFast.packedGroup 6 0x37c3a187570b3e1844309838d0752077c36686e30e321adc40883a9071a054c01389c50e921bdc122823500ce017431f84ff0dd61d1c39b87410e9a033c2b6809d02da01fc03e83d101c2121c0f640e188b6132204ec11902650196009880e8073004c4078027004200e40328087013209044e287490dee22ac16782cd102627143a187570482079c4d9816b0c2a0e3c0d483a90d8a20543a187570e921afc77082970f31024e72e8fc90b3238ac4e24065804237e40098021013205a417b8e050072090406783610ab2019420b890f102a28c41bd809d102e0d0c2868a030c6e0f5c2ce82d11cc2017450682870fb208cc22486f101d10196009802101321564067836100720904013881500ca13bc2788093102e0b440708bf113821bc40c2877b12763f3c41840e182a6354c3cb86211061024e17b816901263c7c06585f103e60eea065c699119607ec1dc8d9e81271a64005824105ee05a43ec80a7058e0eec628801f0de607ec3a285cd138a202c1238de280cb004c010816905ee38142ac80cf06d63c4c03286990d422b7c6df4065902e0b4401080130132205401c82410fb2314414686ef0de21b7c3bd8263102215a4440403982d2004c1b5803900ca13b404485591072162405c872880cb00846fc40398132090417b80210026009c1b580cf01c237d472e81e700723f240a986bd102e002c087816100ca16240a285870c6e13e47f285cd07d60fb40b5839f026208ba032c2f70482054c35e8817001605840878df502d2033c2c6806510b615142e6858b0c6e13e427d8fe502fa08ac24883ea80cb16346fa82f702d2033c31d8a8d0f2a071c04987d91dfe1a9c09a40398042038472e81e71bea0bdc0b480990026033c0c380fd1e2601943ec81b10b96032c4c083a11dd631e440b810f007103f60b48cc9030e39740f38df5019e18dc27c84fb1fca08ac3af82870eba1f64091821e80cb00840708df505ee05a4009802706d6160c78985cd0fb201943b040e18042004c013836b09da02242c185890b9a2054032c18705ee05a431f87c11e261f6403281e701970a343ae40a98f9a1f3c629873e813300846fc80cf0052381204bc029008613bc45140298846095c2d84021804200a4793808d819e108c4ae807b01f23242014c17710260084014808d1e4e033c5698035097e1f6434889e2811b033c300880b019e00a404684bf0d22205c1b5801315a6203c2ea80270cea1dec3a18523069e1c7c37880990152025c3fa87f313221e22054c035019e119c065843f0816121c6ef8806812f004c0108029011a033c25f8691102e203c2ea86750ef61bc401387430a460d3c04c832b075a1df43ac87790df600d43ec86010ac62b1c05487910f2a025c0848b0f05160d2a054c0cf0c0200a404684bf0d22004c40b880f0baa19d43bd86f1004e1d0c291834f01322b1c38f8807014b10446ef4099819e12fc3488817006a2b4c0198417080e01741cb8aa4812f009c3bd87790e861b7c292852304c609941d6832b038a046c052898a811b008479340618322273a014c097002600a404681cb004201842348f27006a38ea04bc013005202340e583a70042018423482c5007605dc0438659019e088c66586b9005a16343ec812f02720264802854d06e20db424480970e3a1c9437d874d0dee04242ca856d1caa1adc0c5818d0c861b34443878500da03f4070408d80521a4401081770026033c0198561160901a6067869103fe12d42598a1d007605dc1a682e903aa01a43538a3f03320a0413e80bf1c9101a606786691aee199a032c8610f6e0b7c7dc40298042018406780290066019403d8177004201840678029082e019402a8035006600ec009802710261f6440b808700d21d143be86730cea27b42e8848b0fed01a640b81a10fb2033c20b80870a460d3c2018407090e0174773877b0de23edc2dd83971c2e30fc3ba897280cb033c0108061005200cc40b803b02ee021c009802701321534096848b0d3e1dec3a189c510aa190c3e6406182ee033c238841f0d460af41ef84a90c6a06f451f895d173e0aea014c021019e00a4352811d1e4e00b63528ad7022100a601d881702ee021c0108013101a1fbc32188130f8200d43ec8c95004e2b1c34f877b101a202c3be8759161e1de43a686fb0dbe1c7c3bf88091022184c308837106de04242e9856d0d6e312c4cd8807031a1ad405184c300d200a4016402182aa01840df8177011a004c1b583bd019e04ac01086a50152205c0098ac70d3e1dec3a186f1010e009c3e087ef100e203c2f0835313d100860df86a5077a033c0958ac7102e02a40bb84ed0b522d3c5bb85830b12082423d8a37004217340cb855d0c92192c08986730fb200443bd878105ae1bc435f82ef1026282c1808249079e1aaa030c08d02aa0dac1de80cf02562b1c0548177002606dc0dc821500c216a41044061819e108c2058ac7102e004c013808710261a7c3bd877d0efe1c7c3a187590e6e1fbc4058809101e201c408837106de0db461085d30f16019403042158d4a08520dcc0cf102e05dc2ae86490e061f643e088130372085615a811c837320743c086bf16de1e9a0dbc287011a05541b583bd019e04ac5638817015206dc0dc855d042a13b456988270b0616241a185cd030e19cc44e87790fb21b7c2dd8262842b) (ReplayFast.packedGroup 6 0x1bc43eb80d90425020e07380830846045210ac0f1153609d427c814b021602cc4048815043a162c2e6820905d6205c10a84af0ef21bec10f8449167a37d210fc0130c7e10bc24a87c4843b2054078814b021602cc162832f0706230440b821507d2112410dc36b101218fc3e284950532307210ac815083e108c01c40f18216226474780f10b020a0c10d821505720af40a3866303f6049a10dc8991d1e03c42c08283042a051c44e8663072631e2078c0f1042a085e348814681e3085c74788990296295c10a8b2f146e086c01280f1131e3aa444287d704d6161a10dc1d30e9e227c2c342179d1e13cc15c814b0216082417584a5140d052e10b8ad3102a1a4c0858a9b09f20e0c13a8589029602246b9421795a6085608582b91be9081e20b86168217080c54d810b053616b474e410b84062a6c5278f13021616b473380f1040e082410a819704d630b210ac3030b0e35646424209911a301a103c581060632141ca839307dd02ce00580ad040e0bcc05981d3060632141bf8d3e840f1a4c7fd838508ca35ac223829f032e233414186371d5d02ce52780b3102a02b40058c07040e11141c382b90c7e300a103ca4f016620546b58e63057235ca0fec55d027d07ee21183aa83f320540bb83b70fba21542a487b083eb1bec0f9c44f037d07b6622877d0eb218fc80041e987d2166c1f7418983121df20f1c5a109da16142c18d170ab5077e2c684490cd907760a3865f128e065c51b41d598ce28720dac6970369052614d82030456089c126814881df0f1c50384bc803f03bc00f41d1802e0d0c1f78cc116ae1aa413f41c9815a292c44c8e1f050a2f5c7b040b3828e119c05988990dd103ce079807e838f243c20b802f07da08842a040b388ce02cc3308a4a838b069443f889880872cf41f583e9008601341a184f105b906fe009842e82b305641668230837315842d141b78bfa28720d8c239047a29f43d240eb86860d04005808909da18e40758408835321dc15c419982763bfa0c8c41f08ba3f8c2358b3d193e387a0c5c699014e0e6c1dd41898eb204aa0c2c6910f0d05f60668116815f205405786a30c6a033a0bdc52d019d02be057817b0d4618343218752815f1a8c212865504b608e40878177035a2f8c409860d102e0aac05788f506621f642dd831510120bbc0b6849515fe1e9a0bdc6a3084a195412d810f02ee06b424d854317c6204c30688170f6238943fc87cb02f61f6457f80cf114e0c420bdc10f102e1a8c251897d09aa215c2c6831114a905b63fe87ff042e1fea0a8c5db02a22702079c021078101d6201840701e601d20b5c29b039e3c4a0afc68115cd05761c48586824b0744092407580ea3f4c23041558d322452088c90d1c6e2c12084c417021e002c2c68599021217ec2fe8025143a009c6c68c79005e325c65581a3153a3c4c69d41098b321634087800b0222042420b839f072a00bc1f68583153a13e47f241098212326414a4145828a107427c84fb008505160a28295004e22320a2c10f0016042463c8019072a26042c18ec10bf62874012807111c1007e00f82eb129902f62a780bd14fe141c78941399d7613ac2a7862c80b7016c6fb40398cb200e40fa4095802611b2029c09500a504d62478489102e002c404412f901604bc40b848f100d04ce345868705d617c41ec41318406153c2ab81eb0c72189421c861f0c9e0fb2097c80700161082095c2070f4d02ce23387d701662f04385845881d734c41b183c50b05038e1ac88948137038c075809a82472f5c25c41138cd228fc22f402d821e1b9c01681130c09047e128869d021e242418281c90eb6169a08ecfdb19e5046616a8aef133d044e0bb86a504a20ac40fe8c6f01a2117a088cc79141a280c14a8a831d8901fe63c807f1419042620b8c79150a120a06ec1430aba095406e86d681fb0dcc10e40e992622262050c0a10146062c0c4864081c309641e540df902a03063c5880710160e443f740b98d4a2b5a052c0a50f15027620b8b7507fe23d204cc67100ba135c24384e680ff07a4501407d8e0205740af8b8b004a346c47040658f121e4c3cb81ab0f21004e0098e0300f9009e4fb8a0280430e7c5ca8044802700846fc80270132004c00787c30f4d00e631f87bf0f0a1f14191811e804f008401c8027102a18ec31f87ef0f82335c40640278042205401c87ef0c7e18ec032816901320084009836b019e009c20b88cf102e01fc0a9809d1bea1e546c8824513820b5c0fc87d8813b13b404485830c722ddc5038995078a101a03fc0cf082e3f243e684ed011212ec2428f13002a34ea013c013101e18fc03281690042004c013836b00fe1ac434e8817013a13b404485830f8217345508f1301721e8c05e8ac6813b18ec7bb8eff1b2205ec80a407f819e1f04496890b04a2158427680891e26408411483e50a3901f6010881480cb204c013808700ca27143a187570e921bdc3a0876902a600e404c8021019e01f46fa85990c2607740f188150c761e543fc82450a5a0944455823510920b1402e80df00ce2c6c22d8eff01821974470890f15720a1c4db407d804e021c03289c50e921bdc0a980390132008400980cf00fa1e744008245046a01740338837082e238424389a11fd6280c017407d80ca02643c58e4b004e021c4e287490dee09144558153046a)) (q (ReplayFast.packedGroup 6 0x43c40b8b9f015e18240c08813027229ec0f6404d973e02bc1018904804b020c00180ef09f2293c00b807101a6035402680cd050207243368077033a15fc799802481172fc411a8b010fe50096041800301de2a6c00b80e9150a0f1420f8367004a17d40ae40718106000c0778071065e15fc62483ee80e3020c00180ef1536080c00b8071042e02d42fd836715be37d2038c0170106000c07784f900e2108c03b841f149e16240428809153609bc76084b7011619b41f78341102e102c2e680d19dfe02ce08a876a81170f8406880e901ee2362038c01507d606a407840459d6e2a6a00bc0030106293c073808b002e00240774017882e2a1400a801709f20d04197832d008a3b04203840301ca0134697832100e20f1c25e408b81ce293c00180830116006c10380b301c603be44c89cd1d1d038e52780e70116006c10380b30006173454d84f9067a0df41018c7901d2038c4518ec11a7e330451b8d41069e0d74012807111c2121c0db881701de19cc65a877b061a1d0c2918fc8816700c454d84f906fa3c8a045c0e7149e105c041819701160fa450680b301db18dc44c832f1d25022e041841701ce03b415481970032045c5df863711323a4c44481af0666120c20384030942022c2688654822f020c20b80e701da0aa4151827112a237d2076c19704fa0a0431b88991d262224199832681cf105c00180830ae215d43538f130502036406dc885179e37d206cc015189219ea001c003032e036431b82031132036c20b80ed0216006c5428341065a011402680e716f9042e1d1818281db160c43c837d150a006a06dc00301b2226410186370106170c0cb80db10f2228c0a540db8006036413d826f113218dc04185c3010a0674076802503760cb406d82bd091a077444284b707de045c066807701ed036e06c889903760cb4001819d01da009406d827b040618dc04185c3010a065c08583ef07d2107c211836700ee33040be80f7002e12dc0aa868902c608242e5410b81b222640dd832d00060674076802504f6080c31b80830b8602140cb8d410746042c00d842301a20d9c03b80f7096e0554344816313020826324855e8377000c2bc80d911322b7c0a5415d896e03da0a5c00301b209bc44c8203010637d415e814703ba049c08bc4230b6503b6001857901b2226410180830b8602140cb80ed02962b7c4988d73067a045a0a5c32d06b60fbc04480e6822f20540578177091a0f6a076c0d9040603b415e81470b522214026812681db000c2bc80d91132080c0768a83029503b62d08df481b7000c06c827b04de226410186370106170c042819d032e2b4c2d380db096e03b42118077022e0f9466080cd01ee00941c185830297052c074411781b218dc04185c30006065c042889904de080c06d80ed084601dc2d384b704f6067408b83ef02ba160c1be838300364064012415d8106170c08b83ef01b218dc0018197010a2264137820301b603b421180770b4e12dc569827b033a15e41d180e90036034407b802502970d6c0448df4822f036444c820315a60d046fa40ed95a6042c19e8a8310f203b400d86af07d603443288627136d042e1f48a8707460e542c140ed95a60cf4541887900361abc61a86270ca1036e569841f1a8217cc3588b9f07d20fac6608a8310f2189c61a40d98106170c0018085033a2a6c31c895109e6160406c827f021607ec0a580db07d20fac64c83991d6201fc1b2811714ea169c076815d096e1ac46e541178106170c31c84f302162a6c0fd8003029601fc1b283eb1d623aa44a883e919320e6406c8581010a067415e848d15a612dc08b815d879203dc012414b8106170c54d810b03f6254420b841f029600d40938146829725446fc411580ce2d0a085c9510006065c078ca371bf103b618983190ca9036600180830b86254454d8197006209cc61680d901cf28dc6fa40d98106170c31c8a9b0062000c0cb895104e630b42bb866d1be902160ce8197015a3d746b58025077e2f5c704827b1535000e04185c30006021431b8f7d1131021654d8e1f0509000e04185c3010a000c059ca9b00620a12001c003010a020c31b82031132162c19783e9084633045ab82ae8007021404184491892036400d80b3037a22142d28bcf04fa0a0440a84830c6e080c0018b57021e162c2098b9f12da205c31f820b043502ce2e189470b0a321444e829f0c6e13e40188564810b02cc04280d987460e542c34085810602cc624808481670fbc2e78630810b006c0428e8f1a9a346454183ef07da107c24140858106006c617863709da29a46fa4083810609dc13c80ed1536293c70f803100122544042820901b202cc10b888508f2295c0ae40b3810609e45278277153600c44a880ed010a082406c80091c3e02cc52b810f09060de46ac858681b318c41f740b3810a020c13c82771536293c70f8031001203b4104895104da02cc2c38d59003606ec1158df481670e24267839507dd02160418277149e2a6c4a8803104da2b4c74e8df48107293c08580b3029603c454d84f904ea020c20b82f10412162c1978333070631e454283ed1b1a101c1af88c1097a13440428654810703c454d827504d213e40a5810b016620241628215057a051c10b8ac7102e19dc3bc86fb01060364224865f0b120dac21740d9857a085c40b86770ef6) (ReplayFast.packedGroup 6 0x14001801b0062016440a800d00d23efa02cc0310006021c00d8005001a196431d87f910b21ec442a854901250106018801b001a000c002810f015e18ec7df4031800a00c420b841b1c8e07ac00182a10d4a044a018c005001a000c018865900760a8435280af0222044a018c005102a18f440f8005027600140188007101201041278df4808302b4020800d00fe31c44ec819a808300341018899132a101c196802e80630014006869d0221006e00280cf006637e2003c003010e205440b80411eed00160678003082e006c00384ef06822cf4542805900520c1c58185590022001403b803100761c0c48d8a5b0d22192c28e881700f2026c178834880f300340018813031e001c05f8b71069201741628fd10ef61bc41198717036101de1f680190216025a018c3070052003400188150906002c40b804904b600c202cc41700360d041f68a8509de3c4c6604031801a18fc177401b993e00c444c84170006016475883eb0036005406b872c803701647588207003633e402c8eb1040e006c03b841707da3e3444c80790a56105c487803704be17cc29a4079882e003400180330aba14f440a85350c7e043c45987cf1a3e082c40b8d27012901de02c8f8d1d62003c20b83eb07da081c0188899001a000c062804903360b8431c80ff160a3be418481cd0a1a05fc12f4059882e00344ce4031882e003464f80311dbe1bb2012c7790df606fa006c059019e0034012813880df2d5c09140599e4e00360678003006a080c40a800d083e01bc02c8809087a2e4a037c58d0b2e13ac2a785be80b300340878817004a033c03d852d072e1824001841f00de305c3bd87790de21bec0df844900b201dc275854f167a020c5714077819e00343048813001a043c40b8003004a00d440a80cf0c1214b4043806f182e1df43ac8e6505a225fc4d980950f6901be006810f102e12544038059819e0034304802500f614440e0813a801b033c101800d053609440e786388083122c0fa8ae4801b00d440a8025019e01ec101800d00b61acc4058041101202b409886391d762c1421c84f500f21332020c035001a205402d88170006122c60b81f50ef1003601280cf00f6003401a88150406002c02080c8808b1e0c4c887aa808301cc31c843900e1009606780030302009401a8c7f04ce20542058417083e01040978045102e047c7bb880903ea113c3998242808b033c012803518fe107c01e8557135e0954338816b0d6500962ab80cf0302000c01285f3053a096448b8c63121e2ff440b800f008a13ac159830b009a18e40e28136809b000c40a8087101215bc20580b2808b009414e8df4804b011402c8025019e105c2ab81810006003c026860902761444275807d011e042c16985c6809b033c2ab8b05082e1acc03784eb0e2207dc0d28a86804b033c2ab8059160a011440a810f004a3aec0268d7280e3105c0ca4059808a033c0c086cb0aae000c02c810f083e182440b808700e212bc3bd86f100ee13ac047800f1d3615541698083829e022a03bc0451be901c606780030322010202cc0cf0302011401c8814809b13ac0228557019e060400186b307fa06940f8846f02e223041d182c303a1011606781810d96155c001817700760af40198087008a1a4440b84af0ef61bc4045814f024e13ac6d885511be2003c71785e30c9a255a022c0cf0302155c38180ba807f086412f8cb2804b154c2f5803f0d323c7c3f1810d1b3e131c31983c302ea14fa00bce45015d00263f8844b0fed000e06780170006020c5278025008a226415c8e8f001200c470f80590afa22346b7827d009a01c415e8d41185e37d2038c07100ee11e46fa4077913a120a038c817006a30bc0a484e30d66108c4ae404d8006293c012804500b2223440b80310572005c0fd83ef07d6107c1a38019009a00d40a484e2809b293c02281fb004a00c474783eb001e005c70f800300b2223420f8ac71012205c04188990afa09f42798d6f057217346b1804d028e1934324880f0dae1ecc3d3404d8816034440b4045804a020c54d84f904f601142c4832f009a31245aa404d804a2a6c13d84f9008a1624197837d06d6293c0428203013e01340f48809002e000c2e684490906085c40b8ac7086631ec339404d804a2a6c13d84f9008a16241978203083e0fb40268cc0808b009454d827b0406020c0228c4901b5011654d8203004a01141f783e9018e166a022ca9b067a0d040388885008901c60018573004a09ec10180170b9a020c00a8bc101b202ac20f8423111a35bc40b8ac70b962b4c339877b0de2084a012ca4f0006020c0778a9b040600942ba8573050206f4248889f00e20cf41a0801b112e172c0a680d311a217a430d861d0c320fac0b38653033e257a038c3ef07d2034c2cd40258106000c0778a9b149e009403b80e307da0fbc038841f019901c6038814681c70cf4076801a819b021427c8a9b04060f840d180cc816b0fac1f6833d090501de5278083000603bc04280251536080c27c8cc10846013403b80b5032e006c19e80cd914637d205ac4f905021624473832f07d10216042888880ef051c2d980718cc628dc0cb8280809b2a6c10180170006173415e867914920af42118203009a01c44c3823b00ed01c6404810f102e2e7c15e80af0846080c31f8071063e01de1aa8c0280e3))) (q (q (ReplayFast.packedGroup 6 0x17744e0401982ee205431e8805101e0c340bb881507e6005c0028817003618ec70b4017802e009400c401f80061f646288ae7162a3b2200cc019003e009c20f80af0cb23a540cc401f815e196420f8019003e3a546fc401f805e00640878817015e000c18385bb0d96007c4048c1d0ef61bc431f88ad0f09007e20f8003172611747f1843b0046310200cc0af0c7e1f0400c87ef003e1e9c409802907e6000c3ec80af051a043c40b82cb09fe0e5c5f087090e0a1bc447d8c511dea2c3460e854f09d6010440480570b7d006600f80270032202401887ab006a20d200cc01f0052000c3ec810f102e1fbc1658011072e00e43db88350032021c4e0807316a100e600f841f00061f64087881706d215540d38029072e02bc3f7828d059600d43d587830832006417d82f9010e1ed407d810103c21644320846c806b107c00187d9021e205c1b4801f00520e5c05787ef051a2f843938705083220c447d854f09d627b425380868063107c22b86571fc60d0c22e8b3d1726000c0d6849916d20ddc07a402f9ae602ba00cc025021e205c20d813b035a13b401383690aaa006424e84a70cb6153c501807f0132192c08140279c0602ba012c361003f37dc057401b82ee006c11c8397121e01ec6ba401b82ee205440b863f003601ec6fa87a10f7e1f242d082ff0356280c01383410c5e202200dc177102a000c31f84190f8201fc00d878300ca1f9c35684ed0ec5006e3f78177102a000c0d987d8800b0014403800d821e002c00188cf082e003400d8033003e01fc0d1802500e2260406a83e7090600bc1ca8a9d0b5a13e469d4025882e157407581c6803f00cc1838144800b001400187d9001620240878807003e021c3d388111016204c0198815089e1644010869d0fde0b1c14689270ede1d9c3a886c1155615b405082648043105c4868b0517ca0954012855d004200ba012c41707d631e4274807e803f105c24b8a30800f000c3488204800b043c0028487000e009434e812f02a6105c4708d8d160a2e4402e834f0a8608d400f86f3010e0b6a012c007000a121c0a98169021e000c097841711c2363402e834f003e021c4f082e70a51007e0a981690d321b645c8830d0a4d001e002848702d2043c367801b025d00160b480030fb20014003800d00361fcc41a872706720a1c3488b068037000c20b801b09da02240758639150a0fb428e8121090a2794354401b882e00342b085a3121e0514038825f1f2616b2006c10f0006256434c85e5031633ac0f18689082e28740e981cd0c622cfc54285a4800f00144678806800b05a40878003000a20540bb8691010e001c23481cb058a38ec6268ccb06ae1c6a003c16902ee2784043869102a6000c3ec8b050ac206d400388bd1f71001e408817702d21a445828561036a105c5c880030fb23bc403040058ee6201c002841702d2001c006801b0d3200c43f7401b8ac233343f7400d800e002c40486d9102607d43a089cf0f16332c3fe400780061f640058809145207d4377400580061f6408e84170fde3fac7014003800600e440a4003801a001c01a8005000605dc01d8ebf0d7207bc04388090892205c56382c5004a19f2003c01b0fde00d4003847d100a3afc72b4007806a001c107801b000a000c02c8423001e017c3f78259122e007c40b804d015a04fc0fe830b193e35ac72d8d6b07de01bc7a5405f80b2108c01a801b0fde09643528ebf0122296a02cc01b00b220543f782591201016600d86590fde14f46fc40398c7e001a01ac0070c7e02ba003c007001a05ec3e04007800e00343e08177102a335c6fb400d80361fba003c01b0fde1f7c00f80030f8229fc0068143000e04fc404400d803e000c002800d025e25c200fc005001a000c34e82e310c9006e00d8f29006a3dcc00dc00d101e203402f8177102a001417b8059102e043c067800d0db2108c007801b0f8600e200dc6d908461a642ac86531e3e001408781330006032c12f884d0d0a080c00d801f14d630bc278813d054a2ada02fc005100e016440b800b021e033c02f8815101a018c18380b080c7016440b800b05ee043c067805f102a001440987a70192079c2a48059102e033c02f8815101a003400180290c7e02a202fc6910e06203202cc0cf000a00340018059015e0b4440a817718761e0435f877b0e861bc401d88130ce22b1c40480870fbe115438b823b00ee20c44178833105a0c3c0ac8157020a0c1c3c78a7900c6041c02f82870522266455f846d03be132a03bc059102a1f7c11d8077001a203a03bc00300b2205405782d102ee021c03b8095102101de01a87c10b1a000c01d8809000a0034168817718761e0435f87790df61dec3788671158e11540df8157089221f4336828705f613144054069848e20c202cc0cf101a0bdc16880590c7e1dec03487c1083e1bc4168800d1d2a1f6c407406985ee0b4402c863f0ef600140348029076901a637882d105ee001400687cd0f921f4c04083070f41016631e8671001a00140018fd10cea39f43078df306c204ba020c85700521e6200dc05107ae1d8a002c005003605dc6fc40318dc203ca00dc03100b2205401a8069032601a402080050006021c00d803100b2205401a854d0076202400681f900ee205c1c0885f1972163c0c44077800a006c02c8815001a033c20b81b880d3) (ReplayFast.packedGroup 6 0x54457f877d0f0204643e587590d7e152c5f080c305162afc2ec84aa8027000c3ec8007102e00442dd80090002009400987bf0fe61e944b1823d0ef61aac378854f0c462be2009c007102e00440008009002e261c009862b05de270c2a786228027033c004863f102a006c40480131025006e00480170006014c01d401380061f641448001130e001c0098817002216ec012848b13520e2c2568aff0dfe1dec3bc878100561eac051871f0dbe1bec35f8263085e1b0c0e1811b098a005643e801c800f00440048001004a005c001800b1012204c0038015007e1a4440a828f025e07d438382f4800f203c004800100061484714852100061f6400480010022204c06786910032001c58382871cda1c9c09640198016004400b8023000d004606787ef07e6002400b80110a42001400c80330d66008200cc0030fb200441f98521000a205c0008009004a261c177801b051208044094011901e003c00a84170002005c47a854f09d61c04200835d0c7e2054019803712ae010c00883e7146e11ec32f82ed09250056507800f80021f02006c887086900260bb88151c060006067800104ae005c0ec84b10846013c43a801102f200d412e822d18ba1c4c05a40018012005401280030fb2003412a80190052021c007813f101200040138033102a04243f7844f124e1dbc3a88811002615aa013c805001a0024014800f027e005c00a87ef004e121c12a8019000218f440a8691141235740898fa903b627d2013c029001e002409f80251012246401280090052021c007813f100a202400187d9004e217440940278f1620444e486d50e610006013800080530064006816f019d003e0068255001e157464180dc803f005c0974019801200540188815000e00f2006c015004a003440a801f003200bc005802900d21fea014c017004a00540068815003e0064017800b1012113c067812f000a00a439581be805f0054004800d003e006440b8017000604bc0238cf4803f003440a8009002a009400b80030fb2021c067802f102e1acc020801f121a08e42dd89c102da10640a98cf30f05007e0178015003d010600a880e805f0054407800d002a033c40a801700061f6400283f3018100360048015001a001c1f9880f000a033a006c003072e002401d801502ee021c00b88170b7627043dd81a080130034067400180022024012801700061f6440b802f0916337c22580090f1a0b2c08382610b2500be01280011012205c2458cdf00062074017877e8053009400187d90de21c7c2f38045132228a43c4401f802e04bc00f400d805200540068177008200cc19f8a9d0ac201c44878f931fc900f601e88168083003425f8691102e00a401ec29300490036006804a8063005c00180c10fb1003601880030052005400b890d160a08e412a800d0032205c2dd85610d56014c0208808806300a400a801700621acc01e804b004e0062025c0030fb2205400b80290181011e40a8025102e000c3ec87810d7e1e9c3c5824b0fdd007e40b80030b760e5c00f403d902e000c00a80170472095400c85bb025e007e00f89bf154d00c640a8029002a005c00187d9001a0302017c737048500a600b800304ae00bc06781d90962108c0278029041a1a440088179045a0b040b2402f805e023401840358d1a03e479d403184ae005c40a874b0c7a108c402402f80f6033a00ac025000600bc0bb80350062173404384f3008e155c026854f04ae272c2e28691007a16ec40b880909162a9c3bc86df00ae353400a804b0449015e00187d9030e049466482631b4a0a1c77d404d805e00d40188177010e0cfc0268e8a808f17340bb808709e6011c6df4031806a00bc01886950a9e13ac094868e806300bc0bb80311025013620b821100e2075c1ae8fe4807b0f4c01d4031819e00d40178033082e171401e803109e618e40eb8531025100f600187d9005e01343488817006a00cc0bb802500762024245803d0eaa23ec38a87ee807b25fc01e404d806a1714486868300e100f642e812a806b00d4403402f806a201c282802f04aa16aa017ce59005e00f40058809019e243c3f78041872e033c40a8025089e000c3ec828d00260104679878319aa25aa020c0030fb21c2438386f10df61d94584842e807b005c3598b05019d00d606780350016205c00b85c507e60ed201ac0030b8a0fcc00b87d9006a00f4133854f016e037a01ec0350b8a00941f98df9030a12fa01ac5c5004a00d401cc4110f1500d66ee8809004a306c38f877b006a1fac63f803d04ce021c62288170d22058201ac809004a306c39286f700061f641cb87650fdd00c620b84f3093e36fa017c05b1029009e00b8033082e1d2a012c0171015008e34880fc8037000c382841911f6000443540198022005c00187d902ee205431e80190ab2006c3fd884b1042105c48786d90472205c20c863f19e61f3422987968037005c3f780230f5e000c3ec801902ee205472284170db2205c1658559121e08e46a9801b02e62702011c01902ee205472284170db2205c2ac890f0472000c3ec80170596008c12b801b0c7e050468f8c048047000c3ec801902ee205472284170db2205c165828d0ab2243c11c801700461e0c083870f00361ed2011c177102a391400c855900061f6420b86d9102e0b2c4878239002e006c0a984191dca)) (q (ReplayFast.packedGroup 4 0x18fc3e0807b074a37e2003c00700061f6409a87a700721e2c03382450012202460d82fd0e3a205c00581f51029002e0008177036a00b47934009800600243ec400780061f6409a80390f16019c00387c1001a2024005881705ae19dc3bd871f07ed003600187d918361c7c3bd800d12c6205a006c001122e096463180e1201a203431d881515a60b92003c0670982000c3ec823f000e264440480098016057c40b4007847e0fcc00080030fb21c9431f86f7102a180c2f78ad3053a0b14234881680031fbc00980010e3e009409a80150149000601280090022000c3ec80170002205c00588131012003c11d8289058e001c37e87090e56098c16481050d860be40f281e10c7e205434880a700260f6409a84d90b9a00640b1873502b6266c320818d157e11340068c4b06a20eca00cc001102e000c012800f0fb218fc40a82c70e122d8c00c80150c861e5200ac001102e003c31f88150d22001c34680ce802700444034001801e190c40680010022007a000c001000600540038011002e004c23a4015804a003c11d80030fb20a24163800702d204d44b1815f0ef61de43c0806d00d6270c36f86bf0386098c08d801300721c7c00a4013860e033a003c0110002000c00480250fb2001c40b85bb002640140968e6d102604d44b1824103ce) (q (ReplayFast.packedGroup 3 0x201c20b80030d3a00244978005101d00260008007100e105c001869d1fd638140da81ff03aa0442001c007100e105c00088170016202c00186f904a20154409890f102a00244078df90baa003433987790df6003c0f98808801f105c0008251079a014448784db090a0122006c001090e122c05e88088013001c4038001102e000c128890f0df2002c20b8055013a155c004834500e9000e00080030d4a3812001c0030fb21f04003880700022c14486823904b20b5c3d3863f102a05dc56a881300c22ba4793400b800e201c00080af17da380a003c001000e202c057852d1c0500262e28e04800f000400380b9102a) (ReplayFast.packedGroup 0 0x6780070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825498 : (runProg 6 (evenMask 217) (s1825498,get4 s1825498 0) p1825498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h58 h60 h61 h64 h91 h100 h105 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825498 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4100,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1214 u72 72),Z2214,Z2850⟩,⟨Z550,(R Z1478 u125 125),Z2378,Z3246⟩,⟨Z751,Z1614,(R Z2564 u49 49),Z3596⟩,⟨Z1001,Z1889,Z2745,Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4117,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1309,Z2262,Z2892⟩,⟨Z590,Z1511,Z2413,(R u124 Z3301 124)⟩,⟨(R u65 Z826 65),Z1636,Z2594,Z3721⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),Z2780,Z4032⟩⟩,⟨⟨⟨Z450,Z4135,Z450,Z450⟩,(R u27 Z1380 27),(R (R Z2325 u105 105) u125 125),(R u58 (R u57 Z2954 57) 58)⟩,⟨Z633,Z1531,Z2435,Z3341⟩,⟨Z884,Z1727,(R Z2646 u123 123),Z3786⟩,⟨Z1110,(R u71 Z2000 71),Z2800,(R (R Z4051 u36 36) u100 100)⟩⟩,⟨⟨⟨Z478,Z4154,Z478,Z478⟩,Z1428,Z2358,Z3199⟩,⟨Z709,Z1563,Z2483,Z3472⟩,⟨Z937,(R (R Z1794 u67 67) u100 100),(R Z2696 u100 100),Z3861⟩,⟨Z1172,Z2154,Z2823,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4104 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1260 121),(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨Z562,Z1482,Z2383,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z760 u8 8),Z1620,Z2573,Z3616⟩,⟨Z1013,(R Z1900 u69 69),(R Z2751 u125 125),Z4019⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4122,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1319 u122 122),Z2276,Z2902⟩,⟨(R Z602 u5 5),Z1516,Z2419,Z3305⟩,⟨(R u65 Z834 65),Z1640,(R Z2619 u59 59),Z3735⟩,⟨(R u6 Z1076 6),(R u7 Z1962 7),Z2784,Z4037⟩⟩,⟨⟨⟨Z457,Z4140,Z457,Z457⟩,Z1387,Z2329,(R u124 Z3095 124)⟩,⟨(R u70 Z667 70),Z1537,(R Z2458 u64 64),Z3376⟩,⟨(R Z894 u66 66),(R (R Z1743 u66 66) u100 100),Z2654,Z3792⟩,⟨(R u71 Z1139 71),Z2005,Z2804,Z4055⟩⟩,⟨⟨⟨Z487,Z4160,Z487,Z487⟩,Z1455,Z2362,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1575,Z2487,Z3508⟩,⟨Z951,(R Z1798 u67 67),Z2716,Z3874⟩,⟨Z1190,(R (R Z2164 u105 105) u122 122),Z2836,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z4108 u36 36) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1296,Z2230,(R Z2880 u64 64)⟩,⟨Z569,Z1492,Z2389,(R u124 Z3291 124)⟩,⟨(R Z787 u72 72),Z1624,Z2580,Z3620⟩,⟨Z1034,(R u70 Z1935 70),Z2755,Z4023⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4126,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R Z2299 u41 41) u61 61),Z2909⟩,⟨Z613,Z1520,Z2424,(R u124 Z3309 124)⟩,⟨Z845,(R u65 Z1676 65),Z2630,Z3758⟩,⟨(R u70 Z1093 70),(R u7 Z1977 7),Z2788,Z4041⟩⟩,⟨⟨⟨Z466,Z4145,Z466,Z466⟩,(R u124 Z1414 124),Z2333,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R u70 Z674 70),(R u27 Z1541 27),Z2464,Z3386⟩,⟨(R u27 Z903 27),Z1757,Z2677,Z3806⟩,⟨(R u71 Z1148 71),(R (R Z2033 u8 8) u36 36),Z2808,Z4059⟩⟩,⟨⟨⟨Z507,Z4167,Z507,Z507⟩,Z1460,Z2367,Z3211⟩,⟨(R u71 Z729 71),(R Z1583 u91 91),(R u121 Z2523 121),Z3575⟩,⟨Z979,Z1869,Z2727,Z3878⟩,⟨Z1198,(R Z2169 u122 122),Z2840,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1301,Z2253,Z2886⟩,⟨Z577,Z1507,Z2409,(R u124 Z3295 124)⟩,⟨(R u1 Z798 1),Z1629,(R Z2589 u122 122),Z3689⟩,⟨Z1041,(R u70 Z1944 70),Z2764,Z4027⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4131,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1375,Z2306,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z622,Z1526,Z2430,Z3319⟩,⟨Z876,(R Z1687 u105 105),(R Z2641 u123 123),Z3763⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),Z2793,Z4046⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4149,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u124 Z1419 124),Z2342,Z3158⟩,⟨Z682,Z1549,Z2472,Z3437⟩,⟨(R u27 Z916 27),Z1783,(R u124 Z2684 124),Z3829⟩,⟨(R u71 Z1155 71),(R (R Z2062 u72 72) u100 100),Z2814,(R (R Z4078 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1468,Z2372,(R (R Z3235 u61 61) u64 64)⟩,⟨Z739,(R Z1609 u64 64),(R u121 Z2531 121),Z3589⟩,⟨Z993,Z1881,Z2736,Z3882⟩,⟨Z1207,(R (R Z2194 u41 41) u59 59),Z2845,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1249 121),(R (R Z2217 u105 105) u123 123),Z2853⟩,⟨Z552,(R Z1479 u125 125),Z2379,Z3247⟩,⟨Z752,Z1617,Z2568,Z3603⟩,⟨Z1002,Z1890,(R Z2747 u125 125),Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4118,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,(R u124 Z2265 124),Z2894⟩,⟨Z596,Z1512,Z2415,(R u124 Z3302 124)⟩,⟨(R u65 Z828 65),Z1637,(R (R Z2615 u49 49) u59 59),Z3722⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),Z2781,Z4034⟩⟩,⟨⟨⟨Z451,Z4136,Z451,Z451⟩,(R u27 Z1381 27),(R Z2326 u125 125),(R u58 (R u57 Z2955 57) 58)⟩,⟨(R u6 Z647 6),Z1533,Z2446,Z3372⟩,⟨Z886,Z1736,Z2647,Z3787⟩,⟨(R u7 Z1116 7),(R u71 Z2002 71),Z2801,Z4052⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4156,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1450 u25 25) u61 61),Z2359,Z3200⟩,⟨(R u71 Z714 71),Z1564,Z2484,Z3488⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1795 u67 67) u100 100),Z2700,Z3866⟩,⟨Z1176,Z2156,Z2833,Z4083⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4105 u36 36) u100 100),Z141,Z141⟩,(R u121 Z1261 121),Z2223,Z2857⟩,⟨Z563,Z1483,Z2385,(R (R Z3260 u123 123) u125 125)⟩,⟨Z768,Z1621,Z2574,Z3617⟩,⟨Z1019,(R Z1901 u69 69),(R Z2752 u125 125),(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4123,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1320 u122 122),Z2285,Z2906⟩,⟨Z609,Z1517,Z2420,Z3306⟩,⟨(R u65 Z835 65),(R u1 Z1653 1),Z2621,Z3737⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),Z2785,Z4038⟩⟩,⟨⟨⟨Z459,Z4141,Z459,Z459⟩,Z1392,Z2330,(R u124 Z3096 124)⟩,⟨(R u70 Z668 70),Z1538,(R Z2459 u64 64),Z3378⟩,⟨(R Z895 u66 66),(R Z1744 u66 66),Z2660,Z3801⟩,⟨(R u71 Z1142 71),Z2011,Z2805,Z4056⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4161,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1456,Z2363,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z723 71),Z1576,(R u121 Z2516 121),Z3515⟩,⟨Z973,Z1852,(R (R Z2721 u49 49) u61 61),Z3875⟩,⟨Z1191,(R (R Z2166 u105 105) u122 122),Z2837,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4109 u36 36) u100 100),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1297,Z2236,(R Z2881 u64 64)⟩,⟨Z571,Z1493,Z2392,Z3292⟩,⟨(R Z789 u72 72),Z1625,Z2583,Z3645⟩,⟨Z1035,(R u70 Z1938 70),Z2756,Z4024⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4127,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z2300 u61 61),Z2910⟩,⟨Z616,Z1522,Z2425,Z3314⟩,⟨(R Z870 u2 2),(R u65 Z1679 65),Z2633,Z3759⟩,⟨(R u70 Z1095 70),Z1979,Z2790,Z4042⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4146,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1415,Z2335,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u70 Z676 70),Z1543,Z2467,Z3388⟩,⟨(R u27 Z907 27),Z1760,(R u124 Z2678 124),Z3823⟩,⟨(R u71 Z1150 71),Z2045,Z2810,Z4061⟩⟩,⟨⟨Z513,Z1462,Z2368,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z730 71),(R Z1585 u91 91),(R u121 Z2525 121),Z3577⟩,⟨Z981,(R Z1875 u5 5),Z2729,Z3879⟩,⟨Z1200,Z2170,Z2841,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4114,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1303,(R u124 Z2255 124),Z2887⟩,⟨Z578,Z1508,Z2410,(R u124 Z3296 124)⟩,⟨(R u1 Z804 1),Z1632,(R Z2591 u122 122),Z3716⟩,⟨Z1043,(R u70 Z1946 70),Z2765,Z4028⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4132,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u27 Z1376 27),Z2311,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z625,Z1528,Z2431,Z3320⟩,⟨Z878,Z1693,(R Z2642 u123 123),Z3775⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),Z2794,Z4047⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4151,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u124 Z1420 124),Z2345,(R u58 Z3176 58)⟩,⟨Z686,Z1550,Z2477,Z3445⟩,⟨(R Z921 u3 3),Z1784,Z2686,Z3830⟩,⟨(R u71 Z1156 71),(R (R Z2063 u72 72) u100 100),Z2815,Z4079⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1471,Z2374,(R (R Z3236 u59 59) u64 64)⟩,⟨Z745,(R Z1610 u64 64),(R u121 Z2532 121),Z3591⟩,⟨Z998,Z1883,Z2738,Z3883⟩,⟨(R Z1210 u72 72),(R Z2195 u59 59),Z2846,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4102 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1251 121),(R (R Z2219 u105 105) u123 123),Z2854⟩,⟨Z556,(R Z1480 u125 125),Z2381,Z3257⟩,⟨Z755,Z1618,Z2570,Z3614⟩,⟨Z1003,Z1892,(R Z2748 u125 125),Z4016⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4119,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1317 u122 122),(R u124 Z2268 124),Z2896⟩,⟨Z599,Z1513,Z2416,(R u124 Z3303 124)⟩,⟨(R u65 Z830 65),Z1638,(R (R Z2616 u49 49) u59 59),Z3724⟩,⟨(R Z1056 u69 69),Z1952,Z2782,Z4035⟩⟩,⟨⟨⟨Z453,Z4138,Z453,Z453⟩,(R u27 Z1383 27),(R (R Z2327 u105 105) u125 125),(R u58 (R u57 Z2956 57) 58)⟩,⟨(R u70 Z661 70),Z1534,Z2448,Z3373⟩,⟨Z889,(R (R Z1741 u66 66) u100 100),Z2648,Z3789⟩,⟨(R u7 Z1122 7),(R u71 Z2003 71),Z2802,Z4053⟩⟩,⟨⟨⟨Z481,Z4157,Z481,Z481⟩,(R (R Z1451 u25 25) u61 61),Z2360,Z3204⟩,⟨(R u71 Z717 71),Z1569,Z2485,Z3500⟩,⟨(R (R Z949 u67 67) u91 91),(R (R Z1796 u67 67) u100 100),Z2703,Z3868⟩,⟨Z1178,Z2158,Z2834,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4106 u36 36) u100 100),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1263 u91 91),Z2224,Z2859⟩,⟨Z565,Z1485,Z2387,(R Z3262 u123 123)⟩,⟨Z784,Z1622,Z2577,Z3618⟩,⟨Z1022,(R u6 Z1909 6),Z2753,Z4021⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4124,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1321 u122 122),Z2291,Z2907⟩,⟨Z610,Z1518,Z2421,(R u124 Z3307 124)⟩,⟨(R u65 Z837 65),(R u65 Z1670 65),Z2623,Z3739⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),Z2786,Z4039⟩⟩,⟨⟨⟨Z460,Z4142,Z460,Z460⟩,Z1412,Z2331,(R u124 Z3097 124)⟩,⟨(R u70 Z670 70),(R u27 Z1539 27),(R Z2460 u64 64),Z3382⟩,⟨(R Z896 u66 66),(R (R Z1745 u66 66) u100 100),Z2674,Z3803⟩,⟨(R u71 Z1144 71),Z2019,Z2806,Z4057⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4163,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1457,Z2365,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z726 71),(R Z1581 u91 91),(R u121 Z2519 121),Z3572⟩,⟨Z975,Z1860,(R (R Z2722 u49 49) u61 61),Z3876⟩,⟨Z1194,(R (R Z2167 u105 105) u122 122),Z2838,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4111 u36 36) u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1298,Z2250,(R Z2884 u64 64)⟩,⟨Z574,Z1494,Z2394,Z3293⟩,⟨(R Z790 u72 72),Z1626,Z2586,Z3661⟩,⟨Z1037,(R u70 Z1940 70),Z2757,Z4025⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4128,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R Z2302 u41 41) u61 61),Z2911⟩,⟨Z618,Z1523,Z2427,Z3317⟩,⟨Z873,(R u65 Z1682 65),Z2636,Z3760⟩,⟨(R u70 Z1097 70),(R u71 Z1988 71),Z2791,Z4043⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4147,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1416 124),Z2340,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u70 Z677 70),Z1544,Z2468,Z3408⟩,⟨Z911,Z1763,Z2680,Z3826⟩,⟨(R u71 Z1152 71),(R (R Z2059 u72 72) u100 100),Z2811,Z4062⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1465,Z2369,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z732 71),(R Z1586 u91 91),(R u121 Z2528 121),Z3578⟩,⟨Z982,Z1879,Z2730,Z3880⟩,⟨Z1202,(R (R Z2191 u41 41) u59 59),Z2843,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4115,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1306,(R u124 Z2259 124),Z2889⟩,⟨Z579,Z1509,Z2411,(R u124 Z3297 124)⟩,⟨(R u65 Z821 65),Z1634,(R Z2592 u122 122),Z3718⟩,⟨Z1045,(R u70 Z1947 70),Z2766,Z4030⟩⟩,⟨⟨⟨Z421,Z4133,Z421,Z421⟩,(R u27 Z1377 27),Z2317,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R Z627 u69 69),Z1529,Z2432,Z3321⟩,⟨Z880,Z1724,(R Z2644 u123 123),Z3778⟩,⟨(R u70 Z1103 70),(R u71 Z1997 71),Z2796,Z4049⟩⟩,⟨⟨⟨Z474,Z4152,Z474,Z474⟩,(R u124 Z1421 124),Z2356,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u7 Z691 7),(R u27 Z1553 27),Z2478,Z3446⟩,⟨Z928,Z1786,(R u124 Z2688 124),Z3845⟩,⟨Z1163,Z2117,Z2817,Z4080⟩⟩,⟨⟨Z532,(R Z1476 u125 125),Z2376,(R (R Z3237 u59 59) u61 61)⟩,⟨Z746,(R Z1612 u64 64),Z2537,Z3593⟩,⟨Z999,Z1884,Z2739,Z3884⟩,⟨(R Z1212 u72 72),Z2201,Z2847,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4103 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1252 121),(R (R Z2220 u105 105) u123 123),Z2855⟩,⟨Z559,Z1481,Z2382,(R (R Z3258 u123 123) u125 125)⟩,⟨Z758,Z1619,Z2571,Z3615⟩,⟨Z1004,Z1895,(R Z2750 u125 125),Z4018⟩⟩,⟨⟨⟨Z368,Z4121,Z368,Z368⟩,(R Z1318 u122 122),(R Z2271 u100 100),Z2898⟩,⟨(R Z601 u5 5),Z1514,Z2418,Z3304⟩,⟨(R u65 Z832 65),Z1639,(R (R Z2618 u49 49) u59 59),Z3733⟩,⟨Z1057,Z1958,Z2783,(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨⟨Z454,Z4139,Z454,Z454⟩,Z1386,(R (R Z2328 u105 105) u125 125),(R (R u58 Z2972 58) u60 60)⟩,⟨(R u70 Z664 70),(R u27 Z1535 27),(R Z2456 u64 64),Z3375⟩,⟨(R Z892 u66 66),(R (R Z1742 u66 66) u100 100),Z2651,Z3791⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),Z2803,Z4054⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4158,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1454 u25 25) u61 61),Z2361,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1570,Z2486,Z3505⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1797 u67 67) u100 100),Z2710,Z3873⟩,⟨Z1181,Z2161,Z2835,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z4107 u36 36) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1269,Z2227,Z2878⟩,⟨Z568,Z1488,Z2388,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z786 u72 72),Z1623,Z2579,Z3619⟩,⟨Z1032,(R u6 Z1915 6),Z2754,Z4022⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4125,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u27 (R Z1343 u25 25) 27),(R (R Z2297 u41 41) u61 61),Z2908⟩,⟨Z612,Z1519,Z2422,(R u124 Z3308 124)⟩,⟨Z840,(R u65 Z1673 65),Z2626,Z3756⟩,⟨(R u70 Z1091 70),(R u7 Z1973 7),Z2787,Z4040⟩⟩,⟨⟨⟨Z463,Z4143,Z463,Z463⟩,Z1413,Z2332,(R u124 Z3098 124)⟩,⟨(R u70 Z673 70),(R u27 Z1540 27),(R Z2461 u64 64),Z3384⟩,⟨Z898,Z1746,(R u124 Z2675 124),Z3805⟩,⟨(R u71 Z1146 71),Z2025,Z2807,Z4058⟩⟩,⟨⟨⟨Z504,Z4164,Z504,Z504⟩,Z1459,Z2366,(R Z3210 u122 122)⟩,⟨(R u71 Z727 71),(R Z1582 u91 91),(R u121 Z2522 121),Z3574⟩,⟨Z978,Z1866,(R (R Z2726 u49 49) u61 61),Z3877⟩,⟨Z1196,(R (R Z2168 u105 105) u122 122),Z2839,(R (R Z4090 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4112 u36 36) u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1300,(R u124 Z2252 124),(R Z2885 u64 64)⟩,⟨Z575,Z1497,Z2395,Z3294⟩,⟨(R Z791 u72 72),Z1628,(R Z2588 u122 122),Z3683⟩,⟨Z1039,(R u70 Z1941 70),Z2758,Z4026⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4130,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2304,(R u121 Z2943 121)⟩,⟨Z619,Z1525,Z2429,Z3318⟩,⟨Z875,(R u65 Z1685 65),Z2639,Z3762⟩,⟨(R u70 Z1099 70),(R u71 Z1991 71),Z2792,Z4044⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4148,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u124 Z1417 124),Z2341,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u70 Z679 70),(R u27 Z1547 27),Z2470,Z3432⟩,⟨(R u27 Z913 27),(R (R Z1769 u3 3) u36 36),(R u124 Z2682 124),Z3828⟩,⟨(R u71 Z1153 71),(R (R Z2060 u72 72) u100 100),Z2813,Z4077⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1466,Z2371,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z735,Z1587,(R u121 Z2529 121),Z3579⟩,⟨Z988,Z1880,Z2733,Z3881⟩,⟨Z1204,(R (R Z2193 u41 41) u59 59),Z2844,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4116,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1307,(R u124 Z2261 124),Z2890⟩,⟨Z580,Z1510,Z2412,Z3299⟩,⟨(R u65 Z824 65),Z1635,(R Z2593 u122 122),Z3719⟩,⟨Z1048,(R u70 Z1949 70),Z2768,Z4031⟩⟩,⟨⟨⟨Z434,Z4134,Z434,Z434⟩,(R u27 Z1378 27),(R (R Z2323 u105 105) u125 125),(R u58 (R u57 Z2953 57) 58)⟩,⟨(R Z628 u69 69),Z1530,Z2433,Z3339⟩,⟨Z882,Z1725,(R Z2645 u123 123),Z3784⟩,⟨Z1105,(R u71 Z1999 71),Z2797,Z4050⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4153,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1422 u91 91),Z2357,Z3198⟩,⟨(R u7 Z703 7),Z1562,Z2482,Z3467⟩,⟨Z931,Z1789,(R u124 Z2691 124),Z3854⟩,⟨Z1170,(R u58 Z2136 58),Z2819,Z4081⟩⟩,⟨⟨Z536,(R Z1477 u125 125),Z2377,Z3245⟩,⟨Z749,(R Z1613 u64 64),Z2541,Z3595⟩,⟨Z1000,Z1886,Z2742,Z3885⟩,⟨(R Z1213 u72 72),Z2203,Z2849,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825498 ok1825498)
