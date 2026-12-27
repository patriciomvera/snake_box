import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1085497268139327664) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 3473785) (lf 56628003282983) (lf 56628003282983)) (node (lf 864796144299327662) (lf 138554572243056) (lf 864796144299327662) (lf 864796144299327662)) (lf 9224371956933029675162)) (node (node (lf 270353) (lf 139105000063164) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 12214919222) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 7896026202252887867526) (lf 3490073) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307680279) (lf 116558433779736) (lf 34638307680279) (lf 34638307680279)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 4228112407) (lf 3457353) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550600218) (lf 12885491776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 990909030104334484) (lf 139104396091627))) (node (node (node (lf 73733) (lf 1859763) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 57349) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389089) (lf 105181121531399715726917660)) (node (node (lf 14161207443) (lf 925761) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 15435874311) (lf 35737416605737) (lf 35737416605737)) (lf 99135164195684672269221896) (lf 8634112179769926238370)) (node (node (lf 119307817394325) (lf 3227943) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925158) (lf 14362001448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8781650092566125297862) (lf 136905372803303)) (node (node (lf 53330676293657) (lf 3539285) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224218816401005428890) (lf 15435874376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8191327264458147414166) (lf 9298240007368016167084))) (node (node (node (lf 40134926082057) (lf 136905708339416) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 12482723845) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 12482723857) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3375413) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638497305) (lf 12080382004) (lf 31339638497305) (lf 31339638497305)) (lf 5839151171) (lf 109412288167125515646877738)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 125358687682646) (lf 139100906021045) (lf 139100906021045)) (lf 66526963769429) (lf 7449927727))) (node (node (node (lf 918828892453732484) (lf 16980599019) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 15435874309) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 122610177982670)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464594523139899412) (lf 15435874321) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 128108608643239)) (node (node (lf 10805813403) (lf 3506491) (lf 10805813403) (lf 10805813403)) (node (lf 864792845495992472) (lf 128655075131446) (lf 864792845495992472) (lf 864792845495992472)) (lf 46734814781461) (lf 9224435015574619766954)) (node (node (lf 55528894308389) (lf 3441003) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 16107044960) (lf 4362592315) (lf 4362592315)) (lf 1794139) (lf 62129856913457)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 860289795624386718) (lf 1810525)) (node (node (lf 1319057) (lf 909407) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 12886007872) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3244315) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835947542) (lf 125354526933016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449862223) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3244363) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 12885688384) (lf 105016045559963) (lf 105016045559963)) (lf 12617996333166656897094) (lf 130307900350669))) (node (node (node (lf 1122437) (lf 16712130775) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 139269) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 8389533793) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 16107044871) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 59930430971941)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 15435874344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62128917192783) (lf 136355080093924)) (node (node (lf 106113677910169) (lf 3473751) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 16912449608) (lf 33539064504365) (lf 33539064504365)) (lf 9076798001593970114710) (lf 1957999))) (node (node (node (lf 630789) (lf 136904768684216) (lf 630789) (lf 630789)) (node (lf 129205167022243) (lf 589829) (lf 129205167022243) (lf 129205167022243)) (lf 14161600707) (lf 6510338135)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 589841) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 3506485) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023577) (lf 131953475846196) (lf 66524816023577) (lf 66524816023577)) (lf 14430150867) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3424613) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (lf 66526426865689) (lf 132507192058063))) (node (node (node (lf 1302673) (lf 16846250171) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 16107044869) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 1004422578034032798)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 16107044881) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 12544182333624451366932) (lf 68727060930667)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341815) (lf 128658162139236) (lf 4228341815) (lf 4228341815)) (lf 104576584825608357357961242) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 2056439) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 3359103) (lf 127005875298467) (lf 127005875298467)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 1812127763) (lf 1024121) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 14228185172) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 15772459235)) (node (node (lf 84628054252200188107210772) (lf 3277089) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957927) (lf 136349643374616) (lf 101717107957927) (lf 101717107957927)) (lf 14966989007) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3359055) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 131954281152576) (lf 105015911276715) (lf 105015911276715)) (lf 119311441748167) (lf 139104396091621))) (node (node (node (lf 1105927) (lf 16577650871) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 10200743941) (lf 1400875) (lf 1400875)) (lf 869299194305052832) (lf 1135028616763703500)) (node (node (lf 29139004497941) (lf 8120967233) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 16912449543) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 13134550210374361710628)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772813337) (lf 16912449576) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595533) (lf 61030211084363)) (node (node (lf 864779649611399312) (lf 3391835) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 68723570810909) (lf 125358553464916) (lf 68723570810909) (lf 68723570810909)) (lf 66526426882133) (lf 7584211047))) (node (node (node (lf 1417361) (lf 8389615707) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 14362001413) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 6376087639)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 14362001425) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3424567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297269) (lf 105565330604086) (lf 136901614297269) (lf 136901614297269)) (lf 14698602707) (lf 130307900137643)) (node (node (lf 15235113123) (lf 3359079) (lf 15235113123) (lf 15235113123)) (node (lf 139100905971885) (lf 126458467762266) (lf 139100905971885) (lf 139100905971885)) (lf 66526426767385) (lf 1080995317913796814))) (node (node (node (lf 1433735) (lf 8389501021) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16912449541) (lf 15906218149) (lf 15906218149)) (lf 1026937276495052932) (lf 6510321745)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163571348) (lf 16912449553) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 9076870068535266394278)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (node (lf 33539064422427) (lf 119859250413626) (lf 33539064422427) (lf 33539064422427)) (lf 121510330785941) (lf 68727060930661)) (node (node (lf 1026915284114751620) (lf 3424627) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 128658296356966) (lf 4228309023) (lf 4228309023)) (lf 122610379350219) (lf 132507057856689)))) (node (node (node (node (lf 1597587) (lf 2056419) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 3473791) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691421881) (lf 53332555767885)) (node (node (lf 12013707411) (lf 991345) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 14630838362) (lf 16040452263) (lf 16040452263)) (lf 1035945575395639430) (lf 15504007363)) (node (node (lf 101715094462613) (lf 3522851) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 12482723880) (lf 100617327796375) (lf 100617327796375)) (lf 16040714443) (lf 62129453998121)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (node (lf 7010609527555859234970) (lf 14362001480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122610110881943) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 136905775456473) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 12080021509) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 1187880) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 128108474425541)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772715033) (lf 12080185396) (lf 31339772715033) (lf 31339772715033)) (lf 6107603027) (lf 61030076801099)) (node (node (lf 6644080675) (lf 3342685) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 136353669906516) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348761) (lf 61030076833839))) (node (node (node (lf 1679493) (lf 1007675) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 786437) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 93089501971846011145191444) (lf 786449) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 13208337187768711561254)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (node (lf 106115288703129) (lf 119858981978166) (lf 106115288703129) (lf 106115288703129)) (lf 14698569875) (lf 9224444023324234498250)) (node (node (lf 55528088969251) (lf 3506535) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298010295745849426076) (lf 138553095848026) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762026649) (lf 1076488969238724782))) (node (node (node (lf 1695919) (lf 139105067180221) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 10201653272) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 106389051217826615441096736)) (node (node (lf 118209782145171) (lf 3277079) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 9076870067985174806694)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 128655343566906) (lf 32439015923739) (lf 32439015923739)) (lf 121510330671253) (lf 68726792429613)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 131957099724906) (lf 106115691372719) (lf 106115691372719)) (lf 121510733439131) (lf 1085498367919587504))))) (node (node (node (node (node (lf 286725) (lf 1007715) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 3506553) (lf 56628540153895) (lf 56628540153895)) (node (lf 864796144299327646) (lf 138555109113976) (lf 864796144299327646) (lf 864796144299327646)) (lf 9224371956933029609626)) (node (node (lf 401425) (lf 139104999932092) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 12482723847) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 7896026205551489900678) (lf 3522841) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 117657945423896) (lf 30239992635415) (lf 30239992635415)) (lf 6375989323) (lf 57731273498665)) (node (node (lf 10805829787) (lf 3490121) (lf 10805829787) (lf 10805829787)) (node (lf 94905178115550791936065562) (lf 116561118134336) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 990910679573102740) (lf 132507057873101))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 57728185999399) (lf 1105925) (lf 57728185999399) (lf 57728185999399)) (lf 106115691323553) (lf 121510733455565)) (node (node (lf 12013756563) (lf 794689) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446953) (lf 15436144742) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527523827993837576) (lf 1876069)) (node (node (lf 119309428007061) (lf 3260711) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 14630469672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712209) (lf 136905372803301)) (node (node (lf 87045020344130017658339344) (lf 3359063) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9224227823600260169882) (lf 15704342600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076798002144061571222) (lf 8855504637150434525356))) (node (node (node (lf 79174032212100) (lf 136905708339384) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 12483338298) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 6510338139)) (node (node (lf 117110136283283) (lf 3260675) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 12483436602) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3391797) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119913) (lf 125356405981236) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 109412288176132714901618730)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 126458199326806) (lf 139100906021037) (lf 139100906021037)) (lf 53332287332377) (lf 132507192090855))) (node (node (node (lf 647199) (lf 16980599003) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 15436128358) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 122610177982622)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608667668) (lf 15436226662) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 135805726957799)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 1116998273120780468) (lf 131953610063926) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 48933972254741) (lf 9224444022773874507946)) (node (node (lf 55528894341157) (lf 3457387) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 16643981408) (lf 4362592311) (lf 4362592311)) (lf 51133398278171) (lf 62129856716849)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3391869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 53332555817045)) (node (node (lf 1450129) (lf 909375) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 589831) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 7181459523)) (node (node (lf 31338296188951) (lf 3277083) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437233557518980268054) (lf 126454038577176) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100949364644900102929465414) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3260747) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648939) (lf 125357211287616) (lf 103916399648939) (lf 103916399648939)) (lf 12617996333166656897046) (lf 130307900350637))) (node (node (node (lf 1220741) (lf 16712130743) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 1187845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 8389533761) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446912544912) (lf 16107233392) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829174317131) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 15704342568) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 136355549880550)) (node (node (lf 106113677893785) (lf 3490135) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 1777753) (lf 62129856929895))) (node (node (node (lf 368669) (lf 2056315) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 1089608) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 1187912) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 120407194820755) (lf 3522869) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279021593) (lf 136351522422836) (lf 66524279021593) (lf 66524279021593)) (lf 14698586323) (lf 131407546245291)) (node (node (lf 12013854883) (lf 3457381) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472885) (lf 138552827412566) (lf 139101174472885) (lf 139101174472885)) (lf 66526963769417) (lf 132507192058031))) (node (node (node (lf 1433745) (lf 16846119099) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 16107217008) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 6510338141)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 16107315312) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 131407143526599)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399019) (lf 12482838586) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429617172) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 131956697071716) (lf 4228341807) (lf 4228341807)) (lf 104576584825608357357895706) (lf 132507192107185)))) (node (node (node (node (lf 1335431) (lf 2023651) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (lf 4362575905) (lf 51133398294605)) (node (node (lf 82814444134824463330082835) (lf 1024113) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 14362001415) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 15369789635)) (node (node (lf 84628054252196339615170568) (lf 3391779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957911) (lf 138548666662936) (lf 101717107957911) (lf 101717107957911)) (lf 16040730831) (lf 66527500738633)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 119311441748119) (lf 132507057823949))) (node (node (node (lf 188423) (lf 1117028512710705334) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 10201636888) (lf 58827831877675) (lf 58827831877675)) (lf 869299194036617376) (lf 995415378645057692)) (node (node (lf 46731190542357) (lf 7584096321) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 16912539772) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 13134568224772871192612)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (lf 114912791199888) (lf 61030211084331)) (node (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 126458065109076) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48934106603545) (lf 62129856897103))) (node (node (node (lf 1679505) (lf 8389615675) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 14362386518) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 52232909938719)) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 14362484822) (lf 12550824083) (lf 12550824083)) (lf 1053962173263995074) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 3473719) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719513) (lf 12214403126) (lf 106115288719513) (lf 106115288719513)) (lf 14430134467) (lf 131407411962027)) (node (node (lf 8338730055520019054755) (lf 3408231) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971869) (lf 128657491050586) (lf 139100905971869) (lf 139100905971869)) (lf 136903762043093) (lf 1080995317913796782))) (node (node (node (lf 1695879) (lf 68726792364093) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16912523388) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (node (lf 828761849185206420) (lf 16912621692) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 8781695141208057757862)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 34638576115755) (lf 12483035194) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237829) (lf 62129722662989)) (node (node (lf 1026919682161262724) (lf 3473779) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691405495) (lf 131956831289446) (lf 106115691405495) (lf 106115691405495)) (lf 138003676373211) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 2056403) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421873) (lf 68725987057749)) (node (node (lf 14161191059) (lf 991329) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 786439) (lf 16040583343) (lf 16040583343)) (lf 1035945575865442438) (lf 15504007331)) (node (node (lf 119307280507029) (lf 3227941) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 12885426216) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 66527500509225)) (node (node (lf 53328528793625) (lf 3424597) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227824150620029098) (lf 14630469704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 119311441649815) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 136905775456441) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 12080685108) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 1135028616360984732)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405347) (lf 12080021521) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136297) (lf 116560312827956) (lf 66524279136297) (lf 66524279136297)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 138552693194836) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882121) (lf 7449960527))) (node (node (node (lf 1417373) (lf 8255266907) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 1089632) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 6376054815)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782372) (lf 1187936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497035) (lf 13208364209916567142438)) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184565) (lf 12214599734) (lf 136902151184565) (lf 136902151184565)) (lf 8043744303020015894674) (lf 9224444023324234498218)) (node (node (lf 55528894275619) (lf 3539303) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808193998979228) (lf 15301640288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 119311374647448) (lf 1974385))) (node (node (node (lf 927837191354318982) (lf 139105067049149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 1105960) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 1859683)) (node (node (lf 118209782210711) (lf 3375385) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796951) (lf 102264782405656) (lf 31339772796951) (lf 31339772796951)) (lf 1695823) (lf 1908841)) (node (node (lf 2214846487) (lf 3375433) (lf 2214846487) (lf 2214846487)) (node (lf 67623924883483) (lf 131953878499386) (lf 67623924883483) (lf 67623924883483)) (lf 990910679573217476) (lf 110016824881924623630434348)) (node (node (lf 30239321546787) (lf 3375481) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691372703) (lf 136355146301546) (lf 106115691372703) (lf 106115691372703)) (lf 122610245001371) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 548869) (lf 1007699) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 3187075) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299262110) (lf 9224362949183415074970)) (node (node (lf 663569) (lf 1139548160517701820) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 12483354682) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 7896026205551422750854) (lf 3162395) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 119856968712216) (lf 34638307581975) (lf 34638307581975)) (lf 7449731147) (lf 62129454243913)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124557991190806554) (lf 117660629778496) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1761367) (lf 132507057873069))) (node (node (node (lf 303109) (lf 1126035161941164210) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 8389599345) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 15704342535) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527527676485877768) (lf 59930162520133)) (node (node (lf 6789122479188201341064) (lf 3375401) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 786472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53331750412361) (lf 1117024664621465828)) (node (node (lf 87046201075363972919820304) (lf 3408215) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548349) (lf 16107044936) (lf 1548349) (lf 1548349)) (lf 9076770979996205891734) (lf 9298226494919463764140))) (node (node (node (lf 237573) (lf 136905708208312) (lf 237573) (lf 237573)) (node (lf 102816082649251) (lf 12885426181) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 53332690034719)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 12885426193) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 120407060603027) (lf 3424565) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119897) (lf 126455917625396) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 131407546245347)) (node (node (lf 12013838499) (lf 3375461) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021021) (lf 128657222615126) (lf 139100906021021) (lf 139100906021021)) (lf 66526426865737) (lf 132507192090831))) (node (node (node (lf 647215) (lf 16980598971) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 15704342533) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 122610177917086)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 15704342545) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3178813) (lf 12684861595) (lf 12684861595)) (node (lf 1116994424628740248) (lf 136351656640566) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12544200349672429731908) (lf 1941613)) (node (node (lf 88253503491431971867082756) (lf 3506539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 16912449632) (lf 34638576148527) (lf 34638576148527)) (lf 50033349713947) (lf 7584194609)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 3416479) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260913) (lf 53332555817037)) (node (node (lf 1712273) (lf 778303) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 1105992) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 48930482233367) (lf 3178785) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437260579666835849238) (lf 128653061865496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448523) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3342667) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648923) (lf 126456722931776) (lf 103916399648923) (lf 103916399648923)) (lf 12617969311018801217558) (lf 139104127639757))) (node (node (node (lf 1351813) (lf 16577781975) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 1089553) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118384) (lf 139103053717709)) (node (node (lf 46731190509587) (lf 8389402689) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961229026328720) (lf 16643981319) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 1269787) (lf 3506473) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 16107044904) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192777) (lf 1925227)) (node (node (lf 725166411895472272) (lf 3539287) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348821) (lf 7584211051))) (node (node (node (lf 9887797121271134814212) (lf 1024123) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 14227767301) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161633475) (lf 6510338127)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 14227767313) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3359031) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 138550545711156) (lf 106115288719541) (lf 106115288719541)) (lf 14295916739) (lf 130307900334283)) (node (node (lf 15235080355) (lf 3506533) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472877) (lf 14630518874) (lf 139101174472877) (lf 139101174472877)) (lf 53332287234073) (lf 131407411994831))) (node (node (node (lf 1695889) (lf 1135045110511911098) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 16643981317) (lf 15906250925) (lf 15906250925)) (lf 954875284410613892) (lf 6510338129)) (node (node (lf 100615582834835) (lf 3490067) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 16643981329) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399003) (lf 116560715481146) (lf 34638710399003) (lf 34638710399003)) (lf 119311307530437) (lf 59930565189709)) (node (node (lf 125906229502117) (lf 3359091) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 136354743648356) (lf 4228341791) (lf 4228341791)) (lf 104576584816600607743361050) (lf 132507192074417)))) (node (node (node (node (lf 1597575) (lf 2023635) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 3408255) (lf 819750800901554310) (lf 819750800901554310)) (lf 4362477601) (lf 68725718605909)) (node (node (lf 10134659219) (lf 1024097) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 14362402902) (lf 16040452267) (lf 16040452267)) (lf 963883583311200390) (lf 15369789603)) (node (node (lf 84628054252200188107210760) (lf 3424547) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015777091751) (lf 12080021544) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 66527500738601)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 122610110881991) (lf 132507057823917))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 327685) (lf 58827831894059) (lf 58827831894059)) (lf 869298094524989600) (lf 1135028616763703452)) (node (node (lf 46732801155093) (lf 14167657960940944228416) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 10201735192) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558569) (lf 102266661453876) (lf 35737953558569) (lf 35737953558569)) (lf 1728595) (lf 59930565173323)) (node (node (lf 2617548835) (lf 3490139) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 128657088397396) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348809) (lf 7449960551))) (node (node (node (lf 1286277) (lf 1007723) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 14630469637) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 14630469649) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 1286173) (lf 3506487) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (lf 14430134419) (lf 131407411765419)) (node (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 131956025983066) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311441764505) (lf 1080995317913600174))) (node (node (node (lf 1433759) (lf 14020088513050138345532) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 1187847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839556) (lf 6510321697)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (node (lf 846776247694688404) (lf 10200875032) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 9076843046387410583718)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576050203) (lf 125356808634426) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237781) (lf 62129722662957)) (node (node (lf 8412526040113556504708) (lf 3506547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (lf 122610379350171) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 2056371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421857) (lf 53332555767837)) (node (node (lf 10403111059) (lf 991297) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1106016) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 119307817394327) (lf 3162407) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322663) (lf 589864) (lf 135802505322663) (lf 135802505322663)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 35736342732825) (lf 3473749) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 786504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122609976533143) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 136905775325369) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 12214255621) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 1826911)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405331) (lf 12080783412) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3260721) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (lf 5704933395) (lf 109412288176133265261609034)) (node (node (lf 3422871587) (lf 3408225) (lf 3422871587) (lf 3422871587)) (node (lf 103916399665325) (lf 119861129461846) (lf 103916399665325) (lf 103916399665325)) (lf 48934106505241) (lf 7449960495))) (node (node (node (lf 1679517) (lf 8255266875) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 15301640197) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608782356) (lf 15301640209) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 125356540198966) (lf 136901614280857) (lf 136901614280857)) (lf 1744981) (lf 8781713157805590528170)) (node (node (lf 29140078370853) (lf 3359083) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 15435874400) (lf 1564735) (lf 1564735)) (lf 136354006220952) (lf 7584211053))) (node (node (node (lf 1187857) (lf 139104127525053) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3408153) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930775) (lf 105563317338136) (lf 34638441930775) (lf 34638441930775)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 2080595991) (lf 3408201) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665770) (lf 136351925076026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990910679573217428) (lf 110016824881924623227781164)) (node (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015911309487) (lf 138554169589866) (lf 105015911309487) (lf 105015911309487)) (lf 9224371956933029675210) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548883) (lf 1007667) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (lf 864796144030826654) (lf 9224371956382669815962)) (node (node (lf 1187977) (lf 139104060407996) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 12885426183) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 10201333784) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449731143) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 119859653066816) (lf 105016045559979) (lf 105016045559979)) (lf 52232641470487) (lf 139104127639781))) (node (node (node (lf 565253) (lf 16712130791) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 1106053) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 121510733455517)) (node (node (lf 1220629) (lf 8389599329) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 15704580202) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 59930162520101)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 15301640232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62127843434569) (lf 131957033582820)) (node (node (lf 106113677910173) (lf 3424599) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026805) (lf 16643981384) (lf 35738222026805) (lf 35738222026805)) (lf 9076798002144061472918) (lf 9298240007367613317292))) (node (node (node (lf 368645) (lf 1121531562716496056) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 12885991488) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 12886089792) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 3473717) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953443865) (lf 128654940913716) (lf 35737953443865) (lf 35737953443865)) (lf 6107586579) (lf 138004750246123)) (node (node (lf 15235063971) (lf 3391845) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 131955757547606) (lf 106115557138605) (lf 106115557138605)) (lf 48933972287513) (lf 132507192090799))) (node (node (node (lf 9961593105864873607174) (lf 16846250203) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 15704563818) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 122609909481630)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 15704662122) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3277117) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120780440) (lf 138550679928886) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 12544200349672429731860) (lf 62129722712165)) (node (node (lf 99517413499043) (lf 3342701) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (lf 104576584825608357357961290) (lf 62129722499121)))) (node (node (node (node (lf 1597573) (lf 1666398938913718322) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 3441021) (lf 127005338427555) (lf 127005338427555)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 1812111379) (lf 1720442135247568958) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 14227767303) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 48932092846103) (lf 3211553) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579116744491030) (lf 131951596797976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448519) (lf 62129454227529)) (node (node (lf 14966579355) (lf 3457357) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 128655746220096) (lf 103916399583387) (lf 103916399583387)) (lf 12617996333166656798742) (lf 139104127639725))) (node (node (node (lf 1613957) (lf 16577781943) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 1187973) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305118368) (lf 139103053717661)) (node (node (lf 46732801122323) (lf 8121098337) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 16644104312) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 13134568226422340206628)) (node (node (lf 32437673631771) (lf 3522857) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813353) (lf 16643981352) (lf 31339772813353) (lf 31339772813353)) (lf 101553901350691461298487312) (lf 61030211084387)) (node (node (lf 864779649745649808) (lf 3359067) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311925) (lf 14227865684) (lf 68723839311925) (lf 68723839311925)) (lf 48934106603593) (lf 62129856929871))) (node (node (node (lf 1286289) (lf 8389615723) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 14228168788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 14228267092) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 120409073868947) (lf 3408183) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974297) (lf 102266795671606) (lf 101717107974297) (lf 101717107974297)) (lf 14295916691) (lf 130307900334251)) (node (node (lf 12013887651) (lf 3539301) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472861) (lf 125358956118106) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769369) (lf 131407411994799))) (node (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 16644087928) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 6510338081)) (node (node (lf 118207768879251) (lf 3522835) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163571364) (lf 16644186232) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 9076870068535266394310)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 33539064487963) (lf 117660227125306) (lf 33539064487963) (lf 33539064487963)) (lf 119311307530389) (lf 59930565189677)) (node (node (lf 810742502000967812) (lf 3391859) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 138553766936676) (lf 4228309039) (lf 4228309039)) (lf 104576584825607806998102042) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 2023603) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 3441023) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 96716463925156082222497824) (lf 51133398294557)) (node (node (lf 10403094675) (lf 1024065) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 14630469639) (lf 12819226791) (lf 12819226791)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 84628054252200188107194376) (lf 3457315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642841239) (lf 12214255656) (lf 105015642841239) (lf 105015642841239)) (lf 14966972619) (lf 57731139051561)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 14227767368) (lf 102816351084699) (lf 102816351084699)) (lf 135804653084887) (lf 139104396091597))) (node (node (node (lf 581639) (lf 1693419987324829752) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1089576) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 1135028616763637916)) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 327697) (lf 3557187603) (lf 3557187603)) (lf 12175328519691929477186) (lf 130307766132963)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (lf 5839167571) (lf 59930564976683)) (node (node (lf 2885984291) (lf 3539291) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187757) (lf 131955623329876) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769431) (lf 61030076833871))) (node (node (node (lf 1417349) (lf 1007707) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 14630821978) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 6376087583)) (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 14630920282) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 13208364209916567371814)) (node (node (lf 2214830107) (lf 3522871) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (lf 14698569923) (lf 129207851638955)) (node (node (lf 29139809902627) (lf 3457383) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401632412) (lf 136354072559706) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136903762043033) (lf 1080995317645164718))) (node (node (node (lf 1695903) (lf 139105067180253) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 6510223393)) (node (node (lf 118208171532435) (lf 3227927) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163456660) (lf 98966247473176) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 9076870068535266164902)) (node (node (lf 1302559) (lf 3260743) (lf 1302559) (lf 1302559)) (node (lf 67624193450011) (lf 126456320278586) (lf 67624193450011) (lf 67624193450011)) (lf 119311307415701) (lf 68726792429645)) (node (node (lf 1026919682631049348) (lf 3539315) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115691405471) (lf 138553901154406) (lf 106115691405471) (lf 106115691405471)) (lf 121510733439179) (lf 1085498367919587536)))) (node (node (node (node (lf 1089541) (lf 1859795) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 3211649) (lf 57727112241189) (lf 57727112241189)) (lf 106115691389105) (lf 68725718556749)) (node (node (lf 12013723795) (lf 925793) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622121) (lf 15301927012) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 15772442787)) (node (node (lf 119309428007063) (lf 3211559) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 14227767336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 53328528777241) (lf 3490133) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150619963546) (lf 15301640264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076798002144061571270) (lf 9298240007368016167116))) (node (node (node (lf 1630343) (lf 136904835801273) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 12214902838) (lf 102815948431523) (lf 102815948431523)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840803) (lf 12215001142) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3309873) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (lf 6107619411) (lf 109412288176133265261609002)) (node (node (lf 87650737709102135901454371) (lf 3440993) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665309) (lf 14362083414) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332425) (lf 7449927759))) (node (node (node (lf 1679533) (lf 8255135803) (lf 1679533) (lf 1679533)) (node (lf 97318390292645) (lf 15301910628) (lf 97318390292645) (lf 97318390292645)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363446580124630417428) (lf 15302008932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315529805) (lf 128108608643271)) (node (node (lf 6241361941) (lf 3473723) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184537) (lf 126456051843126) (lf 136902151184537) (lf 136902151184537)) (lf 48933972369477) (lf 9224444023324234301610)) (node (node (lf 55528357437477) (lf 3391851) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356244535) (lf 15704342624) (lf 35738356244535) (lf 35738356244535)) (lf 136354006204568) (lf 62129856946257))) (node (node (node (lf 139273) (lf 139105000063196) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 12214255623) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 3473689) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 10201137176) (lf 31339772698647) (lf 31339772698647)) (lf 5436465223) (lf 66527500755045)) (node (node (lf 4228112411) (lf 3424585) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 972894631594852500) (lf 132507057873125)) (node (node (lf 30239724216359) (lf 3449251) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309471) (lf 136355548954736) (lf 105015911309471) (lf 105015911309471)) (lf 8191345281055680184474) (lf 1085498367650955440))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x692284c4850b12142436a464f844205f413f823906f60dc41bc837503f2043408580d5008a28a40128023000600045108a61196628f4105882f123e248449188bd1182231448388e911f204ec03380e90c9e14fc65086fb197629b464a8a3905b2250446b89a313da327a65dc6fb0e2a297434786f10dea1ea423b8cb98b1232de44789a7196b27fc50b4ca1804a008c010822f124e24ac46688d1128628046504cb394c207e4086810b009228a401380250046008451080df14a220b464786fb193a29b452487170e32297434786f10dea1ea423b8cad1422235c4a0897b05b2128451c8cab00ce239445c89930a5e0684658ca45195f0d6c4214cad911e19bc52c4cab8a4a296264ec71b1491323e5148027004a00840028a21045e24b446989831492322e3f284a300ce122c474852793f225d2110c17d04fe08e41bd837106f207e4086810b01aa011c0228a29000600045108221191604ec2938a3d193a294429f8c8f1946235c4d189ed194a019c47388bd126608ec654c685101d329e52484810945329629f864f090a1622651c025004625044fd8ca185b228e464a883714d9323e51e827f03f228a4012802300062884105891d191e248264fc58908ee1bd433d880e993b28f413f81f901aa28a40128023000228842c280e911e623dc647c8b9118223a40338c8d14da325451c82d9128623344be87e51491149e022817d000209fc11c837906e2322c09d8221021a042c5148a2101be080c2938a6d191e326e0338c9111c9324e29c8568992322e46464c8f844204340858a4919131f944c0893d91a2280441b491191ae27ec41b452794a2298414e823906f60dc41bc8199008e01145148027004a008c010800514422924293806711ca23a445c88c1121a24e44ba848b094625f4466894305b228e464c8c928a4f0a740cc8047008a28a4012802300061f944be88cd12860b6451c8527193208ec522893106b622e44868939034a324415247e5804e00846444527895e20b40228a29004e008464c8a4506b6149c49e88c5122206942928641094e25ec46b89af0cea21142f385d30a7229323d7c3cb0869149e522835b008e28a40138021054a1ebc29384a712f6235c4ee87e510861cf438f867f14b9322e110827f145228844828907117222f447380671916323c51c4c95858620ac1a88324991f24e44868c8f192a32660d08a58992f1c844204c95853a066402380451452324e52281a5054a0d6c648c8a9086a0f2c5384c8f94da323649c890d008e01145148415034a22bc1524c8b821a042c01380250046008416c8943119a25f45248c89894613fc25349358006000451080e90416121434287b70da908e602380450006000409c8239121627a449a4c8785660eb416d4c8585620cbc10182df0db2320e4a08c819426274263fc817102a15f42bf82f102e631f6279806098f7117c3584c798cfa1aba63bc3c700c131d642d8539101d31562748c5498e715242e985a298e31b2436384f50f2a0182637c6c90d8e13d42364c638a3a318a636c2490ec531ae3e1876298d3209c4124c678cfe1dac39e4c6594262772631c29b00f5318634d801c98bf132c124801c98bb19fc3a14c2f985e21545ef4c5b8f562f7262cc9d118af284c4924c5589d621fa629c6951049081e07180e1040d30d658380b5168130ce4a98c3193d6275a103c205040e30466088008985f21345f28c2f1862091c124824310962b6c54e8a5b10ae30d45e684cb0992130c619801d00f601840a782d30c560e740ca8600987b053c3004c2f9862092454e8a5b187a30cc6174c5191a2272a627c1e11649313606f83089897080c1834c49988a268a61ecc31048e090c4258adb153a296c61e884d10ae2f945e6814d029e051c03d8c23183201843ac86290a3e17f261ecc310492090c617884b15b62a7452d8605109a2f9461e862b00c1311e46689990acd311646b8996988707bc3654c418df6210260fc00903c6307a61ec6290c0a30ce2ac8557003930c64258adb14b630c4619881f10420e8461e884d10ae2f945e683c50786181461fc62900c130f64258c311866208461a83a098770f1460c4c339862212c56d8a9d14b6213442b8be5179a30cc2658c35074230e616882d3003930d64268be5078a30d2619c76118320f1431583a110461812618cadb14b630c40b2884d186a2f9460c8c32986f1d6c3b1827309d60182618cc3114b62a7461b82d1003a30bc4258adb14b6051c6128c19109a2f9261bca5b153a308c4258adb0736063461b875b0ec613ac61c801d185e051c264806100f609c414b81d29873132c6174c37831a2b6c54e8a5b053601ec28c8c33109a215c5f28bcd028e306261acadb14b6213442b8be5179a0f0c26180609867212c54e8a5b0ec21a7434f801d1863053c617c857179930b64738c2b809a236e45e88da98531eac36b4c27917202bc45bc8b70011309634e84cb0ec1308e34e869f003930860048c1f809a22dc50288d8983b284c4a64985930a28144c94c1b93a21b5260cc78f0f1a018260bc2c5076a0e7260ac45f1739304e26284509823019c45d8a0711cd303e4738066981b27b450989fa9817111422187589813154c2aa801c8a5303d42d2450b890a191c294850a980f301c5df85cb1731301e2db85bb173930160a8800b00c1) (ReplayFast.packedGroup 6 0x89411582a50e32292212fc35b058a0ed460b842b07320bbc434825f0512070c1264a0b82fa01140008a2107c20f8c09c80e9120e281c47a493d80ca04340858a6d146a327449e49218c5a21fa479c3b5085d1f865068a0a882b29444908a6d00ca0434085817d01aa01140008a21082a28f407488f311ea23dc45c88bd1182243449c890711d204e409d8047008a28a40128023004228d466b8a61193229140d28643181228e415982df1282250c46b88cd1422249c447822504561f8413e82a4981320a45158a2314520094010801f14423254664821304220fec604807b09f6124c03385a50ba6293464989971332235c4668a11124e223c13e822499af28d408380471452009401180210d9e29640d08643148a335451c82b305be25044a188d7119a2844493888f044a1ec43e082a499ab0d544148a23003e0b0c64a8cc9052e085c00b81c105de0bcc1e480cf19a7174c4224cb186a22112649c0270046324a20ac829199e28e451a841514c232c4183880b101a3264522835b19a61bec4214cd39052009c0128023004208ac49388cd1332271c2b486b1149a29742e9871f108d32c641480250042253446b89250456326437d8cb0882b10544148027004a008c010822b124a249c46b88cd129a27444cc83071016203436c856908ee29342e98cd18a921692667c02500460ac416f8307199b30744a04ccb90c61802663c8cd13a52486032810b02fa00045108cc701d223cc45c890d12413326161834d064524860228a291241331e51a80451452000466388d7129a0c1c15c8139120a22e44868921913a248249ec025004224f41154cc7804a00844928c9d0455331632f85a899871ea4378406580ca28d2660c859148132fe2658606997b11dc656c4a31491252e46a894a9957226c52c4ca5879a0182651c569193f234c4cf4c9b8ad232464e589eb1339323e16f8c8d933e26464e18948931725f44bbca0d133125d64148842926b31444a349239052210247cca1314210b6623f86d4850719f4358406585b21bec03280df147a32745368413050523164268a70882720ac488428399322912110c2cf059a0072032c2d90df608840fc810b02fa03540228a29000228845288c9d14da20a42098a3d01d2325447a88f711f228e445e88c1118a241c4748923027204ec1598cbb10be250446b895900ca019c141837d074e2914488c355108501960018a2100ca082c20ac70d1491104e0fc8c9d14da20a437d810d021601245148027004a008c0108a2106060c1410181ff14c2292438b871914ba29a434786f50de211dc3d487c314ca21546568a1111ae25044bd84a11956019c47288b9132614bc0d08a45081f193c42142d9844207e4086810b02fa0354012802300420b6406f8a3d082a29b44158c951472103c1178927119a250c4888a4105960c941aa8a4508260b8a488cc950fcb32ec51c441185660b7a207ca3d03f2011451480030002288413d84110fca082c207806711ce22f448387b38272217c09d441183f228f4208827b192a28e40228a290006000451087e50416103c03388e7117a241c09c82b31916328c284c37d096f235c4ac44119056323a207cc95147220ac27d87b3148a104425b8a410566103c6518803100a235c4d189d10a1112de16584b70651103e27d87b3148a10442078c9514720acc6518a1319191f9641580450002247c45e8907027204ec42f8c9e8f6720ac5158a2306aa0c9c1fd83f900f51056086810b004a008420a8974896f28ac51183ff07fa01ea20ac27b05b2037c086810b02fa28a45108c9b02fa1f9420a8911096d142e1a68324896f09ec0be8049008e01145148005000226444d189d1194a04ec4828907121622e445e88c5121a24e447a891f1316069415289350f6612dc28547e584f6000c510820b1922247216cc22103f20434085817d01aa011401280210002288452882d9147a03a441888f311ea23e445c88bd118a241c4918977027204ec42f87e514da325451c8cbb128623344938c9f045d32ee1598cb3804a008c16f4ca186aa211264fc1f9192a28e41598c8b1946235c6468c8f87ba103c19383551489322e14e81991915323614e819912b20df4645c3a508222914644c35508691f9601280210fca08046468975845e24f649e892a8fcb009c0128021000a000c510820b00ca09ec524848b045e0dc6251837912590b665288221021a042c0be8a29004e00840028a2106060c1410181ff14c2323c1b88a6d14920b6440188050fca23344be8c8a8fcb20b401380250046250c4cc89c705be15a43588a39149a29742e9871f1932211c1ad8a4485b30a740cc80451452009c0128023004200140008a2105b2019c47388e9117a230448389750272122c251897b12fa235c4668959128632241be42d9853a066401280230fca25ec4be88d7119a25644a18c9f06fa0b645208a39193229141da835b0869327e14e8199004a008c644c3a50822291421a864f86b60b7c51c437b8e3e21021b8c17d021604340ff8203191e29241b88a291442326a1bcc8d313050dc6086810b191108e63c38861110108860fc810b02fa0354012802304fe08e41ba837906e20dec110864f040628f464f86d10e1629b464a8a3905b2250446b8a111959327e51e817d04720dc41bc810d0216035465049219136)) (q (ReplayFast.packedGroup 6 0x11dc0138021130232b246ac441092d231615882de917b0f0444247b3829e0e8a208c79300c10dde1e58882821b235449740e98efe1fea032c355126500164ff8928800723e44e2400181aa04b403280030002037c51e88c5148a0014672812d118a29146228807004a008c010811711fa23fc46688d1128624ac16f89bd1471001620880019a0a24040be80030f66241c45e88f5144200040748a511096201c032812d004a008c0108d0b022e043447e83dd06ee2334520894305be001451c4cf1993631ea086c829100e201401380230042045c47e88cd128626642b48a4d0ba604343278a44821b201c47d88d7129a04341834cef8b562102002cc170009000e0018d048507009c012828299d70f2c66fc79111010dbe3cb8cfa80070354032800301be28f4208836f065631145228cdf194d338e33e86d499bf20ac06a82c3192a30241fc884319be29843908a69113e296266fca230d9e085c0e082ef079629c444a8a5899771204655c67d0db1329e4608a389943009c0108ca6988b0d1c51a4a29997a29321b7c0210046045c47f88d1125626f451c804911fa23344a1882b004a0a8c5228355141629041b782de94170fcc67149bd905600940108c9506a207e46754987809228e2208c5bd14910bfe6838926800732ac00140478a3a1ffa022c4111471000e022817d0002288417f82f901d223d445e89070272019406a8a6d00060f741b68c091472011c02488c1868228d2024c0250046008408b82e3060623f2023c2ff14da000c52885ab12660d54002ca0b1489000e536804502fa000451082ff05f203a447a88bd120e04ec09c88f7118223a44c38a5100ca009c0118003008e0cac49985d314b2293430585390ad6265c4cc88d7119a26bc50889bd009228a40028a210c86179c33c84fd00ce12d43de888e926720c44224279852e01ea087cc451421011e41880270046008408b88fd119a250c4cc8cbb147232c42e98a59149a182c2b5400394da01140be800114420bfc17c80e911ea22f4483813b027223dc46088e91266294441880650b56043c65085ab14da294441880471452000c5108a45196228e465d82b3074e25044a188d7119a2564508896b06fa105c13c80670476105632a87bb111d0bfe5288065025a008c0108a3d0546291417f82fd060a0c0466f8a6d19fa045c47e88cd12860f741f48a41004a008c16f8891147210545384cdf948a009401180211052240408b88fd11fe233446889431256337c207496592ca0eca480ca490b9a2962250c35b10890c0e506894285ff019406a80230042340417f830319e2045c47d88fd11fe240446b88cd11a2234c50889431332260450184a0881f0094011840e993b009c01086fb19de129c368c52d14d112862508a6d106e327451a44a183f2009c01180211052292467f85d314b2293444f856b14d219c43358cef094e128444786d108ee1ea437b8a6099ff20a4327c0250046193c4224cf199fe16ac6788d039052009c012802318e618f4422884106b61bec6778a39146a29a41018a610e3e297416f8941128e235c4688a111396223c3ee86b49a0301946808d031a170ce451a4d0992fa341e50689c69a07009c0118021022e23ec47e88d7119a25344cc8307101a15a45268d031a0b32ac5364d038ba633e2680c5ab021e33e467fca6d19fb17445244cfb8f32018267cc025004220a4422884106b61bec51c8a35056208ac1838cf7983a249267ac9c3120133ce4148c7299e329342e38a4899df1c84530820314690a8e4518a58844b281c483410d91fe23444958841146a042e37d80250042080c1178a6105461c84534406581aa042c032810d01be326411248c5918a0fcc66048c5918a212c6608cdd85960eec1ce47b3808a00043d94225948a28f40cc8a59044a0fe41f98a41113629b466e889514e133b6012802119d7337c4214cdd86aa20ac0128023108633a451c82b305be1bec012802119ba250a674c82b06aa210c515801f07960b0c64a82ef086a070413482ad0e4607c2112ca45147a00940118021195629b4415835518120c8c51c82af05be250c466892708660a741124ce787960d342174ce5913a29b2112c2251469338e165832299c30bb43654cdf8df6336a65ec027004632f266ec8cd124e336e1158a3499b315ec40d887e99af11ac0304cbd8a6e15a262fc5691499302641582c306a20c8a482c9470456239e468892a87df203c4a08a1313d904360be812d1456288c0228a29003e00045108a51021a212c48283dd06ee290409c8907117a239c47a80e918122914426885710aa0fbc5388a5514ca019c1dd855109f60e741cf82d3048e317c03d865f0c0d30265058905821a212c5288065021604b45158a2314b20684522890510b2215c42a8a4114aa29941fb83f50aa201ec49ec65d0992181a482c84b10b221345208a71182e0eec51c839d199e0b2c51e441590ca305a12fc79d00c1043620a83dd14a20434085817d01aa01140138025004600840008a21127a20a45058a4504be28f40748355199223d41918a39117a0abc41182df120e250c4a4813b119a234c4be899f192629342e988470b4a1bec65e425f948a0f74032810b033205f40968047008a28a401280230042000418083e907de290409c825f120a28e445c82df1272250c4668927146a) (q (ReplayFast.packedGroup 6 0x190c5eb4a398aa2181c2fe85a9013a18ac0a84a358c5630fa514c5190a1a1ffa510c3cb05e126f62ea8cd0934f05b427b8cfa930327ac4c049838f921bba497c1f90df11b46108832485f709bc030410b8cf607e43784001800228c4515801f14da0bec425810b06561b4440b882b147a2164426885710aa29045388a5514ca24bc51c832d148a0eec44188810c563062368c8430da22112497ca2b003e0d741e0888311020bc40b88c1891a70d7442246d386ba210a17dca6d05f6042a17ec9770ad50bee19588d3130620ac51e82fd05f61b4c51c832f14691b4e4138a61105229440008a310da224bc52686d314b1261e46b8a11111d1b4e29b8027004616b43248569132e235c4d189ed1422162440786d3111d260e0008a3111a61b441958844925b07e419246d18df6009c01085ab0bb2175c5268a4914b229443688cbc91a70cac0008a31054620a4413884914a229842d585d9130e29345248a59132e14dc240864911ae268c2c442a38656210a085ca6d054628e40128023021620ac4138a3d14c20ac416f8943119a249c524892d1469042e0008a31054628e44c18a510216009c01088430df621142d5898714922964368c999133a2334468897d13961b44253410b804a008c1ab835f147a291451a82b105be250c4a488cd11a6249c4cf810b130e21044138a6104060f8c66749878b5617645144983800228c42eb8829108a20a40008a310bae0a8c51c802500460d5c1af8a3d148a28d415882df1286233449388410217009401086fb02151b4614186d09267284c4e2492d804a0084101870d0455233e4ff89a686e3316411542a3925a0004518835d004a00841518a451266260c37d8371094220ac413892f147a29845268cbd133223344938a35040608aa1b8c00114620d744c180d50bb229345248a5906e2233a4c1c8431092209c2ec8a61149a292452c84810a6e233c324895998921622327ca1313450dc64cc899d119a23441b8864f147924ce2d5835d108a24bc52685af1491042e085822a925f205c515801f019231fc178826f05e524b65288829000228c4495c35d1253175c422490799022712141c6fb0e421c8c530828314b924063cc88ff87a22202475c4810da9230634888248003000468247e5858a0ed4177406580ce232c47540019202035403280df147a000447f8a39118228f447f8a39100e20ac012802300420b7c4a188cd11fa045c52c81a1148a0d543f248ff90560d444268a7111fe31143f28a4491ff302464a82970046008452c864f11a223fc08b8199034233a4522464f925626f2000c001194e035403280df147a00041958c45148a041c52c8c0907f60fe41618a2b112a29c41e58ce905e205a40d6404990562112022c9d1142625ea000c0210046240406a806501be28f40008049148a0d544158a0b1482011408b864f14720d544158a0b14820acc42186fb004a008c01082df1282250c46b88cd12b2249c67681f9146a0c9c11783dd19160dfa327c06501be28f406a80011202012452283551056210c37d80210046282c5208045022e06640128cc9192a0fe40fc8ce914e228d4115892d11a6260c6508a610e42224c5344045804a008c47e88ff119a23444a1892b137a0112024cc99004e008c010811711f623f447f88d7119a23444d78999125626f451c80490c9e0e941d38a711482219444186090ad629343128a5914aa19de29f863f0bd1193e1d78048881f20843ad40659202035452880650cee296440388051052009c01280230042193c2e98a4d149215a44cc899f119a234c47e8949022e0b7c0d08a39148a0d6c2078a3d0fcb282c660464f900e2014414802300421f9408b81a1148a193c4a3894911a2234c483899f119e29323f2c027004623f447f88cd11a226644838c5e80cb294448080d500ca19de653832b1052210c37d8c45148a19dc52485d3149a29640838027004600843f2856b133223344be84a70a5a29a43908a3519aa0ce451e47e58c12186c3058a7114aa218c1bb467786560c16414884480cb2944480800101aa01942e98a59149a292418283dd0fca19dc52247e59052233c4cc899f119a234c4a4840f147a0d545058c090fca2902467ca2b004e0094011801f0ad6182430d860b14e22954431888310fe0e941e583cf079a1d9451c806105c61e6c2b4894714ba202446889cb0d6519de1ee8027004a008c01081a107c6045c51e88fd1812233451c894313320b7c4068568881f20a41b88843081e0d6c467437192fa249c01280210df6327466d430594b2174c5268a491146291441480270046008418283710cee15ac4cc899f119a234c4be8949094e1bec421840f06aa0d6c51e88cf856228e21b8c0250046182430d860b14e229544318883074a0f2c1dd8a3914820b8c159894506fe233c4ae4305804e008c010811711fa23344cc856b0c12186c3058a7114aa218c44183a50796261a032ca511052240406a8027004a008c01082a3148a12840328a39147a0ac4494830506e2293416f89431292233446988fd12fa267c08b856b149229643398c41094d0dc64148027004a00842a485a51082292423b86fb146a0dc411549299052128451c8065147a0ac40138023004233e46818cff149a250c4a488cd11a623f44cf81170ad619d452c49079052210437d85490b4a) (ReplayFast.packedGroup 6 0x29c2d5806d00d2014c0278a2f10c6220c3048575159e033c00c809b012e133c30386671a462bbc69886b3138f32442b5441785c61a8c0298051009e1e8c20b4943899e181a466c2e30eca2b9c3b58af300a6013c20bc881110e218c1a4c5750c650b8e573841715de0d243b58af31a860d2420b8aef074a029c10d85ab157a0d141718943119a27f441b8ae70d571d9c57586fb140d0d2620b8aef074a029c10d8ae70cfe16ac1a48abd068a0b8c4a388d1139634bc357434995ce19fc69786af138e23344fe8d1307962b1c1a48836882f041c053821b15ce19fc2d5806d00a6013c517841715a6174c6988adb159e033c00c809b012e133c35586b3139623444ce85690ad614e4304861b15ae353457946ab9a822b9a20bcae71a822b6c10d8ae70cfe105c37d86af138a235c4e88acb0d562b8c3908c988d571bec35544179596086c573867f07ae1abc4e289cb11ae23444e88947082e210c413896b95c61aae240856f8f6a1b5220bc3a5014e0cac17482e315790f5e38b8ab8843f225456d421b95ce07542b788cd11fa253c4b58d0515de3584563821f1572078455e821b058a0bbc1e0889715e5086e33f81d51572078455e8ac70b5601440278ac30436029c20b8ad30d562ad42ec811b159e2b2c29b845f0ad2265c46b89ed1a7a34ec55f82ef10560c8c69c83d68d572b1c55c8ac30436029c20b8ad300d601a41a38d531aa2035406f8abf1056101419144178b56175c56d8acb156a06840208347022d086e0ea8089010e0bcc17b82af05860e9455f833507be0c2418380d50436049420b8ab503422b6a10fcd61158e3414577856f119a25f44b5894f11fa07542d5832b107e20f46b28abd06a20d7455c8abf156a1aac56183df05720c2418380df03f2087c10d821d04062b4c5718d3115b62b2c25181a108ee105c08b86f5074a029c41082f48d573414577856f119a35845638d65157a0d7455a8351157e2ae441f832b11fa07541628d6715a6037c6a980a705ea1a8c04586aa9acf15bc4668d0515de35845638d65157a0b141ae8ab5157220fc195897d11fa075435185ab011634c456d8acb03421c5c02084a7022e14b40538aeb05ea0f046504d6583c22ae26b0cd0515de35841ad8ab903c22af26b0c1d51a0a2bbc55c81e1157a1f946b08d63811602240358069108610cc41584089ac334145778ab903c22af4351808b0112014c028843507962bcc3d28d610e42224c5754d61811a022c036806b1ac234345754d618d46357e3ed87269abb22a456d4d1f86a20b0c1774d058b5615bc46689fd1a3e344c6828ab89ab70f741f4843107762b0a6acc7b50dad3416045808903c21c5455e83cb1a09355e22b8479094535562a088b69aa716ac08980411595354615782c3157e353e06f83df0611353643186048adf15bc6a44d4b903a220a6a4cd2315dd351e29d853d1841350e1e58d1e8adf2ae44e38ae70cfe15bc56587171a8535164a68a1311f5350e3568d418eca1d9c6a08aea9a231c5c56548cb811a022c3b287671a211aae1e08af3194222ac575456f959634c456986ab08a62ae40f08abd03b227bc4ef81d515ce19fc2d58a7514560234045845f08ba115c56785d915b62ad40208d3715d615bc195883f06a20d6c3ff8abf158e1ea406f81a1022a23ec46b894d1346350c403880d057a1cf42c580090a0618fc46588c89a870f8c184456f95a61a8c036806900a60144027856f0a6a14fc6a08ad70f4a218c31288830b020f0406181510cce33e22b7c6a30bb22b9c33f806b00d229dc02980511a8234ec3d282f305de15bc0618879078203fc561885d101e0ae455f882b064a210c4128721039a085a6a0c08d011601b403588011a7f1ff439087d89a7b217415c880e9a770abc162880f10ba2b0a69cc06b00d20f041e584049a6f227c56d4d3590c621fa699c8b3158d34c62e98acb08be2b3a697c713159534b6432839a940f02340458765100122ee50388ba985b30b403348cb8966232c4c64d2b81be0c2a694cc9915b5349e022849e9837284c60d4d2581620b72691c89b15b534861598ac29a3f227456348d991b2013268ec8a915d5346e29b8d19816a159a68bc45f0d5922e664d86ac916f22e445b4d1587ba0e942184d0f89021622501cd0f1405344e4488af29a2320045754d0f993e159a686c7d90ff9342e05a82dc9a0b20dc19584349a07117c680c6ad1922159249ec8670aa224f267fc233046e17a42f38133026e12c42568c2099fb24d43574cfb8886139c2394cf98a961802490cced194a1e5c4904ced91062204317836e99d3027c07e4ca5879e3292672c4f109da1b1266dc7cb041e1bc266acc550999260e249898299a313cc2364ccf905a154c2488cc10dde16a43e587c901f601ea660c01b09221bbc37a87cb042932b6279847294bb29746568b1d0e222e7a656c7190e1e2c9a653c7cb0ffd32860288053011a1e944004c9d908620a45298ad3177a227c44a8bc718be2f2a52eca5d17d53166620879b0f3a316264cc89f15d5322e63f86fb18be022c0468acb10021c5c3c88ade98ff1bec016802f14961c3438b8a6314be1a3c3644c5f98821e643cb8c59946a0184622c3cf1105310643f8881079a28d261fc3410082045a52ecba50e2e2cb2528ca5117421c5c5944a518e021c0c58e4a3d90c6)))) (q (q (ReplayFast.packedGroup 6 0x1544414859f0b4601a453b806d108a326445189d5158e125c1aa835f003203f26b8c67d0e0635d24bfc9ff12fd314e34287b51ad1255e4b689568dd70c0443185511a6e01ac0288a2f14ee01b402984910dd6209461c8da90c0e133c3c087c30eb6073c12546eb8dbe1bac6b84221945e29dc00e822118a5250e00c809d128536b63ab83a29b572084180886300d601445178a7707ba0fa41f18ac3158e0eec1ce839b029e0744611824c9b5301a402780a3814605426d1c7ab0da908865178a770441360e41885510b5203e443182cb059a28e4265801c9ab701ac036882506321f5437c4d4185862092686c481196b162436a8c97986226a2180c3011a910dce16a8824860b023404587a90f6a1ff43c08ae6860336a456d8301060a218443b8c99011a022c035806d13aa3432182cadb06e60c046d48adb113e2bac4ea8d6f15ae190c42b86ab111e32d418246ab811602241ee8d5b0d5610ca4eac827192d0c164ea89c91b521ebc55e8da315be0c04046808b15c619f46c1888110020e941dd86fb15861b5456582b3090235041828ad29b071ebc55e808b011201ac036887d0f0210d43ec8d71157220ec6c14d6f811a022c3d487fd1ade1e0457187b515cd356e04580891ab536a602780530c6d369e3488da590d220926d1c04f00a618dc6a6cda31a9a2bba6d1cda11a510dee413837a9a9b35346a48da18f22367e046808b0e4620024cfc5490b3d26464cf899105b926664cc8a0d1b3b27f441b4d9b8ece275a6ccc0df066e281c1f18d979a7e0c223d7c08b01120d6c3d7455b802e006c2ad4d95983a265a50dc3a51101275e33f86ae840f0c24103830691d323a403343498e3a1b12180cad7009e014c319863715b6348c57785d315962b4c29f863f10ae32641a4882706010d262d5808d01162b8c2408589135226ac4f589c313ae286c6ca8d710ffa1c8c3c08adf15ce19f41a44d95811a022c044806b00da1ea43ec888f0f02228c1ee8801158e20fc21943018a7e02340458d6f0e421f0c42188010f222b7c55c87170601364e3d487fc9383270c4e04d918032053c4a14d8f9046132c61283970c0d315e407822b18ae27b269bcd371b1b087c5794cd39052334a6c5c7d70eb13626162839c9b0f03240954d8587e62b0a6c1c08d0116210437d87210ffa1c8c57187651a862b7a6c0c089010e03d46bfc357025134de69b806d00d218943324d7d8f5635ee34286d49aef029c6bb4d7981ea26f21b3c36301920d9a6bbc4530afd350e0f08c78926724cc4a64d418df60cac391835515722b7c55f81e104060b6c64186d69a6f350c6a08acf011a022c029804f15b618cc2f98d3715d6322c3c08d510df6226c45187fd15de2b1c3e188290e462b8c4408acb15722b7c1d283bb079619f45618abd0566354c1958341108a175c55a4d7583c21ac26b9c753074535463c0808d01162002645c5e10b0a1824046808b1136228c5778ac71ae6327440087650f222ae45658adf191635426b9c609011a022c044806d00d61bec390872315962ae43ec8adf0ffa1d9443e8d51086935c6046808b0ffd35be046808b0e421ffa6b6c71f0fad35ae05a82de9ad3080c36b4cc78406203c36b8cc713dd359e50b895193fe25426b2ca171ac327fc4ea4d5383c20b6c49a8c7a9aa3117c1ad835f157a2ad40f080b50b8e271c35a4d4d91322baa46bc3e9111d158e40789ed11ae25044e282df0ac61ac2501c3dd111d17262e480b5140620da6a1c053009e18ea6a0c06d00d2199a69fc9ab13862552689c123023e0292682c01700321a82658c9a5141a27ba466c6fb119932861018ab898c314dc240845f0b1231242b24c0d94ee28bc34c8c6092b325644564a7586962842515c82b1961284638d8836940f037c2c549a3932e037c46b89a30b15234622f856491972b6c573867f0436233442a8649113e2bac46586af139623444a389c511ae2844046808b011201b403587ff0f521f64447882707ba228c4218ac706560c041ad8431101a2af44eec3a505b5233610d8ae70cfe2b6c44f8aeb119a2b2c35789070691274629b856492d715640a8400380061aba466cae7011a022c036806b0eca34fc465430184362b9c33f85ab011a022c41f88cb0ffe1abc3d489c511ae268c4f68a1110aa1924407888f0b16228c1808ac70d570d5455f42e3904e210a03ec21b15ce19fc2d580a700fa2ad41718acf1a92175c5698acb0a6e117c2b4899d11a2272c35986ab18f513461e58ac685c717646a4407d8d460b8c03e8d1315de134456d48ad8a6e159a268caf30116022445688a9158e2bac21a883f1941105e4078c0d106d0dce4518ac686931bec390896a80fb01f4045808d145629d457385ab0436029c4668855082e19fc1718adb13a22b5c3218349110621945618a07159e15dc443806d00a6134468289c511ae268c4ee89ed14220dcc56985d31a5f226c5774373903620644088ae710aa29dc517853f0b12203c69e847705662afc2288abd0186007469787e91a762b8c3da83730e7d34ee40c88111a73084437c4d2f811a022c036806b0ffe1f6410886f49a0b2b9c10d867f07ae1aba1b9c373111d0f5e1eb8aca940f19fc29c860b0ace265c4ce88d711a226bc4ee89cb19fe1abc39f86fb0f521ffa1a4c053009e0d224e8cae70cfe086c08382e3119a) (q (ReplayFast.packedGroup 6 0x822105c0350415121e01b8486891700dc2454489806e1222231c02708c514be042852e98cf213c63341f584c607d2200c829080137f61ad87e489e302342784d818bae360246ac03f11a933460178cd0995b00bc6564ce9807633a224ac03f0929126601f8498893700fc24d4497807e125a238c02f08e1010e01c80428a67023429940cd80560332067c02b019d034601580d0855b022c15642ab81160aaa0d8c089036106b604481ac98c700fc63140fd807603f207fc03b01fd040e01d8102820300ec0804219807a086210ac03d0429041601d810488db00bc23640d38056034a0fbc02d03ed06be04481ae842f00f410b4c2590ce3092239c02f08e511be017846e88eb00bc23a41f1805a07c20f9c02d03e507be01681ee9b7b02246de4dcb8056372a606c4e7181933ee0178cfa9bf705cc31d8df980be0f6a6fbc4c90bf937d61dd89a7086932a624986f893df28344f78ca89be71e044404df18a3e14443ff45138ff2144c4004def90ca373a6f6c331189937ae44a8bae93c727ac4f14983905a260a4a2c9ff128937a6416882493bf28344ef4de782c210ba6f2c1670739378e0c7839c9bc314fc5d549a79102269c4414ddf8f061e140304ddd84860e6a472c4930a41019e47280669bb7099c1264d7b890235ea143c287050a0c1a1d8c0b107620b72470c04d137623826ecc6510a7e16226ebc60f1759375615880df06620c2c69f858e9ba719f45d848bb9176002246dc04d11b624ea207c40f0735374644f8bae9b9f0eec4404dcd8de22eca6e5c09702c603420fac1c303e937260e581c90735371e3d484770ddd3716131839a9b87206c40885a29b8309241cd45a1902a16826dfc551104936f60c18161035936ee4498bba986f227c5db47a18a7e2eb23cac3a30736059461b44118f2a10423cfc79f00be1e824b8ca0512e136e6433875a9b6f0ae41f4837e9b6b08441944db380ba016c3d14c738a9618944418cf9080717f4139816518aa0182200c191032a31ca193c40300ea100218fc327102e0c7a6d8c0df0b7a16326d5c62f0c5a01826d4c05d00be0f526cac5ad13a1360e17982ef02de033a6bac3fb01e20c8a637cc6f1abb00bc36444f189e214ca681c67d1a050f7e19a82b907be0c1a680c5390b7e34026adc9ef101d35462b2898b9316128a6a6c20306021b5213cc03d04f134f6015802f0afd23462df853911a11b3639186cc9a6f0acc1588b4e9a6715242e9857c98eb117c63a86ad18a227ca698c4ef0ff934760f08c231a8532c60c885a886e7006400d8372889b1804301844d099d322e33e867f17e131ae0b28604987334f46588a0685ff0bfc11548e5940a2392611c93505b5303622184ce94731b5448386ac939700ac0b7836e9393203c6588588938f00ac017858093370acc16d48cd8aca3244358430198660c1a074cadb19320c046c68625159e368456f822115b616b40748ae30c1219246308aca86331bf435640e9863203a456d88cd1aa23262074c0e915b6233418c86970602219c41382211a6e013c0298af30c76152c412899b0d2e161453b806d092a1bbc3e18d1c93371a5c433805100a6132c3038da9072e363c63587a681d30c644668d29011a022c3e180e8929b27fc4cd4943872e2092466c7211a510c6611083010c122b9c18c86fb0e3e1c8456f8aeb159619fc3b388cd0c4a2b6c56785b50a6e340a466cd5d15e50c6618c874d904e2102375c2cb10490c6618c8d8c89a327fc4e443d7912a2bca18cc2210632368456f83d711950c66110882706022b6c312831910862bac2c285db06be34ca18cc71f119a2b7a110c3011a6e01a45178a7715a615446918aef105236344318d750bae1bac2d48221104a33a418c8d8309a22b8c37a87211ab513461808d8d0c4a2b3c5698d2315de35d42eb8ab510c620a42a88221104a29dc69b86eb0b5201a467482c3157a02d45178d8315ce1824342874d15be086c268474d9a9a3632268cacb0b5634c438089c70d6108865698d371a462bbc41483010aa21bac2d48d751596175c55a85ab1b1a1894567886300d2013c5178a7700da014c304867b1042303457184d11286088407e80cf0d26113c56f8c391471134669b830115a615446c688631a462bbc41486eb0b52303457188210cf603546ba8acb0bae2ad42d58625159e28bc53b860918461a4407c809d012a2b7c55f86071a621c046d5874d09a231ec0ea894d157a0ac405a8331061236542b5494d9a462bbc6ba8adb011a022c179883f10023262268c9c51396284c4f5894d133a15ac2b280b5101a2af4184832b066e134417842218aa2218c41485a9181a2b8c410867b1596175c55a85ab159e01a40278a2f14ee01b40298943099e03f40678a3904422b7c61ccd310e02086c35889cb13d626742b580b5157a0d441e082f0981b01b40298c0d0d2e250a375cad31a462bbc6ba8acb0b56363456d882914ee01b423b8c390cf6112c24b86eb0d2e1a3c5758ae715be14b4698870f0ece127c68486ac9873348c5778d8d0602218c56988290aa234dc0358a2f14ee01b44128db10c0e36a41cb8c390922322c3b18c250f021f5a645cad3060236343128acf10c62b6c6458c989b632b4c6c68d2315de20a456d8a7700da111c24b86eb193135d669b830115a6348c5778d7515b536be0f08c849aeb) (ReplayFast.packedGroup 6 0x152c4e38c7318d605bc0308c550c0a025c70e4c6b84e6152c31289c710c6160427a846f00c2110c6354eaf8f861bba756c3431d130acc7444eab85be158640485610d613aa60eb81dd1a8d3a9e49a82de9d4b1ce42f34ea388be25342b24c8f816a323c68c4ea18a7614f445b4e9f8e2e31ea74ecb8b0e3e2e3268cc5c31a311dee2a388be89171dec02689e6887310e424548ef846e23ba294c8310a51248e2e989229d3707846bb4e998e362e7a6bbcd0706061ac46bb82de9d2f03d42d14e958d1615144d84e93840207f46084e918a461ff2747c5d50af53a3636486c504e207ba745cce50a653a261d481dd05b53356430878719aa36ac43f4e878a8e151409a8c109d0b2e041aa8b5299ab1e743488861110209bc13286cb0eb61d84234851919a93a0e0b986329d033a045d785af17393a062d685b5172d39fe3428d0c9cfb1c8c3634e7b86be212273cc32f189539de1f483089ceb147424a4e73940e2d8a738cba314962b2c72d4e6f8d1e1c7c41386ee9cdb1a3c3624e6b8a1e14ca734c6af181e1db46154e6787da0fac6164e659056397a731c82b108a0d541ab8afc9cc320ac2ec8e5f86ae2112723c1371841122672384889cbb176472b4e5b90c2394c317862d18322b5e652888092df2b5c00a8011002626ea231c463001225ba72cc2b31361395e1af884482f705ec0488157027139561ab88428913140424484b50e2e117426d86b49ca7218443f8883079e306247bc8f711d139460fc822c9c9f0b3410b4e4d93622852725cc5508a213d44bcc4f310fd122601b8501091200244bc4e498c3211842b24e47917e2622722c94d13650cce199833b06862cca199cb1506662c5a54ac3a71529390e42c885716e139067208bcd0ca22efa720c6430c922ef251eca3d17c538fe15c83069c7b08f43af4e3b8afe11042d2479584921e5271cc0cb07920bc271bc0df0b1d38d65b0876b16b938ce0c481ac9c6311ac3654e2f852a0a640e9420f841e1be2716cddf0eb138ae03c85171c531d8c544824a9c4f146c28b84509c4b00fc01d85a49c47064c0814e218b7a281a6acc6851ab1387e1f083e916a138760c7815080fb01f456f4e1b991638663b586ac9c2f27dc4f58e158cfe1ab26adcd5b17f21dac5f54d5d805a3572709c0750ccd3846016802b05e5198e34f82c71049198633180770cc1383e039806f0ccd38362a6869d1049382e0c980fe9c132014403858b1c0f34fc18545cf9c0e173c2e585d1160d173e5ce85cf15fd381e5f18b110b9a2e9a702c1930209380e34c86ee98b7316c5ef4e01858e20940e382ee810f0bc417b82c703e1010e04380429bff06fc4a94d919aea2c5c19b8af49aeb0d1c19a8af89ab71da43b88be89a3b2d745538b32998331e431b857a98f315fc0b8857a98c303e419145b793fe16dc52b4aab888611945554a9f802e0b2454f4c5f80ba0542559c02d00560bda557c03f007a1be2555c75915121e9a542c1c315092a9e0f08c8695471bf45944a9f81862a7617982f104de07c254cc46f0af52a56159833d1523078416d4a8d89961142544c75904ce1d8a542c26303dd2a060ef8c7894fb1c0c68e4a7b8d3233024d3c699134d29e64358d9094ef16bc6304a7390c6317a00eca6b0039295e5298a769447293c5114a13948e284a506ca3f141928165398a0493ff296c4ff49f994de27e24fbca6713ed27d652589f493e728ec4f949f1946627c24f6ca6313d927ae52f89ea93d328dc4f449c39486270a4ddca571375289e4178d74854b0fcc152407b945e01ea4daca2f136900e60148038806328940184969803e25a20fac02d03e9010e014804280f7289c03d4015802a01ea009c01300f50046008807a803b2aac00e4a77952a0072511ca910039284e544801c941b2a0400e4a05956600724ffca9d003927e6557801c93ef2a9c00e49f5951a00724f9ca7d003927c653c801c93db2a8c00e49eb953e00724f4ca7b0039270e542801c93772a6400e49b594ee0072038c071003901be037801c807f00fc00e403d807a007201cc039003900c6018801c92d3288c00e407380e6007201dc03b003901364b4804c801325a400448c79376231a464c9e91191230e4f488c2917f27e445f491b93f2246a47bc9f911ed24c65028930923b281448e491793fe245a476c9ff11d926c65068d5a91df283447749af941a26c24adca0d12b52456509891492db284c4d748e392da238a049c96d0125258e4b68962920725b448148df9386237a4d5c9c31369263e4e189aa89c727ac27141bf93d606fa407c9f7101d24664fa880e922f27c4407491593da203a489c9f3101d138e4c784e2837f245c0df48ef922606fa476c915037d238e48c81be812723bc04948df91da024a026c8e30099237646e804c9193237c026400991920022463c8c70011230e4618008917f22fc0044df589ee0182636c69f10d231b267fc85d19fd354e4328df498eb19fc63a479590d21e52681c7171aa528e633e8a38999f1c046814cc1802a333a4d3c0151981172604489a6868b0d142e44d918ab23642207c869081d363e4338d8e9b6b21944414d75859a36d26a1c3531ae933763818d4299b71a6c66d42a590ca3372073c03301cd068e04182a4810302040d141a58102069205cc0230171079601281e481cb00cc0724209806a))) (q (ReplayFast.packedGroup 6 0x1bd27f5cdd5147d3fa636c80dd1d253f9e3918f409fcb205c4214fe3801e0034005872113da27a47868a4a9fbf118422c8c209fb7225452d4f419152007203dca5b00160034007807b1d4722545024e298b5a14dc5038c491a3101ee40e807b1bea3f64441407b94b601ec4e3c8a3148d01ee41189c7009201ec2ed4c05913e007203dc81d10fe1d9420986fb06aa0b2c52188591046271c527800d0016003c52d8a530c9216b429b8817055e2084517805700aa01645258fdb180a3f7c30089bb0c163a8c76e8c75199e38a44fb8a63092a01ec3e78f409dbb1bec007800d0016297c76e871f0f0e27b473f8a669fc31a1465a4e2980f20abc007800d001631d466789f714c61f347144ea38016003c00689bb00b212a426985e70f0e26cc7518a5e9fbf207441186610cce3f7628b86049fb700ac01481a901e204927ecc00d00160f2c1dd82d49faf208c2e98d3c9fab28bc007800d0016037c1848955131e281c761853f144631ac4dd4df5948e228c52d49d7902e204417882ef1102220c06282711be9078e0f189d68f131e2c3c480609fa70d747e8c0c905e13f3e2c68fcd992e1b627e5c4810e1a010436c8045808a12927e4c3d107a6018263ec88110fe0f441e98c7c85f7220443f86c702e60bea7e3c957101d3f166358625110621fc1e183c509ea01827e1c5391f83182c68c4fbf8a6e16cc05a89910ad13ef62d98d1a9f77204440b839d074609941ed4fb9873a09941d14fb799021b5a7dacd8907420a4c6ed4d9b8cfe3e046cd4fb390160b6a7d8c81d1b9d3ebe22f85391f5b3e043564fab985e2dca7d4cadb002600444ff4c1f83b6307a757c6971d5d3e9e34182b513613e961a88320991b0eb430a82dd191a159a7d1c3590fc93e860c580fc9f3f150423c858c9f3b02a415b82dc99af15f42bf817319ad31de71c8c7698531a146144f9b8d7e1b0427c4e29903a20847144f998026005401d4f978f861bc27cac5a50a3623527c9c46b06913e46042807f094e2b22759c7650f023aca7b4c4531ed132ce29c85e894630aa43fe42558b623b0a010c1b704aa08ea000c023004200046598f1b14613e3e4b685e6817304dc09980b89f1b15a47c5cc9f1231342e19f8d0a87ab09cc1ea4f89888211ba7c3c7111b353e161d2899a9eeb358446785bd1ee9366e0f08d9a9f0732342b44f8198a2244a774c1e10455097e3cd825e95bb3ba40f08adc98e721846394f7f90c631627bec22f045609ec0d14f7b809a26527bcc5ef0bce04dc099861318413c4e15983ab1e25309e1598e891d820b7c61388d89eef11843b98eb49eeb12047b9c6d51012162221cc5cd08713cfe1668f3e9ee3080c71f4f6f8d1207f436b4f6d88863dae273846e9ed3029c2c04f678baa15f27b2c54b0c4a15f279cc8611e713d8e27386049ec311b43654f5f8682342a7aec82710562d7a7adc5370b1135fe07a85d71afd3d661a08d251d1230aa7a1cf430bf93d5e3bf86c49eab1b2c7a9ca850ec1186630c8ea89ea3156416788249af311dc4188d789e9f1c7434787910d8d3d163088f449e9b2fec33f8bec9e970fa46264f49859a3d1e34f88249e8b04cc2f44f43831e18127a0c2130df13cfe10683209e7b058c04b80cc9e77058c2c044398082129421c84a69e731e1c4424d2585660eac6924f3787da0fac6074f358a4a11f42524a818ef22a0273bc2b91ced3cce27285329e632af40088015002627ca6ebc61b1bad3cbe1a9850581ea20c4191443f8a0a10fc6084f2d82fa024409d4f2b8cfa1c0c3584f29802627a2793c01313f13c9639184129e470aa42194f218f6a2fd2024c35500913c7e07a81269e3b1eec11d4f1b929233d40894f1993363a2478bc1d718413c56234857a8a1314244a04f13816e0b8274bc82b0aa2175c74b4f118a7a02bc2b34f0f9862244a786c67d1a053c2e38686da9e13209c37c4f078cfe2d1a782cb470f5a2d2208bc0b3022d3c0e30483a511053c06431888311021e7451a4eff8d061a0445d4efd8c923b0a77dcbdd0f6a2f7a72ac82b1ca93be65f087ad17bd19ce29d853d11750a164a48cf5193e251c4c08c51016a170c020845f050a30fc33984a69def1a443634ef58d1e39bc2488c6e9de707241254ef19d9e30646204eef932222b2776c915138a1aba72fc8290bae397a775c21109263afa110c23914ce218c62c822111053ba603f8083045d3b9e1a9842c850b117c38b8565101231ea13ec27d050a089a772c43d136123de184828711ee039a771c8311d2d31064318c409b032afc55a8d8115a53b865e2892916193b7e22f86b49db73b7476d8adf1ade1e1c57587ad15cd3b7652f87870f22299c3d68a6a9db73b3c4318c5914e6306476ccbeb0f5a2fa276bcb8f0f5a2e4276ac67f17893b4e1af835515f13b462eb8a329d9f218c3158c449d9b294c4948a329d972c245e0892986be20a44944ec982fa0c22731cafd0bae398a763c72310853b1629d868b122d3b0e29b858a9d830acc1d580b705b93afe00a801100793af639f84db0e853aee348878b0d953ae602084a69d6f1a3c38e86c69cd319fc3de8e689d6b078435a440390c6220c43f84030c013ace4eb8bb498e730644404c6b90c61894441887f04e6152c4e38c7318d61e1c3cd806102ca05bc30285811d63145c6064c6b90c61894441887f04e6) (q (ReplayFast.packedGroup 6 0x12e7c1800d0016003c76889f31376218c42c83e9057201ec5168a25003e251c4a0894913c623e460e84b7193e0c2418380db01be035c52b88290aa2292c412867b122a14ec02583a507520eac44188810c121d942b5845b08be237452f8edb117e08840dd873e809714ec42c8a2d144a007c1bf837d037609fc33988c3118e303c48589370c9a3cb4447804b1e393f662e389f49faf0c0c5534fd592ae0c2a7dbc5b91fa9323629c8c8c9f0716b42e18ecc9e83038c2c54d9b8e22366a646c0b519193b4603d802b005a0f2c17a4ea9913200726aec7ab198f1a1466343458a720d12695c2470eb52ace1f183068d4b25dc4d886a50ac901ee007800d001601ec533c9f91477226c52d4311832a063c1cf415b913a291a03dc15b14760b141618a43147e0fa45598a6702b628ec1618a3f058a290c03d8fd7149e205c007800d0016210c42286fb0e461c842d585d7149627a452f89ed13e20ce41884ab382b628ec005800d001e299c5598d2b14260f2c5028f4114b534ae007800d00163f92533c15b1476296c1ad89c68ceb1bbc1d7c6f50f960852188c04108be0bf633e82031c7e253c4a98d0711ce260461886ad045a129c36b8765053a148c6c942a383c228b4512801f1eee400463d428583c20a1416f415b902e056c421807b1fae293c4108d5d14be21042d5832b001e002c00685d713e202d41518a051496117c1888a3714960abc0f08c7f1845056e007800d00160ebc52f8723003a34ac03d8585001e003400583af14be27a47688723003a1c7c4f682a3140a208401680591fae3d843c38a670f561a143b28a4b0df6293c1578a2d144a007c76680b50b8e010417e845508b6056c1658a4310ba296c29686751d52265c4ce89a118ca2604481894b0e7e129461f8f59046a11fc0cd8c0e8ceb2074157860911060e9416e894919ea19d461f4ea98082171c05a8a2d144a007c2b38f110c32251c4a48981186233d425286d7187e11fc0cd8e928c3328b4512801f05be3b04754415b8b8e02d440e82af145a289400f8a3f1fb2080c44186d70c12274c4ec8977060633d42b382dd05be30fc0ad8ea885fb292c03d8fd7149e161476685c7016a003c006800b075e297c391801d0e3e27b41518a05104200b402c8f610f0e299c3d5868513d21bec40e8619147e3f6410188830dae182417e89d28c33292c03d8fd7149e161476685c7016a003c006800b075e297c4f48ed10e46007437d82af145a289400f82cb1486296c2968eb912fa25dc18185690ad60b7c76086189da3003c006800b067a0d047668a12875f01ec2c283af1d9a3fb4525807b1fae293c2c283af1d9a171c05a845f0df6002c006800f0546281415783111ff6308e22f8c7b05be20247c14873801e0034005872113da35c44f443af949601ec7eb8a4f08be1bec005800d001e0a8c502881d055e291c1d78d2b14d63fd439083a5074e27b44f48881138619f40f0878105963cac5338a3f138a1ed41018fb6875f01ec40b832b067e3b444224311903a0abc4e689cf193e252c16e8f030ad50a8e007800d001627d403d8fd7149e3f9c52f845f06220a8c37d8585055e003c006800b18460ebc5098ecd016a171c4f48ff303c221cc75386b4984701ec7eb8a4f1fce297c22f831105461bec157800f001a002c7f1801d0ee227a40f08c231d693f9e52d800f001a002c7f382a29fe7117c2b589a112963ff2188c31106563fca78fc02b00523c7a7ffc89300390c4603d800f001a002c2eb8fed13e10a8e40b82a31ffe251c4a48c51193e401451b88211aba297c03d8fd7149e292c22f881d102e003c006800b03c231fc75a8f2b0d621d943b8876b14c6202453589f70ad21f0c2d5875b0de2211c14883110429401603d8fd7149e205c05a8a332007175c42050018d021a0c6104fff9042357452f807b1fae293c40b82af001e00340058fff016a28cc2eb884706be291c4f483af15213ffe4108d5d14be0abc7fec2df1ff7078451b4f1b9e360b7a7fbc89314093fd63918fe314bd3fce40b88449fdb0d0451b4feb890235f27f2c8a1003934ae4508a4680f7205c695807b108936660958127030a06ba03dcd2b14a6296c005800d001e3f6c502807b0c1216ac6cc8a4f0c92205c41088431fea297c7fc8a4a9b3316ac6958a5314b6002c006800f1fb62814324807b0c12205c31289bb1496215c29f8d9913da120468789a5135226bc61885e70952227c5358843103a2084007800d00161bec3918a5f0cfa32d42b787a913ee1e043ac4d99801e00340058ff71fc934ae5298a5b001600340078fdb140a192403d8817055e208c4108ff30c4a34f42ec89bb0b5620fc52589f110ae14fc6ae8d9914be27cc7fd89a5135a26c44ab867d0cfe298c4fb8d2b08ee12543e686f103f20c447f54d2b907e0cac40b82af10421bd47f681f91a5628fa7fdc5ab001e00340058a071a1e16245068a6308ee3fb27f9ca5b149e16b429b832b0c9218241578821001e00340058ff313e23fec41f8d5d14be36644f98c8f03c227a26ccc2af05860d6c51f8d99148d3fee52d8a4f0b5a192440b8821001e003400588411fea297c4fa8ff9801e00340058a7714c63fde3908c049feb293c29b800f00b200b43518f611dba292a7f9c35f138d3fc622f81e111993fbe53b8a5e9fdb205c4108311107e) (ReplayFast.packedGroup 6 0x299a014c00b001e00340148a23005a3c74533402d801a002c0078a6702b6161400f807b001a20ac421892d14b6015c44f832314d61c8471440299496003c006800b14ce00b452f845f02b614dc014801f001e00340058d3d13e60a1c5198e550df6296c44f8a6b10e61c844e289cd13da193c1bc84811a1e19b424f4287801a002c0078d3d13e600b452f815b0a6e00a405a89e90682326a0dcc0b51935056e007800d0016296c7518a5b138e002c007800d14b628ec006800b001e3b444f98a570052007c1438355149e104c7668a4b05460d044f44029803e003c006800b0b5600a451981b913f216dc52b8f1f06a6056a2dbc00f001a002c0dc89f90b0a16da0dcc029146616ac732801e8053003c006800b00523f6452740298b56003c006800b037216dc5298d2b005229ba695c5ab001e003400585b71f0629ba014c5ab003e296c2dc8a3306ae00a23e7c8690d2e1f3c6954fe3831603fa64dc71708be326c4b34fdb89023c5e29f863f0b11384624b85a89b33035419442a18542077c113402b808200aa521c3a7056629f2088c53f0221015e00f8057001a002c07f831b00ea061410b84330e420ab2496c01f00f6002c190832507f603fa151ca5b005a297c006800b001e38444f9845f13d2078449682a3139a273c64f894b0aca1824305861b137628144318a4311050a8e0168a5f08be1bec007800d001621cc4b38eb5003a02dc05787750545259e0f08967101631ea496c02d14be1c5c006800b001e38444f9880d0a6e0a1452b8f171465068606a892c822319442c5405583420442015c47b094500a602a802b005236627dbc53f0c7e162a7c1c049003d3c76730801e9e2f007c2eb8f1e9c2301ec7084f038a6e26c276ec5370b193b6e2fe851f0eb1291e1a980f5141500b6007800d0016299c016800f001a002c00e889f14b500be7fb801c805b007c017800f001a002c0168f250d9a291c3c889909c530a5c10b4d3d803e01ec015802d06a20bca521c3a50776266c5214d1b837a06d416d4d15857a14f44d84c7f89fe14ba3f3c7e7094d308e1e082f4909f213c4f74a638b66281a51fc5390c2a159a51dc89b13f128de12383a2944b091c3b149a38536101a4c8c89714091ade12683a083bb077478b44e38cb211f42c444e190ca221221fc1850209007e52d801f138d016605a85b31322346a025c5390b66346c32889a2803f007c005800d001e3f6c50283bb10ca28ec53788830c1237bc0168dfd13e628fc017802b14b6138402589f100b215fc2a48a530b7210fa02cc33114b618243b282b100f60154007800d00b2002c5278633016a289452b88290aa2210441286fb0d6e19ec4f48a5f03c233f416f44e194b637bc006800b001e00b46fe89f30562138452b8ecd0ba60cc45278a4b13d231fc1428a5f0f223012142c0b5050913862d583bb10ca220c304800d0016003c0168dfd13e610fc519835f0bb2293c2718a4a887f192443282b100f6003c006800b0662037c5128a2309c226ec42b853f0b1626944d68957061226bc21f4a2f840628b62408dd48333066414e8d14944b1924714496783c21c5c6114937842a1be2463c7bb00cd1ad63c88ea88c9b0fc406d830889c300bc01586250957152c2c0443f8bd20f741d9c12d073900861d988c912cd007e00f802084ff138435a422188f23042010c00b001a003c533401f801600340078fdb140a290c51f8ed113e6296c010827f0662088452b801f14460a1e2e981b98a9234f200fc3310c8621641f482b9145a289400f860b0a723464647899711f230744b68915111e0c242f381b9050e036c06b843e84ff28fc005800d001e3f6c5028a5b0042190c2f08a4310b20ae402a8059005a28cc766835f009614fc2d585d91496293c319860b0c9a210c2558ff910fe297c40c8f60804328fc005800d001e3f6c5028ed113e600841978a368043002c006800f1fb6281451f8a5b145e26ec6358a4f1f063b444f988631486216415c827f004202d45198ecd06be192429b8a4b09c60e9432688431fea3012326c02f001e0034005802d1026209c41c86c913da297c24086198cfa2722271c649005e003c006800b005a220c44086090956210c40988270d923fbc4f644ab8a6e19247fc8edc84ff0034005800f1fb6281476889f3145e31ac5278863147e296c52182b900f6012c4f8822114ae20a42a88841104a227c5358ff513aa1c8c1d28df30d41088652183e9057219247db404b805600a4005835f125204ac09381a90209008652d8f83001a002c0078ed113e626ec43182b900423b3429b8a4b0096253c4bb83030ace3c0c16e404b8a6e296c3248f83001a002c0078ed113e621641f482b9060e07e402583a505ba25044f488f90c9e2454101889f111e162433d8a6314d61ea423b88271fea1bba025c5370c923e0c431888311021824456899711f2193c48a888f1a1e162433d8edb14c611dc7fc88270de900867c1800d0016003c76889f31376218c42c83e9057201ec02582dd074a220c44086090eca008468c8997183a2454184867b01be295c4148dbe80430ae416e83a905be3b045258021129e25dc2b5845b0c3228da010c53d0a760ae45168a25003e0c2418380db036a19cc75088c3118e2364485893708b614ac796856b132e267425b84e3070a09fc01084ab181d))))) (q (q (q (ReplayFast.packedGroup 6 0x40861618fa48dd721943754efd8b5a3bf280fc1c103e12bae50b88cf1d850c163d8830515d53fa64358fe8a03b20e42bd501b9052209280cc447092d405e3c0887ea02b19242dc8c4d1a7e38da7bacf75142d1bae41886eaa02714fc3288d0e955711a455550118fae36e230fc61f08b61592807c8691b11393e1918e4f063d403638f8842a017155c412500981ba196c2c550078ab2053c4358600a00b033c17a5001899617f27fec7050d0a3c7a6d0c2f3012a29aa6b7c44b092d348e0a783a09a2f1dac35740d38246034a686c1fd117d16ee2dd8d0c95df14dc6864ae7888a11ca527c70f1a2d1ad60a786048d671114237407d80fa087c57988191a462bbc074887f0f0234a203ec07d1a51086e22286b480fb087c5798d2315de368456f8ae7103203a443f87650cf6014c42a8d6f1ffa1a644ea85ab00fa086c5278acf1596117c35989c5139a23e41bc8ab91a22232c56985d715b62ad44518eb9158e19b4355888e949f207c5274ffd843e2bcc6918aef1ade368456f881901d221fc3b28883011a022c035806d15c61f643ff86fb15722b2c7fe8ad30902087c57988191a462bbc074887f0eca207c4658a3908a6117c2bd8ace9ffb0e94035806900da2b6c4518ac70f5e0eec4948f3115862ad4159834114f93fee15c8f0e9ff326c44a78c4c9b0b0ac41598d85157d3fde6e482148143028404f88249feb11dc75746f790261bda7f9c0c90af93fbe1a682f099fb1c5c0f08cfd15293fb61e08fe9858a0e6a7b5cc0b1ed53f9e5a78c5316f13f961928e2906453f7600c80ce9fb321a412487609f070bcc177816f1f053f2616282ef1f8b0ef41df80609f330b1c34a82f305de1b1c364816f09ea3e0e13980609eff204440b839d074605cc13280609ee732043278f710b12163c3df88090a82150c7f44f719902193c7b94f1f8b7a343268bc7671a2d3c762a485d30af53c0627b817300c11dee2a2877a9de30b147e84eeb8bfa17fc435818302c20542768c3c311013b36432888310fe0f141b74ebf8a72171420b4ea990c221cc1e988829d47220c443881b103a160436182f49cff396c21781a700c1396e154842c9ca72afc0098011002a2832716c891113a2e52712c54b1fba33e2707cab50026005400889f08c330ac430c4df585620cb41834ddf832203fa6d5c16f0199368e6a983070612080c06f8b0a9b072d2459b88b31681354e5e18f7116dd31f6035806900da14d42a585890c7e25ba005c00b18f9352e0058fc498ef002c63b4d3d80163f22695c00b1f31097e005825e8f13002c3c44c73801631ca693c00b1cb50bee00582fa99af002c66b44038016100a676c00b1e0133560058ef09883002c6204ca580163baa638c00b1d7d31660058e529887002c66a479580161e52038c00b00e130ee0058e0e9843002c716406f801601ba01dc00b007501ce0058072807b002c01e4c1f8016389201fc00b007d2abe0058aae8b93002c2e44c198016354a56bc00b1b551046005841094e7002c7bf4a6f8016377a535c00b1b05299e0058cec86df002c1b749218016248252fc00b18b1296e0058ca494a7002c5394a35801628d2525c00b18e128ee0058c4280c3002c030487380163062334c00b1875142e0b98167073d0b9e51d881d1106208c51d88730cd21ad42c08a4b136a294c0b782e7003a03342ec850a94a7208c3cb89cb149f11bc2c04a4b8cd228ec43988230af61ad627a846e8cd3002c51d8873103a205c4118821007a00fc03989b50f221e1c12f879b003a27dc26786b513f2275c52b89f5149615f42bd8669018e1af42fe89f10dea26ec4ff85b913da14fc31f87050f5639fa525c00b1476208c35a89f913ea275c52b88730f0e27dc3c8801d136a097c40b8821007a00fc2d589ff0a5a292c2c084530d7a1bd44f687050d0a12046938da2949720740b788828cd3002c03988730f0e1e6c26789b504be28ec40e8817104601bc712857d02c6181433446b58d6a21ca51dc00b10e626d440e887d19da00b2439ca3b13fe18b4439801d136a292c4598a1293af002c40b882313ad292e005881d15ad28ee40e887e9467139c26649d78ba638924e3c16502a121ce00589b513fe207449088a31425056e131824a80f7056c00e807b06b6142e44c89f880f7002c03d815b079601c4285881d110209b4156450b801601c417782a384d20ab203dc00b079601bc01e803b00e221cc03d8883103a204428582a280f7002c4e383cb00de00f401d89b500f610d451982c3064a275c0d64a3380160f2c03d8435136a271c639887302b6007403780710546220412f84f70f4609c417782f7102e06b409089ff094222bc4fc49c790e60f2c210807b086910861e5842102da05a4441892d903a0bc2439c3cb085a0d6c4fc815b1d5116de0b4843085472194204428782da06b20adc15b00f70d6c03d89f884fb059c0a9415b801626d41e5806f007a00ec038827d05520a1c443888110ca36ac40e881102b627fc178842f02e2033c09084a114750a1e005836f0f2207c404382ef02e2352a13ec00b0796354c216843502b617241b7881d02d20bc20adc881103a2044192840880f7226c4ff405783e20bd2016c01d113e27fa014c82d0df1007e2308459183d003e100827d0dad00360ef81d91841002e6fa800b001e003400f802906aa) (ReplayFast.packedGroup 6 0x21a794c04f10e61d6a6f1c04f10ca0f141e1838900c228d426186029b43013c00a8f2892cb013c41783250dea368437848a782ce38aa452c965114a229c5f0496597c622a45ff4507881a168c2a48555019d103604a80fc85ff06546f1425985fe3caa0c0c47f0a4a1292007c32f04061c0c33e81e10d6227144e78c81183a04344a590250db20c1c185800f044e0b6c16f850703020964206815d00ce259282ec2990429416e1678017192a0d4404a8a9ca0b3227c5f2505791422e5282ac5b51a1d414e3118604a0a3213442b8bd8a09f2134600504d809e212c754904d0f0e21f4439878f02ce05c482782c50742092402b504f90963aa48208e42a09b212c754904111020f04721504b8ec21d6414a824aa09304040cb5047809e004c0088015138541163ac875f0d3e410e149824aa083013c314862b1a7a31ca754c04f1d5221fa716ce2d180533de101870d0db1325e24085bd19ee04c664b858e815b006c263824c812730ac45d80ad0262024a81fc0f9065140f600c80fe9c57062c715503b8e3a1bc281cc147074140de3da8b46926324c446c44178cfe105a81ac2a9086940ce0c880a4a0631d9429187f6a05f14347994d9787d20ae46cb502d87d20ae4187502b91522d22814c8951681408e3b28cce931701044c54f4588be3d1280cc2130de13ff61f48fed93623fae50a888e9fc71ed451c4fd986aa0c827c9c45f0b5e14dc33e8d0f1f26269270cc67f1c313f2e4498b489f43117c2d785370cfa12043808f93134a274c68788890da93e4e68389770d5a21c42b24f7988be3dde2408f458e0228e279ac5370b5e333a77acb3505722cca779c4e9099d3a565ba81e11631347668e8b169d270cb419e8b169c77016c31d4e2b813a054270dc7010dfa2e92695c04f002234aa6ebcdd7175e18545e64ded99f6181c2fe816709e618ea6dfc63f139135f642d833f9e1e35f202ac0b5067e01526dbc16f07b536d60278013002a00445024da18322318a6cfc29915a7013c569496790be259a6aec7071ab900961a0802498c31c7c77a47d38e5a386a0f1c76f03c51f461678c608def013c0b180608de71bdc37946358fa201e43e946318c62017431a49678a723de2142c71712cd009638b8284801b0094006401f804a007a384c0351d2516ee38485ba8f571eac7fe4c8d856632326c6c5bd1f952aae2228aaa9b0b153471d4a43867a290a6c0c7931f25358e3888f769a93217c7a24d2f8b6a3cd2694c85b1d29348628f8e2a8adf1a142b749a7905a269a540c703150133de3828fea949f19fc527420f8d36083a630c83118c1330e42c8db6994321947f64c998d3e3f62644c2911de51aee28a901884371aec10d415b8386056a63ec09d1f4131c60278013002200544f64ae3809e004c008801514252b7e04e8fe295b7013c008801500262aba13cc04f04f12b4e0098c70959f0eec6da4acb87d238fa563c8631b7d2b0e1a88842936b0b44412404f936a3524694804f1b3e2b7a55fc865110126d64da8d28957b16444204ab980820d1c1174ab5858620c407a834f06492a6600b80cc936b013c56f87911b19241602089051ad524ae414892a91970b0c5358da1002e3f923d7c723195d1aae05a833105b90f5e1f18df48397072c10a421f83f2330a074c2b1011b3f544ed408b8e462122044c32f03c23ad449a899a80fb070c0f8406d814e0bda034c2490eb5014e00b81c114d50146158830a809f2b6c697821f159e03a48148ac70d46013c0298051104e01a454c8af30b0615f42a6846e80d70c2c67b822a80d3087c56785d315a62b6c0288acb15721c5c4658c99011a022c39087c30ffd0146565821f159e03a48148ac70d462b6c03e808b011201ac0348051009e01b40298ae30cfa1c043558ad30c9216d42408abd0bb2232c55a8d6307ae00642a7846f0b02026406188251e6221a44308abf07b232221ebcae30d562b4c56d8649159616d424085d9156a358c035806900da014c1eb8f31158614d4411854b0a9a31f465a9023136a13344c787a9123231b469043d795b61ebc1eb4ac38bb21aac03480ff15c62b4c56d8649159616d42408ab51ac601b433380e901160224035804f00a63cc4066858108de110c55f8355141610cc56181511b0a21642ff89c90a7e25ba55fcae3157e32846ea4d6381160224035806900da20ac41c883d157e10cc21a8d631c6e0f741da89ad1e62255c688c2b11bd92af656586a320522b1c10f8acf0d562b4c2408adb0b6a192403680690cce19f4074808b011201ac027805300922afc54c8d1108de1534221857d15e620442fe896f10ae14fc30c89c9157a0ae41ad8ac3076a10d2688c5830af62054579ce5d0942033254cc0190a9e2a62355c0e9009e014c4148d330ba63c7449484a108de0c1600c80cc8603012449480fc843f2b6c1eb821f15c6209c8148ac700d601a403687af1e622ae469487211086344456d832b06aa0d7c55f8ab505620a14565421f80da01ac0349029158e087c57987af1e621aac182867d011602241808433086a36141d283bb158610246b1885905f21bec55c8acb03c2340c63d8341138a360429b891486030cac1aa8abf15723284158870306024092182cadb060a0f5a814c8a315b5409e48f820aa04b19f436b502380fa01ac034806d1096215c412854b12dd)) (q (ReplayFast.packedGroup 6 0x1ff2457c3591fa120ce7908bfa8dcf2fa43da8be68b7718d400d85bb0e4611c22ddc63510d6006c87386950e3a11b402f84e709da3264457863d0cba147c43f82d100f243b41f98833104a14d437390f718062ea45e585bb17f922be31a90e7003611b4273871d0d821a54168886b00f222bc301839503a608641f98e2da19638b287fd0f71806226c5f250f7912222545f150ed85561ff2373cbdd11362fd231ac2d110d601e437386351c4a152c1ca87ab21da1a5436090f7104943b643582d10dce18d42a587ab1c4a0e24442845321da197428b8c990df63f8e87988931ab62fcc5fc8beb178e43ec7f150ed90d618d42a5801b21da17f287ccbef15622bc45fb8b3116ce2d34007c2b1001d43a68748c00a1cb2f2c3248be4a0b343945e04e05978e19245f047ab8d3631a231ac6e710d601e400d90e70d2a1b0438f846d0c6a0174273865d193243e429a887f0c7a010c38f80170df61eac70285ab21fa416437d871f112643f65e38bf317f243ec7f0c7b51fc11eae8788ba918022f2c5fe8bf70f562c4a87dcbf309022e9287cc2d110d61814412839521ef20ac87ac21903a543ce82c8c009917322c5f4868517cd43c644990e9912a2f82702c07900ee39942038e051bfa0d7c0688126863b074c10c831d10491ba644b8b908dcf21ac8744635a1e21b0434a82d110d6006c23686e909ce32643018635072a1b9c0e950f190d6006c2a885fd21df12ec23650ed897611ba875cbc90c922f8a874c87f1149439e00d8470a1cb19245ed48ab915622a45c4507ba0f6438c58085b9175d438e2d685b3160d41ee5df8bab0b862c0a457c86b115e12ec83d48af90d6180c1c488848dd31b0434a82d110d6006c23684e709da180c290839509321ba40e948a5914a300460188af17c94386276846ca1bf051c0b783a0a1bb051c414886b0aa2180432f80111f52226c7934c2180c2130c6105039858a21ac3ad878314de3f1481c50db852e101a86cc67f1f591d7e5fb861517a1127e2408537093e0de448c475d8ebe20643ae43d980ba017c1ec50d783c20cf4115500190ce155c8004c3d8ab230f286ac3e507ce303a6b7c81f0d1e16942d1851b1add434e10087b90dad0cfe342833ea1a30fe421942e38e420b8a611c2c51845433e2a58e25181a1812866c6250a9633b443f878704be05940b78e250c0a30342c050cb9122225c5c950c993a2159429c8bbca18f01841e385a6a18b0b0448a50c390420bca860c55501ee16a281fc0c920dd391e0998e4684270b3c0088213207d42fe44183cf04bd42f607a8353063d42ee2bf8c79019942e6248803ea16f367c37a50b581f60fec19450b189260fec1fc90b0833b0fcc1ce4117833a045a859c3fb04f20b0c1a683f91a560c92858c013215142be3ff87f704da0aaa116c8e7130208b4252829d0a461ffa48dc91b11b942b620887faa157132c82550a98922124c008803e94af0054008801314ad32961098ca50b5112e625c852109da1142853c171019d31fe2518c7f094d429634d86990075428e53580cf00b607c2850c50f0929427e0f582f29f370bcc1788a9d1f360f1a84ec6050bfa063c333509b8a6e272284cc28b055921de27b8877213210c4216816d06be01841338dbd073d426627b887704da01840b3850b073a0a2416882ad0f02093284bc8610ebe1d640e8824a918f1ef446345bb8f6a1a142dd45a7818a0bc22d0c5a10b4d17b630a85ec878f0f241e38060a12b34cc78e816f09ea0182848d0910c01424e2a58cf9212317f40a384c300c1081e4a889170d0e081a644c76315123222847c7270da5423641485d3133d377643483c31bb9422e42e885b16e141fe533907f2113220443f862d1a79421e4328824a10b0f2c40b881105de22041bb827109ee1e8a841c88310fe41fe3cb8d3c87df2a5433e83ee9ceb1bc473a86f49c63084439545718ae20f441e98e308ae3208c40d82f520fe15c412f8884a1030e840c68152a0ff208c06582f4a0fb0ee41db8060a0f7221483cc3c50786018283bc88310fe0f1412f4c2d895a30b2718c81f00c2097c718507587e60c8273fc48113911bfe37f8b270e162f9a37fc6ff0e2a2ca2027c04f1cfd3c060278f009eff013c7bf4f83809e3e0a7e4c04f1f913b360278ecc9f33013c7cc400b809e002a6a5c04f1a9531de0278c769a7b013c69e425f809e097a3c4c04f0f1131ce0278c729a4f013c69342fb809e0bea66bc04f19ad100e027840299db013c6764c6b809e31aa66ac04f19a931060278c40994b013c6524c59809e3162621c04f18851e5602787949843013c6104013809e004a008c04f0021005602780149833013c60c4ad7809e2b5a208c04f082129ce0278a7294df013c53749cb809e272a53dc04f14f5299e0278a6686df013c1b74921809e248252fc04f14bd296e0278a5a94a7013c5294a35809e28d2525c04f1495318e0278c6280c3013c0304873809e21ca334c04f0cd109f61d0839b031a09f2839c04f15a6004400a8013007e1bca838c04f0c4e188c030506f8a9217542bf506d819205ac0b68fd1104615f268bc67f1a2d41ae0278d3d110209c417a4f27809e00547934d3b8a36147c69d506990ce1d62833c3e3172141966408c1d19ee202c185506396b6080c5ee4fc5809e3f12830c27304e20bda82fc0c506b2) (q (ReplayFast.packedGroup 6 0x2fc052431d85d60c742a591331e4221ac867814f0712051c44291590bfa36341fa83f321b643fc7f1c4530df6199c61d851f0a361444232844500c224dc5188fe2a1b7197400a8db51fa722544ff4d8d863a152c790886b05d6433c0a791590bfa18f41c488850726051c1ca913307ba114c8ae84071346436c03c828d00e21104232844500c209d43928e2d1e12415c64581d521961bec3fe81f30a463f4c8868bcb16ce2ea45fb8b311626080c6c6510da21a225c50b914ea0371ed444747258a9600a489c901b0e494576435854b1c5a20ac41284451876456e2e98c1ea2b3303422180729e4334d47908634a2af0b0c17951559d2a2cd2684cd091d71454e2688d610d5a44128a8c0951fc940de81b8b44a29b2ff45b38b4d17962fdc58987b51a2245266b3888e9eeb120451c4f21863a44cc790914508113c868a690cb063a44cc17583dd08a61bec8a4863d22a215dc8a986670a3e144479090ff0e4217643fe82a90836021c8848bfd17962fdc5898ba90f6a3dd444751538ba643fa8a8c04921fd4526899854b21fe1c844158f6d1c5201242fe85ff0aee20748a4514d863a44cc8a68404a29f223c5c787b5171944ce03b9132a29b451431a514b888212528a4cd330bb220fc192809d01fd4516146829b00f245128a3cbfd0f6a2fda8a2c7fd227313b4299431d863a450489c514383e609d28a0c86b10fd44e689c8634926f209c49b513f8b7e2efa89cc2eb063a44e487f886b06d233ec88f8c9708a61bec390847108ea155c00a805f0bfa197428f81f10c7a1ff415583f31bfa43e47c9c8951f262eba89cc31d10d633ec175829b07ea0a3487386050712221c64b87fd20ad0c7618e9138a27b0b0c510513b91362f8289cccfb223e34ec67d86050aae11c218ec863063944de2ab855900e50c7618e818d1a75317e00a801118be11ca18ec31d19f617fc0ca840508120bac87f863d103a325c2388475002a017c32e851f0c6a0d5486586fb0e421ff402481f11916106c2d582ef225744ac896cdeb177544ae7c98b7f17522f2c5fb8b4d0566448e240909a9f2722545ce8bdd17b63e4c5df512190b221545bc431d80ea33ec18e82eb21ce34ec30245bb812e16ea873c5570ab201c218ed0e710320c7414b829b10221be439350e785360a3464b87fc9a7711c423a801918bd325e2768474863b110423842eb863a439c899801305d621ac69d9121192d34ee34a86c12259325e175831d21ce44cc009886b219e0e2444283f5051a0a6c00d905711571ff4276846e85d70c74873913300260a34149829b04f2152c00d82eb0d2a1b042358db903a644748958c0d102e0b1c16690cf0bfa16ac69d816502c218f44429135041e448c39185d9107e174c21a8c971b0622ac89b4c9797522ff45fb8bcb18022c4c64b8b66a26f2fcc5968ba516c62c3c5178bc6a247004c14d828d0a66448a64bc0df192d44d62ca8494a26706540c68cf90bfe219c60642eb85d61a7c4339124a257152c00b912b223b206488e42eb85d60a3414d801b08de13b4898c7fd0e4d1c963fe8724a25715f42dd90ce85d71a6c18e8c0d053601d4873854b0036005c237805d00be13b469d8151219e17fc408820f092a16542be913103ee0bac4224d5b9ab644ac5f7513190c62294897c28d05361ff2890c69f2249439e18e801b2242439c34a86c1225a004c0a681950bfe3034261846ca25b0b4414b8245848a074a82bc6e920ae3002374c8930dd144ae5fe8767180144a66b28c52a2430c748905127909a21645bf512585360a4c3ad51238ffa2292890c01b08e211b434a86c100ba139c69dcd3b223f06540c685ff8bfe206c3014d3b802609e469d8293223b20740e94d3b802e004c13c81510526181441181d28b77058c0a8431d80ee0c7403c84050b7634ec235910b2237445c31a5119913e2d2288bc72321fd443e6038ba7179216d45f14d3b80ee0c7403c8409059a10142dd854b0036005c22986fb08de017427384ed02a238942ff884b1022219c431863d0cba147c69d90ff1fc60f7422986fb1e421ff472e8845083603fc2bb832505e207e48848ba917de2cc45a68bf7162607841a0910ea207440c877c89517b516ee00d90ef0b750346093812902d2034288ac6850dad444e5db8537178d44068318b248b77439c2dd8d3521e71c8c31ad0f121e516ee18e90e700ee01e420486c10d2a16ec880851f20d218d2885c86314b62212883c34d05dd38c65b7853716d918d6166801b08da38c431a510180ee006c00b91072202180a883c0770036005c40d85ff2203054402e846c8c6b074c02f824e8b7701dc18e8079080a294c87f431d80f221ac16886350b7638942a5839522021a54360871d0639440643585bb1c4a0e24442854b0c6a0b4400d83dd08a61bec880872108de017c27384ed193217f431e865d220e07540e381f7104a3f4c41590cb22162ea45f78b3116ce2c4c5fb820322230ce4887c04104b1442e885910d991613446b086b12209441e435854b0bfa1974390851f0c7a32647128389110a0da41ee86fb220e0fcc6fe90f9109a4426884910b942e223c44a8efaa21313446b091032209441e03c90eca207322c881510597d22f045f38b9f090215ba881c6b10fa62d1c0f08b2aa20321ac2dd8e250712221487f50cb909a21545fe4f21883e) (ReplayFast.packedGroup 6 0x46465d98bab175e41545cb491b97be30a45ee45b782de16da0f2c91b03c9463e15c8b64841f2b6c1078aaea31b025401d518b8eb20a543b04fff802236d40098ffea313052c0375165a2ca433c8a2857ca30f2da41f18b4ea30b169404a8c1ea3071a7c1208760a2ef17f48a286049deb2f2c5fb8d0f175134de69b8ef4841b0c8c190803b041a34aa8b0c3e916a945160c785ba862f0c5c69a50dd97522fdc5e58e3511d635966b2888e9fc70a9c3fe4e3596fe0fa45b34e199c6a0fa470c443f82562a7c21f81269c3338645ba4e359c6a2d7270cce1916f138d65b08e351c293dae7b6846f09e617f2656c1e116990c5e3128cac85d700440a84275802e07c20f9c2eb09e60c5c43590dd1ed6155c22284731a4207cc36084690e4646048b0805b04ea101c6f7863a95cf2b9c3d887ad17e12b9e5f987b517f109d61fa82750786415a0f9c2eb15ce189431a831710d643747b58557088a0bac573918120e215e42398d210036451420383b71fc645dc0f9917b86b60bc27f1c2eb15ce41c418b886b21ba3dac2ab8445230211cc690844308824514203857322f21894313801b00323f8c8bd5161946a18d27b5c2eb09e643748b88f6b0d721b048b051798a96423441491790b494606165882b104945de1629176a2e31c8c23750dd862e0bac86e917121fd09d6149828d04e945ee2ab886b0c0e0e541c482750fea45ea35bc3fd05961ada239c4450886155c4358761224a302c1ca8607032a11ca8bfcc4122dd45f61218760a2f709d489787ed0a4200528bcc65d1a5534860ca8d209dab3b545e0517785a207ca8bacbcb169a2d9c6888b129ec70b147b15173832234aa8b8ca35078633b28b0d1611ec128b65b98b4f16322cd45b58b7716de2bec10186490b6a28b28b3c5f120d2147c3eb51638ae63342821d0ff078b297c8b74317862e0bac1e285f32086459c8b181950cce01e42028a5f21e5458e39181950be6197400a90f322c60fe48b7d16d17c222845c4516d913e45ae4518b90a2cf0c5c1e2819505d617cc8b390ff0cce01e452f8404a2cf0c5c82183c5032a0bac2f9865d002a44e487f916307f244bc8b3916997fe227c5f15167913a22645c8516394be0c9a88bcbbb0a6e2f2a1e2c31705d6410c00c855708860f143038863222e43cc1e2860710c6229288bd0430aae110c1758019078a181c4319116a2bf05c40b982f4a0870bac821915f22c3189431a4f3980ee3ce28afc2eb2086189488bd117062d410e66882ea93332edc392cbaf11662e0a18ec99913a10c5e175831710ce0c740ca85f122c23dac60584738a3e005218ec31710ce0bac27984751eda11bc2a586270c0e006418e431785d62b9c2b99043032a437423982eb15ce189431a90430cba065417584f31f122b9c2a5857321ba20a42d28d2b051a0a6c13c91390be641c451886b30e4a0c5c1935043a1ba410c17584f315ce152c2b9862520e23db4237801900360f143038635102209448ad82a9108a128420c9142a2b7442c899cbe52263228c5ca510b912e22545c450dd85d62b9c822c62521fd410e17584f31f122b9c2a5807905360a5c1468c0d22723dac00c8445078a181c40886f922613dae17584f308dd3ce603c84089adb19ec37c8c8a9a4301dc0c68c0d0c0d2b9e17589f989e611d2239c66700f210140248408878b059c18ec18d02a10bae175831d10ce11cc57386b90d8244941e289f908d2152c899846b1a42453c03990ff0e461c7c3eb8db904860e440308da721ba199a690c54b10ce449461e909319f201cc1218389072636e413a8da70fda1b8c3eb43c59e720f0c1e2838700c2139c3b049f993f211cc18e886715ce1ae48928f211a42147c6b690fe93f30c742398f2113f13d8e7e282f495cf11cc18e886715ce152c7b5888507860f141c48f6300c13dae57384731ed6410c18e82eb0df644cc8a7863d0a96219c1ee8f6d1a4218143d4851f072a00546da884d0ec227d487f867b10261a5c638888f142e3584475915b14ad410e239831d05363db46904f6b95ce152c18e886720892b9e239831d10ce0bac67d911f0d6a27e45738d210a3e00542384d2190ce41a43ae881f072a1812573c29b181601c24fcc8670bfa17fc40f83950ec111ce18e886708e61ae48928ae7226611ac885847315ce11a41759133063a219c35c912513f23484008915e9bef1c8c87849f98a96219c8928cf90bfa37dc0a884c900b6059482188851b72281444889f91adb1c8c6b64ae7863a219c23986b9224a0bac7b581951a420054573510ba21610127b5c31d10ce11cc35c82eb20022b9a6fbc8670ab237dc0084c5f831a01bc2ac860095cf3c848b1846c88e72b9c175831d08e644cc43391651ed60064008851f18bd3dae175831d08e644cc2a588671eda18140a8805d00b61acc8254c5f9ed6317c23751658a9641167b685fc95cf0c74433829b1ed64582239c86719f6447c8b08473226e17f4690851f15ce317e02f904488e733ec4338c5f002a1814239881f22c7017c8255161853638f4822515fa1fe1c8c017515d90d630f48ac85fca29f004428b86b590d6156435a431d9a6a0c7263bc2c3069a31dc177511b8b52167c2eb8c7ca21b0bbc17b881d0b7618127f3cb771fce2c6218ed11b0639436e3ea8ada9e43139c221846c9aa72d5c6a98b209b1b)))) (q (q (ReplayFast.packedGroup 6 0x396a886c63d0df616ac41f842f1c66175c8954e5ba2b618f4422835f145a197c8ea4e0ba2b611042218557003600642328723009e4594415804906aa39842e991d31c16181440e8322809f0f1c1ad8e5b009e07c488651658e421c8c31e84530df645942ec85d31459459639087230c7a114c37d857d22ca472c408835f239a0a9c516865f22f128b68658a2ca3a7379c70e483b90d621fc41d51d190ce0e3a41dc9c70e421c8c06684450886155c22986fb06d221ac1c7883b1072460441282c523a120ee8ad89c70e46033400d883b08ea017c0f88dfd0aae110c4358f430e42110400c81f308a61bec8e9882923ab0c042d251d386d218f43338079042e3e4c87c82cb10563f6241dc0cd138e155c221886b1e8618140a3846500c220ec2e98667239e0aa48ad483b819a110c2ab886b0c0a051c23289c7003207cc2be915b00c241f41548af3107610b28e6c5b715e5448e5cf8bb11782448c5f34edb90ce462a4e3c0cd0886155c00c8edb21fe218c3028f43138e221a7ddcbfd17ee1ed486e45cb972e172c5d74f6b88620a9c00a4edba1fe221c1dd889d913a2e4c4518be2913b227444d8b889c5f2cec0f08b1e99f7341c3e947718b8a2e72360c5371a1d1ae615591ce871f155c7a18edb23160052066c31710d63dac67d887f019a30f42fe91cd071e45746068f6d05a21eac11f80790d821ae21c7c31709ce45c443581f320ae3eec1db8dc0819b0c5c435887f0c6a0c5c4358f6b19f6114c3b8887f071e3ac435a8fd305a21eac30281471e860da40f986fb0e4645c4238805f09da07dc8e9839b07b6033403c851f1c5e1ff440981cd084a0c848e851d390d60da40e8918123a343e4881d103138a320487ac89517be44046ac8bdc871f07cc18b91d119f643d41c791d523a543d63918f6d0d6a3f4e7e98a048d731ae471750118d722092717d18121e9033671788131cba033469986669f77139c8b8802e8bf7307c61d438f83e60c5c8e891d31eda07cc18b91d119f63dac43587710d721c7c76d838f1e42404427385fb0746369c83e824310723eec0b78cd6a3b31f5c38f8f6ca3af0e5c3b0494392861d828eac86b0bf60e74169802ea3a71ad401751d190d632642fd88aa9b5b208443585fb1b5937061688dc0a0230b4c1c5807120210e3e4358605071e1d82455c2d11155473e288851f0ff9473643585fd0c02139c0a380609a1b343446e51c585a620928ddc51b0a3e1be28a0c23f03a53dae2a58f6b08e13e8e1588b631f0e2c5a7b5c31710d621fc8798cfa9c2f0ac46ae4dc591262fca656ccad16613426038807300de436a67dd0ff22820c5a479d19516ad22ae12483a28ee30c5c43581f3058a33ec3b884f30af241c47e28dc51ec51dc667d854b062e0b1443591bb238a1dc42bb85d3107e20e47b68f6b05e6209435a81c718751dc618b886b19f6152c8dd91c5117a0b1422986fb0afa3fcc06188ab0e4231a43d5801d13d21a5c4fa89eb140a27fc4f887710a5a17346848e16915733ec2a5857d01863fcc18b886b2376471416281f31eda11bc7b5905311e622ac61d48f39052197424b8fa318fa1692455d1bb062e33ec43588bd0a9647147f981f30afa3dac7b68635019638cc237805f1e86199c03c851f1156071c6fe915a91570b14412883b115623cc15551c5858a1ae4360846b104a20ec7e451bd858a0ed445751bb862e21ac45e90fe99f7334467d51ad85ea048c1774cfb99f611c2802c61b176938be00982451c5e0a2c3fe4cfb862e1b0467d87231bfa21ac45e90569f4730241a891a304190916122801299f70c5c0f98cfb10d622f4360846d00ba1ad471682c5076a3e8c8025109a0d2462c3eb4cfb858a21ac2738cfb1f8a1b041cd8d891ec6053c37b8243047e456218bd1bb062e46b4884914d8e4218d2888d1a301fd44268d691c5237607cc22986fb0c6a45c47b6805d09e644441ec91090bb220fc8ad91cd085d44262a5857d22ee212c408886722b601245798e5d012e46f42ff863d145b4534516889522120fa45ad4e1380f2384a888cf6d22e2017427980a300be114c37d915b06b6472c2bb85d90ba620e417981d5203e3e948888b7f17ee2ea45988b671c6a2f2c5898be50902405615c9014a22322545ed8b9d17ba2c945838b5b220244428e6ce331b7a17fa051c81d0145472e2a5857d108a20448bb51c3902e20ec8e1826f05e147263909056a38f223c6bb8a14a38b46ec238514d9c6a45328ddd1bb10c643348dd886319a221fa8e1c81710760bca8decf3d237a17fa8e0cb151ad22cca8dfc54b22ee433c60680770b75405619c9014a37b197c32e840d092e16926c5c86723163b6c6c551bba1e646b28dccbe716522e3454a8b44a36f0b0c1a89157104a071c54e51b5885a10c41af81aca367078429b85ad119944fe7408b99227e2eaa8d8c2f505de0d7406740a3904618147a180a2a35b46b487f862519a146be4bb89d087bf080c1ef51ad9a6a43fa8d5c0df1ced39fe29b85af1cfd46a628d8496813b027401d4cc58aa233128d3c81510223d0a8d1c1932345469644a8b72a347062c2ff51a182c2028a76dc86709923b6a8cfc165014546765ee88eb17390a065e18a07161508ee1c1837f050208ea6f3c1651bcd466e6188cf6a3330d8c0925197890233da8cacb531a1e2d7a8c9c2b91391) (q (ReplayFast.packedGroup 6 0x2c845958b150a6e483a921cb83166e35ac57e405596e62db459a8b6900aa2bea920c519099d48fe5e28c4d161948f65ad8b551666346457c523b968619f45a2523997220e9c5a452378a3a14642288072a46b1a149074ebb8c4e41c43c48ebb04c636e2544c4c9151104a60c3819102513c0e15c8f02a3e715648f942eb8d2245920b0c18302c20baa919c4e90c0d474642991d0a46329bc8b2520f90ba483a03fcae100fe2b22917c013002a27aa916d22d173d45362fa914c83cf12ac54e82f303ce41c27cdcf9b17f948b65f38bb10d822f02915cb7716de2dac7188d0e871f1a74265838e89bb016c26e5229902e0bc2546c557151903be077803a803f02bc00f52278c4a152c431888310fe0f0469e84f509d648968bb84aaa44721cc3158863244319a4441521f829e01ca72cc8591cb1410643190411d5126e64498be08c4301344dc8620a43b09240e9521b82d205ac1784dbb9b762eda90ccbc711262f2a799c7fd1e661d72862cea1218a22da90bc78323f545061689140a42b0b441d052138562215433e81e1065e314c75589d2a4230a4c1ce520f856624524b5c2711f05180e2fe896b0c0548364ed920b92ae0c32904c8630c4a299c80b887f06de272c0b290cf0955481e79e84aaa40b1e641e688869f5300547d44e3d94de1f1c71e5203a0fa0fd42184eab9a0e0c0c75589b0a38b005c0674d059a0a4712900c54b0af547fe5b782b3167902165b982b3168101fe042807f15a2120425251e985960fcc6a3d07d23d115ae2b58565016e351a3d2c4f50f4901b60ea806ca157219c00d869d215547f622f8b82a3f7130c64c509382e20182819c867212530f61698c3d206600428fcc8670d3a132c8b29171208947de0a38606a3eb1544433814f05a630f449e83a30cbe091c00847958d3e0b443ca51f385a630f28f8c7bf090a1b52849d0712125291e4188a46a3df0b147e291e89b4300446d051ed83b208ba8f4c867073a0e6c0a391e89f5721647d54a8d8d3a2a328f5c2010f8240928f4c24300c101f6131807ca3cf0eec44351e581aa0c928f1cbf31ab22fe28f0d0b30645477e5bb87b516f147764f18a18a3b703b401d5179818a0bda26ec54b019645e2032c065132a13728eac0a90e11474e5b38e35189547461d682b306f9473e1a1834b15ed137625184a509ba14ba8e6c65b111d033635e80cca3970edc133839a833b0b2c0ce51ada0e233e28d1c4cf0d6946665d48481179545fe00a84c58726131430351098406314c1588c331565348e1698d22a0d3132c22890690a3a44228bcd0710b0130f60a78c3d1f720e74303907102e613a431d5103950a440c0f7435986b2431a793c0111e4d45c63e382471b71384600a8d2b1c21459626487c520d138761fa8e1ca2a707b47b1514d9f7241c271dc0671272068a3b8c7b51969172e02f8e3a8b83172c2e08770a2772c945ef8c5316b5410e40990430b5144e66c483a105260932881c26f073d410e3498695007534ee1ad8a9c809f0334821804f09e634ec312914ca08b155c00a814d0c0d410e02784f321fe189423a90ff10c6033438e9042998b20b46624d359da228d2066c04f019a1cac2798d349f7f20a42d4472ba1fe2274529872a9db7010c8cc4a2d9a7a46b21eccb2117862f145ab8203222907ce58f820316a9033667d83d9009e18942b980cd09e6114c37d87231f1242340f9881110ce21ac8ad80491cba128488190e5145907ce1ec80cd009e13cc391917100323db431290710c4e152c0f986071db63efc0a8807700ea44e43ec8a3122b53efe8ad82a920fa10c4216835f1b793b6e1ec87231eda152c0668607009e13cc35991710c4a41c40f98c0b184a3b6c3e287ed04ca00540c1843122b5361633e88ea8b4300fc01d85a09a771c7c23a4445977e2d047df8b06819b111402784f3019a34d61808cfba2fe18d2180c72308e90336222804f09e615cc2bc8625229a0334414865f22b618d48b8801906023612066c04f0c4a41c42f885f309e607cc8ad8635019a384c15486b3239e44e43338a3103121f6421882650ec10c5e83e839e826335ec2408130819b013c2fa85f303e611a48388317019a3ee41698c3a938f2dac58e8ba116a60f7c5c04445a1fe11148bf4899913244ea222d0ff14a622721ecd045009d0336168823f0745013e0f980cd088611144e391d11a6a0f6431a84430aae17f4408881d1096006c8ae85ff0882114c37d87230e42322c0278d3b00ea468c10b8cc5065233ec7c9d13f16fe2ea45fb8bcb17ca2d9c5dd84810c920ae484d4cfb9f2643d444a905913a633ec5ef4eeb9f762d32027c4430aae17f4408801b22ba17fc00c8eeb08ca456c3918e5d009e3cf42be883f1bce10bc219826b00c144ae6459152a21b197432f8014a04320ac81050e38a3e1f521ecc3d90c69401616288249f772ea45dd8b3117de2f940128b129f3740145ef4e5b858a0ed41ad8c969c17382c70a8b469c17385475a8b2a992f0e6c144842c90772e8c5958bc5168e2ed4586853721c606e21eccd351076271c3908723019a110c22291d10882155c00d801903e6114c7058c9707b211d270ec2a708610f6602e8e1d0c0a204402f81f10146456c8658c8b0c7a1bec1ec835b14d63e6c25085d702363e4c6648fba87b301748ad90cb19161bec1ec910d0092) (ReplayFast.packedGroup 6 0xacc7bac8a3166d286e2c3872714a6493443186fb24e249cc50d8883080621fc1d285350eca3dd493bcb7324eb228c5b44f75a24249a47ba90c3963a2ce45218b809eeb19f422f90c31eea3eb415990369437294c93888630c1218ac60d836f143549ce9388781202e220430483a5183549c65c588a317b5306e89f867d24d2306c7188b6b22aa49be22f88cc9837306c936cb9d24d7228c5c04c1b8cfa117c86189d114ee12044cb8889183549a65d7926791462e0a932c89f17b9180e88f8602a49b161c92d8726a11f496c4318c4106b63b3c1e58377210a28d4847827120c24934177525b90c6240451a9082a49b0264067522f865e0d0457c520d8d0a470e78788eaa33b1264290515788be3eb280ac8290aa218042fe86bb22353fce27b87a6990b2edc5968beb16c62c3c5a481e1016a32127ebcbdf173a1a146334045808a1b523b9d18d1539057e29b845f0b5e36147ba89d30eea1dcc0af4f45802248ba51cc1d5014e455a2c3c635037706ec501420d912a2f720ddc1bb10ce1cac39186fb224e161c5bf8a7115622bc45d48bef166219f4106854b249a2f948728bcb090216d48ad8a39169a32b415989c90a82150c6868b130bb239849068b669a1b120402083411ee62714492894112f633741158e891a4a129426f8d0c9473152c5988b7f10ce45947f98b671c6a4054589420d8e561c8c2c38bef0cfa2eec395872317de2ea45bf81bb224e219c37d915b041a2d3451c82b30a6e3eec5e585d710522bca51ccb4d195a0acc7a2420d8e561c8c0dd9127147208347c945878b0e456a21fc0c906ba176421f45878e561c8c877872b0376219c2c3924d0e461bec44a8b25173a2dcc5df8481238640a48ce910116b632ac1978fd713a5467644a8b9d09022b6454d8a590cfa39840248b070b560d045538947128230c47b988892339470e592854b10ce1bec8b28ff322022d6c5838cab07d2470a926c8290ba62bca906c32f19ee482e6bb89d2a387037c19c920c9fe7152c72e80c90bb23fcc8e19070a2cb20ac2b751119b62037c19c920b135943764a08a94a1872c845c28b3d067a0acc68150ab931e2462831c35b078e01b27d2c3411a053d1648a89c518f534be22f82fc80db117c67882af122a27144cb8c7b00da15a2678c45f05e20bbc05381d519e131de0e0803c8b0f1cac39181bb10ce161c33e910b112a2c945ce8baf16e63e845df882914722bcc81480850bae0eb46818341160d319e5928bbf175e2d6c2408537249908361ad88670e4620ac02482c30ade176c40f85590aae350c24c820d09921f148b287ef0a41083616190b304192bce2a8925b0b4515be1a8856e94731544414886706b6198c2b78a390d76181c2fe81670b9629bc0f890ab209600fc04b90c29473154441488670cc637b47df911b151a229c300918d0986172c31d8173010d161e395872321dd15be33182c3236e20947f2869d231906ee50181bb0e561c8c64590cb0df6161c5bf8bfd14e22ac45788ba917de2cc45f291470ade43945e590dd090216d44758e611ee204c46188b13128225ec06a8a190082223c2518d2f07ba3cdc22e8c091eb22d322b7c8290ba633cc846884501aa11dc195856f13b6255c73b8b6706aa456a2c3c4d724be456c3da86fb0e561c8c0dd90ef0ed6322c2a58a392196469444a8b25177e46747ba89d313b630c42298d0713be255c50c8d1719ba319c0ea902909520d6c54f84dd15e6418c5ad83e9057240b42c3888e95e7398463b86230bfe44440a8818d181128e6679908d08ee135c2e988290ed61ed451c845318f215fc04a889515e6225c5c441bb8376280e5ee866d912a2fda0ddd15b0e561c8c64590cb0df606ec5bf8bfd17762ea45f291470b7e19b487287d395de2f2a336cbbb17522f942df8bef08be2cc43368b6705fa24a4589466d90522f945988bef17522eec1aa8929162619b45a682b31f7519b62df845f0586232c0ea8c7b138a273447c8c8106f2356475c81f90cda280c7d241bb8e561c8c877925f0df61cac39192631bd6154464590cb0fb606ec26bc89517bd0bf602083e906720bf20ddc45f10521dac3da87d31e8a27144e6803708ee11fc23d8c8118ca0de42cf8d5918ce1cfc44a85ab0bae06ec5928a5916e6135c58352639bd63e6c92fc89517393e6e89f8c8b1f362f04373905915dd3e6e22f925f178a2f7c7cd92618c9229da92fc76b0f6a3dd492ec895177d057e4bb815f13a1496644b8b829c3338645cc8bcb178a2eac5e0925708be0f6448387d289af3ae486284d7132614ba7fdc01901f93c0e5ba8e591685386664590cb1e0649647fd8e3511d6274c6188d071c32458429b845f24ba244a8b0d16116d9057e0af8568a4b7167c35d88a69e07322c86592591ff623ac92d89d316fe2eec7818b669ff72c745d18b9716d62d4c29b8ffb18a5496e47589d313b630c44ab8a19111e496c29b8fa1136249765ae82b916e9496e5b68b5503e60ae418785878b0e244a92cd25324aa477c3da853709022cac9268b60a4af1ed45e252558f6a2e8a929c7b517694946134826f086122c63cd862910fd18864588b8c82bf057c310524f865e2d2a926c2b924973c3c67b48a78bfa229c303433f85660cfa2fbca350bee1e3c8c152498ace007e05b801ea48f1e740f486caa48b2ca45958685163e))) (q (ReplayFast.packedGroup 6 0x17ce2f9914c9cb70fd472d519f8e0647aa822c86b2089446e2bc91be98bf065462f4f0f9052446a122c2d1048928462e38f0e8b8b17145084213905e084a610c8671841434e34290d2a12321a484845ed90a217b26a5c8631a9538f602d8e3c9513219c54446c18b5e1b022fbc8610bed45f6434917ca087207c8214a318f3228c28a7d14f200d42561399094a02f218480b4d6f902635ba86fc86b21bd34e634d8d38a16b20c485a4fdb8b6a3f6a829c54b20a53ca64308f28a27b1a5492351358c4a4802691c86b1a4537064348dc0915721a445550cd869a44f284fc51b22693c0643190cc9def0b1c84f40ad80f202b245ec865117936063478d8094670e348cf418383064682226c44314650f161398f0082f31e1c77b413b82f204ea175c77f05d505460a8844d078a33548b751738d221e1c36291730d8d1aee35d8fbe9ce741ec8898bc7161e3814739428185022d7a516c8290bae211a1e2c44d0b0e0f14201c41322dd0f16226815110c628b41e281510b0e100c40a88411086218c43f888304e6154422687a314be36a41ae85da94bf0d7c2ed4a2d889a054443183c502a218a42268587252a49fc1ae86d314be212440b8a2ca4ff34dc8b789291c32227c93f529582a2113494a908f22dd4a5622690af9a6e38643668ced913e22c65f58b49161e2e940128b2c8d9b37445db444d82a2218c2c3844d2526405a286c86319da1e44458887f0d2628d4137826b0d9a4384400444d82a2161c9498a5310c621fc201888306de1e5c2ab81650bfe113492080790a1a42ba949c8630c5218ac51a836f1102474e13591a49c3338645ee51a59002144c299519b970a228c5df4f759eea2d027afd20f128122c643188b10f220bea272cbe91746340c595415189ca456c1aa815106be0d6c19585870c6a320e5018d37251a320c5b38b3117fa2ea438691d31acf30cc6294c83940634dc8148deb19060eb48d24c83a05222545838b9d17be2d6c5928f5f0d0a1ed43868c8292eb359c73b44e592ea1392888d1110e1a1c145965111974a1c1c58e502d96b60f7c5924f9996da2ecc5d58b0116aa45845cb8b1f03e6037c240902d2222254c404919a89cb139431a4d558a8635526a0c8670d2235027c9c1eb1f3113962c3815122b63e4c1ad8caf09ca204c86384110c763f5e27986c49f27456c2c384131f25368e6d18af49f2718d47eb81510b0e449c9468bf717fa1a147c94fd78c6a05442c3928d041a469442688951fad4a4614d87d8a51f1ed48e1528d90ce1a443bf86c50d8e3c847a9522990ce1a443bf86c50d8e3c840f681eb209545ce790815ba316056c3b0503182da065a24fc5af0a6e19f424f4ac390562b0a6a7c2b9066e353a787c3410371127e787849e9907320c6b44fa193722f920a8c63502a2456a666c26f00c105460a884e51f420cac1aa835f20622f945ed8b7316822c945ad9101154e0fa46668e3ea06334dc8b94fa192ea48a45f28bdb175e2f747d08bbe893f14dc33e891318a2117c3808d85093e1ab43d490309f433e845ce522992ea48a450149758b0e25d2914d229105622545f7867d2517449c7c952298b0e210a272c587195e0d6c40a88111052212430085fd0bb648a41e384c309d6139425d87f710020a3c3ec5229a45204842dd818d085d4a268d28b7e82a305448ad52878cfa498622f927882c32d4c5ab926116b905462c3841302c205441ad835f1a6e280c8b98e1997b62ebc5a08b2517be2d6c69dc7032425327627b8c9c82a3161c4218829109216ac0b08c8b2196104c0a88d37140638645289059224505462c388431022205c40a8161218e18ec27b84e909de181c3fb8801051e1f6403b85bb02a2005c69d4c9d89de20020b0c5870826327469b8a0302c220a4494884306563bac8b98bdb175e2dcc5a08b25173a19f41d68d02a2e722547754c67875a40a20b0cc9d0b0e104c021816106be319c7ddd0291699319e69b8fbb041a229e44a8c6682c3219c20985cb1092210c2ed8813102a45cc31d9231184213a43e38607114e05846e5cdcb024945ce0d5817302e210bc21a81251e720a9c8b94c9d8b0e104c1ad8c9d1091431e1e48171245132762d58587195e20a440b881510260d6c43385cb0c12178402185db218e01743c184e92462462c30388a702c204940538a03225a32746334ef58e1a2c9a633cbe517b62dcc4268b9d0cfa319a64ecc9d0a6e22b44cb864f112a286e8728ef48b0f161c6358a1aa50b2604253524d971622cc5ed4d75968a2cec5a18b3d1e6a2ce26afcbdd11662e32579c845024a176a52fc8630c5228d469e82711101286e2c388630e56286c52f872322dd03e607c8fe494371cac50d88291abe493469b858710c61c9c80a8af314a618ac2eb927106de22041d28d7517664a0c5ee4d75a4e234dc33e926925062c945ce8b41171235d4681528391462e0458d8b37004a2bf293fcb7b17e62edc5f588590cfa43ea50dc5870e4e286c93f528191462e3274bca5915b22e740af8bbe9abf357c74b50fb974a2f842df8bc71c0a43ec84d4e978b0e3a5c5f9927f94a649f65c6927b91462f7274bca1b0e563a5c2a8924d0b0e218c3938a53080618ac1b78881074a49c433e926924ee49cc936927b164a2d045c48b07068e340a93dc8a316362cdc0128e62a4f33e2c2b25273810a) (q (ReplayFast.packedGroup 6 0xfc47cd835b106a0c6416283b502be03ac52985ad112a2fbc5d4867d0e0233c21f8cf9b02be294c50183f11f36057c52980eb106a0c641b48473225a30f45ed8bdf17ca2a063da876b1ef22e72239cf9b02be294c8968f9b02be0fc452980eb08e62f6c5f28dc5173911ce41a8319059620ac7cd83f306aa0c8c06a91b703f2057c52983f101d6322c20985ad0a6e1bec7e78481112a2ea21f8cf9b02be294c501815f1f36294c896815f08e603ac7cd8a530fb6102c41a83190a6e316c5a08c2f15362f6c5f28b5b0cfa0ac44d88915124e253c4e989c5164a44040f08703065e467c5408227060e47c41f8808298b7057c23980eb1f36294c41a831906d230f644a8a1b97de2ea422f90f888e720d418c8f9b05960fcc6a3878323f620ac1aa8323236e21ac0248e07042e01c407685da82bf18d423980eb0bc221bc50d8bdd175e296456c8bdb17c2316c0af8b9c943730dc41a831908e603ac4358c8b113e2fcc3248e0a88e73e6c175ccd50c6903ae7cd8835063221ac5398a1b1bfa0ed41ad81eb03da30f439187af1e4a204c72d80eb0b624a240a7879319ca1b143fb846700e61f62075c1ed03d60bac1ac877f08e640e444a89ff01d63ea281cca0501d636d2711c4c9226e181250dcf9b187a29cc8f9912d1e4a14dc50d8bdd16822f7c5f28b2516b60ac442789d322761c345ce4a1b9e4a16b444a853721962fdc5a68bfd16ce0ac43428919131e286a6f6ce8b100130f67cd895994e618d2239c46708e647ba1c3c2c510d61a7c1248ded20721f14009814d0742485c7e242ff8a6e2562075c14f0ab20b14435807701d630f41768d2305fe0e1a61ec14f0ab202947118c3c81d702ec07580a49bdb1f1c1239038870f053c2ac82c510d642447808607070e130c84982f09b17155c2658d8b20d2462c8b38deca517016c0f68a4aa5133f144358061028e16c293fc35d058a3f147e482f103da031403052638d96013c36352299f7209328b2d16522b546de41582cb06414596286916e86b31c8c1ac433d963e0cf45aa81f305622aca7cdcf9b22dd34d64358d3510fd417e7e58b4ca057132c822500b89961d8a7f9c5cb1fe53e6e41a83191eaf21ac8ad8ecd0c5218ac83c836f1101381e34e900a803f007c16d4dc58e023e6a453c8a31f510f266e28bf686330c6493f91b717c50d663488f5686330c6493f835921f6280c93f831907920d6487d867d0d0a229c5f78bfd0cda18d2453c31924fe0d6487d8635063249fc1ac83c90d0a19f487787232452135a3e9c0df1c0d19b6391922887930d6487d8b41253240ac5a6435986b22f745a2908f0cd90d6694d908f0c6a423c944908f02a218f494f83c90cce0d64792841300921bec2d585db20be45949318ba9228e1f4a1acd08f1c36423c94583c902a2199c28f8511253e0d6c31e88a70e461ebc4248df10fee205c154879306b24a82453d08f114d4a862d5853725410f26847835b02a206540c98189181210bc1e483c7254a229c94552a58e461ebc20888130d8a3c8427991a6a543214c44a92a0a54725342b352a196b6491c583529fa11e44b28b2c86722ca207c918508f94e63354847529d93a633da94dcb41253244627ecc2af1fb234da94cca531f754a5e6af8bf2a52b496c8ad527f863249fc8b7528d96122d746a7ca071a7e353a6a0cd4122c949fe8ad925b1ee9491e15c90ab140d0c6618c8be3236e0c6444e51f38e464a3289cd12b142d342e5c58d0b16110c6618c913917ba47cc87d9280a3e7280c89cd13921f647ca922c89516fd47ce33e8685227218d452982d723e61c8c94684d717f9480669f8d10a3e743bc5f75139a2de19f48ad850d24e143ee5398cd519153a5e3ff84f189e21fe218cc31917ba49f43368a530dfb227c5f94319a2721bf474b831921872efc44f8bc686333a5c18c8b7b113e2dca18cd0c31d2e18f42f082b30c6a21bc5398cd5224243ec44f831917b5430e3668e9794a64a24529863d218644fc70d82b31d2e14dc15988531392120492f50c394a644b274bc859213612045d44e1b977e306e44a8bca8fbb004400a90c28dfb306c8b743198dfa2e7474b86c108be1f744d28d070631382e5f58e1b1c1547ae0088015002627d2705cbeb174a117c3608a771c162692861c0131445306e60d92769c17341c35686090eca21fa60dd1390c7a0acc934915b233644fc60d8b810902216484d4c1b8a1a218c1d382d724e2382c52886091835382e52882d710fe405c8f58765138a430c22f8e0aa3d70b5c43f90170eca290c92251d9874e0acc6858a9515e93a4614e8e908a1b1c8c28651bf8032006c16a44838a82120c4e4513982a22f8c89c91b7913e43fc5298bfea34302dc30e8566a29b02dc2b3513982a2227261ec86b1879425641591b681f3005c07c487790ee37ba82fc3c920bd36163808d849e0321ac8f945ed8a7217b2754c3c5212934e64178d389cd321847544c439e02310a686c7171a1938ee3dd8e6882bf1c3c0af40938ce6024a61ec14f187935f63428d7c928721a44a149058682241212cc70304b103e616780f88107020c71d5109867a44227ffc51923b1325e1fa8c968b630b1489c431d8b620c72652c0151ffd21f64188ca490ef21f443b506b80be41aa832c20320c9417e02d905e80571c340154fb5858a3ed275dc6911d75) (ReplayFast.packedGroup 6 0x32962f88634990b0b146344c8388962c1a49ec6990d3624f2571cb4305622d72272c80309c92a3678080eb0f9e0054009803f216e083a458c8b117c129463ea893694671eb45da4a2990e6363a512c6f51b3e1bba50dc5190a2a1bba506c6f10a3a1bd24ffc4810c3127d692a8ba085270a4c58947b390d61eca4f9c6850e7d27c61588e4c93db2e145a88afd13d314dc53147b385a61eca03ec07d0741250e5288943173d25665e08b9f17ce2d748cb8b26907720ec5f449439dea2f9a3eecb8d16362cdc5c7921316a11aae00d8e8c8d431f7400a80110026295c8f58c711b4227dc29b84810e1a3f82336c169086913964038855176a13945a3456f82a21b14246c4eb00c1112e15886aa8527224c58741518d9209c436240eb817e053478088ab00dd02fe03a8077205500be01780eb08960b5441480bf14a624a41498151091a32bc25086fb0b56250c6f5889516e62f745ad8b07164a2e746978bda891b12346e2415185aa02fc52980eb1252112c0a8865f0cba0d540b583019b6a22547d4429381d60b5405f89291052294c2258f250e461ebc421832b190502fe01780eb08960b5405f8635211e24a48578727082502fe4ac82d4805f0b5466a886701d6112c0a8865f0cba20a42a8802f0cda15bc49486a106b6198c65784a10df616ac2ca8293017e2084164807109962a348c584f5060102fe4338e07017e2a72149c9e90fb902fe3e382a700e202fc5378e331e660a4c21949e9a08e47ac7298da11c1e31c46978f4492872eec5fb8b7f16622d9c5f78ba91a5e2c4a350cd370f063bac3e382a71d2e1bec8148deb112a2c1c8808b25173a2f6c0f089048cdb112c2b7866d23e515be17582d4805f0b5466a886701d6112c0a8865f0cba20a42a883550d4200bc494856f02d6411c79882b30f0505ae15383f902d51e0e8f58fa90fba36847078f31004a3d12017c867194a0fe43e88f3f005e381c34e84cb1b163fcc05186bb80ba016c3d346a185aa3354792863488970b543c1844b10d603ac414855112861aec16283b506b6396c4128e010d411aee5718c850f061aec4a1c0eb05aa321422586351252197c32e886b105215444da87230f5e210c420859901a63f4c886869307ea0a9c7468e8b0ffe119c14a92031b7a0c5a069c86b05a6053c00880a51eae05bc069444b85aa3e6c642886b01d62b8c80a85cb0f0620a42a889431a0a112c1688825038e37f435dc3691436123644a8e18889724a443588290aa224f42258825091a0fdc1fa917e891b1544414893d10d638f414380fd0d7616a4303848d14663daa4a1c0eb125221ac80a88290aa21c8c4218f0d083e0fdc1fa8c9d1c2218ec51491f6927b00fc01d85a88f073214571886b05aa03ac2a889431f361e0c51289f313d117ee41485fb0bae24f24f4c82918b624a451189e913ea27ac4f68a0d13e224f4101833908be01046fe81d504b127ce32f865d23ea0fd4008493d944627a44fa89eb141a27fc4f88e0b13e51e0e43580eb1052154449e8c5b0f0524f62a8893c8f0721ac0758ce509861e0c6a391f9007d3e6e64286349287321407589430c69339643580eb0aa2339480a4c8595c603ac16a89290be20fdc2a8882914e621ac66a8d0501fa0fd48478a53185e321423b85a90cba443400987dd1ca636847a28f3118e2484c4fb4c8585aa294c617908f14e62b8c66a8e1901d624a487d86fd113e32127c5cb4d16ce0ac45a68b6716263de61988d6a9e1b03ac2a8882910d626d42e58f011c7a03f435d85a90c0e00fc0a3844b088218ec27b86c49c7b21ac03b8075029a01bc822824d09d20c5a49ed1f5029e0fdc1fa893d1c21339631d81470c0e1aec265803a95c70b541f982cb06aa03ac28291b710d615448c081cd042e0a2c14883a31b7a10ca2f8c877159d0e1e41480f506ae0e1c282450d96e640b45c4444f97ee2fbc33e8ce485ab45bc94a80eb1e8e054432e916f10523de469b915b0a1a218c2f88c8b05aa18ac949836f0df622049388e191e1a0e942eb8845065649a47ba84e511462e345a8921316350b564318551110621fc6d4836f02ca181426780190036113c16a8ac68be3219c0758f4702a2197c32e916f202e28d42f88e3d114f229c5714f79a2ca3d1c0758e5f1e1b3dd493492711ef22dcc5ee8b89160e2c945ce8085074e0d1c7864f79a506228c9398b68936b1a544da4f57a4220e82512c86b0d3a132c88687c714493d1e7ab916e9e1f13bc400c8010fee0a3c155444b889e112c6a34ef397ba2c94386913a9a6b34d4766862b06dd382e15880249b8b2eec5898eeb169a2fbc5988ba9101a284250dca1b1775351e2a88f0f0c0d33963808c7a98b70b447a345c398b62e5c2e18afe98b716fc2e68b00928721ac41485510d220d643bf8f2122e2250c3038605221a334261ec35d1459293e5ed8be1173a293c5ef4c2fa2222fcc59487191741306e3038ef30c011a8688686a0950344245fc447584de07da239c4f508e90fc69118d34870f09e41924319807600f4192416b886610b40b581ac81d703ac5df8f9b0632294c60d431981d6430a0afcf8b1a3103ae7cd815f14a6280c7cd815f14a644b47cd815f14a603ac2398bdb17ca19f418c8a8117bd0c660758bdb106a0c6461785371f360fc46fe815f070e07c4528913f173a017c83144738a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1764836812a9bdb0aac144828d07350a3e2898079051e3a2c3fb45138a2637b2799c3cb11013c3634887890d9607b40f5904b1e0313a40304de98d1e37a244cc89922d13bd60fc86f293ef0054008801313ed042e4d8810b060d3bae8af91b08b1b263c2c64edd829a306a72dc68f0e3a1bba71ec50d17b9007e4bb8303003e1592718cb8f0d0a37ea70cc2630499191e2428646806f00dc0198edd1525191e3238f5a982b2ebc60a8bda9c231a3c81d464b8c963d02705c85d0cfe2722700c71f0d1e28926fdcb69241e2cda6fccaf51a9e2c5a61cc67f18712b7633f920e95772f7c5ed8b411f0e2c921eac88307aa21fa360cbdd175e2e743608bbe949f293c5d74ab795762b7455b409981320b9a6f1cbfd0cfe2fba6e5c6990d3601c265dcba9179632ec5f74d8f8d2205426c5c54b240e18026a3cbbf1b0a2f6a241c687090534e602181249a6b1a540f486c69a472fc45e28ba3232e2caa1eacdb307a9052e0a58c1a9a131a6434d806e8d7b1af40274c138d32304c00a4cdb85a20b9a652c68f08d226d441282d3007930ee5fd8bed0ed6300a389c7130e2a2c721dec2c51ec60ef413183a095b7111c70147ab859a1eaa128c251228528ce3708324942719fc67e49ed8cfa0ac467b81e12415264605e857e8ff717641b0421b9eda1d747b6821b0ec51ece8dc8b768d6b352c89a465d8a96189491388831a9636ac2c045fb89ba01822e5c08d090220246d8408d8902080c19c80df011a33da236cc6f1d1a07bc02f846c8b2b286c2238a248523428c54e423f96da38c45b58b7516f2117c86c41af93da2e0a069d21b035d00b6435802f01d608fc34c869b0d2e00b40a6819514bd00b6017802d0e42034c20980d3005a34d40178721047e1a5c34d8699104203ac148865d0f6600441fe8212852321ac3338e131876144428f814f229e29e42e582ab0d6e0f143fd40d3805e00b4390823f103e03ac4138291195e210c420835f0b2a176c32e859901a51656347869b0d32207c2fd8c3a852300b469a802f0e4208fc34b869b0d32208440f80eb10d6209c3d9814f0d6a01e43e58e131eae26442ca86f304f20a422cac59d0b2a02941748846932332fc6fd91a28f671a6c34c8991142500b68b7802f047e03ac3d9865d005a00441fa8ca4805b1a6c34c802c8f6700bc8b7823f0d2e1a6c34c80eb1c2630ec31a8c410776376c69146b5880e29e22fbcc550d690a4614887b2847f00bc7a3823f0bee03ac32f8a3294bf01d403782d314f128ce390882713aa24de52f88428bef00bc41380eb047e1c846658667126e15442fb493799b6004a2fbcf47005e08fc390882701d6332c51286670b2a21241aa837b092217dc6578adb146617ea175c261049908fe075823f032a32947a3423f9e8e0bac7a380eb005e209c31a85f1159e0fcc1fa85f521b6438c11f851b126d33965ca83e316cd28ce51987b29997146c28f86ee95b7199c8548a2494f348a41d14a51851e0a2c3784a3385220a54378478596922edc889863b97d62c3c5968a11174917e65198bb68847090c3c2875a87e32e943d68ba281d721ac01783f11a6a03ac40f869b0d2e2b6c0a790070846181c2e58079097618ea211c86b029e29e480340eb805e0fc439080eb10d6209c528801700360b4466d85f900ee1f244c18a0d0dde08440e081c92142010c20381051bfa1ffc211841f083621241d08dcb0bb532fe02e8df8951b2e245ad8df51681294601783f10e4221ac4138a510bf21f2450d86ef0c0e123c90f45f987e234d4075802f104e1c842fb84c587ee456a1f8c86b005e0fc403c84c5103e1a6434d869700e6053c803860709d217e42e5863b8c7609340b98d228bf30fc443584c5103e00bc34d869900e6053c303900709d21a5c03c90791a46376c67d44c58c6a1314168802f104e421c8b78acf0bf208fa49ec5190a2a34e211fc2d110d618a451a9079047e0e82262c02f104e03ac1f88635226e21ac49e9087098a01ca1f8c3f10c6929e69198a7894a3155c2ac803c8bef289413c8c630de10fc6075802f07e21a6434d916f07ee0fd47d4801118090fc6075886b005e209c49e83f100360b443d58ac70bee28a424a820f07ee45ba514c29b0fa917de168886b1bc617dc12488850742051c43943f1904e24f4514855707e23422514c827127a21ac84391810726332c303862b145234242238a5105360a5c7844a29872233545148f2900de268a49ec55905a6421a075c86b005e209c67287211a6a3c045468551127a260c0758aaf85a21eaa075c0eb155d2a366728d351e0200bc390886b104e2b6c54687c9141a1bbc247850f00e637248ad87ff084a210a642c45f17312b6e34c869b1fa52a3669a8f01005e1c84435882715b603ac1688cdb002605341ce841310860d7c213904881d734d4780802f0e42209c075803d0aae2a342e58e3d002a0a9c3e58e9695b700bc390886b104e2abc00d82d119b6004c0a683a30392125437a4aaf9a6a3c04017872110d6209c075803d0aae2a346428447208a181c3e581470de218ec14584f709de1fea01ec03d007e1bd2546c86b0bfa18040a68a25088e00fa075cf0110d603ac54687c314de2b6c557814721ce32fa642cd350b9600bc390886b104e1bd4377803d0f96367c2ab824d029a32146fd839e9827123c6094ce5a2de) (ReplayFast.packedGroup 6 0xfba009c94d1f8500467d480130022005460288a7002a004c00880311e6201ec7e9403185ae16840098015002200fc0188301005a25bc42b803914ae19441738f45027a1c8c350869108d90b9e52b91eb002600540088a230a720b9c72982b10b4200fc22f8fa90c1649e453b867f18e227dc41384d98e423aba01cd1eb002600540088301144600c4016896f0a72368416b80391a5613644f58a111c1e0d7c2eb80d089b3004c00a8011007e326a180cda106022054413882918e2295c8f582e71ca60cbc386848108c6383c1af85d9109227b43918f4488c7080c19782b101be172c18ccd3f00a10c067d491eb1cba383c0088013002a307c52b8da105ce394c2d0803f0c9228bc63887210cea20644908d7e80630b9c7298da10b42004c00a801113860fa40188319183e397452b8e0f1a22037c4aa898f022226ec529830086330b9c72980150022004c4e183e9065e0ac44098811104e24846388db504060c1c4a78953060630c46438aa703aa3d1439191eb0d8e1c343bf8c5313ed00c600a80110026270c42c82e71ca60fa46d0832f056216844b4803114460c64413882918e200bc52b820312de3d043288307140a120c4a7895512ee26bc72c898f21923c442f3867d0d12404c26c84628633004c00a801113860b9c7298da1065e0b5c18c872110860d7c3c14319802600540088a2305ce394c1f48da1065e0ac416b8c71005e080c4b783070a72253c72c867b0cfa3d14391846c85cf34ac00a801315a6004464a882b1e62229c1aa8f2514160c644f589c3055e104c37d87211b4221648f58c7103c219f41738a2318f600bc4e2896f0a722452173c3551056004400a801306320b9c1804d7f912a36d260fc5d3183d326e391846d0cca410a3c1cda11e62383c00980150022288c05a85a1007e04f44f591eb193620343c14a05805e25bc00980150022288c2d086090c2a281480b86a08b43004400980150b561bb42d08d7f14ae47ac2da8fa89aff20a460fc549183d354629f8d9a8b43004c00a80111446168452b85af23d5168600a85ab0022004c3768829183e154433285a08ddb3c9c44d8fa8873f15fc2798d3287330e7c40e839889e31bb452887cb09e10ba617182e906a23542069c35d058635fc282818701a5353e413868f1cde342682e86f48b6716cc6a74639895e1edc39e45ed878a05cc34e86cb0d8e13cc221804f00c218e413288610ec1140e2a684690b020f14365400790a2001c04785ed1966140c25a4c0980b618da561c69b1a12372c039907285d31c8456182e88e9b2efc5e5860f1779025654e809505210ba6304874d05d23022860c699088219d2174c03d0e42209c65782e32106206c61e83d105d221e469e880109da160261ed083103a206c443879906de1e5c065858100ae006c237474d8e42209c657874d1812496c933860b11462e1a3a6c03d17b62ebc5ad8b2515b2296430487210fb61d346048c3d24b6275403e90171c862c1c5e685ab173a2dcc5ef85390c26185c60a80410e2e0ae433f8c7512321dbc1bc804d132a31fa6a8c74d181227542d5803d00fa496c3908c3d104e32bc6a888a3164a2c1c5ad8baf17b63eac5e68b9d16e6305429c80410e2e0ae485b9279133a19fc4c08bdf1fea128a6a8cafd17162d4458d8b83170e2da45c08e430a720ae422f8d5124f23abc33f8b8e9aa311dc5c080410e2e117c6a850b7975e30547cd856480fb0b144328ecd078222041b7915f02ce01f2857cb8916b6353c5b950ad960e228c57e4c098e42209c60450a9977e14dc5d7474d8e42209c36987210bb61d32851c3dd0736387a745c2150de50ebe1d78f411755387e70f91869c032ea422f8bee9b3f117c45c4d8d819e05c4443403d904e1c8401e81eb1d6e1e4460447a1924631ba1d7cf410f4100f601e868f0e42209c6578ac3075e1104362879122b5329e70f8e3e807b1a3c3908827007a2b0c1d790a1092a1bb410a8a0c981332bc8ad46ed94a2329a1d7c68f075e396a09ec8271cb61f24700403d8e421a3c413803d1306302409e80111b3e294474b413d8aaa1c8434789832516209c657807501ee0aac376813d1d1642b2604c7210d1e209c01e85550de21bd43e590a901ee04f42088c08827b0b2409e8d8c98131a3c39089832516209c6578e8b10011bb607b88270dda08548608195181136de7dc8db70739424e4358cf8a1232d6c3218b58a08f15242d2859f0326411a847d049081941b65ad906991462d42825c5d32076412c7ca506390aa215c5e94f958ba615244148f9519e5412e2e98549208e412603b819311aa4232823c40d01fa15f400c90458c5a11ba81dc549105215fc85d8095003240e667991a90b493ede06f85b91f6d26462ec854f132140b62ec8844a05707b40304cdb85a6336a80ac47b08fe3042084c2b1138a273c60e810d12960144115810905bd3fce5d88bcf0c162f6a7f0cdd717b22f943058bba9f37170c5ce85c7160d3e1e34689b09ed71dec4744c698c6a20ac4698f6b17f2218416183570c7e16142f086a30bb22e945db860b14ee2fcc34b8c690ab62a7406288731e6645ba7b5c63510b619fc16183570a7e1a8c52e916d079622bc5db85ad00da2e9251cca390ad1286e50d84ce9ec7208441184509e8f13dc3194f418a7214dc5de4f3f86b638e2095c0cb06ba)) (q (ReplayFast.packedGroup 6 0xa3e289828f0d8d42864498b30a10f2cb444f8b2482d701d40b54ce785860c8c6738185196135ae27b83c51ad540d61e69034a1030a9c86846d991362c920dec689136206f436c46a18d422c026efd0211bbe325201fc861007d342668486eea0e726ac4f24f4791063d1c4404d978c922cf23c6c0df0672365c50345ed8f1a17b2460c861118141ae6258b229b1b0bb46c64df996322c6c591863f1bf141760ca8666a08721848b9408787960dbc3cc87f10cda021a815c78107dd3a0e43f8e8311010a3e1478269055516c63c887af0e464a2c289828f05550d263478348858f0b1c164806e818b03141a782f0801716c443087871cd208e400581731e19401e1a081150226066c8ea50018a3e199a7e9c7f108693d8681582ee9a7f34fc7db45a786ba169a73ec6910efe39f2716c169055b10bc21a828d055917b643086910f0e08e443f817300c209bc2f68f609a3b1a444308f528f1b21843c6887f194b3154279807a950b3f6c5d74a7d93562582504c2d300dd011e24a90a1008d16362c68918926f006c34d8e7482b71a4436286c702b62a1422685190eb524ce6528e8c8d57283437a8e7522961aaa448c7c50f8e05723a3c71f126e0dea307cf451bd1101e0c3818506510efe03b8406865b0cbc19343018efe29bc3c0876507ba1ea43a387c70e961f143e187eb0e9205740c68187077e183c4488bef17ee2d9c1808b4d14122e54196893294132d345b38bf717de061c1ee8435065624ce5988327856233744998c4a860319f45b38a03064e2dfc59887031ad230c421a835b12a60c046014a03858a0e82448c7c30f0229bc3bf87470e921f1c3e2815d077e183c0c38195031a1fa43a5820d11220c9c1d08823102e0b143038a03108638b2501c8171c5a21041b085d9024618c40ba4891830e1fac3b283dd07ee10d45018d37112243bc19587a90eca283c3818a08941f22545924a098cfa28248e083ad14f928264e989db0606255c6258d1c91230cac5ba8b4f166a22445be835f1d2a2c6457d870319ba080c0844a038fd6061c21a835b21fd1d3615c8fc71c7d0efe3f487a90eca0f1488f83bf0c1f0fec8ad43bfa0a205bc1d283dd21fe0efc8ad84191092283c20088431c82205450185811f6a114c50488750c1e1d345ed8f77173928264c38a08941f16ac8288fe110ea37ac507894d1f6a14e42b2889518293ed644a8bcc877f41445ec8be517de2fdc5b38643111e19f450a8fb513620ae41588b7f077e2d327dac53f0a722f2c4918bba9f53206c40f875b0a321d82654c7cd19513e5e3ad876309d613327aac929160e2c945ce8b411eaa3de60168baf179a14e45084f5592522c1c5928b41068207845ce804117ba174c024903b2202114c12c4f458aaa154c0374a3789e615fa1fec86907fa28da7a0d0790c5a3b32798c5d906ba03240934f278bb239ea778c07700f21012775cbaf16e62f745ad82b9250d32de2c58ae7196d31265d288d117d5298e5a08bbf160e3ef46248a629ca72e1c707c8a3179936d644f8bd49b43227c5d24d7f8c4e00ba6b5c39d2396059c03040c1818201ba696c02f17662f440258609159e1d7a695c3bb1a59342e1588f789a074004803806e99bf2c7c5d88bb30cfa1c0c3574ccb90560b0c1a88fe500ea064410b90209963486c0d64ca190d2092490a4c9b8d8e1b140f6846b00c131c63d68b0c9867147c3324c2384e207c260fcccb144930163218bae95a72f6c3218bce80e30fdc0ae4029a17200a403882788bbf1bc450687d48b4715642ab806e80e7177c2d14071832a32c2037c06f00e601c40ae4a578b0616042a485dc945f219c0a08604926b41f41fb8430850b02d42e381e1065e0ac46b589350509288e1af8a2c940b0cbc68147cb8e42209c1af88428f931f2c3e4815c93ef3cdc8e68c0e93df1a5c7cb49ed96062c845cc8bab14222f02376c35106b61bb24f5cb6f05722d5a4e1c34f0a09235640d849711aa006485d49bb838208524b7c2ed110d25a66298c330601237e8389224806700cc01a805114fd229e29f91c28ee319443b847e78ca2272217dc4f305f51e0e16b83a705b61e0c8ec8e2e8f07342c5d846ed97822e2c9468b7489eb13d42bd440780f2101a350c45f15fd09f62bd857d09ea1bda02bc3c110ca220c02b827d0b971894016405787822194440888309ee16c4162801700ae31cc0308fb5012e41aa02bc05b02e2015a13ec3c110ca220444184f70b620b1413e826715ae018477581710386015a131c2c5078221941ae8ef105de0bc401680c50176172c1318061110213dc44145cb858a0f044329081194116c616283c110ca2204441823904be1e740b3915f03d616c20d7c35b17022bf45c185c7163601041a88b51065606bc5c289a5135226b406f8d0711ce26044818113014e172c43283c1058a308c0ea86a11722337c03e46a197021c64117822b03f2080c5c686a11716117c3f38ede8d43209c38f868f210e19d673a84490de9172e0d789ad12ae2bf45a88b8501be39dc5b445b396d62e6457f8b970b662d4a2d0c25f0d7e45e21f7c8611e65034e02180d282bb0044376402185be0b6c0ae825d00410196020806486030cec1018aca85cf216c4f7407b8f0e1a447aa403f90e6221201cc60b0a72323a018c2b30a7e04dc06c80a91f3a237c4a440158566) (q (ReplayFast.packedGroup 6 0x5b40b3879915ae28d413587810c121e5c3b2882910862104369832b0bae084c1aa82a7083e17c469b82d3065a269c07b909f0de61bbc0e68214865b2b8469b8943052a0cb42d38bda852b2cec8b08294865b250c1968b43168e2cfc63a8b38865b250c645832d0a72057c2ad8b08865b2f4c5e78bd124262c8a07bca7b09a623940ae81970b3603dc85286ee842720a442085d70da6210c001801f0f320aac1b0807900ea0a3408f82131b96294214acbb317620cb458f423182ce142c1ce81cf0499000e00f878104d6000c64582950da621042d588430f322b5c1b7816d02ce28d41e286090f2e1d9408f894304620d7c2eb83af1c8235d4934906302c20ac489186eb07c61f720b0cb5f02c22d6a375cc8b1fda448c93c845f13e908c6421836108621bac79c83dd1082176c2d5832b04622b4c8488f550c862cfc5e88801865a2c8a375d2911d2d08c621883dd240624d40ae8df1046214d468280fd0b52143c63187fe8463418c64589ed055e2b8c1d082310dd6223c4fa903705622d7c6678b548dd7285c50a894d13be48f41588800823f007c3c0826b0da62104421832b0f322b5c1b78167146a0f1430487650826395408f46b7963611264518b24823f176c4a184490a6a203493885a70d6e1e0c08f8ba116722e045218b6a8d6f0b2c1ce83a10dd6074435b45a797be2f345ce8c75175d11262d5844905960e741d083dd046249c42d38b41164a2e747bc8b068b4f327432185a6993b2f445cd8ccf1759169e64e8bb30b4e2ed264ecf7511462bf458d8a11170127b68318943191626c448c8a15193e42dc2ad86e715a6223a2adc91318a21abc4f68e2e889316ac570810f24e20c547ba92690566156a18acb7716d6333c5b64003852a1b4c421801f06de059c3cc8ad704d61e041e280030826395418a8449101a0214938926b0f063dd4509c2b316da284457d4449803e1e043cc83c506de059c14a884300060c5472a84130da60cac3cc8ad7146a09ac3c086090eca112218ac2cb073a0ffc1d086b7062a1f240e886f08893043c9358ad1023f1e0c5708449023d1e0e4518b1a823f047c7ba4449901219fc4f68bb4823f1c5c0f086af139a273c64f894b24861e0c5b888d116d9043e5ef8b41164a2e745ed8b89008f284c5b94003852a1b4c421832b1082007c1b7816d02ce1e6456b8a3504d61e041e286090eca011c1b0843107ba176c2c2811f0f521f241fb8d3715c20b4c0018bdf179a2c945ce8bdb08922eba001c10f175a2ec45da8b1f1c5e2e5c321867f0e2e000c447410f821e14e459f8bcf160a2e6c1428b22821f27b45a18ad31d96223c0878d1893db156c5a38b15167e112459c455b8ab62cac57a88038cfe057a2adc1e1191e2c145868aff089319fc38b8fae85a72ccc5ae8b1716b63b4c5a9802516a9047e74b80790926260c379869b0429011e42085ab1086175c08f83af008e208441182af13da2abc1698d0900de11dc2478e970f521f247208661032e0f7422490631fd911264018cb91da9011e023801b0d3220942248d08808f011c2ad881f0d36344c037455b904a156c68449ed904246fc0238e750dde0a640e546d39082210c195801f0f322b5c51a826b0f020dbc3b28caf06a2015c36989ec95c3422c5bc885f17a527b62d5860905d220ec37682af22be07544a18c8b24d227b49384ad191462e2a4f6c6af119a271422f8c1d138d20ee93485391ca51bb664591211c3e24644078c9f12ae42dc4e386ed0c8642448358bd08ddb322c8908917142e387c447926924c21b9a299c8a31c790a5600f836f02e21e6456b8a3504d60f143048765102e209c41588291c820ebc0d785330ffe007c3cc8ad7146a09ac3c0836f02da059c1e287970eca20a41d78827191620ac40b86ed0fb20a6c14a8f570862428c8908d37107514ce00f879915ae28d441483af04d61e0472088271056205c1b7817102da059c1e286090f2e1d9429981af0ddb20a41d78827191620ac376843513d91bb641388290c1235d41d78e41191620ac376835f13db0efc7bf91211a6e387c41dce4d0b611bb619588291056209c40b89ed06c220ec21883dd1e720e8411885a71eba16ce6968b0a8b4f21543da888f23ba27ca0d7d13f00ae169c1788f990dda06bc93d8ccf0b6520065a390370e7d16c64148e41104e223c28987b524f9144e5c788a317bd11661f4901a803f144c43f88810b62017c26a8c9d0c5218b4277801f1e66200200fc7f70f5220a41d78e41074a182413588011bde109421488491c8616ac4158d371052209c22c8b4517662f0c7ae8be715c22a845948b77065e3bbc1f4801f1fd51166415845916862c9c5ba8b5d065e080c1f491491c7d11662d5882b1a6e20a433e8919122a26c464f898f12822854447916124f2159c01b802708b2029c8688b3d16422b445b78b57065e3b047888f18a1a316ac414858b01aa34e669c85da8b6321fc44081730b613c3e5e1865117a12a465998b5d15222c5a289c87f110205cc28985b1a3a60182289c84300be32742778425100109ae39187910a2616c44098819108621fc440817304d6109478780608b631e4439186c505f620442d8884085f70bec43f45b18a261c8c3c886c704d21b1440885b1108607bc147801b084a458c44345138f221c8c28987910e46206443f8c9d2349) (ReplayFast.packedGroup 6 0x3de29f8df920d249d429f878d215900ce00188631022210400285d31c8217642d5884310ca09ac0d78355033600cc5938b7517822d7458480f7179d066e58a8b3f167a2ccc59a8af701ef14fc3c6403384d6000c4328861102221042d580050ba617644318e41108606bc1aa803310123b5433f8046806709ac0018811108216ac00285d30bb2218c7208843035e0d544328d3708160cac430881b1032212c3ed883501ee2c5c7698b6114fe2d5c5a98b4f16b2078438b80410a7e087c01989151392249c4d2819b138a11f4117900907d607360f1808281ef34dc07b8e9516de2dcc5b88afb039a087c4d28fb681ef34dc72083e901ee2c0c5cc8b210e2e01040f0821f129e066c6a9421f9a0e0c0c35886af05be114c3b280a70b022b5c31682a92349066e4938a150456087c44740f787d234dc2d580011c82066c5828af5161a2bfc29f8e0b0e2e03dc23b8d090215066e1f485ab248e3d2c06f853f129e25544a88bd3179a2e6c5918a9715aa341c1818cf5142e1c5c02081e103c6349408a888f033638ea196c53f187106be0018811108200142ec85d30b56210c195826b10c2219443188111032212c72082d5035e49c216ad19b0a7e394a0d7c49f24ee3dd48cd82b31cb224544e48927134a250423b81af24da343c3d986f50dde07e43d48fed07c22bf458d80411dd100160018811108216ac421886110ca218c40c884b04d600141ae835f0bae0d5c7209271075e49a493b849f1c3e34dc7ba919b1cb20b544a789430a661f7216ac49f1fda371c84d40058006204442085ab10860cac430886510c6212c135800506a20d6c934822d85d2043c83692770a72322c70f874d0572440430586ec821f250c5e78b9b16462c145b88bad16b234bc5e840058006204442085ab1086218443288631032212c135810f101a047c0028bcf179a2e6c5918b05004a2eb2002c32b106a203400088090a722b345478baf17622ed458f8b6d172e2c04717864324d21c5c020835505a64584116888f142e1344002894503c61ac41158d2508ba07ec3bd88dc845b20343d4925317661bc437781f908ee0c1c1168952821f0cac16a83551a6e0b4c269810f22c22ebc5d88bb516da190c33f8fed0e9a1ea492981f91b99043e269810f15ee2c2457a8b0d160e2bfc35081e10cfe182c38b88cc821f043c1f4832d17b62d0c5f48ff315a63f0c0af899711f225b4752888e865b156c2728b41065a144c59c455b96562c9458e867f0a27182c93044e5850a078401c8b9c89a72f3c5cd8b23167e2c141428bac85ab49c424f926905aa2f345cd8b23167e2c14509802485ab0b545928b9d160e28445a042d586c20be43c182d50c161c5c22f88cd06e707847ba41b98c1649e208fcb3f0a722cea087cb3516da2dd458c81b916d5042e57d8b03161a2bfc58582b9251d011e5b08b7916561e34586401f80ee01d43ec4003808e047c4218841003e0dbc0018883079e420c76687810eca09ac085810f0bae0d8417c82d515a21e0c4518afd166e2e0c5b482b300490b564518e848217047c421832b0006220c1d29083003e1e04135804709ca0dbc0b283cf1d9a1e5c3b282d506ae49c469b849f02160dcc48a8b3916d62c7486e8b80821714d408583ae893f19fc28943738d6e49a438b915685ab047c02385db10810a2e58c82b31629084e57e8b3714222e0a023c11f1082210c00f836f0006220c1e783a521063b343c0876504d648242e9832b0d6e3dd4938804716de3b545c28cfd1731011e0f08047170e2e3c5b4853f0cfe37ec4a0899a808f228c5ef80471739073658c871716d506be93687170d6d047e00f836f0006220c4e583cf21063b343c0876504d62054413882b1052448470f811f241216044a18453227216c208fc82b1a6e209c6459121105200bc10983af101e26c4489894b12ae274c62887b31286271c4ac86af093e38ba052c0a500dd042e16a86050c02145c267869906e503de48b880f12321d3450b8957131e07e491f893708b20a0202acb3516de2dd45bb8b7316e22dac31f89fe80672d7c5ad8b5716a6120432489c8800709ac00f87810f3228d407b8e4115ae0ebc001836f02e205b40b383c50c121e5c3b28055021600cc3698817035d00ce6458e41075e18240e6828b1082212408f832b15c226c44898919227e35d44a19123124e253c4d28c51193e00cc7d686af156e49248c8428b9c82322c1d790631362274c1458b43168e2c545a28b330e06314a145c9b1134a16ac916891318a20a2c7178cde8517244c62885ab24f2117c58e8cdd1741084e59e8bab16422f045e18b571a762f1208fc8171efe37b47ab811e839b0abc69b8ded1eae0e7408fc3a1083e0fdc1268849002e041469c410b80aa20ac08f405584d6007c3c08799146a03dc7208ad7075e000c3f5836f02e2059c304882705c62754174913f02160aac146828b05122944379850b0cf6207c4108699158611dc57080a51a2603540e691ff0b1226b4481805505663dd20e6c58d0399042e19588271c820ebc1aa841f06be17c469b8ae1039a042c1aa8b3316ba2d6c7698b6110062d52085cd370426281c4d289ad12ee26c44ab832d1f7a4584085432d9e0e2d0a109cafb16122c341f4867f1c161d3423b8ef4839b2cf45d58bbf16063b540af40f7803e000c3f987eb06de)))) (q (q (ReplayFast.packedGroup 6 0x341c1818cdd0d620b6c16f845d1d6609740588def16da2034404848b11ba1dec0fe88ee8d4b0d0402088fd124e25f4115818103f24794803466d901a14e40128bcc8c9730145d6460197a214e45d945b1973614e45cb455b979e14e45d84541964614e458f4371960214e458242d580be016c319920480b3433416180871b1a29aa02ac26b00aa016402482d5219a0f2c14a42d58336016402a80490ba63904490881d0b56349c1aa8e611056001400187210df609ac2a08bc117322c845e18b03178a2cf402092570682078416a83fb064207e41b8911485ab0164490881d00aa0d54730882b0a6a000c39082d50ab6296c2d892050b02221c03087f10cd916c656b82872069156e3cb862d110e16046d5801722a1150629f85410a862f3c5cd8b2314aa2cfc5828a9715aa2dc45e881e11a190b5602a80591cc20d540b5815d033601242e986611c8216ac6938005101a202440280030e421bec13584530ae63db416a8887074a0f3c52d81ad09aa119427684990a421ea43f6843307ba223c50b8a1509a225fc6b0912b12b60a0c03f91050d62455412d837f06fa06dc2ad853f173623ac5e8455b977a2a4c2a28e4685ab1fbc3cb87e91f12148202cc055105601642e9853504d6000c3908e61145640ec00288451f2a0c4c271855b0b3e18f443080fb01aa0cac406880903361bec33282d509f616c423784371eea49dc3008b8b148a2b147318b1b17022e345c481e1008217346bb88fd200d180640688090a6a201445183e1164a2f6c5ee8bdf03c21ed48e345b180f2017c3cb86b88ab723547c480790a3a143c02f879721d9138e53388251b521aca16ac05900061c8402a8e610ba628ac81d845310562114195826b1eea42b427188a317162c6c5c082d51719138e5928b9d17b62f7416ac1e10082096202cc19b05a90156021826b00aa016421ec315085310fc193431592560c9a02cc055000a20240cd80030e421bec1358059062a20a4001872104d61bec404800500aa066c02c8315209641fc43085d30a6a211419583df08ee41b493e8e1f101a20242148b1d13ea3532214ce1f101a20241f18c4b0f0638f21f1c953186233dc3c1913a87bf167c2d29047032610342bf4315970a2f045cc8b5716422f0c5b783df12a6144c6188b3d1ad241fc430925680ab066c001872104d624844088e5d00aa01641108b3d06b612841e5892d052b15d461e42219242204472e80030e4209ac2e984a12095016640688090a7e2e6c5918b0516b202345e840559242204472e8d270336000c390826b05ae412c02a8b570a7e2d6202ac80d0336000c39086fb07c601545cc8b2117862f1458181e1065e0104101837118a5015629f8b9b16462c142318bd0806f000c39082b1064e066c37d826b006e349c490800519162b842998811129e274c72e8fe70562042c1f483311e96354a01bc3270562000c390855b087a066c37d826b00aa01643048c590a66269401b919080b309ac00187210336112415883270ab6015489f843d0df6088418a805910b231642d84055a27e390c1f4805484430ac41108b1f1cf22eca110d13f056200dc72186a4806f44fc158897d134a01fc360849d006e0cbc6258d53060e0c245308ba10c96138c2c481ff03f60384110405984d6000c390819b08920ac4193855b227e1824369843d062a216430088611d0613bc14a83e900b20cbc58e8b211e6a2ca202cc8611be60e94158800300861c846a9830900b23bbc06a80a71b460d7c0928429035222443fe46d38eca1e0418a8ae10c030fa42d8c6eb0529156e0cd80030e4209ac5678def10ee18243b287810fe20f7460c832b06be27b221ec449064e000c390894f12aa341c4bb898f087a2b3c6f7913f232218243b2849d0aca337422f8ba0887b1124001894f1a0e0a0c4aa898f12a6260418189770e420ac4193819b0df609ac2998c5910c237cc89f91910d8218241d2807f245612747888037234239242b28e59065e10f478c453399162b844d8449d963a2c846878b2888930c9c1358b4315c62d741f1c26b00061c845f38b27065e080c1f1830707ba0fa42f88b7487c709ac00186fb0e422f9c5938bdb03362f3c5cf894f12a625544bb8c31131e314c7ed8be91d96349c7e18bb0864f09ac93880030e420c9c5c680030e4249ea193c26b00061bec390832710de12747ba83e3150e2b1458d8b5104060cbc6538b69001e00148fe43e3893a3dd48368e9305620f8c6258448893b3dd44a78d070cfa09ac00186fb0e420c9c24e85330ab62c5c69b81e1000a31ec5aa449d92a630c4473894f1a0e19f458d8b51040633dc0f0832f093a08aa2adc94f0606341c13580030df61c841938e930a662c5c5488cdd152a0e943b28abf169d14ce00186fb0892144e4a98c3111ce253c683867d040633dc0f090d7093b12747954327973e2ce458e8b8116a62e8415881e1065e080c1f18ab322120c9c4a78ba30eca0c0c43089dd110106be5d6885f035d134e2d7867d090229dc4e48609202e2b8224fc8590029087e5e08b6f167a2e145908015178506be5d88b6d163e2ecc59d80151705066e0018721241200ba07bcb33162e2d5457c8a1116a500ce2698b58800b21947a08a668007000c4318811108200142e98e410bb216ac421886500660d441ad8e53233614fc07b90af160d) (q (ReplayFast.packedGroup 6 0x1bec72085db01f206ac08e836f06460c941ee841d03f23fb44478887038e47fc50b860904962bbc4a688d117cd00d6001872104d608744308c8b10ca2074425811f009216ac1aa882b0aba01540cd86fb21020a640928a5b079621ec01a892904263904298803b03f2085c00d847109f212a404980f9038e06d45a18b750566448a0e3cba116d62ce436b8e5913a506d6125860b11a239142f340f9973a2f340428bdd114e2efa049ce41191615744fa903723be0fbc1258e590c162694360403b86420c9420d8d93052100d60cd855d023e0b54001826b024a0f2c0fb8a5b09aa0874432886106aa420412787211916207440d8819109601242d5882b0816015437d87db10de20d42ed858501f200940fc803506420c9488e90b507ba03542cc859b0076057419a843709723fcc3d4923704ba3fb422989b1122a203c7d6897d138a3e4414186b10cd622d48aa81b504b6024c50f4025845a157464581c71fe609744d889d30dae35644fa90371dc22cac0128bde84bb157414580850c160dc20e3cc8b0aba0fbc36b89d312ee14cc85b8565064e071a116cbe704ba2e82092c003023e0d5410e829921020124415855d03361c84443842f086a0fec3fa87ed02ba04940b8863309d208b42ed80f9019d08b610e881d023e0d54024882b0336000c3908929023619847f2852100361262092c11f06aa10bc1ee8003043a0a64443860910c2219442580490b56157402a819b00861c8413590cd066a24a40928e4101aa1bac1f7822c866b322c2ae833507df322c4fa903723be1b9c22f82b324f10a6643c8fd2843b000c08f8355063e21fc024882b0aba066c390821d1cbe05ac7418c5509de0a64727859901f6166c0ae82870a421fb4219429984d6000c02a821d1cbe157408f83550e4220ac07c805903360c7c6f78e4310fe182402485ab07ba0fec14c87a91122322c19ac33515a60fbc48c9279193e0c9c60a43ef8516021432183719736284c59f43359c863fb44478085142e28544a685651e060c9e2ae845f0d422e6c7e18b38863f1e5c3f88a5b0b9210d210ec19b0aba047c16a83550092000c72086610bb6087418f811b023a03c4866908102ba0c9c14c87970fe2296c21a4327823e0d5484080030e4201242d5882b0aba01540cd826b0be210bc2198a5b0fea1fc462a887f212e14843048c8b15c211dc24c801b042e3f6489192792136321218fc21d023e0d54415855d0336000c390831f10fe3a0c14c84ef1fc6393a18fc11f009215742ed836f0356000c3f8811f06aa20ac2ae804315e6272c21a4299823e15740cd888110fe3a0c20d8d30843b047c02480030aba176c0cd8e410e4216ac1aa882b00aa010c13587a90fd21fb47998def110221fc304821d04261f146458ae10522393c1ee841d111e2bcc50b80a725450a462d580d5023a10cc1ee8fed045b223c57591fe843b0a6c14c9081023a0c7a109c15d01e20fec72741c796860acc5ba411fa4da066c08f8b870336383a08fc55d023e084c22f805700aa000c39086fb04d608741938829045a0d4451582c3119603e42d581d50522071c0e08c95204203ec2c98405104a21846458cf1119a1ac443c860b139a44bc5838b2506f2148c75c422d8aba08747cd811f0426117c02b80030e421bec1168b1b16a22e345b482fd15f908b608f80570336390c2ae821d1f36000c390821300aa09ac6c8822d1cd218244518eea864f087408f821300ae01540cd80030e421bec193855d0bb628aa10ec11f0426015c02a819b00061c8437d892b043a0c9e19a8e410aba44fc4518326866b2d445c68b8516d20ae433e8e430ca239fa10ec0030e42047c495821300aa066c37d8a2b0b563904193860b114608745c2432797ba2efc33e848114ee1dc43048e6917bd084e1359270823f09ac9388327023e397c02a819b00061c8412e821316462cfc5088b0484bb2d145948a111615084e35b80550aba0c9c08f8e5f10ae084c7ba845f1422078400a8f2b15f627347668c9f160e1824468411f80aa066c001872104d6047c125cbcf177a2c8c5e88b3f08be078479589c5179a39043279054823f000c3908055033609ac08f8ecd1c821824938855d227e117c2b28997133a193c62886c1093a08745e18d711679087653b9280823f215c001872100aa066c37d826b043e1944938927d0b5e343c4d48c3113022694683848108be19f42698cab094631ec10e828a80ab066c00187210df609ac4068055075e15042ad85b10c02092c12e853916b2080c1b8892912562e1c08f83350a262aca1b8c25d0a72092c001819b00aa16c4390826b00660dc402b85c7021d0976001819b00aa09ac2ad83ef170609740ea8e2f06b60f2c0438881103a0bba1f7c8a3175d097602a80030e42066c300824b03e62d5452685b104d6156c2a083af10121bec4948371067201041158927124a341c12e8c811d66047c6b483ef24a5092e0cd80551076066c02a83af1cbe0dc400185410b620104390860104d6156c414880d100a1bec41a804906aa16ac07c816b00b2047c16a8341000207843368acd175a2ebc32585470a8a0974493897d142a1a9411581811042207416582cd0e122db412583ed111e1ea492987810eb509760cd8055175a2a3c56680030a8209ac2ad81e106821c8430085b1101a202437d87db10de) (ReplayFast.packedGroup 6 0x5401a8005009216ac01280550336000c390826b17622e5c5d68bb3167619f45b6885f056601f472f8baf175612046df407d833600945d6803116da217c00a826b1762000c7178b3b0e422ecc58f8b97159a2934002840b00aa1bec3ed8b0100b30d0402082b30cfa396448a892713a627144a0822f233e1ac47448d250346117446d4031800a00d41f988771d99005601a800506aa01240cd800304d6433406783cb1a3e0b5480f8c9520b6046c02c4005806a009401880051456174c934400580061c8493e8005006a00c472f882b004a01540cd80030e421bec135807d0ba61524422903b08a63e5418984e3109621849388c8b0d6e0dcc93b8093168200545c440938d6227144518e3080fb06bc5b64005804a00149344031804a01540cd80030e421bec135803110ca01f47668005175e44fc59d8bb1172e2eb458f8bb3175618fc7ed81e10cfa120465a89a50f52341c7598e8300be315427787fd05560a243ae9252806300d401280550336000c39086fb04d649b40188b6916ea2c645b88b7716da2dbc33e8e6115f6024c8aa80410b7a12045208a83158219443b88f1f1ee62de43d4892512f61e0455c8e910949024e01a802516da398457d80030e422ddc1358b750cfa2dbc02a819b0df641fc4308e410077477c78f4031804a49a493680550336000c390826b007600c45e78b2317a22e1c24f8b3e8063217c936803b006a398417c805500061c8437d826b043e024c5308be715422ca45858b8d23722d1402081e10682251c4a583a70566239c407803121ae2ae43418eff053e409a085c2b31231024e13580030e42015442f926d0076087c01a8e61012616d42de8b068127404c4d292710cfa39647ba403b806a398402a819b00061c8437d826b06a228ac83f8a9f0b5621846ef8e41191607e493e919b006f12047e68d0e806b00ec01b826b008610f401a4037807600dc01a80250336000c37d826b17622e5c5d68b1f16aa2e0c33e8093175624ac59d8513067900ee01b8035004a066c135892900762ec45cb8bad163e2d545d5867d0127120467b89d9131e2a1201bc035004a000c3908bb3006e00ee49088111cb900de01b8315006900de01280030e422ecc01a804304d610a201ac03700061c8401a80251766033c93e4037806a00dc067906d006a00dc06780030e4241fc43080570df600ec4e38b1d1ace2e8a01dc035006e41fc02b80030e4209ac430884b00aa066c37d803b0125033e83f8811103a09ac1ad83cb14420a5425040939916024c1018c8b02160ce4067848116de03de1f4874c819f322c67b89d313b214cc4c78db113d5024e5918b2115ea2c6424085bd0ca2464a01dc0030e4209ac01a803720fe218464588111036015c37d85d3044221141ef8e1f065611dc1f1850d0f06080c71f9274806f00d402b802500aa066c1358bb1175a2c7c5aa8b0116da07cc33e833910be45843a64035804a01540cd80030e421bec01a8037000a2e5c5d68b1f17662d545808b3b1c5e07cc33e834100820ac4115892710ae26c201bc02500aa066c001872104d600ec5a28b5f1766412c7878036807734dc01a802500aa066c00186fb0cfa00ec5cb8bad163e2c0459d8b6d1c5e07cc1a0804110be315a01dc0350cfa34dc02a819b00061c84135904b00762d4c5ac8b4f16ae2be442f84810b7a1f9a01dc0030e4209ac82580350cfa34dc02a819b00762c8c58e8b2115ea2c6424085bd01be217c2c6403b80061c84135904b006a19f469b80550336080c01d8b9b17322dac59c8aff01be217c1978fc7061500ee001872104d6412c01a867d1a6e00ec57b808d167900ee001872104d6412c01a867d1a6e01540cd86fb03c200dc197803b160a1944581403b84060104046822b16de2164086880e806b0094001872104d62d0c5938b9f17ce2ec45ae8b092096118c5e04025806a000c3908025023e157402a819b04d600ec067809312520d7c720913f063e37bc43f8d370c1205847218037168a4a1c59c4093819e00d4012811f0aba0154001872104d63e6c11680f7012634dc1588acf1bde2ce43049022812709ac001872100aa00d411680cf0cfa1574012819b0066215c08f89b10126274c304860b18b203e67798b9c819f00d40128448812709ac02a80350aba00940cd803310ae3e6c48c9279193e30541938448807700d40018721004a047c2ae805503361bec135884b10ca218469b8c8b136224644e98c9f007624a47cd810f045a44ec3058449064e49e201dc003004a219437d88610e4209ac645884b0aba015401a8d371362274c7f38a15134a066c720913f11e600dc6918459168900d60018721004a047c2ae805503361bec135805706b640ac1e5808719162b844408887103a2044496860905de128405385ab0ace0b544cb81f11902245400b8fe7214e0ae44948160804b047c2ae819b04d601241aa821d103a0b5401a802507964334177921b024209d40674025843a2184432884b023e01242d580550336000c390826b004a024c01d4025806a000c390826b043a21846458865103a212c08f80490b560d54415855d00aa066c37d85851cbe00940fc8321080e0f7420e8287066a221c7f9825d0eca24647d685a7193e0c9a01dc03500061c84135821d10c2322c432881d1096047c02485ab06aa20ac2ae80550336))) (q (ReplayFast.packedGroup 6 0x2b3c13181250eca18245a48bd51892324475a41d397d62e9422f882716f60ae41f481b90d2e316466a860917aa31244cb88f90c9e25b444785890bce1ea423b84a919121be20dccbf9014619fc0dc8bd4838f0ac40f08eec836b209c80641a38bae209c72b916e8307006c2488d4e8053209c1ab80f50052208c3688f4480530d5c2eb8ee30a52124c0c18195005220841c341838fa2060a014c5d70a52124c7718195070e318c16682cf0051066e85883fb0dea307c18d887c830742e42ce8a2682f3182c22f87171a0105863e486f282972d6c3248b5681e3152c078860722b242ea08ec86b1db903c62ac801900ee052a076c0a30c69034603c8e8a8147009406880a30c5228d40018161005a29cc6208a5b04da034c1aa835b1a6e03c41699087113e03b45d740f191622eda076c8b1113e2c1c5ce8b41050a2f6a069c435085a061c14340d1814618a451a8609000605840178827005a218c068802514e631044948843108a296c4fc826704e209b437d8435085a048408e81a920c203b40698823030603c42048f39237e384c60d40f190460fe47a882cd182601ba069c8250aae156403780d303a6084479c40ed82b619ec41081a31a6e071c5db8be1174a2fac5968bc71692117c8d940d180060d7c8b740a3814605840bc81b501a20d5c001802f104e00b4431881f1046155c2ac806f04220c9419080f101a624f477891bb1d9e180a069c4951452083a051c1b502f20584017882710c6034c41282c30145034e1ab88271042066c07683250dc2210a051c1b502c200bc0bc8357104e210c431800302c200bc4138825005a1c7c44183d514b60f3c62a80a281a30d5c017882710c6154449485d701ea14a40698a2d0086034436f8f50836b05e40da81cf925200920dac161005a218c001815b004a29cc6208a5d0eca220c1bb83a51a6e08fc0da81c7913e42a40d741b594ba2d245db8ba517d62d8c596845f011106be44f8b4117b62c946cd8bde82f3000c8b781790ab2000c0b0802f104e00b44318a73188236cc4418377074a296c62a8605014638ac412867b034634dc84386cd19da06ae5a08bdb173a28145ad41a3904e0d54519841282f3000c0b0802f104e00b44318179033600945398c411b66220c1bb80a3074a2b1c2ed80491a6e000c3c285db108a227c1958baf182a11120cdc6990d3601ba0bcc86310fe000c0b0802f104e218c27581790e3e1e8c139888282f305e456d8ac3143505ee2488e0282f314643ea924100ea372c2ca416198d6218c092415b9096418c8659121024b172c01686b51106176483c85f70cb9047e5e28b0d1a7e48fa08dc03b15ae1e74768411780062e445a48a811659033e59b82b1019d043e0018be0819f2c6c6ae8b8e80b321042f68726806715242aa85530a6a207c414810f160e2ebc5ce8b4100662f745928a1117b61c7c6378c77157a1bd2019c5490066043c5f09111175e3e6c5a08b07016a3eac06788230a6a20a431a811700b22f7c03f868506aa01242c98a0b064a2dcc0fc8e5913a630a208bcbaf182a2f6c2b4867d132e22e448a87651bde0212087c549006630dc2a880331b6a14d47a28549006644642e181b310ae182c321810f0c6a227c02c8ba514d22aa45748b0f165a2fe405a8fc3068201044cb89a112da240c4a585e70bd230fc08984b1095a055c04888c303ba309c485817a821f227c31d40cfa2de00ce001915b00063eec41480cf0e46210c1958553103e1e840ea8f250aa215240018fe10a6a00cc5898be517762d9c1588c8e806715240678f250aa6207c39187a103aa20a401985910aaa31dc37a8deb112a2f745838b9d164a2d6c880870d05622412067c0030a9214d46e29029112a37ac04fcb07173a2c945088bda806720a42a885490006012442088450e460cac6e28033013e2254067409f813e3712067c82910821c8c4ea8f5517b5027e81488951bd62c1c5b98f9b1919024e5898bbb01262ea204cc1170c2e311c47e4093969a2cc45088bee806b00d45ef407f96b62c945ef8e1717c100d601a8bb480b3016403ec00b0bd9016602c871f0f0e218441480030ba61524460807d1e3a40ec63c80571e1901f638f869108d23e5404f89d7059a073c07e87610eb601d47ff40598f0e2184414817900b201f42e98549108e230417281c50132336c7b2815a80fb1a443c386c502f221848b98f2100ae3d4a02cc6910f0e1b140bc886108d2110c8b980571a3901565ea8b0f00722d2201dc86520ed00d65868bd31f862d1a018cb0b17a22f747e08b44804b000c8b74015895e30b2002d16f1a4e2fe444f8bde80071f6c13580030df61c840cd8055006a20ac002840b009216ac00a8031004a349c72e85d319162b84720803b17ce2a845d08b2916162f0c5bb8b4517e2078402083410566042c72c920f1c16263c49389c508fa4024117822b03c609ec041403b833600d40028049004a174c72080030e4200c46938ae104d6322c4158e5d002a16ac20580550df600ec5458a49173e2c745648e7117322bfc59c8b6b13ea483c65a834105663fb44e28941090a3a246928cdd0eda399a01dc72119161bec03e803b00b22c245e086e71e3d00ee5b7803b15f501f657b8b3d206e3c7a02cc7210df61f6c159810b122a0de44c789c500fe343c24e82831606078402c40258062) (q (ReplayFast.packedGroup 6 0x25bc365433d8d2a0cf2269c3130b0212e62358d3d110d12d63178ad704be07b425a82f510420b1c23486ca896b2b5c0f6862f04be15e4365913d067912ce02f879b1475127e43583a288df2f5410f8fc3169110362068ffb08de15fa24ec16f0731125613383988917134448b8fa305622d82244c67d08be328c0854485a45e2bdc19c8b32883743bc50784d708e2104c39080490ba616ac24287db0df60834645815b0836497c92e87b509023ddc44a8d7b08ba115c58389d313b201044ef898f008a1cf480984fd0966261429744859cc211c644a8b5a88b714fc32980dd0b15116627986b2889320a42e984a0888b1c0c15881e105b6251c4a08c31183a35a44458c4a887f17644ea443d86c20b8a219c86b029a305a214c51b0a2a17f220ec35105c5106e44a841a85770aec7c3441b97b61dac5ef441789020b22203c2c323c10cee41890b304c5062e15c833b00b1006600c818b002d006604e818b00311016430892087fb259419043f98f7e0b621f7c765110d0f8e4138746822f1a5c08b43d586a20b0c1908c95032240f21c3c3510586209c1088386874f0b0c41387ab104a1a6403743878642325407fc19101fd0dce331806e86e31764182433f8e3e410a19ec69300dd04260848cdc866b0d6c842432796e60c9c0019244864f227c5bd431f8bb2211a18dc1db05fa3e9a18ac2c705e9018e387877503be3b7a003c53910a217a42f380070272018c25a43138ae207ac0a9427f84fe159217fc2b7015e0b7a17ec8051012203475542e582a6209201bc67d006d0b765f2852d18010b564598b2485a71c0417e409981660262167c85d067d042619c810882ff16140bf42c98d0a1dc2155c7170a250a7e42a84588533152c46f429580364302148c2c70ee50a2e3858968850f1a1431c42838b5a191a140c14914bd09ee7a2918484eb168c8ae41858a960612062c2c3018909ae16583fc84c70b0c4e1425d8a9a3c5212accd50145054e2a6825481870b340a9406f818601ba0a1c14300dd05260a4806e817b02f403740bb817601ba0a7c14f00dd026e04d806e84ab153c0374097812e01ba0a9c2cf00dd006600c8152820300640804017802e054a07ec01701f903fe00b80fe849f194c071825484972f544498bd884832f645f2863f179508fe03d8da6845b3e2c5dd42218ada210210fc00b161d00c60188bb2843b2e1c29c8b82841f170c7cd8bae837b2f0c3838b2081430284080417f850246542c58d0f01be2bfa0a2cb070c862c12092c75f1765007621a801d085d045e433882f1ea23d2403740eb8f0e1dfc31a4091828a01ba040c091010200b2048c7870efe2292040c0810f12051c433878b0a9641c43028e2509961d4403d83a30742437c6d3819519ae165c33340818f12051c433878b0f0e1dfc8d680eb114901ee1688a0880b31c5420b401d851a0a8a005c1070122007400585ab0bae2f1c08b8be1174a00bc5ea863f176e2fcc3058a7717d6016403d904e80b32cb45f9911108162edc5d2802f17aa182c2408f17134a25dc6ca845b08aa233c4df89a9186226bc31f82ff0a722ba45548a691966179c0de8159011e22dc45f890d1312020402c84b502fe05f43968cb68103018c29280810cf1045e8b58be080f7056c82685ec80b326bc29c8cb30bce06f404788bf0e12262447486db0f7212d2005c00b1cca2d8a005c635003a2edc048802f17aa14e45f9800b10920cac1ae835f165a2e4410181248017024400e802f17aa215c31a8bb70a722e945f986fb00b220444148bc70b5e404c32890fd134a25dc4d7916f18b22f843048d951892179c229800b095201ea02cc635003a02445f9884511a60d7c02c811683e70b146d2401d97c200748b54185818e189c2be401d8c6a0d7c00e8e6116c604ac5a482b10bb22e940488bf31252349c6a58849178e056c5fc8ae717aa1bec29f920c803b17645d2809117e644448788c01226a2f5400e89291a4e2f1c5fc84810a7e1a143b885b517c100760958b491cc202440c2894f060600720c2cb9116c62cb45f98203030900768788c0102562d247308b63165a0cbc15885d9003a15fc05382dd05be48e40f08b7b17d6046e432811a803b17648788c01226a04ac5a48e6116c62cb4197809117e644444c882b10a9a045c00e81f30b06029c06382dd074a00fa0f9c54d103618b456b878f230609047d484cc830b419c6fa412b9cc20416064835d0bb2010c0958d871e6206140f9892b020a10fc164846b1fa2333417941f39e620d742ec8d87030a264481f810483a721a48c041a3856219f419787031d3504965a482b110ae2acc4a789b105ce19f45fc85ed17d5043e432810f078619a456b887e821f220c3178c72812343a40e98357036a2fac0d18bc7021e02446348bd52082028a048c1d306ae06d452e8b2d034638140878beb174a39845db845f178e16bc88986cf155229a45a481e122de04945bd8859056606e43968c5919aa18245ea89d1119a265c4ce86810d06193c4b68c510b163d6c2f38cb301221222092c8650249077633f81c683a72d8c8b790e906be06d45f581a3104e39748898bb7108a2e942d5845f17c2074c425886510c22dec15c81b883a7068c1af8827108a38145f08b2d0b56210c37d8e5d22262edc0da8bc7024a2dec42c81d2824b2fac5d2845f1bde) (ReplayFast.packedGroup 6 0x263c0888f9f164a22fc020890902760452092c303075a21bc092802f221637ac11d88950c6a2f6c79281b516b60d7c641423ba1e20c0c092802f112a0b8c1958aa71649049609287e110a60eb44378fe11f6a21d444a8deb21e22a6c52c853904762f6c3478524824b3ed40928deb0a72225472c867b21e2149629c861517b61f841d6885310ea1d9418189770e461b14363845303aa15944cd85ab06562122092c7e110a60eb4437852514c22ecc5508bd1024a180443a823b8ed61ddc3bc852312b60c0c42983ad056639647d386810d4e391c11d8f131261149642983ad056619f44d88525175a15041818d0703c21c0c2b082e08a4b14e46f54523912a2b6221dc43b1dc914661618ab51c52141228ac2c31fdd09d62d1886b04ea3ac43024073905a01ca065c8871d46032c12f44e590d2488443f44e38b4605cc0b78a2f0996029226ac01b0d3e082a137c26f02de018211ec7c71b7208f4610424b8ca2092a151c3cb003a0bbc65880750545129e828802d224d11be2378be0894b227c5318bae891721a403d882488b7015c8ad41e7814e114c0f3426984d2469222cc469047d1036064833c839f073c206442182323e52206c92922b506f60de916e8807174c4ea844920750fc62a485d3105242342d2819308190f66693863487a3068c4e94347817a15f218fc80d011908a6621807c843b063400b420b8eb61d8428c84cc839b2e3410e80ce837b000c8ad407f80fe2f720dcc1bd07b1036606e80d9182106b61ad83cb085a10d40c38421035906be7ad91af134905ee5df8b5b179a2d042818b0681571b240e08e8c80ab0d7c18f404b8a92174c69984590afd011e0558ae7104e011c10f90f11802028c0d781b916c607340258bc701be194429f858b135a255c77c88a31dae210c657832b1e0a39dc6888b7b07ba17c2025c04721e230040558ae7104e3be405181af041617e429c87a902f606e45b1800b00962dec02b886500f63c140198de90a29012e10f8b2d0672209c00582b922da32bc02a804b1161082e0558922839b2b9c41380ab19dd06e60558402823f265c3278110808f1eb42718523014606bc3d68ae7104e02ac3d48843195e104c420832b06be3c145b085ab165631c4158811f0bf2011c5e28ef909ca00e476c804b83aa3182023c53916c2194402580470c122b3a08fc0ab08262d845738827195e3c1415888410b56210c1af832b014606bc4918ef91c822f1408f853f07ba17c402340ab95ce209c0dc80ab04163b5c72e81cd18e2087a0e6c1b9015618d40e687ad000907365738827037202ac31a820b1dae397405181af07e21c7c76c86fb02b62fe4596867f00823be432185cd039a174c2a4804909420f7c5b18f0508ee071c158848b0e6226c44d985e712fa19c425241cd95ce0fc431a88270e3e028c0d781b90156082c76b8b2d1df217340208ed917f219fc3dd87bd1552397437d8bc704520d5427e8f0503c20d0415083271cb2483c49389a5138a08bc22d81cc85430fcc2f84229978e0fc431a80a3035e06e41058ed7165a3be42e6864316c61e345bd80570be23c141ee850c8417102c8b741b9837214bc5fc41b98c6a028c0d785390bf214fc40688090a6a2b9c1f8871f1db21bec3d687bd0f762aa45348ae9043e2cb45e380410ba63be40dc8f0503c20d046bb8927129e08ac4518ed700922d8c32681fb1ed506e631a80a3035e2b9c29c85f90a7e2f1c77c85d3104e12848b641af97aa1eb45e940ab8bf202ac29981b9035e2c320dcc5f9015618d40dc8f0500ae0c9c15f82b910162b9c38f8ed907e2117c36780a30df6056c3d687bd14d22ba410f8bd5165a2d8c2e3804106a201b469e83cb09aa3b5c1a380990452249c4be88a318fe264c4ca804d123a082c15042299a0e25dc51c86b0837302ac1598525064d06be573871f1db22e8c5958bf9101618d437d815b0b8e28447828057064e0ae45b0835100da0f2c29140ab8bf22b9c38f8ed90c6a028c0ad81af1e0a14cc0dc8bf9154a29945728bd316562e8c586845f0b8e08a468389771362018c2b486810d0602ac45f85650166184c46e422995ce2cac5d18533161a01042e3871f1db2117c31a80a317a62fe441386fb0f52056c493897d094e128c3f187df08ee3ebc33d8d6d07a207e419c834704522d8476b81d50796347a0dcc5f915ce1c7c76c863501461bec0ad87ad0cfe29a4574821f17aa2cb45d289b11f5e171c020845f12fa1dbc3b681b924f231fc30b8f7a8a67002c297c89f1df106be2fc8ae70e3e0b5c28a8ae70e3e056c0d7452595ce1c7c31a80a310ca14946f783bb0a5b36cc7a3452595ce1c7c2fc85150a47228476b4515801618ea286c21f17aa2f842868bc68a27087c5ea8be1178e2d24286cb6324023eda0eecbcd164a2f7c5ed8b5b168214fc3b381dc8a0714fc19882b11ff113f61618ce7003a0fec65844e391262ff226bc53f1c410e9e1d3909483a7219c41582cb1c0e152c433882b03a63d24681814f04d61814712815d18be36b20c1c71f0305134e38f8e6c89731c2c1738d9c803b0f2c00e82ee867b0cf40f68cd70afe0bc423482c6867b0bcc19e82f6896b12042de8e3687a31ea43f18e510df10cf64108503058d0c4e189831595ae0f4425a431386260cf412f80cb07a61604361846906290cf626984b9067a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e42ec835f1e4e0614021923114de08f4027815d0af606a40948f2320e1079e5078b3081f303e444a8b07173a18fc19c8829177e037c4138bdd005e007c2978635037a205c409870d0902010423185bd20ca2d0447d897b1e7e0d6c08984a30c76079a07cc1bd1052209c017801f0a5e18d431f881710262fdc5e590e51626080c5d4870d096a118c4d48b4d18623cfc31d8cba803f20a4413802f0c7e028c31a81bd0a46007c5fb8bcb17ca43948a38bfd16621a1407c8b130b722fdc5d4870d04dd03e64138bf70c7e2cc4101882b102a3c9c37d8723020a1b5c5f783d11699007e0518827105218d40de8523005e18fc4158815112a2efc5ee8b25220203e44e989db12ae007c446830d160e3c9c39190ef0256068c5a0430d81be0ce4186401f81f230c450c8827003e22545ef8efb17ba028c31a802f20e206f415486231afe056c31f888f053e0f741938f7f029a0edc8da40f9912a209c41580f88a47028c413801f0c6a00bc83881bd0552188c41c883d0bb246941e280d2803f028c00f915a8277148c09d40d98b36148c06c40158a46166c00a46b58a46401a353c5230b3627da352c59b0a464052350c59b0a463f7a010c523004101962cd852300c9079629181e48ceb166c6aa46738b364312041c59b010515ae291859b0ad519c6291859b21a919b62cd85231c8d19ae2cd8523118d081e2cd8523040d003e291859b001d199e2cd877a8cc7148c2cd8f72801b166c291800c8cbb166c29189668ca7166c2918c268c97166c33946018b363a822fdc5231eb116ee2cd85231e6d15be291859b1ccd13762cd852311ed00262cd80088977166c46144ab8b3622ea246c59b0a463a1a21ac59b117d10462cd88b68813166c2918c0e8533166c29188e880cf148c2cd8066851b148c46442898a462382026c523009909c629188dc84d3148c61541478a4623620a0c5230e1102462cd852319fd007e413802f1022205400f857b0afa433c048804f10920d6c1af8f3c81232044413802f102a007c2bd857d22360da486784530122028c415876504fa09c46fe90f9112a40a41348c4f17b5007e04880a31052209c0178811102a20e441e8635028e12ac00f8e2519f2181470986670312065481787d9085e1fdc0b782730919007e4148827005e028c04888390c6a051c25585d9107a20ac6de81411e7a0a3400f814d076a0a240ae84350552018425d853109f1007e4148827005e028c04888390c6a051c2558811102a45dc2dd902f003e1fda146c829104e00bc2ec80a3012220e431a814709563cf441e8817051a017c4b5428d8eca20a4413802f0bb2028c04888390c6a051c2558f3d105620f46de8141128616ac31f8811102a018427582990bfa1f9431e81d504d209be5fb8bcb1752451c5fe8b130263037c09842699286322c877860121e9051e40888151eda42748d385fd0a2240046f887f704da1e92048c0a3104e00bc4158811102a204c31a81bd0e463c9c26e883d01221604867846b1b7a05042088a4b04d201820a0c165028e05046f38435051a1022048c4dd107a028c31a87231052209c01781bd1e4e204440985770d8a054436487930822024413786f702d2362c712905d085d137605186350e46209c01781bd1e4e204440a857b0afa2124867835b1e79049e1af81268123209c01790711022205404884dd0c0a433c27585fa89bb20a4413802f20e2204440a881304fa20e441e8f930c961374255856f012e427471385fc8c97205c23586c31f050246413802f1022204c93181eb0c961af486784690122326a325c81510264074362463f905618fc323cb6700062d8c44f8b5a8c7f20ac238463b8e46104464d46398e263a6459346219a2e2fbc5dd8de31c021ac2301c869193213a426a4601920e1aba07fc32501fe0c822fccbd917de2ea45898bbb0a7238042e388cc8bef06f444e45ed97ba18845fa45cba31e2df22e4c7271085170e1da900e81770b1c05d45b18032169200ec3cb003a0ab42d6881d11fd02ee05d82f085130fd47f48289085516b621a826d055916766c0871d14b6469444382a915ad166e2cd859c8b4f24ac414835119a6232a2cecaad11362a6a2cdca9b113e2aa400188951561166603f8b408b2f365c5a045958492090c0a4813f098201822c8c5950b221e0443088810f861e0434b88610eb2315452d459590c21e04799800317da21fc11c8593994a296a2c8c0030f0221845d388810006349c5dc845f17ea19f443087811e662d2c3ed83bb16fa294c159858d0a72217c48a8b2f138a35c208fcf1101c2047a2c6cbd500062f5a2c1d13f1fc22f2c1208bbb1c0206ba2b8c5b91ba915b61dd8df28ac3207c33a455b8776204440b8acf1ad622022acc14300c1155e16590748aa30b0c1e591068a47148c2a84555816a171c61f45518aa22bb22a9d25103dd154644d8ad88a472b642918af10006227c574454f8e2a20da2a6cde7003115065ec8dd9179514ce05a84888a5f043c6354525822243da11dc3430db106de33e8bc082772ab45368c10824b0b5c2428b1706622bd2088c12506060eb444a811117b6313c4cd8b2506820cbc5838e6116b504468788897112a2e2452c8a9b024a256c18183ad0e463c94793892316b62e745838bbf19860fa406f83310b7a47446888c871a4a3e740db895519ea) (q (ReplayFast.packedGroup 6 0x19b20c3c36f110e2b5c15480d282a305443888aa282a32cb43818bf2825304a45ce414d973a2c9438c8be082531c345ee4123800e210208ec54901920d3c2ea833c81e3260c3e4901902b902fe11a823701b1007e4358075029a007c00d80f1017e04741628a79032a424c312915a823b02fc00f801b029a152c435811d0c4a028c7a1909304ea12fc44c819120f21e64442411d81e2456a05fc01f0a9621ac05f84cb0d3a3d0c838824322fa09cc18840f1803e006c0a6886b07ee10cc08e8123212646b43128623076e0c5c1338261025206a4078842d21fe20fc8d2863482530fdc435814d0246424c3118317025246b2091c11d07ee10cc00f801b029a152c435818902a23d0c13a84bf0b0215ec0c8907d062e016c1308305024610aa0a8c86b03120fdc0a690710c460c5c094c261126904761fb801f029a152c43584cb1e86414c8388243062d007e0a6886b00f6007c84991ad0c4a13147dc401f803e01ec2a5886b032a064c2f981871e85007e03d814d00ee152c435811d032a127c14081d10252007c41241298a9601ec03b811d032a17cc44e8acf21fd02060a680770a9621ac0a88129010201ec1998fb9093e204c83891ad1e86064c0c384cf050213ac0e19262830f21ac0a6839d1f72130c45584e300c102064358187010230941c7824320e1061e234869300360544094814d00ea21ac53c82c5030e06448d6418790d6061a0c8c01b00ea152c4359071049a3d0c2c08311097e41e40b7907d07b505460a680750a9621ac00f89b502a241c48d68f43032a06442c08333097e132c030824d02de0c42199c9b5047e0a020c8c54b10d611a411f90ce82a3007c0a6854b10d60544234807b047e34847dc41518a9621ac00f89b5029a05447dc8821058a061e88186cb04e612520a8c3f7037904a6435814d032a46b42a5812906ce0544395854b032a21ac0a691ad02520d9c2bf83ff07ee424c1998191030e0d8c76d85dc86cf21ac0a68195235a06442a586bd1a4211a4040807b1a6a02921b1c86b198a37a4248807a825305341ff83f7032a424c43591ad0666152c2ba857902a21cac1b3804306c604a21b3c54b10d605348d690930af205442ba862715320c14078823f0dc63aea0a8c07702a2363c349811c8667188c43583bd03da0d9c7e441a390d6168c0a78604823f352400a40e18bde17ac333861104e1022e1998b2f249e2d92003c11f22b6047c4148e1b003e047c82888291c8218fc41380e105ae0ac40038bf70116148c2d58be50bb23f845dd9199113e06bc84d85831802114c342835917f9022e08f8007085e038400f88290c7e209c5d48be517ee14fc16b90511c8216d4240861917de148c1af808b0c69001e070811f0c7e001c24184b50c3e18d444a8b07164a3c9c5ce87230902068a30fc5d90977225458341a383462f6a25ac0e10c7e0cc406f842f0a7e0ac4414801f1c8220ac4138895096a162c4d6895722020c2a25ac8950b7a2e72241c8270419001e070842f0c7e007c08f90511052209c1068e810a7e0ac47208483112a37ac3608b9d134a26c44278689000d10be00f842e886b3ed45ec40e1803e0384217cbcd023e038e44a8bd881c312ec08f863506b614fc00f811f20a220a4720882b104e204440b80e1112a2fdc5d490551352233c6188a1701c636144478bef07ba38d439183b51b1221248bd842f024236f2071c829003e3904413811f01c222545fb8ba920aa26a4618863f10221ea48a381e70e1a080c2518cbb16261c8c1ac80eb0256302c87087f681c3047c414801f1c8218fc415882717ba2e7424084b5135226b461889570c3e222c3e087bf17ba120452c81e7220233dc40586890d0e0c3c07180e1086a0a6230fc82717ba047c41581e722023c2a25acb9d17ba12d4360812b160d12ee7dd811f8c7e000c08f82b105720c9c0dbc05722322d0208fc003003e047c0ad885717aa06dc69384ba836f000c00f811f10ae2f547218057167e209c5e8815b0c7e12ec0db8def00fa1d944008bce897722845c3411f823e06f219ac4bb1215047e0018829003e20ac0db811f075e0cd4289861f0a2614fc356c89f179918ee59e853f167d0cd630a8d2700060cd208fc003036e047c0238d27105220ac41386ad1232263c31d800b1ce51ab600181b7023e011c693807d104e18ec001886f17e619f422f463b8f6249920dbc63f07ba0fa42ad8326823f20a400f8e410c7e209c7f6888f142e2534467863b036e27a45df8bbd00123f0c08f8b3c8c77209c31d8c8b1a4e374c5d9463b9052007c72088272322185630a88110c5a2b5c52d879d1101187e44f8bbe8c2b204485f887e836f1574001821f142e233c414801f1c82209c44f86c0823f20441ad8f3306ee431c12f4009836e2f0a003c5af12ee32f44d786510c2a149451f861f023e02dc00484bb131a242c003459b8822051a251c70d0945117e5f5800317dd079622f8c7b0d5a096c0f2452f80ce051a291c24b1661128e240820301be16f419c8db11f9e26b44058fd4834719f440a81a3253909be158812504de2bfc5848af5090219f4925426f8562037c137867d101e26c44ab89a5061612d41018b1c84df2c9c2318b9e84972f2c5d48b1308c62d3211ecd65204903e61259218809f4284596401f904e00bc00f852f102a204c31a81bd03ce) (ReplayFast.packedGroup 6 0x1ac5b3803d00a22eec7008ba9094e2fbc38b804301320ac40f080b301622e5407b9057000e1c844f781f901b903de5f78bfd1bc63e0431040dd807a2fbc0f0832f056201442538ab3129e254c68389b111ce3ad46f182270eca0a7426140b180d60d7c05840b3807a2fbc0f0832f056201445dd88090a720bf43588bd9129e273c016894b064e0b7c54a8e77014e2e5406a8126813301ac0038098801f01ac5b3803d00a22eec70084a717de001c5fb802f086a14e4598800f0133234c5a6400f840619f419780f7001d01ae5b3803d00a22eec7008ba917de2c4c2e3806b172a339419b815f17ee00bc33e8701086a14e405982bd16620104101825901ba026400686130aca333c4ce84df25090376015847b12f6320467b40b3807a01445dd8e011752171c0b5802f086a14e45f78bf70e0219f419b84a714e203744d89287122a02cc4a78613138a2acc219820503c905ae0288bbb016a0ac406e415f96ce2c4c035805102be2d34174905682bf2d9c5898ba900a22eec01e8bef050a2cc206ec051094e2eec01e8bef17ee00bc33e84350a723e32058c007108901ae5d4803d17de01445dd800709422cc41428b4c80a300f45d480dd00a202c431a806b059a44cc08ac387080503760588b67007a2fbc0358bf70cfa01445898bcb16620c7c25140b197ca18d403580dd016216ac024915a81bb001c425815b224e414416581d3003e152c7038d7f20e222447a480d994de090c0a7875d04d613240ae40b180d62fdc31a8051162600f45f78a71000e456c024841306aa2cc42e986fb175246640b58bcb21ca010433188fb12f6355c0c080b1135230c48cf8cab03f207f407f80d90d6a2d3464a83d5052102c65388b3117960144589806b17ee198c492803d17de001c2c485410b1e150c06a80dd1c9e05041ee81ab047a02248a3406b807a2fbc598806b0e2e2ea2035c06b16ce18d4390841322b501ae31a8721000e44cc6578b4d007a2fbc0f082b100a22c4c19c86350e4229c400389d5124616ac5d48bcb0082037c0358f1b03f207ec05889ef02b62ff46f18115139e203c35881e30cea133a08acb131796037c15882d706720be4481810d1296255c08a822f05b606648ba413d8cfa0f446b440519cc20142091c51b064a065413c4051800e39740288105172a2cc45b38bf7040600f45f78b4d07ae0aac5d440e3877e3e5a040c0071cb901460038e5d23921764091403da2b600f4003805117ee43cc31a8f25195e2d9c598884306be092a028cb3101022d9c347871f00a210d401e8bcb000e2f9465783e31e4e2d343558485162607e40c840818e3e104a028c63502be2fdc34780e3000e43cc02a8b13007a2f2c5d48be50b6a43947928caf05c62d9c5a686ab0656037c0fc8e090ae2014423b89511cde04f450b87a9010238d4447415f81c6001c8798055007a18d47928caf03ad038e01783e3007b2ea400386350e462f9459880e30d1e00f44c18b4d02be2c4c019834122b63c944ea8b670306174c27882b118de11b45dd84a703aa26ec0e28039045a38446f48bd9128225243d4886b11f233d471a888f0cde15520afc635000e1c8c80140e38c6a1c8c5f280e30bae39ec89840e397522cc45fb870d000e18d43918be51626456c7928caf16ce248c5a682031776129c0178fe105622414071853903aa057c73e868517f90ec62e3898b0ad10c3632b888e845713343ae42018382085a0ebc52316cd06ee393892283572cc45a68cad068208aa0a5c7931fad02de03083c702e224b2057caaf000e1a3c38f8932815302bc05b859a811300bc2a58867000e3502032c86f22b643dc03280890826052a044d0f7112a2e7443781e71c8201940038caf205206ec5df8a5905f20ac419780a9005a37ac74083e3064e2f6c60a8c67154e1c5c04481ab129221c43bb87790d06327c2b540a990de43dc0f3800700ca32bc814832f05620be47208635112a06ec5df865b0cb22964446840b0a9601544208b070b56010406f8d11129e254c4aa83030a4a239c67a898f07620c9c08a81131f3e21ac00f8aaf034a02a43e4890d0822019c0fd81d704ee08ac10a87171c2241620ddcbbf000e2f74017805508262c1c5ce81e708c6052a032d0f7112a2efc32d865911122234449886f0c6a3904003863d0df61c840dd872317ba00bc5ce81e71a8e397424089d913b62c1c1bc89570b7a0194100830d0296106c8f4805f2065138e5ce8d4717b9133e22e8146899714b444044458cfa0cbc22244c590d2017c154824309aa450a261c7210f861fe20cec00706aa282c1f9854d033912d62df8ff0892b2184001835b07960074734816d1e8d038e0718835113e1632166cf1d059a34ca21ac835086a1ab42c644839ec601ea1e9c5ed1abe000c5f942f182e20f4c17844338672312a217c56f111d10ae23584b315321602206ce6b0dca28c21ffd129053d0f6e3c8859c877b08d41198014876f000c1a884fc859b423c7ca40ff859a03fa037c06f199640f21d3d0491f290e1e27983679f120fc21b1c35d017a1a4c51d435d8bb20d741304275800e397413a433d843e2e942e690fc8667054c2c043118a923d9a140c05f181109d60d6837704da2b5a133c06f0af90986064840d1dee054a0e5c3a7070e054a0d4c079104a072c506419181be0c647db4189846e))) (q (ReplayFast.packedGroup 6 0x344410f40b59a4e41440c883dd0f52057c3e28cf301f2486482f888f0a7e27c2058c869000e00fc1c98e0d072a316c34f854b043a017410580b11a4e02d418080eb0d7502d6434800718b6152400c80b10a96349c828800f007e08741c98f3f032214d409683dd022a31b42548e410bde26cc4a88895205239745838bbf0562049462640b1807e0e54434800718b6152c1c98e0d0d3e063400c809b9346038a01fc3dd10d2006408a8007016a064404d810318b61a7c1248ca10a9205ec0ab84d5193201a48928fa909ce1ea40388cbf0006215c72085130fae223c2698a1712a208fc01f81f904960ac41eb80b1060d092e4598b36847f006454681f9007d055e0818ca10cd2003c11f83b914de055a11fc103194219a48ad417b84920f143014103821e456c0a9809b016a0f7400c80071a4e003c828823f0916040c33d8419205a334c44a817a847f349c007807110d2001c706869d098e0e443b187c502af22547d041038032045405a8d2707ee01c40a9809b10d2001c03d823f09160e8433d869704861d3c3ab875302ae0294040804b020507de0a981d30206176451b815083a7174c1cf4157a0a206441ee80070182463405e806102ae144428d81d30aea07120e9c00709f215dc0e2c27b0cc1055e679811720be0a4c2819218822f14c48ce409b90d2001c1628e0d08b60ed48bd8ca101360dca05ac869000e152c62d80b50a9621a40388e230992188c838860720fa090c0af83a110422a2205ac10f22b5006600382cb038a0064435854b02ae38340e981170c4a02d40ebd0f1001d055e0ab801906aa028c8ad41578032001c0ab8843014643ca0abc0190146003c0e282f922b6106c87840198032075a0a8c1530bb20d1a01fc15108ea07dc02d803e82a31a7c0ab409f801e000c0a8845f17ce1c1c5934019a2160d5404f910b0496071416582f921e2006420d424ba2160d54120c2e321e108f63308520838b0714117c00f005637aa116cb41175e2c945ce8a11160d089e4328de51e8d08962378bb6842f1a743a7814307410796007802b1b75075e00781c5854206f20d5c57b06e216020d2c32716f9067625884ad0b35014e161832500a63f92034c69f00d103161a782c31a7a03147b041998d2a1a3c40991db069e3f9201dc8650076059c7a34195869a0b0c1904191979a10d444d8bd682d724bc183415f8536065428f815c815b091c121859502ba12f4056855880e30fd403841598a3220c407a833b04c642c47a28e270b51055e168921c8273054c133412790d2007c1c7807b029e127c712824702b9010e42d89b10582010a08ac4710c8d03de08a82cc80c7018c6b1866c81bb1cb43428f4d1cb62fd206cc4ad0c26179a05ac2cb003e21ac2a5800718b622440e98e0d1afe0364838401990d20062035c2f705de01ac16340b38cfe01b200cc00706aa0fcc0ce832306420ee400c88ab04d6085a058c32f163502664b68cb281271c5c25a408f811e056409c402b912a1574885802b06be26e404982e3005d024e885855d0056375c49489b90aba02c460a8bdb01322e74003913f177e019404987211fea06ba058d10b00560d7c04fc86f0c6a001c7634099a21600ac1af800701323b1c878409981322efc2ae913f173a21bc5ed8c150126027c527879f139a327c4e88cfb1fc1024e2ae802f17ba375c049409fa2161f2c0154099805624a4885402b9372442c04c8b4106b615741078b07173a213452c80070fb61ebc1718bdb182a250c0178bdd164a10d46eb867d008214e485b88cd199e265c4ce81d503b21ddc4c08dfd18fe00ac1938673132502662ae820f160e442c5ce82d721e2026421a802d064e02141d6811111fa253c0588b5b1e4a2f6c04f8b2510123e92058c2d70aba10d40168085064e02d420583310896193473b8941096e330c5928c3f02ae3cb40d28225121d026688590f1160e02d42ae820f173a21340038539147e027c4cb89a10e463c94640894b16b60ac4685891503aa19ec73e86c918de0a547794093977e019453b406b9fba016c716405186123514089404398ca245439e873f057e00f625884ad0466166a014c8a10015003e00780430c6a397c014806b007a01445dd8e0117522fbc0038bcb048216bc7f08a77035e2fdc23b84d8808701445dd806b086a14e401e8093001e010c0358ba900a22fdc007803d17de1c041a8867d000e232c0ea8fe10bf100a6598800f175200f45f787170132075465682c306a20bcc05380b11796169c0588bcb007a378c0288bbb00d610d429c800f1c022ea45f7841d0052356c58985c7117102c601e8de317fa01445dd806b086a14e40078ba917de16bc20b8d9f17ee10746ad4099807a2fbc5d4871700d62ff402884350c42273464f8bbb17ca3f84468406b80a200bc01e800f00d637141ab82e30c6901ae0078051005e010e20e8634801f0144007802f0086456c3e58634801f003c02185d721ca014488b8bcb007a2fbc5d48b310e2e2d9c2538bbb000e3f842c18a7708ee2fdc31a82e90e422d346568eaf056203da021c03d17de2ea40288bbb16ce2cc45898285169a010c01782e90c69010e5f2803d17de2ea40288bbb16ce2cc45898285169a1c5c00785ab1c0210d48ad8fe106b623444ce8c5113023ae416e82e917ee113c16981d50fca2dfa007cb31001e) (q (ReplayFast.packedGroup 6 0x1a7462d8097003202940b78171018e05a409388850142030400740a5800e00fc025809d10d2029422187550a161602052c007012e006401f804b013a1a7443480a50bb2028462d876101c638341c5918b0cc203cc44281750162069c8ad40b18162003a079c57302da120c0cb851d00210296003886918b600fc025809d0d3a1d84071805b012e15f456b816d001e0294060c661032e02c644890f0814b025c00c8101000e21141af915a812f012c01f88690032001c2a48c5b012e02940a1809c814b15242e98c7900ba001c234844107e216942cf818501e630ca04ec8690181025e0528869000e152462d804b007e027403081d3012e02c4060c07b1ae6122a058c00710d2152404e806103a6383416281cf0609025e43480971c1a1a7426091d6813b029443480070a92316c2e9803f048602742bd8d33016202f6410807b088645f204ec007007e15242e980a5017a0f0c121805f10d202747dc807b184a18da04ec007007e15242e980a5017a0f0c121805f10d2316c1c6809d0c6d02f6121886907360e64410807b22fa309422385b0814b21a400385490ba6012c01f874501d61d2c75481f309160e64052806110e602f4060857f039e3cf2060c5d30a92001c220859f0bea0a0205ec5d30a92001c2bd8d3308823cf42d281191089029602d850b04f9012e01f886900321e540a9804b04860294410807b017a174c06080eb00c231e42348441039e0fc2075c4f709e903063ac8c0b098231e403040bd837a012c0528397071601ec16282af1042001c01f879501c60644123824302a621a400c81151a4e003c82880650cc202f42d585d9014203040538577060a05a40cb815d098e1d642418477091e03ac4a180f9167a2f0c5e08b21001236ba060c007003202944108869007e1e540a9804b0486038c03d838b017a17640508661072e091c060858102121d6426084c700c240c40084109807e1e540a980c10b02001c00c80a5104221a4025824301c601ec1c582c5017a176405085ab0cc2349c007806520a20e5c1578191048e04543b2875109ee120c030847702da065c0ae848f01d6250c07c8b3d17862f045818b210406078408440f98a7e272491d826f04190306434803f0f2a054c0258243000e038c052882100f60e2c05e85d90b561984693800f00ca00641cb82af0322091c08a84650ae62aac2218441181601840ba8215034e3c240ae85210fe610b4195925d0a7e05fc0af89ad12ae0c2c44a9100817b349c00380c108ca2aac60580bd00c215f40b688410fe210c2060c57b198213dc2748758817b349c00384651556302c03085b70fe22102052c007007e1e5402580e3048e054c43480191c1a0b946d386970eae03e41ce80bd02a2029409c857b0afa1acc276918d059a12640608cbf022e198409240c190d2001c01f879505ca1a5c00c80bd1c1a054402580a5059a12640a9857d231a03046d3857b0d6613b407c875701c6091c69386610362049629081970021029608785d3001e001c01f87950096038c43482e50d2e006470680f9073a0e9433d81531b4e04540ab80a506e636dc0a7815f024a2cf20afc0df0c3d053e2e985ab029d055e2e98007007e1e5402580e310d20b9434b85ab01f20e741d2867b02a6369c06a8156817b00fc43480f9073a0e94003879505ca1a5c33d81531b4e383402580e3048605cc56b806109e602f405281d30afe03542d58157837a053e00780650032064401f81150b8640a442882b1020604965e18bc1088a2c82081c53f2156162a05ec04b048e040c0088007007e1e54071824315ae21a407c839d02e6018427982e50d2e054c7068373231a02f42ba8db7022e065c81d8660822f001c21388448207001c01f87950096038c1218ad7001e21a407c839d02e6018417287570d2e383400c8077020646342ba812519e6045c87841258a360712081c15303ee029207cc04b10d2001c01f879505ca1a5c3ab81531c1a038c12382430286025c0a4806102ba074c08184ef01f1040e4348007007e1e54172869702a6383404b804b0486050c03081d3048e05240ae875701c6160427680f9893208f2071c247048621a400f903320e2057428b8e2503460e5c703404b807e1e54434800700960274410900b00f502764348e0d029e127a025c03f0f2a21a4003804b013a02c670680970745027604e804b007e1e540a9886910420b1403d8763088615ec2ec83051e7a127204ec04b007e21a4003850b0162018404e827310e629bc1cd8399058a3cf405ace5d20ad02763ca8869081e1d6c7e2907920fa208434e80971b6d012e04e804b016313dc274875c809700fc434809d0a16012a04ec03f0f2a054c43480070b02116410d404b807e1e540a98869000e0184025848b1e52108c55586370b01012e01f886900c21e540a988210d22377431b80b4807f21a400c8007007e0e4c1ca818d1c1a02c40a9814f012e050c6d3804b134602d404e88730c5a0efc11540b58436160204ec04b003221a401f8395000e0e4c70680b102a6053c04b8143031a268c82b8a6f0eba0efc266844d09d21602025c869000e00fc1c980b105ca19ec706814f0322054c6d38143013a025c1ca838907ba006408a8d2700e245ec82880b50096038c537821b098a1d74780858081c7003c82f9219056214fc407889312ae) (ReplayFast.packedGroup 6 0x3da012c01f0022000400c8115008e009401685490ba6415c3748cd300ae0f4c04f83611b06002c926813d05aa2c6a016c025003e004400c8007005a2664015800f00ae0d842e4402d804a415c012899900ae002c0168191004a0044000815b0032045429c859907a622cc0674025803e00440008635014621941dd81bb0995007e00f80250053000c11740258052009400f802d03220044000815b0032001c023804f0a7200ac007805710ca0eec2f88def0b3200ec1ee83f50066190c4da888f1bb6285c50a83a1129a0abc01882e70069013e00f86cc8053007c0148003009e003a014c02d03220044000815b003204540238c2f00ba015c7ba9297056200a45db8bf9165a14e466340298e4a14e401480ce80bb003c0158998804b009403a800f10ca01e43cd8978804b009402e807700f349fc00f802d002200040ad8019022a000c494800b039a0044001800b000200b40c8815b003200a601485390e4900a64598598804b1a8c03b800300ae097c6f780250016207c29a86c5005200040ad8019022a033c74e4077801e01d6015801f009e288c39186cc809f00ac92c4025800e175c00f8865136a009434980ef1add009612f886500ae00b451d84b3078618cc442401f8a92174c00f801b0d2611a412e8c79004a0d74746872300ea046c02740758afe017c0758362809f00040768636804b174c00f854908d215fc63c86930032001c182900510d600942838e270cc9009600f84690d26152400385d318f215fc182900510d6015c12e801b000201d4200804f19e6063c012404f80ea001c802886b18f2015c2bf8001003231f4012c637050203ac12686cb05da0e6200fc011003200940278105003e03f403b8193092e423200fc5d30a92007a027c0250d2a013c0f49141000e15244da886b0ba6004400c821900f201d424b8665133d013e02780110ba6018423581cf2075013e2a48025002200642e98c791f2a0e9c0e780fc804b174c2a48025231a15f4027862f001e37dc491404f8a9200948c681d300c2454c2a48025231a174c2bf80d500f6001c49186fb0e4640444328cd30656004400c800f000204547e583c9009e224c10180e923c500962e985490022007e003903880230044050801f004a21940eb402580221c7c012868f013a001c05785490ac2088405540a1813a0094435854b015d007e012809d0032007c0c88003001e0044012871f0d1e027400c8115000e0154171892306561aac0fc9029112a2c1c5ce8bbf01be0c6404d4011813a0094000815b0032045400380a100061c8400781bd2052225402a89d50022248c72082b117be2f6c5838bbf0b56064433f80df0205007e21f843c8023009400f87c910d6152c5578721003200443ff8e970a1e0342008c02505c6007c2a5886b0e42006415382a9083e10947fb801120e210a40b040a1804a000400c800701da02842a485d3039e45bc31a85f107be124c03840a194ba0274000815b003245bc31a85f107ba012e289889f0095027602b800f08b60d6c120409b80ca135c5df40978ba615240e983670afd012e0ee8bbe804b00fc015800f10ca015c001802d0002006400380250be20eec03884cb0d1e1c7c3a381a9144600ca012c03f00560094007403f8d9a000c6f5800e80030004007802b007e37aa000c0011bde06f2000c04b00ae000c01f802d10d2001c33488730f1e026c272860902da000441282270a6a3d140168019016239041ee8513022a0efc156835f0949000643984e502ce1e1c33480030032208c050874b07320a6c000809d00ee147c28e8096813b1d2403d803f013a1f5a000c03f014221cc27281670cd21d2c1cc829b07ba0abc0b6878f0f0e00043e680b180e206f2000c02d1c820ebc0c888570f52015c0018019022a20d40de87d7055a0d7c27d8fed111e0cac83d80092476285c00082070b650286439804b0cd2026c0de807b10d217c41c88071098e1d8a04ec49108e63d8a04dc8691042085a04bc0070b3e3efc2eb8ce8809700fc01688690032006c34f8249009619a44398dc11942059c09f8acf0135012e01f802d10d20924301887e807f043c01f809d02a622ac2a58dc102ca005c03b812d032214d404b804b001e02c40508c98816329bc31a40a180ca21443d484a9089a17bc4d98d6121e222543e1835909c50276434800718b6028404e804b0292224408786348143027401f8869000e383434e839701421d8422180b10a163cea058c09d10d2001c70683970d3a02843b084430982316c05882c50356043c31b40a1813a21a40038e0d072e00fc050850b10e629bc0eb40a190d2001c70682c5013a02842c0857b02c60dc2050c46508d202844398a6f00c209b405e857d10d2001c70682c5016a0c1205ec869000e383404e838d007e17646de843120ad0286025809d00b604fc448810f0f4d02764348007009600fc00c809d1c1a0b14050874b073209cc1e28669017a11942348061062e1e9c0b787e90afa1fec42140bd8b0215ec0b78370814321a4003803f009602747068c5b0142030405e857f0b02043c06340bd88ca02f403040c7800e02c4007809710d2383402585730c6e1304241851d09361f0c87840c1800e21a401f804b013a028470682c5060a043c0038e5d22b502c60718c24814b225400740a190d2001c01f804b013a)))) (q (q (ReplayFast.packedGroup 6 0x1ac15186bf103a3cca008c03f002202745ed40118016001c0de803f0056003c6578255032214e403a86fb0796083c1ad805700da19fc008889f037a0954001800b092a2fe2008c1bd04aa002c24a8bde801701d40178055037a002c494820f04aa0644008804b00020c9c0038079210e1b3429c8049067e1c7c34781b512220cac08a818307d231bc23681b30382177c37a827708ee00d432186550cae05140a68a59186a102402083b100a2115406b84aa806b0044017804b037a015412a8191001624a403c86cd00921c7c34780071222060c23681b318de075408a8001064e0fa40da832b067e011c29c9087041e015c4478a17142a25344a289af1926089401a80d9113e3b143298b40809314e4458889f045a2f6a005c011037a015412a804b005e00041938007227e39041d7874714ba002c08a83e900ba144a005c011037a0154025802f000e1d1c52e8255075e390489f80490bb6002c02ecdd1113e2f6c5928c15168229640de8255032201d402b8001064e0acc0f08d9b17be3164304926f21921a0c3408997133a25b462880631965015631a804b805200be00881bd00020c9c00380551cba00bc12a800f112a012c39082e3082640a45df8b0706560454088894f2355012e0de805d005f064401781bd00221c8420981150006003c0038e5d00aa01d40008327205222542928b07134a026a017c02f037a01d40c8805500ae0004193804b009216ac04b804701022f1c10f8a6916922cb45f58e0517f214fc159867f1c163fb472c920f122e040c23c847d07d628544a089e1017e1a9c75e85fa8103227c040409787b206f2040c055005e015c0008b41010a2efc5ed8b251aa22f7a025c02f037a297402a805700020c9c08a86351a4e0fa4025407781a6221a02ac1bd0ba601540078049022a0044000832707d200bc0038e5d012e029c422832b1a6e275452e8d27008e09540c8854900ae421c03b8005113e190c4478beb142a19fc74d8b4880ef2d045f08bdb03c23a9c55d40558022174c4ea90f0805f00440de80070e3e0154491837b0b5606d41958413022a000469b868f0d5607e40178077013e3904040409f802206f4003871f124606d41958413022a000434786ab03f22b2c1934081837a015c0008327129e25442928a17001e000c693804711ad01de59e85970c762bdc3e98a06805f001c0de80110e3e104c491868f0d5607e408a81b5065600041938255001e2b2c4a785252051004603a81bd000e01dc12a802f001e020472e8011013e3c9408a889516822f745df80a11649027e03b8081002206f412a800f000e028c4208065013d028e0de807704aa0204008802f000e397400780750002161c31e809f009204541069029112a079c5df80a188c62c1a04fc075037a01dc01780070102250c12a80111cba003c00083270b560834814889503ce29645df8b0717b60d0455384810cc62502008c02f000e06f472e85d30806334c4918049019a0e1c008408180ee01f602e81bc80ef01f444a800f000601dc0408bb7113e01f2040c07d014a0004193809f022a0fa4040807d0006227c289409f832201f43218081037a001c04f80031a4e244437d889f178e14fc19e409f814a01f2040c1bd0ba601240e7807d022a064432185d320763e5406a80a500020c9c1f481bd00ae001c0018d27108a011c1958975111d01f603b807d175e174c0de80810092027a040c0810379027e0008327022a0fa42e98085168201d40de8b0720760cc47ca80d50612253c4a985251862003c6938ef280fb064403e807700ea06f40038baf17ba2efc5ef8e5d0a7e120458385bd059201fe0948b2480fb01dc0c88075037a00041938007175e2d045ee8bbf1a4e397429f800f160e019429285bd134a343a03bc19100ea06f402b8001064e15740158539001e000c04f8be116822f74042870500ee44fc5df8481059e2f7c1148c5917b61824943407780ea00ac0078003013e2f845ee8705000202145a081bd0aba064429c8057064e001c494820f160e30d42448bdb00fa2c9403f8bdf00820d041aa8685241e35f417388fb08ee274c08980770342246a04fc1910056003c2ae809f013a01f444f802b001e000c2ae81910a7200041938bf3044a2d245fc9235132d027e03a85bf0056003c001853900ae0004193889f17e6087c2998b48813b00ac44f845e80f7048449684ca80f3000419382b32232021203bc1bd06aa2084411881d0186392c52d8e831e8e220c0b685ac80eb2e7405280031b4101be0c8805d84aa18d202bc00110b20c9a027c4810a7e272201dc66d006100ce019803b160500ce2da8032807717345cc40338b722bfa018c0e10c1a17aa012c73f077a1cf200fc2c3000e2a740378fe4803304d41c040118ba615242be8f1d08420b32000c031001e22540de8031001e00ac00c8115004a0ac400f80110002001c5df8bdd17be2ebc59286851cba2e740468b06806306f400c80250022007c000815b0006028c2f88047032239041ee850d111e285c6b081b90a7e227c03f4025837a007c0128003001e019401580110002006408a8007006212846578deb0b561bec44a91bd177e2f7477d8bdf160e04c45ce4031804a000c814800e805b070c70c4025836e18d200fc0250006003c0158deb004a000c007910b004a007c00880191252) (q (ReplayFast.packedGroup 6 0x32c02e804710aa19fc033801912be256c4f18a150e8612bc21740679242032c42a823706d6199c7f64019834a011c42a8019095e31744f289e3135628642f5836d111d00660258271028e069402388550d4615bc1c28137026a019c13b82510366199c0ce8c5d20e6179a00ac765110e2b5c1548609124221940d280cb00ba21543b7876d0cfe0154025801500ae078405c82db128e25044f184b712da00ec2578737003102e6195842d07ba044200ac8550f761ccc0828a7d0031002e014892110ca0694065805d103621543b7876d00aa012c1d2887b0796007c159800b0f761ccc00c89611356005402b401987060df4099856e802b078439887330f7a1eec15988550ede1db433f81050c2209a40a3856f0812006409a895d0062251400a88ed0446346a005c2b3005221543b7876d0cfe012c08883eb07da00bc02b81e10e2e0054005895d1366044a00ac4d1128a1ac47b482e080170acc0998375051a0054478874313c225144cd82e1068202e2001c6a300da040401485f7124221940d280cb00ba011c42a876f0eda19fc02a804b0eca0044000800b074a0f2c00f82b302220fac1f681150216245c4d589e11a9200543a183750005045642a876f0eda19fc02585450a8e00bc380811513a60fe4812814100ad04564d789df022a17942f1803a822b26bc4ad811387061cdc11b8030822321544478fed142a15144ad837f03120df2005c88715ae18b4351800a81d701e47fe400b8552002c8d240e981d24514075410f935e256c32188550f761ef43998731020a18441348409026a000c4068384821320342f2838480771d0c2f382370a8a00ea082c8550f761ef439885eb026a04cc297401990aa1ccc00c866a8207216c4d781030962179a081c9af136232cc15f866c8203011c01a8767001d03fe0238769006903f634287b705b1010e4fe804313f50226014802b0a7e1944408884b227e01543058d95035e49e44cb847711f202243d4888e81f3204440e881b01ea14a40918ee281ef20bc34d821107f9030655a829704c5006e00d80c0815b016c056400980d20022054c85b0151029634980a4813b20b404e40f38bc221b2078c5e10cc903be2f08632802f178400b40ed8bc218c2075c605032103a62fe819081c746240c840e18c46064206fc62b03210376312819081b312fc0c840d18c520642067c65f032103362d181908197218c0c840c790d60642061c699105a006c2488d08804b216c01240c1869e056205fc05f081902f629f8416816b21740c540b186a6084a057c82f033502b60b98230801321a400440a98a720362011c023015102ae41780f0804f009c35040a5858e0662051c8690ad902862e88a74813f0d34203409d8d2e32a204dc85b050d01a64348068812f1104870408d8db2015a045c5ff0321000600088328113000406e40818002022a03ec00121d501ee0008a5680f300042e54073800201ca03ac001027501be0008f4c80db000461d406b80022262032c001221d018e00085ce80bb000451e405780022cba02ac00117c5012e0008a6c809300045c9404780022fea01fc00106c900de0008b64806b00045ff40338002300a017c001174d00ae0008bc8805300045dc401f80022d2a00ec001162100460008bf4801f00045f6400b80021ca2004c75b015a1d62002c00121fd000e42b85ee800300440008003012d00060028009022a00140058011000204ac00f802b0066000c0148191003a0c9c017800f1152087c5e38bf9065a2faa017c00b002204ac00181bd06b606b4151881d04ea3cca002c00b000a06f41ad81b48057002c00281bd06b606d4005801117be007c5df812b160e2f6c0158009022900ae014819100ea16f400e8001065a0c9a004c0290016004400080050256007c004886d039500a6001807c800b00145ee80030df9007e0de800b0892004200ec011037a002c1ad8cd3037a019400e8e40800f0c540654005800a000c10f8007037a004472e889f160d0016002801f037a000c29f806e800b001400fc003037a002c008835b19a6430a002c10700020c9c00283e9022a002400186348013001c0de83b70015001603a85bd0d9e002403f8004803b09540074005800606f400880750c6a001412a841703210026001801100ea015c3249055119e18d40028a172035000e001801d0012079a00ec0110006003c005812b0975002600e80290406007c03a800b037a001c3d780110002112419383e906b60b8c02b8339094600243a640298006003c0de800b06b60b8c106401f8006079c0088003001e002c09584bb101a20240088075003a06f400584490006003c046925c803b0074001800f037a002c1ad82e3000e1ebc00881150112106a00ec1bd00160044001800f0892064400e853f24b900760de800b06b60b8c001800f041a06f4008800b0892000c007925d037a001c00584a10b5632bc37d80110006003c224806506b60b8c03a812b0f5e007408a801f01fe07e401b90ee803b01d424081bd0022002c2248007094216ac001800f00ca1ebc02b8001064e0ae44e488950cfa2f6a008c029037a002c0f283cb000e128412a802b00220d6c24a807b003900ae00881e5037a002c1ad8007195e12841e585a1003a3ccc090892c802306f4005835b000e00fc015800f000632bc1e581ad0022) (ReplayFast.packedGroup 6 0x11603385f6807f20644438a5b005e11ac66c807b0d8a16ac01586fb017900d60d2886f0bee000c007804710aa006402a804b0c120c5456b80dd003e094c1e68643006a00740638011000201ac44f861514ce0aa440e805701a60d0401f802f00c601043868045009b1c34020868510aa23f44be89d3142a060436a8d59111e11ec0fc86b507ba3662022c685060626bc4ef82e71a4a013426f84db1d7a01142f58235046e11fc2464035806a032600880c787b601aa033c92100d500d656b83cd01ba019c50b8a151ac200d2033c7b500aa190c42a888f053e01ac1ee803705523b9a01ac7b50d0a015406e8ad70c5a21543b289b10a7e00ac44f8035055200bc02b91a50e1a019c36a8d79006d01ee2a48e8e800f001c8448d3d103211ac670807a814b01f402e860e8133037c0804019803217da026c04d13ce1df200cc003001e006404c80c7014a0012062c03b0051029603c81a50566007c0528353057e0ae41608029020e015402583cb219a154406280a703d602ec21b84670956006c47a802b00fa44fc06480cd01b2034406580e881932034403860b115a265c327896d1d8617a40be80e4818f1d946f7800481330064001800f0eca026406380c909c20012064c003001e006404c80c707760012063c2af034a01e41598353003e3f4406483c71dee11ac199409980320abc001800f008e02640d2807905660d4c00f8fd104c20c54052811d078e16ac019802b01c203fa04cc003001e046c00240198006003c04c80370562007c00c80c7062a0012063c099006e031c03c40678df61c740334019813200dc03c8019018f0ac400f8765117a001200cc09900f2006443280ed018d006604c80370562007c3b2810b003200ca085c86f000903866c0801101c2052c37d80bd005d026600282af0006003c3b28def034a0acc00f83cb0132221c03bc811103215440f681eb219a0d341e5831505e202dc03b8fdd09e646343628053064a1c7484c40999bde06941598019003d01b604c899680071d94351806d00060694082c8651b9e17da081c3f30736155c64b842d1b920baa080c0d100c100b65018f570059019e62980108093219442a80550c8614e43058fed122e0f742fb89b31f620eec1d98cb280770154005c5bf005d000e351806d0eca000c02a864301cd000e3b280470eda1dbc351806d0006002c2ae867f0076019c4178101003e01242fb805f8796154486680b9110e05c4077805f03e2407c55a91c48093157442a802b227e14dc48c898f1d86035408183dd07c23324024410390aa245c4d9805500961d947f685f70172182c08241018cfe1d94080805703c22b744e28e9f005d040629c80e7817217da049c5390c16024a05fc32b0682141400e40b98196220443f80d114b5024e02b8093005d019e36788550ede1db433f804b006e0fa4033801f017202fc11a87331fda223c29e85370c96180450b8a1511ea247c0a3894512a2256c1d58ec11986112c197812f0412039c18740bf8172007c01b83e910aa19fc02580bf111e1eec3de80570102078408083ab0a123c4a080c269028e10243008917101e25744ab8ec9070902fe50b8a151d8a256c68a841106fa0eac0a340b9803e00dc1f4867f046e076c01b8057010207ec6ff8e3e80cf1dbc33f885500aa1d9405c873100ce245c4d980190196182c2f340678a72019a05cc05500960054033c0cb003100ee3b280470eda1dbc351806d0006002c33f8055009600440008015019600ec00c803710aa19fc14f8a151a2a256c50b8d61128a0fa47f68a1d0ede1db4025801f00ce18040a383ab1e26330c1be86a9025e08d467186a5005d019e33f823703b60814471403b8d4601b4025804700aa19fc3b780030eca1db40058001002a032c00888550032007c2fb80670216203c90789131fda327c4c7894b138a30c41ee80b90076015c38181e11e56409478981f9004e42f417f8341003902e62ae8055009600ac89f8283234215ba033c04b00aa19fc3b788550eda00ec325860112e6051c02b861d0a6e00ac29d870303c23c4c4a389411292314461888f913823cac63d902519c6223c2af81f9090e0f7427f90bd0cf2067c00e403b8cfe08dc0ed80570e0607f47b788e313b5006679985f6802b215429c860b122e3fb44d983eb07da047c2f3400b86d21a8c2ae804710aa19fc025880d00f20acc00f800b000217dc1e585150aa23ccc443881100ba032c304817101de040c02f8a15111e0f7480f819480171a8c33f85f706d201e441782b3003e2034157855d00aa012c1e58515069a1544799888700ba032c3048171020603bc4d2805f203e07c419291c501aa2ad477e802a80071a8c080806d008e1d9401485f71242207443281a50016221c56b82a9000601e4159801f115e0d3403b40038d4604042fb802900da1d9402380030016221c56b82a90c12248443281a501960174408881d103221543b7876d0cfe01540258015003e22bc03b832b069a00dc1f48019111e285c50a895b135e277c01d89170e6e042200cc3e905521d943d4810f0ff2253c05f816a802b1a8c080806d0bee1d94023800b110e1824014892110ca0694065805d10aa1dbc3b6804b002a0eac0a380190f761ccc082866b0ade26dc09a896307090066025892110ca06941d5827105ae221c56b82a90c12))) (q (ReplayFast.packedGroup 6 0x12ac246819d009200c2013c027168100ee2fb88610472164c80b4027906201ac00980990bee009c202869100c2405c00b80dd00fe1f1430480b101b1009e2fb806b00261e44082808516e63eac5928a59047602645ef802712420f6c77d8bdd173a026c342870b097220dc2a38545140227ec61888f91ede1b5486980fd09561a942dd830c804f1e440828085164a08ec04c8baf0a72005c5ee85c10971005e41887910bee00d47a7871d0d1e0d241fd80fb05f6289c40d881d03de154c6a1805b1c6601ca009c5f700d6004c0368027014621941dd83f3054a0b2c0698a47013224846de81f5041e023470e8431055209340e88dc9216a091400b80ad23ce1d943f889830dfe20dc4fe8d070076226c5ed8b2519ba2f72051c0130076004c11d80df004e448444d8bdb164a2f7c04287150cfe028c5d78ebf1739028e5ed802717be004c5928715010a2dcc11d806d00d61f6c2fb840b1242022c2a7809b8b56018c049c81d01a1022e2a4867f03c229644fe8a011a0e0c0c6bb88e70d5e03244cd85d50eda0eac5ce8b070512010449f8f7c804f01ac2fb80a30bee01ac20280130076008e44d8b730b820acc11d889b10b22f6c5928baf0e2a07842a789fd1a0e25dc18182fd1f4e26c416f8ead1d820bfc340802704fe008a036c5f700d601b404583bb07e60a9416580d30ab6032c1a98adf1b7a0ca470e843103920aa4126408b81be01b40098059913644846038bdb164a2f7c5df8b41010a0d0c02c406d802617dc03584050f02028c01fc89b16e62d04159823b180e226c42c8bdb164a2efc8548baf0e2a07842a780af13fa10ec23083031f4e3ab404540138bee01ac2c8801f001e01bc03585f70b22011c02a885501be190c009803f034a21941528a47124204b400e80291f86182c036403f8b0a190c2fb85910006015c01f809b012600a204dc6cf1062161402b81e10bee1644023800300961f6c2058921103a00bc38b86af138a27344e788f918ca0de4086894b01361eec05f801d01ea3cbc85889bc817f0d040208e891efa24e449d89710bf614ac21c409b85662154447873f07ba0dac05f82da807f0acc02388550022000466e89c511f232046328915111e467c04d85470a8a0fb401f401381be01ac2fb8591008e215402a802b01c6069443283f3054a0b2c490855b025a00a4065860b06a619dc00e80131365038e06f802b0a7e01ac2fb8591008e015c0f08003241e271435780e18e2e00ba06fc09900d503763c088610bee1f1c8c5902f1fc5032e2fb88650776040a04cc0990bed02e644d8bda8133032c05c879906de026462240d9960e2d041a28bae818303041008ab481a717dc1f98d2a813b349c2fb4071813a01c2068c35301f23cba046d1cf0119033e39c873b0cba0ea41be40cd8a723782061c0f71845016629f8058811f25dc0478f11066901263208048805b420c1e082c501860dbc8af81670059023e29c8977011d032633f876f0191023e4d78567011e32ca064c1df0d5d031e065908312020262030c8610f0e21fc11c81730d221d6c3ac826518aa0182061c86507822202055c1e110b614e433f883700b227f415a82b71a0e25dc0f186b10156009a00ac53912ee0c0c4d78e590ad2266c05483a9002902be41b831d13fa18241818f85110d02ae29c8617229902963098022813f14e405a409790ae195428085e68117008c16f407b81b61022033d06f208a0c42027c667053101263228408807f1cb40018075009208dc01f89d28093012c14c80750282149c7b786dd0e1a121a01ec85b0e5a000c025873d007a1cfa012c0290a72216c39680030096244c48b8fed13c626cc1f6873f004a185c0484045806e03ac0d2403f93be27ca003c685000d00ee44d8b408073226c5ad40358d1e1c7405540158d16005200cc70d005d00563468022800f01f4017802b00ca013a001c003001e1d9400a8039003e00d400381eb003100d600180150072007c3b2800f102e0b0c163806b00671a3c38e82950d89006675b806a800f01ac0018019008e001c01480150072007c02280330eca003c062868f0e3a1b14229803b006a01f401f40358d1e1c7436289830c1e3034079804900ce01ec04b8cd1006a033c071808a80f720b46848a2501f6027a033c71d0d1e0a3a01dc00f0d1e1d9438e86c508a6215401980a5007e183c06585390076159201fc8550eca00ac29b89d124f2265c39a896d0bce00fa019c0550eca182430d860b0066032c43f40458eca011201cc765007201140d24049818629ec06780aa808b0414002403980ae000c00780150d1e001c014804710aa006402a876500d600142fb80450e3a3d3c29c86430c161b140ea845305f600e4015913f1b2a00ee93c89970e6a3e3a01cc0550c16190c29c8855007200ec01b856524f20fa44cb872f130d00e640d881d015e3cbc05f80390039011605c8004802b17dc00a81a5008e00443428001000e00a400c8765000a012405c4015808e015400c8007005200440008057002a1d9401fc0e7000900563428855009614e4321860b122e203c7f6801513660fb41f5825b04ae32cc2f38137096212bc0a088e300e9001e0038004806b1f243fb40078006003c08d85f70006003c06485f70eca02e401a85f70006003c0238765008a206440d803f000e221c52d83cf0855) (q (ReplayFast.packedGroup 6 0x349c003800b0626037c008804700de003c001806b0bee102c00383cb0016000401b8057124220740048079034a22bc00b832b003a015442d80e1005e00340318012801b190c7d689171226203c4d98c5112ae35243578e7708ba115c06b800c8027216c1f480150fb6012c0178013019208cc4e28c65096e04243a0401590b61eec257841523ba1cf2009c041002a249c4a78012802b01042a2854710b6341c4ad86af1c2a07540ec845d05ea12ac33680a7070a014411a807a8023002c2fb80070796000403589210012212c40e8017115e0cac00840138a8a151c15c8013060e0c240ff81fb01b6013a009c3e707ca19c404191ed0955004644d8bdb14b22c945ad8bdf16e62c1c15c83e9173a018c05080b513f623e460e8415159619340ff81fb009d002e2fb800b0036037c035800b0002005403c81a500aa190c01280130bee001c1e58ceb0f2220440088886802b008c009c00b0bee006c005806f008e003c0358855001600a402a8057000200dc02580070132002430585390c8601e40d28045122e244c3de87bb136602a46a480910bce17a42588137026a01d400681fb037d002e0058001000e226c2fb806b07961e444438ceb102200248158013002300cc6688348801717dc00080070b8201ac004902b01321b6401c80b911362ebc5ef809f16e500262fb902b10ca00b2003c009013a002c003800900aa000401b804700d6015c2fb802101320f6c0d28643002200641ff400b801217dc6938007003e002402a8001010201ac023806f0006003c01b8057009617dc04c892110ca069407083e90c8621540f082b10d5e071c4e289cf11f230744b6894b082a223c5658e8905b61ef40fd83ab0061002600380550052002c00385f70036001c0048029003e000401b82b100aa012c040804710aa009c0d283e900d61e4404c860b0a72190c0128f4f0692075422992790aca0054345868d132e285425b896d019e223a012c025008d009e004802380d600863c881048013001c2fb800900371644035400980d6001c007806f0006015404c8029006a015a003c0010bee01ac00387910076041400483db1136004e5928b5b17be004c5b940098b820022009c28b17b9002644d806b000e00ec3c881052242000469b809901022c945ad8b41175e2f7c5b9853909722f741a48453001227f42e28b9c801314e44bb8303057634a42b485651d5a0292003c89b0012301c2c285ab000217dc03580071242219469b88111036212c04c840501022f6c5928b5b16822f7c5b981e10e2a0fa433f828b1aee2f744a78a151cee105403180d5020e26f46e18491092618f40788067111e05dc05384dd118a151c7af40098bee01ac003892110ca026420280590002020403585f7000e24844328d37113617dc035892110ca10143ed840b17b62c945a08bdf16e6153c38a808a800f01ac04c889b000e301c035800101022f6c52c8b25177e2d6c42b8b41175e1c542a781e101560ac44fe89fb1d562f7c181831b0c9e1a047d98781049e0e9401f88870ca20da4304808e800f226c03585f7000202045ed8b2516b6215c5a08baf0562001c5ee801317be21843c080230f861a5c3e783bb1f6201a4004821500e20e72009c53903c21c5433f85630155001e5d78539168200045ad82b117b62c940f0871510ae296404085f7081621bc33e8915038e008c4e2894106d21ac42308020800317dc0358007018e0f2c81582c3219a15441a680a7002e009c40c881b002600a402e80550c1614e401e879103d607b44438077016e031405d84e909e6052c2b384510692006c37d899708ee00440008f71005500f62fb80c72056000c02b806f001e00d60bc802e802701ac00382c30bee0d3401388190aa240ac1e580c70026301c01a879103da221c05b84f302960d2437d889b177e2f7c5ee80bd173900d603585f7000e031c161834d002e004c0668c07004e212c81583cb0c72226c5ed8bdf175e02cc5ce4027802e17dc06383771e660bc427b80ee802701ac00382c30bee0d3400b8551079620c4009879119d6221c03b80c11a8600d200bc5f7079622bc71c8186802701ac00380171136004a00bc5f7069a1544161805f010e030a009c06b0bee001c0638baf0a722f6c8158bdf0cfe2c9438a82c3069a20c40658b7314b2154486683cb01823bec1078053160e02541a591c5106e055417883ef0085001e03585f70026026401d8027008e015c00b802b000e0f6c0088065005e1c3405e400780d6004c04c8027002e00ac29f807d003e1e4408281a50566015401d8047224200a489f860b000e1c74347834908a60bec044927913a206bc1f683eb0d161a344cb896d1966025c09b8074800f009c03580130132005c00f8791020a0694159803b008e44840038010802f17dc03580130f22041401381a5003e015402b803b008e000c89080991062005c49083db103a0044000802f00920074031804b0c8601341a08685007a151c72c403d8d0a190c025804d0606277c692873f046e00f200bc02700aa01ac00980990c86007c3c88105034a0acc01d8047002e009600880010d0a0092013c06b0026009c44d8c07007617dc3c8810501322c945df8b73168202145ef83430a7e12e45ee83db1e9e0d245d781d508a602bc38d8b9c804f226c01340498baa024a018c5450a8e) (ReplayFast.packedGroup 0 0x2800b0bee)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h63 h64 h84 h100 h112 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2911 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3862,Z905,Z905⟩,⟨(R Z1582 u127 127),Z4163,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2325⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3206 u122 122) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z3950,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨Z524,Z3437,Z524,Z524⟩,⟨Z1334,Z4021,Z1334,Z1334⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨(R u7 Z703 7),Z3656,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1452,(R Z4090 u100 100),Z1452,Z1452⟩,(R Z2168 u122 122),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z3895,Z958,Z958⟩,Z1619,Z2353⟩,⟨⟨(R u65 Z409 65),(R u64 (R u63 Z3273 63) 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1174,Z3967,Z1174,Z1174⟩,Z1821,Z2537⟩,⟨⟨Z566,Z3501,Z566,Z566⟩,⟨Z1370,(R Z4038 u84 84),Z1370,Z1370⟩,Z2005,Z2678⟩,⟨⟨Z758,Z3715,Z758,Z758⟩,⟨Z1479,(R Z4107 u100 100),Z1479,Z1479⟩,Z2218,Z2801⟩⟩,⟨⟨⟨Z161,(R (R Z3099 u122 122) u128 128),Z161,Z161⟩,⟨Z1037,Z3911,Z1037,Z1037⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨Z454,Z3322,Z454,Z454⟩,⟨(R u57 Z1235 57),Z3987,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,Z2583⟩,⟨⟨Z610,Z3563,Z610,Z610⟩,⟨Z1389,(R Z4055 u112 112),Z1389,Z1389⟩,(R u57 Z2078 57),Z2725⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,Z4125,Z1514,Z1514⟩,Z2235,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3136 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z3927,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨(R Z1294 u58 58),Z4003,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),Z2624⟩,⟨⟨(R u70 Z661 70),Z3595,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1422 u84 84),Z4072,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2126,Z2751⟩,⟨⟨Z860,Z3805,Z860,Z860⟩,⟨(R u63 Z1538 63),(R Z4143 u112 112),(R u63 Z1538 63),(R u63 Z1538 63)⟩,Z2276,Z2866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3873,Z921,Z921⟩,(R Z1586 u127 127),Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 (R u63 Z3219 63) 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z3954,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3445,Z529,Z529⟩,⟨(R Z1345 u59 59),Z4025,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1978 7),Z2655⟩,⟨⟨(R u71 Z721 71),Z3665,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,(R Z4094 u112 112),Z1457,Z1457⟩,(R Z2191 u59 59),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z3899,Z974,Z974⟩,Z1627,Z2363⟩,⟨⟨Z424,(R u64 Z3278 64),Z424,Z424⟩,⟨Z1204,Z3971,Z1204,Z1204⟩,Z1852,Z2554⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,⟨Z1374,(R Z4042 u84 84),Z1374,Z1374⟩,Z2019,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z771,Z3721,Z771,Z771⟩,⟨Z1486,(R Z4111 u100 100),Z1486,Z1486⟩,Z2222,Z2806⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3104 u122 122) u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1048,(R Z3915 u100 100),Z1048,Z1048⟩,(R u65 Z1681 65),(R u63 Z2388 63)⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,⟨(R u121 Z1252 121),(R Z3991 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z618,Z3569,Z618,Z618⟩,⟨Z1394,Z4059,Z1394,Z1394⟩,(R u121 Z2093 121),Z2729⟩,⟨⟨(R u65 Z830 65),Z3778,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1519,Z4129,Z1519,Z1519⟩,Z2239,Z2838⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z3149 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z3931,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R Z2434 u127 127)⟩,⟨⟨Z500,Z3385,Z500,Z500⟩,⟨Z1307,Z4007,Z1307,Z1307⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,(R Z2141 u58 58),Z2755⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,⟨(R u63 Z1547 63),Z4148,(R u63 Z1547 63),(R u63 Z1547 63)⟩,Z2299,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2935 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3880,Z939,Z939⟩,Z1601,Z2333⟩,⟨⟨(R u1 Z379 1),(R u64 (R u63 Z3265 63) 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z3958,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,(R u121 Z2519 121)⟩,⟨⟨Z550,Z3472,Z550,Z550⟩,⟨Z1350,Z4029,Z1350,Z1350⟩,(R u71 Z1993 71),Z2660⟩,⟨⟨(R u71 Z729 71),Z3680,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1465,Z4098,Z1465,Z1465⟩,Z2198,Z2790⟩⟩,⟨⟨⟨Z88,(R u121 Z3041 121),Z88,Z88⟩,⟨Z1004,Z3903,Z1004,Z1004⟩,(R Z1637 u128 128),(R Z2376 u112 112)⟩,⟨⟨Z433,(R u64 Z3283 64),Z433,Z433⟩,⟨(R u57 Z1220 57),Z3975,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,(R Z2565 u58 58)⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,⟨Z1378,(R Z4046 u84 84),Z1378,Z1378⟩,Z2040,Z2703⟩,⟨⟨(R Z791 u112 112),Z3735,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1500,Z4116,Z1500,Z1500⟩,Z2226,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3111 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z3919,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,(R u63 Z2394 63)⟩,⟨⟨Z472,Z3335,Z472,Z472⟩,⟨(R u121 Z1260 121),Z3995,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),Z2601⟩,⟨⟨(R Z627 u69 69),Z3575,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1405,Z4064,Z1405,Z1405⟩,(R u121 Z2102 121),Z2736⟩,⟨⟨(R u65 Z837 65),Z3784,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1525,Z4134,Z1525,Z1525⟩,Z2243,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u64 Z3172 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z3935,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u100 100),(R u64 Z2449 64)⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨(R Z1318 u122 122),Z4011,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),Z2642⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1436,Z4081,Z1436,Z1436⟩,Z2150,Z2764⟩,⟨⟨(R Z894 u84 84),Z3837,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨(R u63 Z1553 63),Z4153,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2304,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2939 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u84 84),Z3884,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1614,Z2340⟩,⟨⟨(R u65 Z402 65),(R u64 (R u63 Z3269 63) 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z3962,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1796 u100 100),(R u121 Z2528 121)⟩,⟨⟨Z556,Z3486,Z556,Z556⟩,⟨Z1362,(R Z4034 u84 84),Z1362,Z1362⟩,(R u71 Z2000 71),Z2666⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨Z1475,(R Z4103 u100 100),Z1475,Z1475⟩,Z2203,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3907,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z443,Z3318,Z443,Z443⟩,⟨(R u57 Z1229 57),(R Z3982 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,Z2570⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1383,(R Z4051 u100 100),Z1383,Z1383⟩,(R u57 Z2070 57),Z2712⟩,⟨⟨(R u1 Z802 1),Z3749,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1510,Z4120,Z1510,Z1510⟩,Z2230,Z2819⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 (R u57 Z3118 57) 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),(R Z3923 u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨Z1290,(R Z3999 u112 112),Z1290,Z1290⟩,(R u6 Z1912 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1413,Z4068,Z1413,Z1413⟩,(R u121 Z2109 121),Z2747⟩,⟨⟨Z849,Z3791,Z849,Z849⟩,⟨Z1532,Z4138,Z1532,Z1532⟩,Z2265,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3193,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z3944,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2457⟩,⟨⟨Z516,Z3427,Z516,Z516⟩,⟨Z1322,Z4017,Z1322,Z1322⟩,Z1952,Z2646⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1445,Z4085,Z1445,Z1445⟩,Z2161,Z2771⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,⟨Z1565,Z4158,Z1565,Z1565⟩,Z2309,(R Z2907 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2923 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3863,Z907,Z907⟩,⟨(R Z1583 u127 127),Z4165,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2326⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3207 u122 122) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z3951,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨Z525,Z3439,Z525,Z525⟩,⟨Z1336,Z4022,Z1336,Z1336⟩,(R u7 Z1973 7),Z2651⟩,⟨⟨(R u71 Z714 71),Z3658,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1453,Z4091,Z1453,Z1453⟩,(R Z2169 u122 122),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z960,Z3896,Z960,Z960⟩,Z1621,Z2360⟩,⟨⟨(R u65 Z411 65),(R u64 (R u63 Z3274 63) 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1181,Z3968,Z1181,Z1181⟩,Z1823,Z2541⟩,⟨⟨Z569,Z3503,Z569,Z569⟩,⟨Z1371,(R Z4039 u84 84),Z1371,Z1371⟩,Z2011,Z2684⟩,⟨⟨Z760,Z3716,Z760,Z760⟩,⟨Z1480,(R Z4108 u100 100),Z1480,Z1480⟩,Z2219,Z2802⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3100 u122 122) u128 128),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1039,Z3912,Z1039,Z1039⟩,(R u65 Z1673 65),(R u63 Z2385 63)⟩,⟨⟨Z457,Z3323,Z457,Z457⟩,⟨(R u121 Z1246 121),Z3988,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,Z2586⟩,⟨⟨Z612,Z3564,Z612,Z612⟩,⟨Z1390,Z4056,Z1390,Z1390⟩,(R u57 Z2080 57),Z2726⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1516,Z4126,Z1516,Z1516⟩,Z2236,Z2833⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3137 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z3928,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R Z1295 u58 58),Z4004,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,Z2625⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1423 u84 84),Z4073,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2132,Z2752⟩,⟨⟨Z863,Z3806,Z863,Z863⟩,⟨(R u63 Z1541 63),(R Z4144 u112 112),(R u63 Z1541 63),(R u63 Z1541 63)⟩,Z2283,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3874,Z924,Z924⟩,Z1587,Z2330⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 (R u63 Z3220 63) 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),(R Z3955 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,(R u57 Z2505 57)⟩,⟨⟨Z533,Z3446,Z533,Z533⟩,⟨(R Z1346 u59 59),Z4026,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1979,Z2656⟩,⟨⟨(R u71 Z723 71),Z3666,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1459,Z4095,Z1459,Z1459⟩,(R Z2193 u59 59),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3029 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z3900,Z975,Z975⟩,Z1634,Z2365⟩,⟨⟨Z425,(R u64 Z3279 64),Z425,Z425⟩,⟨(R Z1210 u84 84),Z3972,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1855,Z2560⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨Z1375,(R Z4043 u84 84),Z1375,Z1375⟩,Z2022,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z777,Z3722,Z777,Z777⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,Z2223,Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3105,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),(R Z3916 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,⟨(R u121 Z1255 121),(R Z3992 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨Z619,Z3570,Z619,Z619⟩,⟨Z1395,Z4060,Z1395,Z1395⟩,(R u121 Z2096 121),Z2730⟩,⟨⟨(R u65 Z832 65),Z3780,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1520,Z4130,Z1520,Z1520⟩,Z2240,Z2839⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z3150 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z3932,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R u64 Z2438 64)⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,⟨Z1309,Z4008,Z1309,Z1309⟩,(R u70 Z1941 70),Z2632⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1430,(R Z4078 u100 100),Z1430,Z1430⟩,(R Z2143 u58 58),Z2758⟩,⟨⟨Z880,Z3830,Z880,Z880⟩,⟨(R u63 Z1549 63),Z4149,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2300,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2936 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3881,Z942,Z942⟩,(R u64 Z1603 64),Z2334⟩,⟨⟨Z391,(R u64 (R u63 Z3266 63) 64),Z391,Z391⟩,⟨(R u71 Z1150 71),Z3959,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,(R u121 Z2522 121)⟩,⟨⟨Z551,Z3479,Z551,Z551⟩,⟨Z1351,Z4030,Z1351,Z1351⟩,(R u71 Z1994 71),Z2661⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,Z2200,Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3050 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3904,Z1013,Z1013⟩,(R Z1638 u128 128),(R Z2377 u112 112)⟩,⟨⟨Z434,(R u64 Z3284 64),Z434,Z434⟩,⟨(R u57 Z1223 57),Z3976,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),(R Z2566 u58 58)⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨Z1379,Z4048,Z1379,Z1379⟩,(R (R Z2059 u100 100) u112 112),Z2704⟩,⟨⟨Z792,Z3737,Z792,Z792⟩,⟨Z1505,Z4117,Z1505,Z1505⟩,Z2227,Z2812⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3112 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z3920,Z1057,Z1057⟩,Z1693,Z2395⟩,⟨⟨Z473,Z3337,Z473,Z473⟩,⟨(R u121 Z1261 121),Z3996,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1903 u69 69),Z2606⟩,⟨⟨(R Z628 u69 69),Z3577,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1407,(R Z4065 u100 100),Z1407,Z1407⟩,(R u121 Z2104 121),Z2739⟩,⟨⟨Z840,Z3786,Z840,Z840⟩,⟨Z1526,Z4135,Z1526,Z1526⟩,Z2252,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3178,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z3936,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,Z2450⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,⟨(R Z1319 u122 122),Z4012,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),Z2643⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1439,(R Z4082 u112 112),Z1439,Z1439⟩,Z2154,Z2765⟩,⟨⟨(R Z895 u84 84),Z3839,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1561,Z4154,Z1561,Z1561⟩,Z2305,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2940 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1615,Z2341⟩,⟨⟨(R u65 Z403 65),(R u64 (R u63 Z3270 63) 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),(R Z3963 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u100 100),(R u121 Z2529 121)⟩,⟨⟨Z557,Z3491,Z557,Z557⟩,⟨Z1365,(R Z4035 u84 84),Z1365,Z1365⟩,(R u71 Z2002 71),Z2667⟩,⟨⟨Z746,Z3710,Z746,Z746⟩,⟨Z1476,(R Z4104 u100 100),Z1476,Z1476⟩,Z2205,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3908,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),(R Z2381 u112 112)⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨(R u57 Z1231 57),Z3983,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2573⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1384,Z4052,Z1384,Z1384⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,Z4121,Z1511,Z1511⟩,Z2231,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3122 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),(R Z3924 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,(R u63 Z2401 63)⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨(R Z1291 u58 58),(R Z4000 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1915 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3591,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1414,(R Z4069 u112 112),Z1414,Z1414⟩,Z2112,Z2748⟩,⟨⟨Z854,Z3792,Z854,Z854⟩,⟨Z1533,(R Z4140 u112 112),Z1533,Z1533⟩,(R (R Z2271 u100 100) u112 112),Z2859⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3194,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),(R Z3946 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2488⟩,⟨⟨Z519,Z3432,Z519,Z519⟩,⟨Z1325,Z4018,Z1325,Z1325⟩,Z1958,Z2647⟩,⟨⟨(R u7 Z691 7),Z3652,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1448,Z4086,Z1448,Z1448⟩,(R Z2164 u122 122),Z2777⟩,⟨⟨Z900,Z3858,Z900,Z900⟩,⟨Z1566,Z4159,Z1566,Z1566⟩,Z2317,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2924 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,Z3866,Z913,Z913⟩,(R Z1584 u127 127),Z2327⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3209 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z3952,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨Z526,Z3441,Z526,Z526⟩,⟨Z1339,Z4023,Z1339,Z1339⟩,(R u7 Z1974 7),Z2653⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1454,Z4092,Z1454,Z1454⟩,Z2170,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u121 Z2945 121) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z3897,Z972,Z972⟩,Z1624,Z2361⟩,⟨⟨Z417,(R u64 Z3275 64),Z417,Z417⟩,⟨Z1187,Z3969,Z1187,Z1187⟩,Z1824,Z2547⟩,⟨⟨Z574,Z3508,Z574,Z574⟩,⟨Z1372,(R (R Z4040 u84 84) u112 112),Z1372,Z1372⟩,Z2016,(R Z2694 u100 100)⟩,⟨⟨Z763,Z3718,Z763,Z763⟩,⟨Z1481,(R Z4109 u100 100),Z1481,Z1481⟩,Z2220,Z2804⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3101 u122 122) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1041,Z3913,Z1041,Z1041⟩,(R u65 Z1676 65),Z2386⟩,⟨⟨Z459,Z3324,Z459,Z459⟩,⟨(R u121 Z1249 121),Z3989,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z613,Z3566,Z613,Z613⟩,⟨Z1391,Z4057,Z1391,Z1391⟩,(R u57 Z2081 57),Z2727⟩,⟨⟨(R u65 Z826 65),Z3775,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1517,Z4127,Z1517,Z1517⟩,Z2237,Z2835⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3138 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z3929,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨Z1297,Z4005,Z1297,Z1297⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u70 Z667 70),Z3598,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1425 u84 84),Z4074,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R Z2138 u58 58),Z2753⟩,⟨⟨Z866,Z3808,Z866,Z866⟩,⟨Z1545,(R Z4145 u112 112),Z1545,Z1545⟩,Z2294,(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3875,Z935,Z935⟩,Z1589,Z2331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 (R u63 Z3221 63) 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),(R Z3956 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z534,Z3469,Z534,Z534⟩,⟨(R Z1347 u59 59),Z4027,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1988 71),Z2657⟩,⟨⟨(R u71 Z726 71),Z3670,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1460,Z4096,Z1460,Z1460⟩,(R Z2194 u59 59),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3039 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z3901,Z976,Z976⟩,(R Z1635 u128 128),Z2372⟩,⟨⟨Z428,(R u64 Z3280 64),Z428,Z428⟩,⟨(R Z1212 u84 84),Z3973,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨Z580,Z3514,Z580,Z580⟩,⟨Z1376,(R Z4044 u84 84),Z1376,Z1376⟩,Z2028,Z2700⟩,⟨⟨(R Z787 u112 112),Z3724,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1488,Z4114,Z1488,Z1488⟩,Z2224,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 (R u57 Z3106 57) 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z3917,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1684 65),(R u63 Z2390 63)⟩,⟨⟨Z468,Z3331,Z468,Z468⟩,⟨(R u121 Z1257 121),Z3993,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z622,Z3572,Z622,Z622⟩,⟨Z1402,Z4061,Z1402,Z1402⟩,(R u121 Z2098 121),Z2732⟩,⟨⟨(R u65 Z834 65),Z3782,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1522,(R Z4132 u112 112),Z1522,Z1522⟩,Z2241,Z2844⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3155 u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z3933,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u100 100),(R u64 Z2443 64)⟩,⟨⟨Z503,Z3408,Z503,Z503⟩,⟨Z1312,Z4009,Z1312,Z1312⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨(R u70 Z674 70),Z3620,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1431,Z4079,Z1431,Z1431⟩,Z2145,Z2759⟩,⟨⟨Z889,Z3833,Z889,Z889⟩,⟨(R u63 Z1550 63),Z4150,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2301,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2937 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z945 u84 84),Z3882,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u64 Z1607 64),Z2335⟩,⟨⟨(R u65 Z396 65),(R u64 (R u63 Z3267 63) 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z3960,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1794 u100 100),(R u121 Z2523 121)⟩,⟨⟨Z552,Z3481,Z552,Z552⟩,⟨Z1353,(R Z4032 u84 84),Z1353,Z1353⟩,(R u71 Z1997 71),Z2662⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,Z2201,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,(R Z3905 u84 84),Z1019,Z1019⟩,(R Z1639 u128 128),(R Z2378 u112 112)⟩,⟨⟨Z437,(R u64 Z3290 64),Z437,Z437⟩,⟨(R u57 Z1225 57),Z3980,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),(R Z2567 u58 58)⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨Z1380,Z4049,Z1380,Z1380⟩,Z2064,Z2706⟩,⟨⟨(R u1 Z795 1),Z3739,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1508,Z4118,Z1508,Z1508⟩,Z2228,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 (R u57 Z3116 57) 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),Z3921,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,(R u63 Z2396 63)⟩,⟨⟨Z474,Z3339,Z474,Z474⟩,⟨Z1263,Z3997,Z1263,Z1263⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨Z633,Z3578,Z633,Z633⟩,⟨Z1408,Z4066,Z1408,Z1408⟩,(R u121 Z2106 121),Z2742⟩,⟨⟨Z845,Z3787,Z845,Z845⟩,⟨Z1528,Z4136,Z1528,Z1528⟩,Z2253,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3183 u58 58),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z3940,Z1105,Z1105⟩,(R Z1745 u100 100),(R u64 Z2451 64)⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,⟨(R Z1320 u122 122),(R Z4015 u84 84),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),Z2644⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨Z1442,Z4083,Z1442,Z1442⟩,Z2156,Z2766⟩,⟨⟨Z896,Z3840,Z896,Z896⟩,⟨Z1562,Z4155,Z1562,Z1562⟩,Z2306,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2941 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z3886,Z954,Z954⟩,Z1616,Z2342⟩,⟨⟨(R u65 Z405 65),(R u64 (R u63 Z3271 63) 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,(R Z3964 u112 112),Z1163,Z1163⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨Z560,Z3498,Z560,Z560⟩,⟨Z1366,(R (R Z4036 u84 84) u100 100),Z1366,Z1366⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z751,Z3712,Z751,Z751⟩,⟨Z1477,(R (R Z4105 u100 100) u112 112),Z1477,Z1477⟩,Z2214,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,Z3909,Z1034,Z1034⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u57 Z1232 57),Z3984,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2579⟩,⟨⟨Z607,Z3548,Z607,Z607⟩,⟨Z1386,Z4053,Z1386,Z1386⟩,(R u57 Z2074 57),Z2721⟩,⟨⟨(R u1 Z806 1),Z3759,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1512,Z4123,Z1512,Z1512⟩,Z2232,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3123 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z3925,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,Z2419⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨(R Z1292 u58 58),Z4001,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,Z4070,Z1417,Z1417⟩,Z2117,Z2749⟩,⟨⟨Z856,Z3801,Z856,Z856⟩,⟨Z1534,(R Z4141 u112 112),Z1534,Z1534⟩,(R (R Z2274 u100 100) u112 112),(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z315,Z3204,Z315,Z315⟩,⟨(R u7 Z1120 7),Z3948,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3433,Z521,Z521⟩,⟨Z1328,Z4019,Z1328,Z1328⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨(R u7 Z697 7),Z3653,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1450,Z4087,Z1450,Z1450⟩,(R Z2166 u122 122),Z2779⟩,⟨⟨Z902,Z3859,Z902,Z902⟩,⟨Z1571,Z4160,Z1571,Z1571⟩,Z2323,(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2925 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3868,Z916,Z916⟩,(R Z1585 u127 127),Z2328⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z3953,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,⟨(R Z1344 u59 59),(R Z4024 u112 112),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1977 7),Z2654⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4093,Z1456,Z1456⟩,Z2183,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3898,Z973,Z973⟩,Z1625,Z2362⟩,⟨⟨Z421,(R u64 Z3276 64),Z421,Z421⟩,⟨Z1198,Z3970,Z1198,Z1198⟩,Z1825,Z2548⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,⟨Z1373,(R Z4041 u84 84),Z1373,Z1373⟩,Z2017,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z768,Z3719,Z768,Z768⟩,⟨Z1482,(R Z4110 u100 100),Z1482,Z1482⟩,Z2221,Z2805⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3102 u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z3914,Z1045,Z1045⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,⟨(R u121 Z1251 121),Z3990,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨Z616,Z3568,Z616,Z616⟩,⟨Z1392,Z4058,Z1392,Z1392⟩,(R u57 Z2083 57),Z2728⟩,⟨⟨(R u65 Z828 65),Z3776,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1518,Z4128,Z1518,Z1518⟩,Z2238,Z2836⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3148 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z3930,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨Z1301,Z4006,Z1301,Z1301⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨(R u70 Z668 70),Z3602,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1426 u84 84),Z4075,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R Z2140 u58 58),Z2754⟩,⟨⟨Z876,Z3817,Z876,Z876⟩,⟨Z1546,Z4147,Z1546,Z1546⟩,Z2297,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3876,Z937,Z937⟩,Z1595,Z2332⟩,⟨⟨(R u1 Z373 1),(R u63 (R Z3237 u59 59) 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z3957,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨Z537,Z3470,Z537,Z537⟩,⟨(R Z1348 u59 59),Z4028,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1991 71),Z2659⟩,⟨⟨(R u71 Z727 71),Z3675,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4097,Z1462,Z1462⟩,(R Z2195 u59 59),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3040 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3902,Z977,Z977⟩,(R Z1636 u128 128),Z2374⟩,⟨⟨Z431,(R u64 Z3281 64),Z431,Z431⟩,⟨Z1216,Z3974,Z1216,Z1216⟩,Z1866,(R Z2563 u58 58)⟩,⟨⟨Z583,Z3515,Z583,Z583⟩,⟨Z1377,(R Z4045 u84 84),Z1377,Z1377⟩,Z2035,Z2701⟩,⟨⟨(R Z789 u112 112),Z3733,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1494,(R Z4115 u112 112),Z1494,Z1494⟩,Z2225,Z2809⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3110 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z3918,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨Z469,Z3333,Z469,Z469⟩,⟨(R u121 Z1258 121),Z3994,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z625,Z3574,Z625,Z625⟩,⟨Z1404,Z4063,Z1404,Z1404⟩,(R u121 Z2100 121),Z2733⟩,⟨⟨(R u65 Z835 65),Z3783,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1523,Z4133,Z1523,Z1523⟩,Z2242,Z2845⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z3934,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u100 100),(R u64 Z2445 64)⟩,⟨⟨Z504,Z3410,Z504,Z504⟩,⟨(R Z1317 u122 122),Z4010,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),Z2641⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1434,Z4080,Z1434,Z1434⟩,Z2147,Z2760⟩,⟨⟨(R Z892 u84 84),Z3835,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨(R u63 Z1552 63),Z4151,(R u63 Z1552 63),(R u63 Z1552 63)⟩,Z2302,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2938 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u84 84),Z3883,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1608,Z2336⟩,⟨⟨(R u65 Z399 65),(R u64 (R u63 Z3268 63) 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z3961,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1795 u100 100),(R u121 Z2525 121)⟩,⟨⟨Z553,Z3483,Z553,Z553⟩,⟨Z1360,(R Z4033 u84 84),Z1360,Z1360⟩,(R u71 Z1999 71),Z2663⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨Z1471,(R Z4102 u100 100),Z1471,Z1471⟩,Z2202,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3076 u58 58) u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,(R Z3906 u84 84),Z1022,Z1022⟩,Z1640,(R Z2379 u112 112)⟩,⟨⟨Z440,Z3317,Z440,Z440⟩,⟨(R u57 Z1226 57),(R Z3981 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1877 u5 5),Z2568⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨Z1381,Z4050,Z1381,Z1381⟩,(R u57 Z2067 57),Z2710⟩,⟨⟨(R u1 Z798 1),Z3741,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1509,Z4119,Z1509,Z1509⟩,Z2229,Z2818⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u63 (R u57 Z3117 57) 63),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),Z3922,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R u63 Z2398 63)⟩,⟨⟨Z477,Z3341,Z477,Z477⟩,⟨Z1269,Z3998,Z1269,Z1269⟩,(R u6 Z1909 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3579,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1411,Z4067,Z1411,Z1411⟩,(R u121 Z2107 121),Z2745⟩,⟨⟨Z847,Z3789,Z847,Z847⟩,⟨Z1531,Z4137,Z1531,Z1531⟩,Z2259,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3192,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,Z1746,(R u64 Z2455 64)⟩,⟨⟨Z513,Z3425,Z513,Z513⟩,⟨(R Z1321 u122 122),Z4016,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2645⟩,⟨⟨Z686,Z3647,Z686,Z686⟩,⟨Z1444,Z4084,Z1444,Z1444⟩,Z2158,Z2770⟩,⟨⟨(R Z897 u84 84),Z3841,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1563,Z4156,Z1563,Z1563⟩,Z2307,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2942 121),Z35,Z35⟩,⟨Z955,Z3888,Z955,Z955⟩,Z1618,Z2346⟩,⟨⟨(R u65 Z408 65),(R u64 (R u63 Z3272 63) 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1168,Z3966,Z1168,Z1168⟩,Z1820,(R u121 Z2532 121)⟩,⟨⟨Z563,Z3500,Z563,Z563⟩,⟨Z1369,(R Z4037 u84 84),Z1369,Z1369⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨Z752,Z3713,Z752,Z752⟩,⟨Z1478,(R Z4106 u100 100),Z1478,Z1478⟩,Z2217,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1035,Z3910,Z1035,Z1035⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u57 Z1234 57),Z3986,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,Z2580⟩,⟨⟨Z609,Z3550,Z609,Z609⟩,⟨Z1387,Z4054,Z1387,Z1387⟩,(R u57 Z2076 57),Z2722⟩,⟨⟨Z814,Z3760,Z814,Z814⟩,⟨Z1513,(R Z4124 u112 112),Z1513,Z1513⟩,Z2234,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3124 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1084,Z3926,Z1084,Z1084⟩,Z1707,Z2421⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨(R Z1293 u58 58),Z4002,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1921 6),Z2623⟩,⟨⟨(R u6 Z651 6),Z3594,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1420,Z4071,Z1420,Z1420⟩,Z2119,Z2750⟩,⟨⟨Z858,Z3803,Z858,Z858⟩,⟨Z1535,(R Z4142 u112 112),Z1535,Z1535⟩,(R (R Z2275 u100 100) u112 112),Z2862⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3205 u122 122) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z3949,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3436,Z522,Z522⟩,⟨Z1330,(R Z4020 u100 100),Z1330,Z1330⟩,(R u7 Z1965 7),Z2649⟩,⟨⟨(R u7 Z700 7),Z3654,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1451,Z4088,Z1451,Z1451⟩,(R Z2167 u122 122),Z2780⟩,⟨⟨Z903,Z3861,Z903,Z903⟩,⟨Z1572,Z4162,Z1572,Z1572⟩,Z2324,(R Z2910 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
