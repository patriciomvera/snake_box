import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 66527500738601) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 3391803) (lf 11476967587) (lf 11476967587)) (node (lf 1414163272302936090) (lf 125356808634426) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553901350691461298487312)) (node (node (lf 1695889) (lf 1648378493358686254) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 3309933) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148527) (lf 53332287348809)) (node (node (lf 118209782161559) (lf 1711436585126035516) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 139271) (lf 12819226795) (lf 12819226795)) (lf 46734412161093) (lf 51133398294605)) (node (node (lf 4093911069) (lf 3326221) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 16643981329) (lf 1499191) (lf 1499191)) (lf 50032947060803) (lf 53332287299617))) (node (node (node (lf 1089541) (lf 1117024664621449416) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (lf 14430134419)) (node (node (lf 1712273) (lf 13577312605488510795824) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 12819292335) (lf 123709622509781)) (node (node (lf 84628054252200188107210772) (lf 17181819102) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91880723694654925561987088) (lf 13422362631) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7822338331541218279556) (lf 121510733455565)) (node (node (lf 8117414157133615939732) (lf 3408153) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 131951596797976) (lf 31339772813353) (lf 31339772813353)) (lf 6241787981) (lf 9445746397716005191840))) (node (node (node (lf 1368199) (lf 130857723248810) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3244369) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (lf 121510330785989)) (node (node (lf 46730922074131) (lf 8892402629997261095088) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234859) (lf 1089553) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 136904298930377)) (node (node (lf 6789122479188201341064) (lf 141304224751841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282405043) (lf 16643981319) (lf 12282405043) (lf 12282405043)) (lf 927851487757353094) (lf 9298154428528259072156)) (node (node (lf 12819095707) (lf 3391779) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 130307766132963))) (node (node (node (lf 1417361) (lf 16175177933) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 3375457) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472877) (lf 136354475212896) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991)) (node (node (lf 117110136316053) (lf 1693419987324829752) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 13356277955) (lf 121510733439179)) (node (node (lf 102814874558611) (lf 3326211) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141674136010772) (lf 13422362641) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 128107132035271) (lf 15101321423)) (node (node (lf 106113677910169) (lf 3260715) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 109963377180726) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 13208364209916567142438)))) (node (node (node (node (lf 548899) (lf 62129453998121) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 3309885) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353737)) (node (node (lf 1433759) (lf 16175194319) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 3408241) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 48934106505241)) (node (node (lf 118209782210711) (lf 141304224653501) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 10200743943) (lf 16040583343) (lf 16040583343)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 6241624093) (lf 3260687) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957911) (lf 92369177608216) (lf 101717107957911) (lf 101717107957911)) (lf 120410282221763) (lf 12986944728738332016672))) (node (node (node (lf 565253) (lf 1117024664621220008) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 3227975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 13422608456) (lf 68723839311931) (lf 68723839311931)) (lf 1744981)) (node (node (lf 10134659219) (lf 141303419363565) (lf 10134659219) (lf 10134659219)) (node (lf 11745468587) (lf 3375485) (lf 11745468587) (lf 11745468587)) (lf 35738356228129) (lf 123709622509769)) (node (node (lf 88520954929301) (lf 15973728446) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 14362001415) (lf 106114751783081) (lf 106114751783081)) (lf 8412670172896167501956) (lf 139103053766813)) (node (node (lf 6375612447) (lf 3522841) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (lf 7315628109) (lf 1876195))) (node (node (node (lf 79790579942186610048679940) (lf 1941613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 3391829) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237781)) (node (node (lf 46732801155093) (lf 1859795) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 12080021509) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 8265118743802991411352)) (node (node (lf 7969822190145161576584) (lf 141303956250849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550856883) (lf 10200743953) (lf 12550856883) (lf 12550856883)) (lf 1646665) (lf 53332690034767)) (node (node (lf 14966841503) (lf 3309861) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 109963242962996) (lf 101717107974313) (lf 101717107974313)) (lf 7449747535) (lf 125909316706469))) (node (node (node (lf 1679493) (lf 15906676909) (lf 1679493) (lf 1679493)) (node (lf 819750800901554310) (lf 3490145) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 118211661586583)) (node (node (lf 7822230218758660702340) (lf 136904835801273) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 15033171973) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 122610245001371)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996995733) (lf 14362001425) (lf 103915996995733) (lf 103915996995733)) (lf 128107132035269) (lf 122610245099679)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184537) (lf 123157516910646) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 57731273498697)))) (node (node (node (node (lf 1597573) (lf 132506789388457) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3408193) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609906933904)) (node (node (lf 1187857) (lf 1974385) (lf 1187857) (lf 1187857)) (node (lf 101716168319113) (lf 3506545) (lf 101716168319113) (lf 101716168319113)) (lf 12953575607) (lf 53332287332377)) (node (node (lf 7896026205551489900678) (lf 140754468831420) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695688749) (lf 12080021511) (lf 62125695688749) (lf 62125695688749)) (lf 125907571876035) (lf 68725987057741)) (node (node (lf 12684861595) (lf 3195157) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 105563317338136) (lf 105015642742935) (lf 105015642742935)) (lf 13893198019) (lf 141302345490649))) (node (node (node (lf 1613957) (lf 15906660555) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3457353) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 117661971955796) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456747122756)) (node (node (lf 10403111059) (lf 141303419347177) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3473789) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 119311441666201)) (node (node (lf 101715631349911) (lf 17249050817) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 15033171975) (lf 132503030833321) (lf 132503030833321)) (lf 56630151028807) (lf 139103322218701)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 116559507521576) (lf 66524279136281) (lf 66524279136281)) (lf 15906480331) (lf 1859747))) (node (node (node (lf 6198790635083801870468) (lf 68727060930637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 3539285) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573217428)) (node (node (lf 86321931657363) (lf 991335) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 1794139)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 12080021521) (lf 12550824083) (lf 12550824083)) (lf 99135754527527676485877828) (lf 52232909938767)) (node (node (lf 53328528793625) (lf 3375401) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 123157382692916) (lf 106115288719513) (lf 106115288719513)) (lf 6375989319) (lf 130307497435301))) (node (node (node (lf 918828892453732484) (lf 139104396091597) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 3424613) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298010295745849426076) (lf 16912449638) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 972895731106496662)) (node (node (lf 47830836387863) (lf 136904768684216) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 835589) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 999920078253801626)) (node (node (lf 981871590655615122) (lf 3178761) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 15033171985) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769540) (lf 14967038111)) (node (node (lf 8265006124671624773776) (lf 3391797) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433495704) (lf 136351656640566) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62127843434569) (lf 62129454243881)))) (node (node (node (node (lf 1335443) (lf 136905372803273) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 3522881) (lf 29140078338083) (lf 29140078338083)) (node (lf 855787295844221082) (lf 131954281152576) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916739)) (node (node (lf 663569) (lf 62129722499121) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309471) (lf 66526963769417)) (node (node (lf 48930482233365) (lf 17248936159) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737416605737) (lf 12482723847) (lf 35737416605737) (lf 35737416605737)) (lf 117111747322053) (lf 123709890978005)) (node (node (lf 14832378013) (lf 3162391) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 119856968712216) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448843) (lf 141302345474209))) (node (node (node (lf 319495) (lf 16040878251) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3244363) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 14227914836) (lf 68723839311925) (lf 68723839311925)) (lf 12544200349672429617172)) (node (node (lf 14161240211) (lf 141303419314385) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 1105925) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 123709622493337)) (node (node (lf 119307817394325) (lf 17248952545) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855234388183685070992) (lf 835591) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113812943986883) (lf 9298167940976811344076)) (node (node (lf 10805829783) (lf 3522847) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 125355600674856) (lf 31339638497305) (lf 31339638497305)) (lf 14832738501) (lf 1603340847951945796))) (node (node (node (lf 368657) (lf 13429734148748914294828) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 3440987) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (lf 1761367)) (node (node (lf 117108525670547) (lf 843831) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 12765570287955624935450)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 12482723857) (lf 31339638464533) (lf 31339638464533)) (lf 114912455614661) (lf 123710025195679)) (node (node (lf 53330676293661) (lf 3506473) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297241) (lf 136351522422836) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 1062975421309026468))) (node (node (node (lf 647199) (lf 9298240007367613317292) (lf 647199) (lf 647199)) (node (lf 89464347790445215167578120) (lf 3359079) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244527) (lf 53332287348821)) (node (node (lf 100615582834835) (lf 68726792364093) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 16643981317) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 53332555817045)) (node (node (lf 1286173) (lf 3195149) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 835601) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443769480) (lf 53332690018337)) (node (node (lf 2617548835) (lf 3522869) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192781) (lf 66528037642341))))) (node (node (node (node (node (lf 548871) (lf 57731139051561) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 3440955) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371814563866) (lf 12483084346) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573321)) (node (node (lf 1302663) (lf 1974511) (lf 1302663) (lf 1302663)) (node (lf 92919941079177) (lf 3342701) (lf 92919941079177) (lf 92919941079177)) (lf 34638576148511) (lf 66526963769431)) (node (node (lf 100615985488019) (lf 1711436585126035516) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 1187847) (lf 16040452267) (lf 16040452267)) (lf 55530505183301) (lf 68725718605909)) (node (node (lf 6241394717) (lf 3162383) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 16644186232) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 50033081278531) (lf 12986944728738600517712))) (node (node (node (lf 73733) (lf 1117024664621449384) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3195205) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 119860189937736) (lf 35738222026805) (lf 35738222026805)) (lf 14698569923)) (node (node (lf 1204243) (lf 13577312605488242360368) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 3539321) (lf 32438747504683) (lf 32438747504683)) (lf 12819292319) (lf 119311441764553)) (node (node (lf 84628054252196339615170568) (lf 17181819070) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494582086001678942224) (lf 13422878792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412634141899923931268) (lf 139103053766869)) (node (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 136349643374616) (lf 31339772813337) (lf 31339772813337)) (lf 7315529805) (lf 9445746397716005126304))) (node (node (node (lf 1630343) (lf 130857723052202) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 3260753) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95507501207548606221221916) (lf 123159664394326) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510330785941)) (node (node (lf 46732801122323) (lf 9445818464107209818288) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 1187973) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 123709622395033)) (node (node (lf 7969714099905612644488) (lf 141304224751809) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 16644104312) (lf 12550840499) (lf 12550840499)) (lf 963880284776317062) (lf 9298167940976408625308)) (node (node (lf 14966579355) (lf 3178789) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 100067638165556) (lf 66524816023577) (lf 66524816023577)) (lf 5436465227) (lf 128108474425541))) (node (node (node (lf 1679505) (lf 16175177901) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 3408225) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139101174472861) (lf 138553498501216) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943)) (node (node (lf 117110136348821) (lf 141303956185305) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624713411) (lf 121510733439131)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 13422960712) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107668906183) (lf 15101321375)) (node (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 116560447045686) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 1908841)))) (node (node (node (node (lf 9518817198302440767492) (lf 66527500509225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 3277119) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648923) (lf 109964048269376) (lf 103916399648923) (lf 103916399648923)) (lf 8265082710607389065360)) (node (node (lf 1695903) (lf 16175194287) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 3441009) (lf 128105521160359) (lf 128105521160359)) (lf 12953575611) (lf 66526426882073)) (node (node (lf 6715326495144419672198) (lf 141304224522429) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 10201653272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97926681115943859833552900) (lf 53332555767885)) (node (node (lf 85837127663781805736280084) (lf 3293455) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 98966247473176) (lf 105015777091735) (lf 105015777091735)) (lf 13758980291) (lf 12986944727638820388896))) (node (node (node (lf 1122437) (lf 16040960227) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 3375433) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 131954818023496) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076869)) (node (node (lf 10403094675) (lf 141303419363561) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 3391869) (lf 102815948431523) (lf 102815948431523)) (lf 35738222010401) (lf 136904298930391)) (node (node (lf 84122774184073) (lf 17249050873) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 14362402902) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 123709890928845)) (node (node (lf 4228112411) (lf 3162395) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (lf 14027432139) (lf 15369789635))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 119311307415701)) (node (node (lf 46732801187861) (lf 1859763) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 12080685108) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 9150593986187843240088)) (node (node (lf 7969822190145161560200) (lf 141303956250817) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282388643) (lf 10201735192) (lf 12282388643) (lf 12282388643)) (lf 40136939708425) (lf 53332690034719)) (node (node (lf 8191210140627843104918) (lf 3162407) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (lf 5302214727) (lf 130307766132933))) (node (node (node (lf 1417373) (lf 16980484301) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122609976533143)) (node (node (lf 7822230220957683957892) (lf 140754200363224) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 15033475168) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 999920078253867210)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 14362484822) (lf 99517816152213) (lf 99517816152213)) (lf 128107668906181) (lf 14967070927)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614182553) (lf 125356540198966) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 57731273498665)))) (node (node (node (node (lf 1204359) (lf 136904835899593) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3440961) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176)) (node (node (lf 139273) (lf 62129856946257) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 3539313) (lf 128105521160357) (lf 128105521160357)) (lf 12953575599) (lf 66526426865737)) (node (node (lf 7896026205551422750854) (lf 140754468700348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 12080701492) (lf 35737416622121) (lf 35737416622121)) (lf 117111747289283) (lf 68725987057693)) (node (node (lf 14832345243) (lf 3227925) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530086) (lf 109961363914776) (lf 855785096552530086) (lf 855785096552530086)) (lf 14698537163) (lf 141302345490641))) (node (node (node (lf 1105927) (lf 15906660523) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 3490121) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 119860995244116) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456747122708)) (node (node (lf 12013723795) (lf 132507057856721) (lf 12013723795) (lf 12013723795)) (node (lf 11745452195) (lf 3506557) (lf 11745452195) (lf 11745452195)) (lf 11806208975238779502624) (lf 136903762043033)) (node (node (lf 119307817394327) (lf 17249018097) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 15033491552) (lf 132504104607917) (lf 132504104607917)) (lf 56630687899719) (lf 139103322218653)) (node (node (lf 6375858207) (lf 3440925) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 117659019165736) (lf 35737953542185) (lf 35737953542185)) (lf 14027432133) (lf 1876069))) (node (node (node (lf 7379382255801213173892) (lf 68727060930605) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 3359063) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916399665309) (lf 14630568026) (lf 103916399665309) (lf 103916399665309)) (lf 972894631594852500)) (node (node (lf 99516071190675) (lf 991319) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 52233044189211)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 6863008549520194945170) (lf 12080783412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 99135754527523827993837576) (lf 52232909938719)) (node (node (lf 53330676293663) (lf 3408169) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 125356405981236) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 1062977070778040516))) (node (node (node (lf 253969) (lf 139104396091565) (lf 253969) (lf 253969)) (node (lf 57727649128457) (lf 3457381) (lf 57727649128457) (lf 57727649128457)) (node (lf 9298023808193998979228) (lf 136355548954736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 1153058409375531192) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 1089638) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 990912328639266970)) (node (node (lf 981886983952629915) (lf 3211529) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 15033573472) (lf 103915996881045) (lf 103915996881045)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 8265006124671624741008) (lf 3424565) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405299277976) (lf 138550679928886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192783) (lf 66527500755017)))) (node (node (node (node (lf 1597587) (lf 136905372803241) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 3547567) (lf 55528357404707) (lf 55528357404707)) (node (lf 855787295844155546) (lf 136352327729216) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916691)) (node (node (lf 1187977) (lf 62129454063665) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819325111) (lf 53332287234073)) (node (node (lf 31338296188937) (lf 17248936127) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695672361) (lf 12483354682) (lf 62125695672361) (lf 62125695672361)) (lf 125907840344261) (lf 123709890977997)) (node (node (lf 12684861589) (lf 3211543) (lf 12684861589) (lf 12684861589)) (node (lf 855784546461073558) (lf 123155503644696) (lf 855784546461073558) (lf 855784546461073558)) (lf 5167996997) (lf 141302345441441))) (node (node (node (lf 581639) (lf 16040681643) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3342667) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311917) (lf 131955623329876) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237843)) (node (node (lf 7748434236364146507923) (lf 141303419314353) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 1089543) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 136903762026697)) (node (node (lf 101715094446217) (lf 17248952513) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497320592) (lf 1106022) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118210990497987) (lf 8265136760400524181660)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 11275124776) (lf 66524279119913) (lf 66524279119913)) (lf 15906480325) (lf 1603340847951945764))) (node (node (node (lf 630801) (lf 13429788191944442740780) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 3490139) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138605) (lf 125359358771296) (lf 106115557138605) (lf 106115557138605)) (lf 12617996333166656798742)) (node (node (lf 117110136283283) (lf 712759) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 1558296054712582170)) (node (node (lf 87421711769747) (lf 3260675) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387141674337476644) (lf 12483436602) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 119310502125765) (lf 123710025162959)) (node (node (lf 53330676293657) (lf 3522857) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 138550545711156) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 1062977070777794724))) (node (node (node (lf 9961593105864873607174) (lf 1957999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244511) (lf 48934106603593)) (node (node (lf 118207768879251) (lf 208915598770268) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 16644087928) (lf 12819243183) (lf 12819243183)) (lf 46734412128323) (lf 53332555817037)) (node (node (lf 2214830107) (lf 3244301) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 1187942) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262142083443753096) (lf 53332689952801)) (node (node (lf 2885984291) (lf 3408183) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455803985946) (lf 117660227125306) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 62129454227529))))) (node (node (node (node (node (lf 286739) (lf 66528037642313) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 3522875) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559987) (lf 131953878499386) (lf 105016045559987) (lf 105016045559987)) (lf 132505178595529)) (node (node (lf 1433735) (lf 16175194319) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 3285391) (lf 128104447402149) (lf 128104447402149)) (lf 11732412989545260630046) (lf 53332287348761)) (node (node (lf 118208171532435) (lf 1711436585126035516) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 1105937) (lf 12819226791) (lf 12819226791)) (lf 55531042054213) (lf 51133398294557)) (node (node (lf 4093878293) (lf 3211535) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091763) (lf 16912449553) (lf 105015777091763) (lf 105015777091763)) (lf 1486230763086635074) (lf 12986944728738600517664))) (node (node (node (lf 172037) (lf 1080992018976014504) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3227973) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026797) (lf 123158724870216) (lf 35738222026797) (lf 35738222026797)) (lf 14698569875)) (node (node (lf 1543675923) (lf 13577312604388730732592) (lf 1543675923) (lf 1543675923)) (node (lf 32438613270563) (lf 3187075) (lf 32438613270563) (lf 32438613270563)) (lf 7084410014100092207262) (lf 136903762043093)) (node (node (lf 84628054252200188107210760) (lf 17181687998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97318524526761) (lf 14227767303) (lf 97318524526761) (lf 97318524526761)) (lf 8412670170696942895236) (lf 121510733455517)) (node (node (lf 2214846491) (lf 3473689) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 138548666662936) (lf 66524279136309) (lf 66524279136309)) (lf 6241755205) (lf 9445746397715736690848))) (node (node (node (lf 1122313) (lf 129757540335786) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 3342673) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95509714830349899919622172) (lf 125358687682646) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 117112149942421)) (node (node (lf 29139004497941) (lf 9445818464106941382832) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 10201636888) (lf 7315267629) (lf 7315267629)) (lf 141300197728441) (lf 136904298930329)) (node (node (lf 7969822190145161576596) (lf 141304224686273) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 16912449543) (lf 12148170915) (lf 12148170915)) (lf 963883583378350214) (lf 1826911)) (node (node (lf 12819095703) (lf 3195173) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 102266661453876) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 128108474425509))) (node (node (node (lf 1286277) (lf 16980484325) (lf 1286277) (lf 1286277)) (node (lf 819747502366670982) (lf 3440993) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 139100905971885) (lf 15301656676) (lf 139100905971885) (lf 139100905971885)) (lf 119311441649815)) (node (node (lf 6641530511650192507012) (lf 141303956185273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 14161584323) (lf 121510733373595)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 14227767313) (lf 103916265447603) (lf 103916265447603)) (lf 128106595147913) (lf 122610245099727)) (node (node (lf 106113677893785) (lf 3440941) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288604825) (lf 117659958689846) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 62129454243941)))) (node (node (node (node (lf 1204357) (lf 136905372803301) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3350935) (lf 12013887651) (lf 12013887651)) (node (lf 103916399583387) (lf 116561118134336) (lf 103916399583387) (lf 103916399583387)) (lf 8855378520966094717072)) (node (node (lf 1695919) (lf 1958095) (lf 1695919) (lf 1695919)) (node (lf 128104447402121) (lf 3457393) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372719) (lf 53332287332425)) (node (node (lf 7895918115861830975622) (lf 139104127525053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 11274616839) (lf 1450033) (lf 1450033)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 100065759117336) (lf 105015642841239) (lf 105015642841239)) (lf 14698520779) (lf 141302345490653))) (node (node (node (lf 1220741) (lf 16040960203) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3408201) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (lf 51133264076821)) (node (node (lf 12013707411) (lf 132507192074449) (lf 12013707411) (lf 12013707411)) (node (lf 11611234467) (lf 3416479) (lf 11611234467) (lf 11611234467)) (lf 35737953509409) (lf 123709622509721)) (node (node (lf 101715094462613) (lf 17249050865) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607919) (lf 14630469639) (lf 132504104607919) (lf 132504104607919)) (lf 56629748359235) (lf 139103322218709)) (node (node (lf 6375596059) (lf 3195163) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 105564391079976) (lf 31339772715033) (lf 31339772715033)) (lf 13758980293) (lf 15369789603))) (node (node (node (lf 79791760605864921497911300) (lf 62129722662989) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 3473749) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253)) (node (node (lf 83417800140907063963435012) (lf 1728691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 90673421238059478307651620) (lf 12214255621) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 9150593986187843141784)) (node (node (lf 1269787) (lf 141303956119745) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 11274616849) (lf 12282388627) (lf 12282388627)) (lf 57729259970569) (lf 53332690001999)) (node (node (lf 1318945) (lf 3211559) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 117659824472116) (lf 136901614297269) (lf 136901614297269)) (lf 6375989323) (lf 130307766132901))) (node (node (node (lf 1679517) (lf 16980484269) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 3539297) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808194401697948) (lf 16107044966) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 999917878962176198)) (node (node (lf 7822230220957885309060) (lf 140754200363192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 15301640197) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 8191345281055680184474)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 14630469649) (lf 103916265447589) (lf 103916265447589)) (lf 119310502109321) (lf 14967070879)) (node (node (lf 7084274890716363292816) (lf 3309873) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7084382990303170461848) (lf 12214648886) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750412365) (lf 66528037642343)))) (node (node (node (node (lf 1335431) (lf 136904835899561) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3473729) (lf 29139809902627) (lf 29139809902627)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (lf 14430150867)) (node (node (lf 270353) (lf 62129856946225) (lf 270353) (lf 270353)) (node (lf 128104447385737) (lf 3162487) (lf 128104447385737) (lf 128104447385737)) (lf 12953575583) (lf 48933972287513)) (node (node (lf 1253401) (lf 139104060407996) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 12214255623) (lf 62125695688745) (lf 62125695688745)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 10805813397) (lf 3277077) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530070) (lf 116558433779736) (lf 855785096552530070) (lf 855785096552530070)) (lf 14698504387) (lf 123709890961617))) (node (node (node (lf 73735) (lf 15906463915) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3539273) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221977645) (lf 123159530176596) (lf 35738221977645) (lf 35738221977645)) (lf 1531272257522401300)) (node (node (lf 14161207443) (lf 141303419347153) (lf 14161207443) (lf 14161207443)) (node (lf 12550791339) (lf 3539325) (lf 12550791339) (lf 12550791339)) (lf 11806208975238511067168) (lf 123709622493385)) (node (node (lf 119307280507017) (lf 17249018081) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 15301640199) (lf 132504104607913) (lf 132504104607913)) (lf 56630151012419) (lf 139103053717709)) (node (node (lf 86441664369572614550798358) (lf 3490077) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542169) (lf 119858042454056) (lf 35737953542169) (lf 35737953542169)) (lf 14832771277) (lf 59930430971973))) (node (node (node (lf 7379454313395251101828) (lf 68726792429645) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 3359067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021045) (lf 131956025983066) (lf 139100906021045) (lf 139100906021045)) (lf 990909030104334484)) (node (node (lf 117108257235091) (lf 991287) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 1558297154291458122)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 12214255633) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877768) (lf 123710025195735)) (node (node (lf 35736342732825) (lf 3424553) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107875993) (lf 12080431156) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 1062977070778040484))) (node (node (node (lf 385041) (lf 139104127590605) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3506533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (lf 999917328870719638)) (node (node (lf 84023517546408279781031942) (lf 1153058409375531192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 16107044869) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 981886983818403986) (lf 3227913) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6936804533563976614036) (lf 15301640209) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8560226109437932765320) (lf 1843297)) (node (node (lf 8265006124671490523280) (lf 3473717) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 66527500754985)))) (node (node (node (node (lf 1597603) (lf 132506789159081) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3391811) (lf 55528894275619) (lf 55528894275619)) (node (lf 846779546229620890) (lf 138551351017536) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698602707)) (node (node (lf 1319057) (lf 13577312605488510992464) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12819325103) (lf 66526963769369)) (node (node (lf 48930482233353) (lf 17248805055) (lf 48930482233353) (lf 48930482233353)) (node (lf 62126769446957) (lf 12885426183) (lf 62126769446957) (lf 62126769446957)) (lf 125908377215173) (lf 139103322218715)) (node (node (lf 14832345237) (lf 3227927) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 125354526933016) (lf 1515577) (lf 1515577)) (lf 7315497035) (lf 9445746397716005191888))) (node (node (node (lf 1122439) (lf 15235375275) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3178833) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311901) (lf 136353669906516) (lf 68723839311901) (lf 68723839311901)) (lf 119311307530437)) (node (node (lf 1220629) (lf 9445818464107210014928) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 1106053) (lf 3288703019) (lf 3288703019)) (lf 141300197744829) (lf 119311307448473)) (node (node (lf 119307280490633) (lf 17248821441) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497287824) (lf 16107044871) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 118211393167559) (lf 9298167940976811344028)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 131952670539816) (lf 66524279119897) (lf 66524279119897)) (lf 15906611405) (lf 1603338648727093284))) (node (node (node (lf 9887797121271134814212) (lf 16175177957) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3539291) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557138589) (lf 15033221216) (lf 106115557138589) (lf 106115557138589)) (lf 122610110882003)) (node (node (lf 99516339658901) (lf 1684412238180040758) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 122610379350219)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674337476628) (lf 12885426193) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128106595147973) (lf 15101321431)) (node (node (lf 87045020344130017658339344) (lf 3195179) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184565) (lf 102266795671606) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 7449927751))) (node (node (node (lf 1302673) (lf 62129856897103) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211759) (lf 66526426882133)) (node (node (lf 100615985504407) (lf 208915598770236) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 16912449541) (lf 16040468655) (lf 16040468655)) (lf 55530505150531) (lf 68725987057755)) (node (node (lf 1946378261) (lf 3260685) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 16107044881) (lf 846776247694688404) (lf 846776247694688404)) (lf 1663051) (lf 53332555800609)) (node (node (lf 1306066984232058915) (lf 3424567) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414164371881812010) (lf 119859250413626) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553310987325458780586000) (lf 62129454227497))))) (node (node (node (node (node (lf 548883) (lf 66528037642281) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3277117) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559979) (lf 136351925076026) (lf 105016045559979) (lf 105016045559979)) (lf 132505178579145)) (node (node (lf 1695879) (lf 16175194287) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 3342703) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405495) (lf 66526426882121)) (node (node (lf 118209782145171) (lf 141304224653533) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 1187975) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 68725718605901)) (node (node (lf 6241361941) (lf 3244303) (lf 6241361941) (lf 6241361941)) (node (lf 101717107957927) (lf 16912621692) (lf 101717107957927) (lf 101717107957927)) (lf 13893214411) (lf 12986944728738600452128))) (node (node (node (lf 303109) (lf 1117020815994978472) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 3342661) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 125357748158536) (lf 35738222026781) (lf 35738222026781)) (lf 8043744303020015894674)) (node (node (lf 1812111379) (lf 132507192107241) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 3219847) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1581121) (lf 119311441764505)) (node (node (lf 84628054252200188107194376) (lf 140753462083774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849709) (lf 14228185172) (lf 132503030849709) (lf 132503030849709)) (lf 8412670172895966150788) (lf 139103053766861)) (node (node (lf 4228128799) (lf 3490073) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 98967321215016) (lf 35737953558569) (lf 35737953558569)) (lf 7315497029) (lf 9445746396616225063072))) (node (node (node (lf 40134926082057) (lf 130857051963562) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3375445) (lf 1368103) (lf 1368103)) (node (lf 95509714816837451367415836) (lf 14362132566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 121510599237829)) (node (node (lf 46731190542357) (lf 9445818463007429755056) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 11275378728) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 136903761928345)) (node (node (lf 7969822186296669536392) (lf 141304224555201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 16912539772) (lf 12148170899) (lf 12148170899)) (lf 963883583311200390) (lf 53332690034775)) (node (node (lf 14966579351) (lf 3227941) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (lf 6376005711) (lf 130307497681093))) (node (node (node (lf 1417349) (lf 15906676941) (lf 1417349) (lf 1417349)) (node (lf 819750800968704134) (lf 3473761) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 122609976631447)) (node (node (lf 7822122132367603810436) (lf 141303956054201) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 14630821978) (lf 3288719403) (lf 3288719403)) (lf 15235326147) (lf 122610245066955)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740181) (lf 14228267092) (lf 101716973740181) (lf 101716973740181)) (lf 119311039013061) (lf 14967070935)) (node (node (lf 123705863938201) (lf 3457325) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184553) (lf 119858981978166) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 66527500755045)))) (node (node (node (node (lf 1335429) (lf 132506789388489) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 3375425) (lf 15235113123) (lf 15235113123)) (node (lf 105015911276715) (lf 117660629778496) (lf 105015911276715) (lf 105015911276715)) (lf 8855446076609906966672)) (node (node (lf 927837191354318982) (lf 1958063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 3482023) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372703) (lf 66526963769429)) (node (node (lf 7896026202252887867526) (lf 140754468831452) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416622125) (lf 11275395112) (lf 35737416622125) (lf 35737416622125)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 10537361557) (lf 3178773) (lf 10537361557) (lf 10537361557)) (node (lf 100617327796375) (lf 102264782405656) (lf 100617327796375) (lf 100617327796375)) (lf 120410416439491) (lf 123710025179345))) (node (node (node (lf 1351813) (lf 16040960171) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 3424585) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860085) (lf 138551887888456) (lf 68723570860085) (lf 68723570860085)) (lf 48933972254741)) (node (node (lf 14161191059) (lf 141303419363505) (lf 14161191059) (lf 14161191059)) (node (lf 12550774955) (lf 3441021) (lf 12550774955) (lf 12550774955)) (lf 11806208975238779568176) (lf 136903762043081)) (node (node (lf 119307280507029) (lf 17249050849) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 14630838362) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 109962437656616) (lf 66524279136297) (lf 66524279136297)) (lf 14832738507) (lf 1859779))) (node (node (node (lf 110512261243017) (lf 62129722662957) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 3490133) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472891) (lf 123159932829786) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573217476)) (node (node (lf 83418980732527781374738436) (lf 15168323762) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 9150593986187708924056)) (node (node (lf 50029859676187) (lf 9482761497348356702400) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 11275477032) (lf 12550824099) (lf 12550824099)) (lf 48933703852041) (lf 53332690001951)) (node (node (lf 35736342749209) (lf 3227943) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 119858847760436) (lf 106115288719529) (lf 106115288719529)) (lf 7449731147) (lf 128108474179749))) (node (node (node (lf 1679533) (lf 139104396091621) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 3391845) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401632412) (lf 16643981414) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962176150)) (node (node (lf 1237015) (lf 140754200232120) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 15301910628) (lf 4228243499) (lf 4228243499)) (lf 14161633475) (lf 999920078253867162)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 14630920282) (lf 103916265447573) (lf 103916265447573)) (lf 128106595131529) (lf 14967038159)) (node (node (lf 8264866511433774596240) (lf 3375413) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433594024) (lf 131953610063926) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750412361) (lf 62129454243913)))) (node (node (node (node (lf 1597575) (lf 128108474212521) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3506497) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844221098) (lf 12885737536) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698586323)) (node (node (lf 401425) (lf 62129856716849) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 66526426865689)) (node (node (lf 18143619768341) (lf 1153060608667254972) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 12214919222) (lf 62126769446959) (lf 62126769446959)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 12684894365) (lf 3326229) (lf 12684894365) (lf 12684894365)) (node (lf 828762948696850582) (lf 117657945423896) (lf 828762948696850582) (lf 828762948696850582)) (lf 981897982156300482) (lf 141302345474265))) (node (node (node (lf 188423) (lf 16040878283) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 125358553464916) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545656852)) (node (node (lf 12013756563) (lf 141303419347121) (lf 12013756563) (lf 12013756563)) (node (lf 12550758563) (lf 3383707) (lf 12550758563) (lf 12550758563)) (lf 11806208974138999439392) (lf 136904298930389)) (node (node (lf 119309428007063) (lf 17249018049) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 15301927012) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 98530627489893313900199942) (lf 139103053717661)) (node (node (lf 10805829787) (lf 3408159) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (lf 15906513101) (lf 59930162274341))) (node (node (node (lf 237585) (lf 68726792429613) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 3391835) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100906021037) (lf 136354072559706) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573102740)) (node (node (lf 99516339626131) (lf 843863) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 1558297154291458074)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 12215001142) (lf 33538930286629) (lf 33538930286629)) (lf 99135754527527676485861384) (lf 15101321435)) (node (node (lf 53328528777241) (lf 3457321) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297257) (lf 131953475846196) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 1044961022799544484))) (node (node (node (lf 647185) (lf 139104127590573) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3539301) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356244535) (lf 138555109113976) (lf 35738356244535) (lf 35738356244535)) (lf 1777753)) (node (node (lf 87421443301523) (lf 2072701) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 16107217008) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 1810525)) (node (node (lf 981886983952621714) (lf 3178765) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 15302008932) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560262138234951729288) (lf 53332690018385)) (node (node (lf 1335331) (lf 3506485) (lf 1335331) (lf 1335331)) (node (lf 34638710399003) (lf 109963645616186) (lf 34638710399003) (lf 34638710399003)) (lf 62127843418185) (lf 57731273269289)))) (node (node (node (node (lf 873787397950718084) (lf 136904835670185) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3490115) (lf 29140078370853) (lf 29140078370853)) (node (lf 855786745484361882) (lf 116561655005256) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430134467)) (node (node (lf 1450129) (lf 13577312605488510992432) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819325087) (lf 66526426767385)) (node (node (lf 84626873552489231146975240) (lf 16040845503) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62126769446953) (lf 12886007872) (lf 62126769446953) (lf 62126769446953)) (lf 125908377247941) (lf 123709890977949)) (node (node (lf 14832607389) (lf 3277079) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 10201382936) (lf 35737953558581) (lf 35737953558581)) (lf 5436448837) (lf 8302034753247350751392))) (node (node (node (lf 1237127) (lf 130857723248842) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3211601) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 138552693194836) (lf 68723570810925) (lf 68723570810925)) (lf 119311307530389)) (node (node (lf 29138736029715) (lf 9445818464107210014896) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 1187845) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 136903762026649)) (node (node (lf 119307817394313) (lf 141304224751857) (lf 119307817394313) (lf 119307817394313)) (node (lf 8855301943827363070096) (lf 16107233392) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118211393151171) (lf 9298167940976811278492)) (node (node (lf 10671579287) (lf 3359011) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 136350717116456) (lf 35737953443865) (lf 35737953443865)) (lf 8707854109071898132676) (lf 13134568226422339960868))) (node (node (node (lf 1286289) (lf 16980517101) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472885) (lf 131956428636256) (lf 139101174472885) (lf 139101174472885)) (lf 119311441748119)) (node (node (lf 117108525703317) (lf 2039929) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 1450199766641705027) (lf 122610379350171)) (node (node (lf 120407194837147) (lf 3293443) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387139475112755220) (lf 12886089792) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 110514274869385) (lf 123710025162911)) (node (node (lf 87046200935750735069642768) (lf 3244331) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101716973658265) (lf 105565330604086) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 61029808136231))) (node (node (node (lf 1433745) (lf 62129856897071) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211743) (lf 48934106603545)) (node (node (lf 118208171548823) (lf 208915598639164) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 16912523388) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 53332555816989)) (node (node (lf 4093878299) (lf 3293453) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 16107315312) (lf 846777897163456660) (lf 846777897163456660)) (lf 50033081294923) (lf 53332555735073)) (node (node (lf 11208532131) (lf 3359035) (lf 11208532131) (lf 11208532131)) (node (lf 1414164371881811994) (lf 123157785346106) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553901283135817486237712) (lf 66527500738633))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c561837706fe0d1c0734e55817a0dea729cb03157e024406080c71955394621083769c9f1abc3528b630a0a2d9a726c1d5018a04824aacaa712a9392e0ed84b6930b261403d4e49858e0b0c25b4e4783a611fc25a4e4587c20a7a721c0c506b9390606486349c7f108c258497792ee017271ec6a31c77234c5b54e398916134a71bc0c90c6538d63ff8e338a0a1ee24a9cd290f7125464a989509c632acc69686329c5f10e447f4e2d81920d72715c5051c531ee469386309acf18746b346e1919e13bc70986e1121d389e1118e271a2e1eea713c0c904460ee41af4e25954a28da236c4e30b5a149a235c46d00d611aa711c6170ddd388648989110e6e362a70fc0b3021534ce2318d329c3b16dc2d987d29c37187430a87409c330f3c1c94e159c2a385e3988875121d38566b1890f12221ccc6994e1399be165a708c921124a12546724e0f8b721482706ce0b184a1aac6104e0b8d5e1b046214e098b72149a6fecdfd1c122ebc3fe8c269c1320243fd8bb89c0f02740508b6b16e61aac3d24e05807e010c33a8b2a9bfb37f46334e0395b61fdc5794e0188c6244a6ffc3b9008e049a6fecc2b10062ef26fdcdfb1852200c5dd4dfb8fd21fac5d74df98c3a1bd4375867501621ca40b74cbb8e5232ea6fbc4931116249a6fac491124937ce1f281eb029137c646486529a971a9c6a54def88ee12c26f6c96514c61e126f5c25b053537a612e83969bcf23341ca4a31951e28c26f2c75b1bc714f43394de190921f4a6efc7470f09377616e80709bb70f8c4764dd98d6623c26e5c7e31026372a6ebc88319c5375655788fa9ba72ab44e94a7394e625a44fa835e9ba3345c1b14dcf87c623ba6e6c31f04fd372e6d58aec9b93217c4874dc78f5221026e2c7a9119d370e42e87d49abf08ec1bb498d805200946af496380f6258c4c64dc1885e0ffa6dfc5fb0f1136f646588409b1f18746c74d9b9b3618e26ddca49155a298a6dcc4e10a8136de3a287889b6b0f344784db382da107a6d8c45f122536be551827b13b725b44ed49d5953a27526d6cda711fd36ae01480270f7936a628e87d29b1721c46c54d478922351a6d3cc9513e5369664a8a4a9aeb121c6ba4da38692126c20c4da1885e344a6cfcd91134134d64918d3512493676182808e9b37292c3c58d9992ce29926cbc3cd11dd36566c88a109b270f744774d91955a27c26c7c7550cdd36365568a6e9b1721cc0384d899542269e53589a69b0f20644754d858a32193a6c1c967153526ae55289aa9b032a6c54e8a129aff207c68d4d7d8c3a1d9c37749ad954e26b2658c923124a1dc46584d7b90961f943dd4d799106248a6bbc455083135d61a483949ae71d846b8c88d124135be28f80709adb0d041e683949ad710a447f4d6993ea09ec4ebc96913ad359e3b28d658b261bd26b1c87700e135861f388ec9abf1c3431c4d5d879e0e626adca991ab32ab45554d578d5625344754d558d4a23c26a9c6a511dd354635288ea9a9f0f744764d4d8d4a352e30a86709a931abc4754ca38916328a6a3c341078e0e526a2c3cf1a8712441cc4d418c2a1a8469fc75d0cdd34f649d84d49a6f185c69b4d3b9106248269cc5950de934de38c86ee93f325b44fc4d358ee2222c0474d3388c201c2698caad13e20d7a697c34107920e5a696c96b149d34ae4a188ee9a5318d4693ca73151e2932692c35f1a47293c690ca6b13ed347e5168d1d955a292268dc3e111e134663de8d17998a27d268ac7670ce925764ae81589a271bf447f4d11869a0d2c00f49cf952e273a687c9431a1b0f4c47649ff92de27fa685c027004a0d7a684c3d311dd341e28e857a946725ac5194d0590ca2442681c6bb11d534061ee894b11d928a654b8a2899ab1854351867093c333544f8495d936225744f082a699ff0d041e6839699fb25244754cfb885e0d6a67cc9ef14f32adc53c4cf78b7201c267ac5050f7933ce0cf873f0b5e16f44224cf1926a1b144774cef81b61942676c45b00e1337e2d78cde99d71854352866e99d31f5c3ea85bb0a4133962f28ce499cf0adc4234ce58612023a671c9331241338653c8ab713a1337e2d8890e99bb233420586ee99b7127c24e808e99b31eb44674cd7911224b44904cd5955a2a62669cb9b01922f4253fca8f14fd334605e8632999f0d6c666c2130fb1332e24f8771125133260cf8418998f05b43774cc592d229ca661c839124533064b28a490c6532fe3ec87d3102a08fa654c00b044a32a265ec6250c46007a65dc72700e132e622c8ca6996f0d3c1a8801e996b210442382e10b6201c2659c92b124932c6447888d011d26164c2897980ba255e4ab897892a325440054caf8f5e16544224cad8f5e1ec400f4cab801632a602e8951154a25da653c86d10d601c2652c5930ed61baa651c34308921062650c84b193f10e447e4c9d8a0a309264dc00b00f6255455389849933261403d4c97829a02f405d4c9592ce2aba649c4e709c620fa648c1010ce1323e116837a991b03843294c8b876e2f7a644cbdf190f0f045d44c85990a310c34c8c20990b1a0c3438c2499070e941d58bc6990331fc6348c6f0fca31ca63fcc7f18ca1fb46334c7f8fce1fe46364c7d98fa31fc6188683186931fe347867d188531f661e8c4b0cf2318263dc16f001a01c263cc02d0156063c0b7807d00e1) (ReplayFast.packedGroup 6 0x76c7434e7f8c7638f64968d3a9c772a6c54e8a650e8e236c3c28b5703b638ea555ce3d11be19dc5b186cd155639fc4704e9790162382743cb5f14d227c26ccc1db0f0a36644704e7f9dbe3b2c5ab8e3b94d22d7a555c7f316f529a64988df492cb2594492496f94d629a24b3c57316c5259631d806300be25bc4b2892b126624dc49a892916be1cfc3a18617170e18ec37b8b0700c601845618e3b082e232c1a48cb706862d5c5558b53073e212443c84390a2e2414557896713e60d741ad80bd0426194c47187d69c772c1c5618839105e233c5558cb69a73259c05e8cbd93e60d724b2c96f0c7624a465e841708321b8c7438839119d1b8e371816d12ca233a65eca5317052aae4668595195e105437a4a53869227c646a8b5692df18ec583806300c2017c561890b12de233465b8343081611cc49e8d390e7d25be485863b00c6018402f896f08e624f44f8496f921610845298797126a24e431d806300be24a4555874112de018c02f8741160e2b0c65e86e31c370adc20f4aab970e2e0c37b806300be23fc557896714e22aac70d8e3a9557233c4b280db0ca613d45bf87a916ee320442587b894a7242c31d806300be27c63a1873f0c2e24a44b7c8cf12ca05b437a883b083d25965838ac31959196e441894e8c771bdc03e8b070e8a3ae44f88b6b1dde2dfc7788b831cfe2d7c7798b570cb60f341a08f07169618ec3c6891d16e635b43428f05021a298c06d896506f22aac780463b9de62d5c32d83411de22e0c1e68e7f1d723b9c4f8808100fa018402f8d970d6e192431d877306f21b7c23788cf09363adc491465b9de62d5c73f8ee700c6018402f8b5308e6196c5ad8da30692126c36f8e870e7e1e344678cc3082d196e7738b871cfe2d7c21c8ef316ae3bc45c18eb91dde2dfc4f88b6b0e8a1bdc6b58aa915562abc4b7896512ce294c5088a6313e629c47848b730d6e1e3447588ef073a0f641eb835d16962d3c18f8e97096e046408b865a9e13027404d8f0b0f061e142fd81db16c62d2c35d8f089e17027404d86770d0a1a045a58b631e130f64478814b103e02f45a783b306b93c1e04e809b07c61afc76e4f05813a026c3c187850bf6076c5b18b4b0d760f8c76e4f0384261eea6e9cdd315553be61ee8ef89cff27c45b58ef117063bf473f4f0188423b9c5c38eff8dee23fa77ec937013e02742488efb87a6135277cc09f013a133448e84d69deb10bc47f4ef193e238ea777c9f116d63bbc4998e829ddf3b9c5c389f116d61bdc050809f00c2017c7778b5f1de62d5c4698b831dd21f8c406881b16ee2d3c77a8ef1155e259c53888831246230c24d884908de3afc3dd8b531def084c7334ef59d723b9c5c3842108722d4c1e68d97068219241bc4ee98142027c7744ef393e2236c5b54eef9dde39fa778c0a1013e3bb44824eef892235e2776c8491106230a775c965155623ea774c88311893b9e4f88eb9010201f4391872d0ee53b9603e8b07025a02a40854ee3956a27e41ad4ee18686106276fc09d01360e741d283b116a62d2c3538edd81c2052a76bc4391d931e1447f8ebd9ab2298a759c09d01360404537c3d9029127c675c86f7013a026c031805f0eba1d9c39f8ec91db62d5c4f88b4b0d4e04040a483d9141d27c676d8b5713e2283e72f8b8293e32dfc3b38b6f0eba2dcc30a874512561a946cb88ef16a60e741e983d716be2d3c0ed831f14de248c76b84b7141e28444b7896514aa27c436a835b0afa088c7594a6f925623bc1eb8b4f07a62d7c47587e3073a365c5a9806100be11d475e849b096a204c2348a1116ee24444b28223109229bc3dd4edb91b22dea76cc5fb0d321e0a76bc421084624445ad882f0692105a76ac42110922442769c47512453b0605e8ec092d325a44248a8d1cc13b4623a889f1d9f21ec4914ecd81b60df2765c09d01360e741d583c316ae2d2c08086a702913b2602f80630eba1d9c39f8ec7925a39ea762c1011a953b0e46c8b569d8313d43294ebf84461eea75ec081160e0e2c1c28671119e3aee27685409d73018c02f8e8d0eba1d9c39d4eb79072107a75ac6b31b9d3ace5bb807f00c221943d48845119e0d241a582b89d6321243dc4eaf8d5e23c2756c6911d1d3aae064835e9d531a34753c5fb0f0527f654e89fc94fb2a7453e4ea584460d6c68b8cf48a9f22942a786309d470d7c31787bc9d43217c4884e9f8202052274ec05f1586040408380e692d7293c730896b152137b60308ac3040608fa524cded14913a6e050809b01022c1c0318ac30a8e149c2ba4e999c762e0a6cccd9915353a5e5bd87e30a56028404d853316c6204c2b98b7709ea3a5611187bc9d271f8c4068b7b16fe093c748c31f04f93a3e0ed87849d1b2dac745c8d716f53a261e68b569d0f01f402f80b902e13a1603e8b07016a0432741c8d317053a0602f8ac3015e03aa73fc8db16ad39f647784b900fe01f422a8d97094939ee050809f110639e642f88c29cef0c7c44f4e758a0a18c2739c62502dd39c61f088ec9cdf1c744894dbf83b636fa736c92d12212866496890e92db25b450c4e6b8e1a18cc6d28902992b32545384e69813e027446d8b57092224dc26a4e67879a0d041bb4e6596e6398e2fd889c9cc317ec4524e5f91a22dea136c26d095d397628187b89cb71bdc27a86549cb30d141a3801e9caf)) (q (ReplayFast.packedGroup 6 0x14ac7cc4f9b836e06340f74f998bd615ca7cbc81511d93e564258f829f0f2c9c5b383cf1aea0d241c98f85187a097c7c34f93851213527c8c8d718613e3e4a68f8d903e23ca7c3c9371f0d3e2e29f866c9f1316442794f87924624942f381c7011d3e164688c389f07227c7c0c8fd1eff35645444f7d8a361f4a7bdc41f082e064465a4f798ffa39da7bbcbdd11b62fea7bac8d311aa2f927b9c6170e46244c7118f718dd60b840c88cdf00e13dbe5578a650e2623fc0c087849edb1cdc39a80709ed31cc439980709ec70a4c148857a9e3701b403784689cfb0f640808f1b0292159473e88ee9e3706540f881bd0376379c3374e7d8ce219cc466891d072939ee49988ea9cf319e43184d3586f60ddc0cd80e699d333a4459c0310fad12ee25d88b3007e01040418085162633fc69a8e2910be39b2714c45f1cf934d64998d7899b7206c73848b39ed239ec4998d3519b60bec44589331cf624843ae8f691a9a3d8c4598e789c0b1a347144cdb9cf63da404787711bad12ee7b489331a9a39ec32c835509761d9c30e89251242381466d888b011e128c0e28f1a9b3b01046ce44bb9ed239ec499885f110639b449184bb080e336c42180171c253dae445849d12453da63b78cd69ecf0cac44588c49ecb00b401886529ec31a3473a4d4d8d5e361a25dc4211cf624cc49089230eba1dbc3b884bb1a9a23b447586770d4a1acc3578f6107ae129417d8f63917e2314438860a9ec30e741aa83ed0942023c58f8b2316662c3c5938b0b008e076c06481271b3e0d726a6c9331cf6248c490876f0ee212ec3ae84210fc6203440c881b11663d84250808f007e010c58f8b23166e2c3c1d98ea51a9a2c9a7b0c4a505f639e27afc6150d4a1942459c8b30c1616d448744bb8926118423184bb011e2af46c58071121e16d44614e7b926639ea7aec4a30ee224927adc2231ea63afa7accb43011d3d5e0e286749e373c6c33a4f0d803600747864f5583221bca4c1caa513053d4e68b835a9ea3315c35d8c229e9f00b401886549e9b24a4490848b129d3d2e3188d270f793d2624d839a9e8f1f9428285511e8b347c3184f43925624827a0c31f1149259e050809b0a5614cc4b34f3f8fca1ee2538ca9d09ea29c43dc4f3d9d161b8a72ccac3160e3962683c6bb1a0d3cee425850511f63ce66d2863094972a745254eeb913a3aee7758a889bf3349c3dc4cb78692233a656c7fb11f6259664a87ba8e832a7453846e38dc218ec03e8ac3160e2dac30e8e5f17061d0437186b312ca19d465688cf1bf2387a656c63b0dc22dac30e89650cea2dec5618b07195a041c761496596d6397c5c186e30d5e2c1c0408ebb0dc22dac30e863b119e32dc37a8f2d0822259265bcb6b1cbe2e0c37186af160e020427485408dc7397c5c187410dc22dac30e863b00fe01f45618b070cde19b44958925124223bc79c838b094a1b8c46784111e7632da371c07f0e82397c5c1892b0dc22dac31d89250c3a19bc477838b00fa2c1c4908f39094a232c37188370de9268e54e89a29e7713a437a4f3987160fa425c8e1f122220ac46747418e823c7a79bc93711dd3c7e76d8b569c0f252c6c9474196d6397c5c186e10c3a18ec37b8f1f0eea1c643558e0716ce19bc759894d020e2d2c5af8b8715862c1c79b874116a53cde21c80c9076a38bc65ecaaf153a32f278fcb6b1cbe2e0c370861d0c76017c5618b0700c61d0c3528ceb0cda3acc0838f3701ca194c2708d111e3d3cde3708b6b0c3a2b0c58387409e6b20344784e958fd63a52517ca9d145d3cce5b9871916cd3cc63d487d29e5f20f420f49658c762592796c07d00be3cae05b816e9a232b0c5838d109bf3187433a810706920d2c6fc8595003d3ca61a088ce9c67212c7194f278a0a18e2777cac3160e39644674a9b87ca13323a0c3411e3d1b8631d80a1013a017c0318a9b0dc21cec77787409e4323445c14f1f995a233a370c6e1141d3c6e2a0801b003a13b4786c353119d39f622a84a48dc33c343968b730dc22a6c31d86f71e3624844418921124a23bc5bd887b00c2017c78f8849122212e473e846909363b0a78fcb7b16fe23ac3f188ef16ee3c7c40f8b4f1e422a74545889f063e3c965af8f239dfa3b0a790c81f169e1f8c5388ebf16a6365c7614f1f96fe1f8c5b188250bf60f9c1f5889d16be2d2c54681db0d362a3c533878a9e3b3c2450a4f1b92563c32753c6811d4d3c662cb883e9e2f1f945bd4f0f9b062382786c63b01422a6c04e805f00c63c3439f4d5b9ab62382370ca9b00be018c3708f0f0e7d3c5625e83769e2711d41c94f1186923712787c63b01420274786c7a5126a283a785c69f11c1341e40980a10136341a784ca8f15193c163408f018a663bce2fd85509de30d0c46746e1953618ec3d48e5f17062194030805f010224ac48888ef124a12e473e8469080e101437088449ddf24bc3d24ee7868e233a76fc08100c60074100859710893b2e43780a1013e24fc75cc80d118d3a6630a866c953718ec54d87750f2e3a2c7038a0e9d0f2a644704d218c66293e5278d2106b939fe00c801d0c4d261e4c3807a946f2a9451b858495372dbc02f80630e761cfc54d86a70d7e3a6254dca9b170638ee3528e8c955721bc7364a9b96962dcc31d86f71cfe2dfc5558677153638ec54e8b6b14ca1a8c5b185fb0f16) (ReplayFast.packedGroup 6 0x1a2c5cd5013803a08342cb8846a0231ebc3d8801ea01f403439f864ea01b194c0ce864ea0170d1c30d88ce967718ec3908b3aa013041c1ca50078d061a745cb500594d61a0c552500389c6144c7354b3780320d1c59b50019dea23ec4258bd29fff3184625868517453fde217884b168e3fd66d388fc9eb70d4c01f804107313c66036816e9cd720fc58388789c2b2fc452f820707252bfe1008afe9bdf0e741f183cd17422fbc0ed8dee968f088c67d4b438fca2eea59fcbeb07b22e7259dc6dd0e4a2c1c0384b3781b62cce1bd837905ba0902597c6170b2a163436e8b2b8a46193a593c3b31647088c1ad4b1f88ee0e9c2574b1b97c20d2c1a68a5a962f1ea430b8517162716542794b0f8d762c2e40988f0960f20fc16a8846960b076c1df84b695ff0b4411f4ae799261ea428f8f18958308843dd4abd8f0e2a344524abb8fd63d6a55cc6791cd52ade4a38e14954f24d47fb401f95ee007a552cae3154d2a5e56f8aa4952b2b5c54b4a8f959e2a52542caff151d29ae5758a8494bf2bec5354a5b95b6297a52bcacb14b529565628a5694872bcc52a4a1f95de290a50ecac7143d286e5698a1c941b2b9c50d408f9586023a502cac3141928065608a04807b00ac01e4033957600ca010c02114012ab617b8ff480ab00ac02a405180560142029c02b00a5012e049804a8093024c024404d81260132025c0350095012601a8048809b00d4026408f957a023a00bc017011d005600a808e8027004c047401f967e007a553cb2b003d2a96593801e952f2c7c00f4a95962e007a547cb47003d2a16599801e94d72d0c00f4a5f9646007a52dcb13003d295e585801e94ab2cec00f4a43966e007a50fcb0f003d287658d801e94372cbc00f4a0d960e007a502cb05003d0216042801e8107020c00f40438086007a020c041003d00f601e801e806700cc00f4a019572007a043c087003d00fe01f801e80bb283402e400b941a002a4cbca0d132d01ee52f807a92bf297c4af497d950a25f24b0ca8512c1256e542895a93cf2a145214959952e25624e3ca97138d267654b899c93272a5c4c94975952e25d24eecaa713b9271655389c493232a9c4c848dd954a23724e5caa513952666552899889bf2ab426f41fd955a07f24f2caad14ad27065568a0093172adc4c549bf956e29520daca1b036926e650d8a049353286c4d449b594d626d20c5ca6b031526de5358a5a859b2a3c16648dd952a237226fca1d09bd26d650f84de859b279c16649b393ca0b320fec9c103f9262e4df81fc836b26e40da4989936e06d20c5c9b5031526064d9818a80f7262c03d497d931201ea02ec98100b925ee4bd805c92c325f402e400b92c2002a4afc95f0015256e4ad800a92b325640054ce78f62339a752c8031d4932b64258cac9c571fa47154e93874e3a4a719c7ef1c6538460218e109fb31ea47ec4edf840a3b7a726c3b51c993efe1f58fbe9aef0d0c6bb4ffd8fd63afa6fbc93b1bed0c8e04b832283bb02540ee41df812a077a067c025019d0c8604b83208457009c1154227804e089a114c027045103d601b80f484af00e412b42558072095212cc03904b114de01d85368a1300a4284450b8052142a2fec0990bf9012e011804a8093008c0244601813218022ffc0990bfd0136011804c819b00940664ffb90263aba7e0c9431f813fd604f8ff49d671acc7594db9808636e2707c0311c1d38260188e089c3f00fc70f4611814218422a3c0430a8d150e02185428a8b010c2a2454180861502292c0310a49015601e80548c270284309460b8142182a307c0a10c1d1836050860c81cb00b407240e9805a03a2073c02d01cd03ae01680ea8673027c19c4337813e0cda19ec09f06790cfe04f833e83db02740f641f3813a07ca028c03d00a107d604e81f480a700f402941ef813a07ba672c04319c9042e01f810a821b00fc0864111807e0442087c03f021d099e0208266822700fc089452180621482076c02d01d90cee04f833a83e302740f8426580820992134c04104d1098e02082628a4f00c429345238062148a294c0310a5109160178244848300bc1204243805e090a11fc02f047d3e6e04e8f9a9f7b00b47de446d806211b27fcc81511e13fde35588ee9feb0b3c19d4ff383b60ed42584ff180de11ca7f7c04f02913fb62c986ea9fd7164c4224fe98b2620fa7f3c5e70bb223127f2c8bf0bb6231a658c48b19613f8e2c985e89fc31aa43364fdf809e052a7eecbe31fb7236461c4a9d87ce3e5a4f9ca9d13e53f66433883f0b5a1f4a7ebc1c308313f56430886300e13eb615784169307260c03d4f878eba2492658cf8717c632c47d64fd38e26110447f4fd1818a11041ae4fcf830e0d724bfc05d14be25fa7e6c6fd18653f2e186829e9f931e24546ca8d151e299a658cf8717c632c446d8c30996324dc5938b6719613e067c0889c92ab25540054fc78dee1baa7e2c2b50615255e190805d12ae27aa6decdbd082d289654b8a249f870ad420b4a23947e2a9c5114fc1889e24427dfc81f0d8e23ca7dec0ab031e03aa7ddc04f02813ee61048207082d3ede4248fb58f521f527d9c6fd11f53ec646d8be29f5f0b4420b4fad91aa30f27d5c8d917c53ea640f86af11e53e9e15b84169f4b14ec3384fa384260d6a7d0c53b0cd93e7e3b389289f3b18744674f9989ea))) (q (q (ReplayFast.packedGroup 6 0x46ce35890aea363138c8d7c5ad0a4546b65608978a357455c32a51a99d7a1e2a8d3d1371de937c635d88130a3a37c43eb51a58a6615428d1c97512f546864b68a6c83531e0c0d4878aa1e7084c879519f8c2a1a8c327519d8d4e19428cdc6170e4619428ccc6c71615465e428889ca32b1f543ec88130a41464e6d38ef4a3230ee4716518f97de2e8462a91171891454e1d983a122a5463628e8652a3170c6c429889ea3131f8c47851878dfa461677a8ebd0f05413604c904c90b32a0442c5183876a44028c0c103072929be08086b314dd45fe1a6834b152945f648386eaa2f726fc530508d884642328bcc1d1130945de2bd87d30aee16dc2eb860ea05b40b4379517588420d728b9c6bb223d26f64de86eaa2e321743e9516f8fb245b657f8844a2d7445427d51698c4a0d3446751658dfe45927f9c4231fe5459e0728652a2cb054436b5163808e154a4dec1c30de507760ee897d137945861a5915f8f62233a8aec7890b421e128add0af173d45661308392a2af063c05580e4a2ab27045085079807600d483c8b20a2a72f7c5c890b1181d379e0808de7215d3f3e4328914885b10b47e74e43885a390a8a8c6770d1e31f45d1861d215d453e21888fd05820ff28a6c5ef0a5e15528a5c857158145262d5860aa28f10a40ed84b0a28b2d4c0098017002a295a8a1cd591de93f363868fcca283147430a8652a27f06640a54b018b0a28ec02e8b01001506be0d781a702490bbe3f587bc854f0bbc153513d802a287289dc9f51462154289cc01514bd44de559913592de1e12854c711215144ce0fd82bf054d44a63539128a263325447e512f901a3432896c213219144ae2f78788a25304041ca8d4b07320d2c1a6864f09c20102893c0bd1ebd449635286bf172d448e28e87daa24304040a3511f8a3a193a88ec35b0856446e10a8caaa233145c32751178c3a1acc8575115818618ca27dc98309f63262889c0c7024d444637b84211225443e489891110ee32ea886c1db1715442e2958550a21314142a944fb92ee13ec4aa510793ee269c69689f51462032434880470a0a39d46ff877f0aad441627a87d6a207081c15c51018846436287fc6c721d543f6359907ca1f7141431a50f98126025c13f50f7829a1bba87ac2a1108113ee27d8630a1e713d43ec50f196ae2d2c7598b6aa1df19e431950ed8a0a1efa872c911121e439423086f713ee32ec696800d001e00445718acf07a623bc33b86b30d5e2b1452d80c91e4d43ae40988eaa1d31acc56250e78f521f62700c7291c014396488890f0842118479e835d1976438e06490e195c62b14860c3e92181437e432890ea1bb1abc2bd50db901a23b286cc0c91fe6435e6ca835ca1ab1ec41568840a1a7108c0e984b0a1a310b4867c0cb06b943360de84d2a197005c0098040a1931ea443487d8a18f011c2ab50c5909a17e444e50c384461efa83ac22318d13dc6489890f1ee21bba7b9d06b0e4e1ca483a4f55994e24427a7c723121e21943918913121e0b8430b8f4f1ee63d540cd807119be1bcc055902c9eab0b8430b87231e9e194432a86bb0b76148c03884e31ea9430635988eea17f21943ec4d239a4618e285ec0c91a4a42d285dc80319e942e63468c0aa16f17ec34d8782a16b1a4471b50b396f22ce44c24ec19b1a36443de8ec106bd42c630a86a7215f040433750ad849a092464d50ab8d4e193a854c5f50f05429e3eb87d305be08fa70ece1d0c15429618f84aea1470f44850c101072910ae215909f843e0d6a12cc27f04fa07e412c509d863e2c1284cc86521323db44875089a13617ec8448beea137302c1e98be0a13321dc3d4891105ba0b4c3ec8841108a145c2f08e12a12f203484585fb18d942566dd8630a1271ea4432890f12221f4c2dc9091833e1cea847d08f186a19ec612508f8cf21a0460f508d863e0ecc257508b902630a247ac3e911e926be4c989aea1130f4c60c5087863e3982842c6190a2e13ca841c8cb0729256e067895b132942063f187baa0ff1afc83ec3d911dd41ee0aa8caaa0df1afc83750798bf6155283bd06b0e6e1cd483acca71a662442839cc5b188a1d1c6284b6f96de005c0098015141941c62848a37946e2882837c3e911dd41b61ec88ec947328e42c2506b921e244c2318ca6a0d30d2c13150678e1641962838630a0c72f3c3a38bcca0c31be431949ad935a326282fc423164d41761548842a0b7194c2708670a0b3318437e8c56a0af1dbc3b88016a0ab17642f18578a0a740dc2768670a0a311dc21484aea09f0adc7bd504d8bf217cc4c2504b81c611741bc5049838605c2823c3c5008e09fa822c1bd03dd410e28f87d8a0830c0c1838210a07f3f5441f503d811a177c81dc847160e0ae281cc8011b3140de021803f0ce140d60ed8786a0672e847a08b88a063178c2a3502f8116178c0858670a05b070c0b748b3805e22ca63cc0110f522cec63c502b8bf6011c2aa5029805e00b41bd50278f6240961a288cea0471864810c7af119d407e0e3810ca00f401c80f86990d3e2e6a80fcc250d3a2e4a803cc6117461a6c6164fffa00e3ffa80ec7fd100e31a280dc37906fe0d1412040558136015280cd01917520ea45c45019877e0e9c5c64c798c2e1ea428b85950caa20fc58386f310ce31e280bcc5b0dfa314280acbeb168e2f0a803d0071886) (ReplayFast.packedGroup 6 0x497c21c8a9521c20f9c0648695143a4a3c11188f914e61efa92fd269249e2b7c8178aef164625ac931925ea187088c7a990c2a4bf0044007800d003e49a49278adf205e2bbc282854912d6290c4128e3307d629d452a8d2d01924a32817c549252e25ac934881524be2bac49a88ef251649a446680111a124304817866f0cda4a4e70f808b0a8140be4668011001a40bc3af85411c3e19c2945c355119a2b0c7c3875d070a19bc336892107da03fc672525f8022003c006896b101a007c934924f0fc617ec94c925f25164a4a94cc01124d2493c56f870d119600bc034919510923aea94bcb2312d61f8c934924f15be0044007800d0cee1abc47186b30d562b6c52a8aeb01921c349478aef101a007c2fd9293252b2a2c5258632a527232c008802f00d249a492791951092003c006925f113a2a5443d892112461dc43b78493011d4a3e008800f001a141431c8a4d14a233144fc835f04462b1c40d801f1c66290a591d269251e1abc5918adaa51f0e749348011001e0034477928f158a4a44567839f241a2a52948c02d00564482947c011001e00341da928b926e2a52591c39d12d649a49278adf0022003c00688e30d661aac52a8aeb07460ee43868a8f158e0d247cb881b15a62bbc00f8a43085e38cc64a88fe92d749a49278adf06aa232c008800f001a22cc577896b073a23c447686770d5e1acc3558adb14aa2bac28283a3076a03243868a8f152a18e41a4894b14962b4c00f8aaf200125ae46588b315de49a49278adf006200ac008800f001a25ac357857b11d623c45218b2301922b141ec925d91b22b3a591d269249e2b7c4668011001e00345918a1d04460d7c46c89f3151e2abc1a4838915a619bc77a8793251d2c8e934924f15be2334008800f001a0fac1f383d715ae10e41ae89f3155e497437b87030e1a283457587550dde48246c7496b919622cc5779269249e2b7c56d850512d627d44fb8cc51a5a2c8c9458ac7251a23c433b86ab0c724a3e3868aeaa51b49a49278adf119a0044007800d07d60f5c52a86950c721bdc381870d141a2bac3aa86ef0d564824337528b919622cc5779269249e2b7c6abcadb0a0a088c70187bc96472b6c46588b315de49a49278adf0022003c00680c9158a1acc47883e907d62b5c50e84391d4925ae46588b315de49a49278adf0022003c006896b01922b1435988f107d20fac56b8a1d08722c8a4b5c8cb11662bbc934924f15be14140158011001e0034017835d06be10e41118a95158e355c1f3829f15d60c3419a870d0d1a007c31c884b0ff625aa944c7a311c61e7a943cff506b94a1655788fca50720349318aee963f0c7c58f52818a0a254a93fc2230ffa0c7c90c8a13095d0d961b2806700ca0d241e98468a4fb052c0a3927b837207c293cc67924ef076c5248e36a4eb2bbc4329194a4e714141118f4aa4e3499c571526f83b610e43c58ebd120949b62458937124949a69348ae2a4d7212c00f52698022003c006926791ae290a932c81f11e1497e4658031005e1f5c92f880d15ed498e008800f001a206c40c8a1d1d4a2b6a930c50709fe32aa92fc8cb006200440078069001a00bc8ca87d7102621243f1881515b6398418f8a1ca4bb0044007800d1ad6286c1a18e2f14ad496e424884b0fb22bba92cc88f011d495e46681f1036e4924377525583821292929c00f001a117c2278352a4a3223c491524f919a1a947b2524da34212c2925c5410ce949260de81f0a48f215c21d8904a48b1a848eb524390d2219c038524187c648fe0708378a47b13ac2eb8546a4771194233807099ef2444487846508ce33da6eec911121e1f540cf8ddca4733d3c3918913121e115c22c85bb00e148de23a8418a46b1be485a523390ba22f2918c67f0192293c31a522f8c1215e2916c4e10a8d48ae0c9841ca45319fc71b522788320b4c20f522584761f52911c31f100e228a910c2232431487e7bc921d9b1a2a228d6c5fd235a28fa90dc43d03aa12da90cc7410f75485e1e683cb1ffd485624d8416a4272dcc00a801314d532a610e8ca8a4230f341c95207807625e4903520f885e1c0c690520d926e4302905c93d1f0d48260df810aa40f17440d9c1b31931481605f835ca40710e41da89f306b548064a5912e9adf1944329819f1add33b68258ceca077232c81d51ff802a005c01f41eb83d6052a8fec02d0062195a8fdc6710bc636e28fcc69f0d12312a8fbc6b71a1147d668b82eea3e70264049855716c147c619988c2a3df27841ae51ed8ff22ee28f5c84b113921664bf8858a3d32aa44df86d4937326e455a51e7862e12ba716c3b51c5947962ae84e10a45478e30b87190ca147863998912a1d71b0487551df947a17f28ead06b0e6647528eec03500722cd4111827aa3b7026404b88a29ac721d46b151d3a1f2088c5ba51d18f52474a31dd1d1013a028431d87a6a3b31cb48ebc6150ca147568358f5508c23da28e9c02f006242fa8e8c09d01421e928e7c9710095473602e8a44a397141c42690c28e031c0431851c987760ecc60d51c7884642928e2d05f18a1470e4248914a3830c3426651bf8d6a1c6430b911ea37b46f48df89770e22214447d51bf8e2610cc47f5159869645628bcc5fb0d3642dc85487890e2645e28dec4312377214c47e51b989ea39e28dbcebd11f546d61df81db0969)) (q (ReplayFast.packedGroup 6 0x40a2977c42125dd4c462488acea6071bac2f3883e811f023c97cc88d0ed624a296cc2fb0675496e131830725b1474649488ab124944be1e881011ae9439e08086ad1b1d00c68e880309fcf0c141314031959e498c57d806700622bdc499912f101a23b41eb93030942128c19b808f21d23f9c6714031806211d492d4031a4c62bec4488031005e4be4873530f860e098a986c31f08723e0a97cd2f9261a2b3c1b2800d0f82233c987839307360f6447289250cce407a987c011001e01a4131808d060e0bfc4949305108d4c3656783d71f2e2054985c9370a9d496e006800f00222a1492d889124c62bec567836500ce0194016802f0922126c56b846f15a60df452b8c9f156a25b48468ac707ae20542a75309863e12bc47e93079ab22842982c6e70b2d4c0e5678365001e248c49290e91116071c980c26307354bfe567836507260e6c08083f2a5f724ec97d52fd88420d6a97dc49112454be6018802f25ef1ea43eb52b58cee0044007800d15c6401434592b5158942fe3d490be8c031d7469d45c58b8a180297ac78b0b8e17fa979c84b1c694bc61b2806500d21cfc36f876d0ed64b5404752ef8e1a23fa89ad135142d4bb622a837ca4b7212c92d87a915dd494e3b09252a5d71c0c47f52e98e0618ca973c31f25cb17ec4515259924624942f3925906ca0194034876d03861cec20f882f121d427e21a909ea5c710d41ad82c3095d4b863868ef4a5bf290c96ec8d114bd27f68d1804884db0e7c5578ab513e627f44b6835b04da0e0a96dca111ab238ba96cc2ff10814b5e15a8846a5ab0ad424e841ea237087c88d50cf886e433a969c939124138fe1cf84771c7d497e018802b103a497a968c74512414b3e0dc8112a59b0ad420f52cb88724b26064870d0d223482895c74d22554b1e3528f64a58b206c1f64a4f819219fc5278e36a58723bc475881507d94b0634a90faa57f2abc71752b38022003c0068f2714b64af457b881925654af642589049e4f1a5479348b3819222ca95dc065006200b4034865323fa185c39f52ad8d8a4ab295cc94b103223ca85dc22321750cd640d8334a56f029c0ab443f887e46ea95ac3e503d54ace018802b0c121aa42bd52b18c2e1952957c78b024e17ec0264a0792c2281a701c03100561f8c92f8e029ecb18547b252ad87d207aa955c011001e003435586c50d822b8c52a8adb0a0a48c2954c71511f507ae016802b03d54a9e36281eaa54b0dec25c837c888725845038442a547032490752a185fa0ce294fc475253b1d1449450d388f6434a0c0c4b5030212ba94dc92f124116862cf85a10c614a2e466928aa5331ac433752978eae2492947c7471d4d4a3612f848d07314a2e356866ea4b700c4017925a86cb0044007800d06ca49d652f926391a22bca19ac02b005e0cd292fc6090af549763b08cd6a4a71d8c047524f91a6297a888c8d315c5441e9488aa4866b0cd414f50e99116222404750e1929a364a750ca33142d2b3e5678011001e00346abc8d914850d96579836515960d0492e496b81fe07c21b2c00d001e00444b58a8512560d92459c223220e0d7a2a7c067005600bc14d829f05f20cea1b2c00d001e00444b58a8524d2232c1b288b311d62bbc3578adb0a9e1fec25d8af68a9f49a41b288eb0d562bac008800d001e1acc52a88ed249e2b7c46588b315de19dc357839d019225ac5428adb0a0a44446ab8ac707ce2b5c0ed835507ae0d4c750801f0bf6153c6cd887b0dee244c20289229d4349a4008800d001e25ac25d8a848a9f17ec6cd86f7121e244c4248421113a0d744fc8a9286cb0034007801112d62a14934924f119601a4017927506ca2b6c3f1800d001e00444b58a8524d2493c56f86590a0a153c87080c90d2a3a841ce83b911de2b1c355881b15d6007c87486f7121e21244a950e98bf61a5431c8a4d1a3a28c4531855702361e2a750c36515b649a49278adf0cb2153c8708695019214143f1800d001e00444b58a8515860194034911119ea088c56383e711de1aac3dc8849121e244439d92530702439274ac011001e003440d8a431d2a28722a7d269249e2b7c006800f002225ac5428ad721d2153c57b928308423a82874d269073a0ed487488ee8a9f0d9456d9269249e2b7c28287e3001a003c008896b150a153c8d48a5501921a5488887b91092243c48886f70842293c31c511194ea29dc69689f906ba444431c51a98d6640be1f588ee8a9f2b5c1b28adb24d2493c56f85050fc60034007801112d62a1450e8223063e40bc53a8a771b1a34b44ed89f9151209fc1ad84211226244437b88490a9d40be1118cf486cb1f8c006800f002225ac54292690d5e204c40f881911de2bbc50e8a43003e0e74111902f14ee3ff4424891108420d941ad8acf24a627d41278ad713ae438e18f8276a05f0e74934924f15be19644ed89f906be032456290e107b22b5c567831f1647093c13b496ba4d2493c56f86590022003c006896b0fc62c8c8178a5b1026207c40c8aef143a290c00f822310961eec55d8a77087227e454a835f126e438a817d297164625ac934924f15be0194016802b0022003c006902f15de497c472893515d61c34346928f01922b140a58147039a06e40f8894b003e212c2fd91a911f5497e934924f15be40bc5778505252e2c8c4b587e30cb20044007800d11de) (ReplayFast.packedGroup 6 0x3a564418acf0936248c494893925e134c633b8011001e0034802932515f534a633b8acf15d61a1456283d9267100be0178af28b930c7c7bc8f41160a17242fe4c7b925a248a561c1bf021928363fe922086cb1fe447043358a0a34a485d402f8022003c0068acf066a00bc1eb92dc805f00bc98a41b582a611ec0da408f8632088413b40698fd614cc282916280cf00c45778065844634c2017ca0d005e2b3c0188aef0022003c0068a1d0fd640a456b926906ca126c3b38e95124a24a443d90e92642007c1cd810114aa019c575806900ca108490a8303011d01a6934803115de0044007800d142628546c18f0911c23de457d884b12562a12033c011001e003449a92dc805f28345678011001e003450e8335005e49d2032c011001e003450e81db160a12c418f847515ee3a548748928805f40a456b8ad3005e1874567803115de1fac19a92691586019c0328011001e01a4006905f13ee36446968a9911c22bec1ec92c714aa2b7c0648ea514b61abc31986f70ece1bbc33781bf18f52836008800f001a2874814833524d228349298ad3255a4aaa017c423005e2b2a956c84915a62b3c03380650022003c00688d115f60f341ec92c714ae11a452a8adf25462a144958910a55700c4577902915ae0cd49348acf0022003c006929124e900be1b2802d005e10841be529188462aea929cacf09360034008800f066a2b3c0328e9502e24a449299275a4ea2b2a929c011001e003450e803115de494c68b8ffca52300340328e9502e200440078a0d00622bbc50e87eb066a49a456788492522295c92989f71b2234b454c88e115f60f649638a5515be03249748633150a1bdc37c890f12822baa948c00d0022003c19a8acf24eb0f3496e52538022003c0068a1d066a49a40188aef159e0d941aa822324a60f649638a5515be03241b184210831494e8148365001e4bfc888c26305fe107a814c335159e0044007800d07a64b7274acacf06ca003c044810926013586084839a866b494c008800f001a0cd493a800f159e0d942488393126e098c1bac30712450cd6929833524c62bec40f930b1ac10cd6008800f001a0cd452f911115b63a5456f926926521f8c008800f001a0cd452f88e11532494c567902925220044006800f14aa2b3c1b2806509220e541c9810925562bac0f78375150a24c449184d505124c821bacd591a3a00c45778365005a0044007800d005e1c349778f2706ea032452b52ab959e4a0e248920aa0533a5419a9253159e0d9481483950202482c3675029a622494a74ad329066a494c567902909223d945678365072a198c0188e94a1cb4a0c56750298022003c0068335265d3a56492893b10410cd69948adb24a649a4008800f001a3a5419a9327152d0cd6575803115de003c00680112052295c3f18505066a287411190e514ea29dc69689f90c621bdc3868a8512864bf448950e5806242ec577433580622bbc282862915d6003c00680112052295c56783811586019403483351486007c49b85fb255638cc3dc8a851092243c37b873b21ca14cc7a352ab80622bbc282800f001a00448148a5714ea34b451985510a662a949898e4114a93a560188aef001e0034008902914ae2b6c56792ad129a29548fb8adf0a0a03246948011001a003c8148a57159e25348fb8adf00622bbc28287e31d2a007c5218e330f722a1442488ef122210849555329a4c64ca457d532d8e1a3cea994d31f24a54c8e8148acaa5071a9c948527189f21ef292cc1db0241494e008800f001a4b7c008800f001a49645759253150a250447786ab24e1494e9348ad7265a2b7c92c8aeb001e0034008902914ae10e40188aef126a494c56992ab11e64a0c00f8ff719422b1c5578741148638cc9915253959e0d9424d8923072624941839252a4b3003c00680112052295c567803115de4cb456f8ad7005a00ac3ba933b158a4c4c99c86c726522b8c56d81410a0a03f492c8a8508721c3473c8a4b155e4af477a8af7143624cc8749334a4b32b7c814803115de019c032892b24b211a4488891310921bdc7158af2a4b324ac567849b24b14cee3ba800f001a00448148a57159e4cb456f8ad724d20d9408a933b072a4b2c542892b267a23bc49286630d914cf647786af203e249299dcacf08ea126c8c18ad2a6730194016802b24f94cb6993932ca66f24cc44193358936248a999c6b7266324d4477532fa222297a996c011001a003c93a532b925a2492994cacf06ca019409981f103760e52993c011001e003452192c726294c965678d0912864aea98ccacf00ca00b4015907f0d7e052c0a391fd03721e6495d894303e14c4e56786b3252149a6007800d00220e749318afb2052295c9348ad707660ed45638ac514864c649895323903e296a98ccacf00ca00b401584a326460e440a09319028d4c8e033802b005e0a5c14d881b25b14c4e5678365072a040498a5269873a498c57d8acf06ca12441ca9269159e0e741b2849107260e5449b800f001a00448148a5700ca29541dc8ac726260a2426a81b9021a2a9c0f75321801e4c3a98fc93711d94c76282931b8e1a18c298cc6c503e14c5e4a188eca6270044006800f14864c4c98ac8d715c54c2e499930aa6272b3c1ce8365072a003c00680112052295c0808a55076a2a5449b8d60a4d30404934502986ca)))) (q (q (q (ReplayFast.packedGroup 6 0x331455888fa9c531ea44778e2926962d4a714cb771e4638a45c3863b16e623bc1ce88eb0fc63cf44648063269a2d3c1f383eb103e2d7c5a592cb16ce193c9a7c4e70a454d364258ff704462d6c3dd8cc5156238e464f8b5e9c73027c04e8e389e4738a4477806100be2dec9a58f2308e54d2e5bd9345879a3b0a86cc7a916ed38a64778f3d00fe01f4489890f1056248c86c83cd1c51436679e891311de243c47587c11056248c25c8b5f08ea2ddc42484210c762dcc1ce88c900fe01f4040914524fe2d3c1f5881f16964d1c86c9344a6930e8455d534789ce2bea9a2c64f16cd4d0e355863aa68313542458470a67f02d405988cea67b10e4943533b829605240548112a67321945c3532f81c21942994c579245a15ea993c54709da13a441f532588522f72991c81b26430f5c476531988aa0d0c20b51af992646ba98ac3971fce0e52989c2b710892a1e1bd837703362a1a988c34306ee4c2e228845300e14c161a287ad06f60ddc3ea87d7033616ec543c2e100e1258e4b18a86a6030d3c1a88a8ea5ff127497ec88f12514bc61f083e300a14bbe4658417083e064482452c78c2a4b1a96ec7ad0fb11da6312876902d21bba963c6a50c9d4aee3128623151d4ad62de819f00e14ace0c68170a55b115c48852ab9226243c22c8d30a4eb329c2338912a4d31d043de52678c121ad43ce4e5d90aa3972931d24324bf1dc4929c4951249490e5ab80150026005c547523d8e32491291dc029004e1efa91cc679019647dc6dd8632a3ff02d480f51fd9696005400b801314a947de0ec870f0f0947564668393072e071408651938af648f42bb5129815e03a2890c8db21d1443e5ea88d9178543a646c8c469e4b15ac7074a7b850a091c40a8b7716f6207c5b1881b16fe23a447187e31e7a01840318879122643a453d8f24a1d33cf4471881b00c2018c40a887912260a145bb881f16c623a43f1807f01023d0c49190e9220e09a400e82090f62081c4239305119d441e030805f0922126c23450e9909219dc03f807d00c21154714825d06820ae41bd80bd21d21ebc50280db25022d9a874c847119e13bc057863f0dce19743134a7b909221ec4158a7b16a6399646c88d716ae2dac87e83410d4a233c1bd80af1a6929ee253806100be0d542348a7b0fc214cc46c8b6b16ae126c1a489250cba233a53dca7b14fa363454587b90a0a2d9c9998e64a1cb027c04d829911d20a5a865c421122933de18e8984801b003467b5099801a48e2676c00d19d941de006923aa0d700348ff4d63801a358a829c00d24853d560068f54a09f003483b4ddd801a37726b7c00d1add3dc60068f70a07f00348875037801a44a27b9c00d1ee5401600690ca9fab00348354f8f801a42627bdc00d209d021600680849edb003481f4b3b801a2cea041c00d010500fe006803e9eb700347ad4087801a021a020c00d00813da60069036808700340214f65801a414a74ac00d1ed938860068f689c0700347bd4d8b801a3f5269ac00d1a6934ce0068e209a6300346c54ab7801a2ada694c00d1a6532ee0068cba997f003465f4071801a01c265ac00d1969329e0068ca69973003465c4ca9833e064c20d4afb8b76148a57bc6bd02852bce9338aa495c700344668ae295df16b42cb4aeb85b20cea571c6a5206d2b7e0c8816e95b70b4c4224ad790961eea569c2d105712b3e22f819912252b2e0cc81ee958f064c0b841b38b8e06ca562d2df001a010401f8cff14e7355c547472d86f20df41f082408c57236c552411d801a04722a7c92f121d0cd621c890483d7141c27f8ca880cf1eec5608066823b251c8ea40f38442019e10b8caa806303cc090402f903200b636088ea8057032419a401182120e52007c3d7103623ca006cacf0022003c006802f0cee00ac565802d079a0f2c52f8a550d2e1a2c54b8f65154900b6991802b805e19dc008800f001a00c41ce802b15f600b4562931915be019c08e8a5b15d607ac56b83b3158e497c40f854e805b00b4571802b15f62b3c008800f001a0ed433f8685152a2a5c575894d23ed00b60158afb073a19dc008800f001a4b1c9898adf14aa019c08e83b9076a296c5758ac71f1e2a52015c39d0cee2b3c016802b0022003c00683b707760ef454a8ac7158a448495a403195e60044007800d25ba1cb40178677159e0044007800d023a2bac0188ac707ae019c52d925f103e153c49b88f2823b2b3c008800f001a1a4433c8ac5154a0f649894031805e19dc018933080cf19dc5678011001e003434a867b220e2b12018c03115de088c396802f159e0044007800d07b20f4c52a8ad70d2a19fc0648a5b154a290c03387eb13a628445398ffd05de2124315835f13ee27cc6968aaf15a64acc54289411a9a007c18f827f023a12da569c011001e00342108439150a2504488472d80622bbc0178677159e0044007800d152e47f437b872d150a34a456988fb155e498c57d933107ae287491087fd1c062bda569c02f001a00440078a971a521cb4542867700622bbc567884b15ee2b4c1118ac724be2b6c6988a5f0d0e1a7c5528ac507aa4392698c81b19f92b4e006800f002200bc54b872d150a19dc56991fc9a531cb433b92ba8e5b19dc8fe8011001e00343968f65200a2b8c6988d2915f52b4e37b803115de23dc4258af71d2a2b4c814d19319f5) (ReplayFast.packedGroup 6 0x14ec472881f169e088c5a98e59119e188469a4e5796562dec49b8f2096572dec5958f209c7338e45ad4b2b96f643945c3884b0fca1ee456b8213022a01fc03e80811e7a395c8a28ffd169e2cac9e993d111dd39967458b731606024455f83b5087248147e98caa9caf2dec8728b8710961f943dc8ad7042639945a7914b042e4d1444881150f663a2c5b988ed11de209433b86bb16ce395c28384ff0e1a108472986331b4a4af2732c06907c2399447753d584262dec03483dd1cca364a872cb7b0fca3cf472f8b831256243c742884916f6045403f807d010245147fe87bb0f722d3c10993cf27a62cae3d9809f0136017c031829921ca207c5b1850516ce4edc59580e4a7a72dec14588eb27a3393c9a853cf813e026c47688ef14f60a5a742cf3d1256243c5bd88911d8604543d9806906820f346cb88cf11da3a1467f8a7b104a4c5435d93c780324f1a9e6c92b022a01a41ce88ed11de4f345af83b5077e0ea45a98b4f16ae29ec67f8341119e3a1632f8e84a79b01fc03e80811dfa117c5ab83a322894f2e4988db0a793212c47d53c783fe34d29e2c6210c3e28129e1c5050e1a17224b1c1f90f7522064b18880a783243c5c353bf80fe01f404083410692451482f8b5a9c33124470c53bd817a4eee210837886cb1a741b253b9840609129dbc6570ca218642914b2b8036186c59553b5803603929d9cd092182042a9d8c3b921e14ebe38688faa75b239c1ca53ab9006011c1df81db063e17ec3c48a6514ce27545178f0904fe431c3db8e60a7371e1437c939b16dd0b1616282cb096d4ea62d485a30f154e9e4bc897300953b0630a86a51d814e961da92caa747185c5b753a1868248429cfc1ff04814e764278976a737233c9ccc6250c4628129cbc4e90a814e5631088cea72709a414b5391817a0d740708b52a71f020403186170c3618642cb8ce71409400e28b9002a71b10f438b88fea7171c542808630a713027404d805f0296052405480eaa70f0f644784cf7862e33da9c2c853063a227a834c39520d20e629c1c849107d4d0e42e8b769d173a2c9a1538181920d8a9bfc7ed16f5331e3128cc6a6fb08d41be537b9012373602383bf1b994de627a87d2a6872dac72f934317054dde47d8de189ea37829bace2f1b4a4ba29a1c93526853cb603486ef119e0d0c7965373816e3cb41a78a04a6e310a447e536f919a1884073837ca6db10ec257536b8b8e174c44e53698b2a1baa9b3c31f1da33b442575365863e12da9b1d10310814d862568e60a6bf04040a0535d86f602a469a535b89da15029acc4ed0a8d47361cd828b072943ee0e784b09e671b8437186830cfa3cca86cc50516c53c5e4258b7e9d37232c1e7839480d32dec0348f209c5310e41ae4db7a39a17fa520ca3f0bfd18ee03f807d01021d9c3ae8b6f0dfa2dca2e4c84b1e461ee2034d0d900d238ec2e440698c762dfc3d985c90142026c0318b6726ae01a45b186af10322902034c63b16fe3a6c40d8b4f0b92238c2828b7b1b6e19dc050809f1c52230c424885f0f722e1c53a934b14662dcc35586c516d601a45a54e9b96f64d445bd863b16fe1724050809f0d562dcc71488c11092217c9a58b869c5318ec4418b7e9b6f17246db86bb16c61fa45bd4db78fc61ecc2e480a10136018c9ab8b7b0fd22d8c3578a408c773c5c31d4a419d3613b42ba463b9d1a2dec2e486af16c61aac5b985fb0d4a2d9c3598b4b0c762d4c33b8f3d26b229d44b790fb14824d2c7148b8710f636c45af892103b636da87dcf3d1092212c87d53598b921a945b386af16c6393c79e87b91c66212487dcb871c6f24ac487463b8f66172479e809f013601841aa863b0f623a345bd82450d5e1a947278b6316ce1ee43de8e331092088c5c38b4f121e239c471829e8c771ecc2e486771e7a2c0c0488abf00c629d453b8d2d13f218ec87d8b6726b22d8c35786c70d822d2c5b98e3701921c3c3868635170e1ec43d78a051d36028c40f88e303d62d3c48983b908420d8a9acc0631e7a17243d9863b21f62d9c53a8a330cee14149ac8b4b0d661b145b58b730bf615442998b7aa6b3018c79e85c90f6618ec87d8b670a0a29d469686771c8143ee46486bb269e195231dca751a5a17245bd863b0d4a4d4231dc05f06aa18ec5b180bd0cee43ec5b3463b8d8e1aec07645c991923cf42e48b670c9e139c3d48b7726b22dfc32880bd09ea18ec03f807d01022dec3f287b1140a035406d8b4b228a24dc4958b5f170e0ed442584390f7229dc4fc835ca6b324cc31d5355a60e12c22e4c63b0b9239464998b7e8b931ea45bb863b26aa17245b18b7b1483290449a8b7294834d2c9a945c9a6aa018c31487a926ae2ddc31d88cb0142026c03085490af615cc3f188e5103e13b45a78b7b126e24ac49a8b5f170e2dcc386935914222a247a085f90f62281412085c9198a2ac448283351ca117260518b4f16ee232c5818091157e1eec3dc8ffd042e13fc5a9895900ce2ccc520843d01a617245a55359919636346ac87bb1ffa24141098e50a6af139c29353558f522ddc31d884b26a724ac5c3534d82da1bca728ce5116a538a62fd8505113a48743dc463b8c762dcc4758f3d1192018c7148b7f101a20645bd8b7716c64d3c3278b67269a2e1c25d935191ae2daa9a6ceed26971c343468e2a9ddb028404f8eec9e47)) (q (ReplayFast.packedGroup 6 0x3ba440d881916f62d3c5b18ffd14ea34b474086770d7e4c745b34e81941e25945bd863f1dd220645b18b8713d63a2c5b98e8126962d9a740c9eb010201fc03e870b228a25947748a0f10362d3c5bd8ffd14ee27e411188191e7a1ecc03193b711de02f41ce835e92cb020403f807d0e16451431f8b8713d6283c79e832316962dfc53d896520fe41bc4778ad716be0e7405e933c92cb18fc5c38b7f141e29ec040807f00fa1c2c8a289eb06462d2c7458b7316ce4e2438683e907d62d7c5a7833504461ff44b24a7b941e0c8c5a58e8b16e619dc35f86c716ce4cb45b1470b8c7e2e1c4f58a0f06462d2c7458b731e0e373c5b386770d8e1c345b18e2b16f518fe7638a0f1e7a244c210824500d2233c4f5832316963a2c03f807d01022dfc385914514f63a0431f86170c2a41bc477877316be0e741f58925169e11d493f4a7b810201fc03e8b7f0e1645145078f3d122610844f58323169629ec5a782230ffa3be41ce83e924322d7c5098a8b26cd3be65bf870b14f6283c3d98323169623bc4768e518d8e209253dca0f1e7a243c1228069119e244c1918b4b013a026c03e83eb11de23b40a086b314f602d4089910707251c2e1228a0f13d63cf41918b4b1d162dcc0488abf07c63c1c6ed8dcf27962d9c3f186770d8e2d7c5b185050bf639441bd821321da29d46c68d2d14662a2431885571e823984385870f00920c748d14e519d162dcc50783231696373c3638b630bf63c1c5b385051e7a4f2c5af86771bb61f8c1f1890f122627ac05e83730c6a4f3c5268b4f1e123d024f5cf3d109239444f593c09ca3283c49589331e2e2e1a122ca0f1e7a091479983691df2212448a8b87109639444f54ef99df209141a28f3306d63ffc5a7834316b62d5c5078323169642046e7892b126624dc5c38b7f16be10a49b890c3a60e2c7a840c245068a3be4799836b1ffe2d3c05e83231696283c7838b670cee1b1c5b1880325013cce1918b4b141e09141f183471df2027404d807d0282052c71cc6b30225091677c8b57141e3cf41918b4b0f6601fc03e80610102451471c892b121e244c4248421048a2d7c83783e916ce4e2447686c70fc62d8c2828f33169e4ee49e74f338742430a122ce39141e3cf449589130842243c424808100fe01f48a28ef916ae1ecc030805f094e0e7c234834f048a3ffc5a78abb16f538e65078b871c7224cc49b8b7f16be212c7994e39970e283c1918b4b13d63ccc5af83e91c713cce040807f00fa451477c8b570f6601841cf84391e662d6c1a782451ffe2d3c1118ff59fea0d6a7ffca0f06462d2c04f809b00fe0fac9c94f3388723be45ab839f141e0c8c5a5809f013601fc9b88aaf13e6417c1ad8b4f04260fac14b820904d13be65078f3d06462d2c3d98e8b16e6027c04d807f00fa018402f80811dfa0f641a0834906960d345af914516b611a41228ef9071e0a5c5a793bf13e62abc799907f12262d9c9708b869e67283c790c92b12662e1c6508b7e9df3283c1918b4b013a026c02f814902821afc075463f8c7e3a02776c2010481281e22a8914888f281c2234ad7813a026c03e865115ae050a744c6bd0ca13a1607086549ccb0adc4204e579d162dcc33b868f0d063ccc5b38b6b01c2475a68ac61d1a29393e21c9221250938e604f809d00c2017c9a084d695af186c30a8112914f347431846e184ba0e4a31dc01901d50c8e37088a7170e27ac7458b7316f60c8c66288d117062ac403f807d01022b5c21088fb0dfa18ec5b78e4f228a10e42178e3916bd393e03488cf1e7a43947968ef916bd2b5e37088a7170e27ac898832293d7212c7768b7e914f3cf4370832314ee25b45bd8e8b16e623445c1890f122610849e689eb16be076c258847512462b5c742845516fe2d6c45384771d1223b256bc6e116f60c8c4688b8314ee3cf44878913279a10844fc807f00fa02048a2835b04462d3c3708b7b04264f3c1eb8ec293d71b8479e890f12264f342108849064629dc4fc8b7b00fe01f4040845f228a0d6c55d8213169e0f9c9e746e196f61b844958f208dc30c8c6628ab116f601fc03e8081170e23445c18933126e2dfc5af884b0dc232848a246e1926e2d7c03490e5119e23ec31dce8b16e601fc03e80810e1a1bf49d18b6686472dec56b8b7f0c760c8c77690811dd118ee56b8b7f16f601fc03e80810c762d7c49d8ee90dc245141118b4f10363c82370c63b16be2b5c5bf893b16f64f54790463b96f62b5c5bf8e4f1cae2e1c9a28e8b16e6076c441811500d2024403f807d157e020486c88cf21ca45141118225043a0ed421c86e11ffe1bdc388871312f227ac1748a13142227cc6ac8e6509b24dcc377863b1d193ffe21c8e8b16e6220c19a8ab3156a25bc4b684b108ea24a449187450ece24cc7ff87848dc310e47458b7300fe01f40408b6f0dc21bf464f928715662ad405e896f12da1944258867708ea4a743c253458c2a4d42872ce8b16e6076c1a1834116b62d5c21483a908ee4d5447e50d996f62b5c5bf8eed064724cc79042e9896212dc17483229cb3122c4914e5795ae3b1c5bf4e4f96ce2b5c5bf8a0f12663bb477487e3103243643dc4b2b89d6151a56bce8b16f61f948728b8710962b5c3dc8b2b1122395c4a793511e7a13d41098b7b022a3a2c5b980690142026c72792c716ce4d2c5b185730af6) (ReplayFast.packedGroup 6 0x2abc525839d16be09145bb8e8b16e601fc030805f12ce2d3c1df83a721e22d5c33c8633017a0dec1bc823508de126c13183929bdb020403f807d228a0b1c5b38e8b16e61c3472f8b831bda42d45a58e3927120f6478f4e398d663a326f6c2c716ce3a2c5b9870d16a7292c6ea4a53858e2d9c74593af16e527c610987d6874b4e2c27b911c84db09b45c18a53010201fc03e826d170627c48a28b5316960b1c5b38e8b16e61a3c38688f7048a2ddc034806100be0fd4217896508e22abc52589f31b060e941ad88e104261f8c8828630874b020403f807d228a027c04e809b00be0e741d283b716ae2d7c1a684cd01d60e340a04b539bda2d4c4f8c34113e137b61638b67077a032418a8a5394a62d6a18ac42f250d09b61638b671d162dcc386807f00fa02041368019003602b41a880b3068e0d345ad914516ae10bc4818aaf13e60c545a58d2381920e8c1ae4315848a2ddc034809d013601840a0814307d623a4363823f19d109b61638b671d162dcc386824516ee38e45a7826d06860d045ad8b5711f62ac45598ab51e1225bc4b683150fc620344098b7f16c617b475485fb16be1d1444e887b126e248218ace8b16e60b1c5b3870d04da0d0c5ad88fb156a25b41a08b571c722d3c18a8b7f0bda2d7c680c3dd263d17b62148b1e862b34045af90e5169624cc6ed426d9c722d3c7458b73058e2d9c386824516ee01a403f807d010245146f6826d16961a4406485ed062a1f5c27a8d231c722d3c1368b4b058e2d9c040807f00fa45148c8842f16b60d2478f4315848a2ddc3f1880d10262dfc5b1831516f517b67458b730e1a292c85a426d810201fc03e9145058e2d9c7458b730e1a23dc2f68b5f066a2abc52589f304d917b602f80eb013e027404d806107d2050456b838d069211c4266426d858e017c0758e391bda020403f807d228a2d3c5b38e8b16e61c3403188f70e8609145bb8069013a026c71d8b5707422b5c1f48b5f08720cd484f90cf06b60d7410a80c304da050c35988e916d646e43eb426d956625bc5ab824516ee3a2c5b98b030142026c048807d157e03bc09b811304da11f423f847716b60d3c50284d912aa254464c89770bda39143c1868d16c6144429d85729c8b23347458b7300fe01f404087450e9219b45b784e90dd52b5e02f80eb013a026c03e8ad69c770454040807f00fa45147458b730e1a23dc1228b771606027c04e809b0122018402f8abf070234441ec834921e213640a0919916b611c433c8633071a2d8c2179115019613349c5911d07662d7a71cc2c716ce3a2c5b9870d00be09145bb809f013a026c03f807d010220544b3914501d639145af83e7053e0a7410988fb155e27cc7408b4b1c7638e2740c0c91d560d841d1842f16ae0d245ad4e45810201fc03e8967228a09145bb8815058e2d9c7458b730872327c55789f31c8a0e741f592cb1695391604f809d01360a7c14e821306c20d6c064839f16962d5c71dc38f028138e602f896701d6027404d807d07d62b5e9c48e3902810b1e72f8b831e7a2dec1638f5f26a10b1e72f8b83058e2b5c4b3806900be039430d80ad119d2b5e1228b7714f7205447a4967848a2ddc40a809f0136259a506c0e107be0dea4f5c4391dc5259e11d8e4492cb10bc47e48f58d7e0c8e1f588f0858f2d3c1638b7b048a2ddc3fa87f71706341c5b142c7941e38ec1228b77169e0b1c5bd83231e6a2dfa191ce8b16e609145bb8d0716c60c8c5a5869b008e3cf42fd8315145e431c2aa84f512ce4b1c5b543159d162dcc2fd8a6515163d04730889d16be0c5418d887b1d162dcc5818091157e21f48bc893725a10b1e5a78323169609145bb8d0716c60e7447a880d16fe2dec1638b5f07a63b0a163ce8b16e617ec34d804701222afc16348f5873a3a2c5b9824516ee341c5b18b4f06462d2c34d804701222afc73d8b7f0bf623d45af82c783b60c7c7a08a8b15222a4c4ea8a2f12de25b413e827f218e15543c58789096e12d490d82f3058e169490348f5926e23aa191cf3d048a2ddc03f807d01023c1c35f914506462dfc406870b16be327c21c83b3155e27cc47883d927222b5a385c94b11e90c8e040807f00fa3c1c8a2824516ee341c5b18e8b16e617ec1918b5f0c7f24dc83743239e822a246ac8c9e848b01fc03e808106462d2c50789eb0c7e24cc5bf82451e0e45144b28aaf0e1625945588f09155e1d0450782450c7e24ac5c3893316fe29ec3d9806100c621e44f58f3d06462d2c7458b7300d2027c04d807f07d623c43f1881f16c617ec3dd87b9113a084c27a887b052e193c9c7936292cb020403f807d06462d2c50782451e0e451431f89371e422d7a122ca0f0c7e24ac5c3893316fe29ec4f5832316963a2c5b98b6712ca0f8c4788245169e207c5b1934b16f50916507863f12562e1c7458b7316ce1c344f58f23141e259431f892b170e3a2c5b98b670e1a27ac75d8a0f0c7e24dc5af893316fe0c7c4958b8714f60c8c5a583e311e21f8c04e809b02921ecc030806310f227ac1228e8b16e601a405080811cc23de45b1887b0f7213d42b988cf0cd24c9a4b2ca0f0c7e24ac5c38e8b16e62d9c386893316fe29ec49b8b5f13d60c8c5a5807f00fa02048a29389066a0fac557870b941a2d3a31fc9eb141e0c8c5a58e8b16e601fc03e80810c7e2e1c385914512ca))) (q (q (ReplayFast.packedGroup 6 0x2e0e1e7928c96ff1a848ec4b77869248525b9c7ab21092d9e17f910296c717749cb47c78f8e4d1a569c20115a52d7e0589208969f177c4234b4b8aee175c2bd4ac3911a283e02f80150026005c521436387663a92136cf3b17c109161d98ff68123017c00a8013002e2a52040c0b1158501fe02f8d9c80fb00548024069847e1f6202fc24516ee017c5b180691026283a034cb5f010201fc03e826d228a3c7c03483b7076a2e0c71d8b4a80d3397c5c18091170e24ac7458b7316be09145bb8091170e397c5c18ecb16fe020403f807d04da451402f8b631a0e2d9c78f8e3b1696032479e806911da244c1eb8421169e0d8c6b4c31f1b222844582406980d209146b48b769a2326a452840919e3e02444248d1116ce38dc5a58a0f1c77017c5b1824516ee38e61ec91989c6f2d7c040807f00fa09b48a28e8b274a2dca5b5c6c711e12d7e72f8b8316be2dac1e98f1e9bdb113c4894b6b96be397c5c1824516ee017c5b58b629ad3084c6f64d1180be2d8c1228b7700d236a2136c24516ee017c5b1826d16be283c1ee8b6b9ff639a45b54b7b878e12441c94b5b820e4c525abc70d1cf109b678f805f16c609145bb826d0cee2d5c5c183cd16152d5e7458b730d3a395c5a54ad786820de41c9842114a711d4257426d941e0d041228b7700be2d8c7458b731e7a341c40983cd16ce23b47fd919916d62d2c0ed8a0504da29945259353048a2ddc7458b7300d20244386884926f239e2502c019046a34d2136ce8b16e601a403f807d01022b5c9cd40a18872027e1cf835a80bf397c5c1805f04da24cc04f409d89ca1854290406390224892030c34f119d017e5298e8b16e635a45af809d09ea1524034807f00fa018404080631cbe2e0c79e80a1170e017c5b385210d1a1c3400e84e509c6233c42282b9082a0d0c379914516de10e479c92ea80bf294c72f8b83014209145bb8e8b16e635a45bf85fb013a01a4030805f0102018c28b8b570c2a185c30d8b6b0b2e2814340931308de2d6a5abc24516ee027428b8a531cbe2e0c0508b8716fe2dec3f780810a9236e47458b730bf635a45af84f500d201fc03e88cf1dde34448a28b57087238dc71c8b6b0d02469271cc069119e344479e808100c61a947af86711d3202b47728767140a23bc48c90129c6f35a45af839f048a2ddc79e8069145a28d46c889db06b60d7410980bd0faa194440a86bf169e2d2c0238e9296b700747458b7300d201fc03e808100c6233430a86170c8219145b58b6f0b2e3b7c48a837d0e8e4c4c5c39145230e2d6a050cf3d1c6d027e1228b770142027c75c4ded94a61f526b4ca0f1dfa3c7a69ec615119d334602383bf04fd2c0e6ed86c8813b02741228b7700d2294c3e9409d813a3a3256bce8b16e601fc03e80810e8a1d1c5b793991e592afe277859694a7091455f8b7692cf0d2424d8392813b02745bf824516ee203450746e3868204041e58396858f04041e8906884db09149a1409d8cb21b8c3f1824516ee3a2c5b9806900fe01f403080810bf6397c5c18815258e2d3c5bd8b6712ce284c5458a53228a027413682c716be0c7c7a088a3109221ec65f87d904022102163cb7b049e0e041228b77058e2afe424809126710b1e040807f00fa45145b3824516ee01a40308cbf0fb2006410982c716960fa456b42c7808e35a4755426d8cb22d3c040807f00fa451404e8e8b16e61a342fd8b5721e20b1c02389a513ae28c42aa826d063e228c3ef827c94a7196437192c716f62d3c1228b7700fe23645ab8a5306820f3475989af046a098c98a83931d3a11d41bc84211dfa42945af49679cbe2e0c1228b7716f620544b388d914a72d3c32c8b5721e20efc13649678fc6397c5c1824516ee205432c86e3258e259c51789d513463a2c5b98b670d1a2dec5a785fb1db62d5c8788341079a3acc02390c70a0213dc4d78213046a09fc13d9315063609240778e53024526be1a08d3526ba006498a496793462d9c5bd865911b20b1e5a7808100fe01f48a28e8b16e61a345ab90f1019237fc0ed826d9dfa2d7a04ec3a12761026e358857a8123026c5b58e8301362dac0488ded07ba39a204dc2c716ce3a2c5b9824516ee026c5c18ded01220f747fd8b630d1a09b4386806914a62abc52589af119d026e0488ded04da0b1c5b38e8b16e61c343478a53155e292c6c1896719a20e741228b77013a026c1bd823b169e0f141d78b4b26be2d5a4d7c24516ee4f1431982351ca9259e7458b730d1e027c04e88e111aa2d5c1e3937f092234f45bf4091941e294c55a896d156625bc55489bf155e292c71c8e8b16e62d7c6f6835504da0b1c5b3870d11ee09145bb806900fe01f4030805f0102024411a8abf16ae0f344b38b6b0cf218cc05e837908de0fd4467939916de1d1c8fb87850dae076c0e980a7019a26bc0ab496780d2259a55fc24516ee37b41638e8b16e62d9c386826d1c72294c5578a4b156625bc55a896d012208d403488db16d6259e9e288ce8123259c5a78b5f16ce3a2c5b980691606024455f8e3b0842233c722837b07c62d2c34881db160a18cc318878b0f0a12c41898319018e167c4bc81b29c8b2d9c1228b771d162dcc02f80bd06de02bc31980e70d1a46645b14e3b96ce3a2c5b9837706fa0f8c05e8b4b0d2218ca71cce8b16e637b413682c716ce1c3447b88fb141e) (ReplayFast.packedGroup 6 0xec61d88b9107562e321d8c3c307622f7a438cd3310e250caa1bc6bb103239eaa1ac4210846368c60154339222243c39a9076a8631be428290952349078e0f184a301fa072aa17c22f0fad50b66ac8d12a8570c7c8da5429845a0ddaa13c913121e21c64389076a84b250c8275423846a1f62a10c88f0029507e0288572a83b0acc00a541b9242248c0e4876109260052a0cc931209d505e3b98928a8232334118846506f9190e12e8828889b1134232846728211136466837d089a190c6b18914889b2334071837c889711342258070a82b116422b8070a827244c48784591ac5504646480712087358c821540f8b6221e2a06c4571d29502e49692aaa8130adc10854078c2a50164688c46a807121c1c9540182e201c40e084570556105a9ffcca712293bce2828ef2a7fb104c9af53fb81aa3a223fad3fb17721fd463253fb8fce20045dd52b598c21be462b405f80be4ad2978c05f25e12a1e02f8a86a623017c988527580be49d2955c05f25554c1602f9304823b017c08e400d80be003284cc05f213133b602f8ceca0ef017c83b506b80be41aa6b1c05f1ac5414e02f90529eab017c7aa504f80be413a6eec05f1bb935be02f8d6e9ee3017c7b8503f80be40fa7a7c05f1e9d3dce02f8f729fab017c7ea4f8f80be3e3a7bdc05f1ef5005602f80148027017c009401780be005a82bc05f20ad39f602f8e7c9d2b017c74a4e2180be3882701c05f1c05362e02f8d8a9a67017c6994d3180be34c255bc05f156d384602f8e109a53017c6944cbb80be32ea028c05f00a1014e02f805299cb017c672407180be01c265ac05f1969329e02f8ca69973017c65c44438596110a9fcc41d082e070456353f78fce1ee274fc3d51d3d4fd642f8842a7e70c5c17888a0a7e3017c392872100e14fbe30a86a70ca54fb646686190c360dec116803ea7d703840cb8199247e233432853e98c2a0d246a0875d0d42041c08489290cda179485293890606107c9f3c19102e14f961ea90a0a7c70ed490253e192723e1a9efc2df06f944e602f801722713d6602f876b0eda3d629edc05f27b61dc43b78012a7bb1d1449253db80be1dc43b7801520ae297a9ecc9231df20e6a9ebc8c90b7616f432a53d580be08ec91287d70b762a1a9e9cbe9049e31729e8c31f04fa275450985eca79f1e843d285b50c1915863ae8f8712420c24252914b037619cc2b087a4a79b017c3ae8f871242127c672866d0ce64f16310810aa78725246a6530b80be4c2a9e0c2dd277f067c23753b985c20b7c1bf53b7a60e4dc29d8c05f194e21029d7c66d0cea1ac4085513d80be005c89e53a38cee1aa43568c29173e20141e188e0a73708ec69a53998bc24e5e30e86f51a2a1bac9c9c19321e14e469c7866f0c2a1884073538f8152042a9c4c49d082e0c0c4944fd783923f5a9bfc5310bde155269fc6ab1a7d4de602f872b0e5e01c29b9c7210de54dbe422883f06060ae29b3c05f002a004c00b8a1aa6c720fc9b188429edb017c4418f6d1086248c9b1c7b126bf0c0415c535380be1c9c39490771ea94d4602f9275121d4d1e0ce8378a68b017c28e911f0fa61f5c80685bd05be01c29a1c5dd09d2165a9a0c05f0b1a01c438f815f0ddd4cf6083839aa673006c08650f1837e43c2996c41310894c9e0ca81eca63b0c241808840a62707240e086ee939714f433649c39396270a970c4a30942451295bc6db0daa06b495b52d191122482965c10501054a760e280baa52317548a4528d8cf63cea942c60d0f3949fe27a85c8a4ef2f5492cc8d7179948564248e2aa413141434690951d5147663fd85c8a3af1aac33651cb85ba105a8dccd5926e146b646b8bd4a34b19e43a38782a2f3300c8a9c8d917b9454660082231755405680a8ba8a29b0e7c1d98ba8a2970714252512b8dea1bac0c9816ea20f01ac3a15105980a212c600510381920c52878c0b102dd3c7e02f89251e3e2482872cbc717862e2c5e290d9875211dc8a350b38ff614143468ef2a15b2f5c5e58bd51c662f22852c05f002641aa84fcc391db72f5476d8c5ca10b3f3461a8703189d42065178550a0b7179441f5047a07a1bd437581930b6a1d0a81ec5d50b56183a81cc46d0dea1bac0c985b90e8540de07f866ea0271a4493b500984be0e4a802c0c9076a4962801c1f103e6065402781469fff066c2394f6587ae107c10382629e7b071c77c4f35a0be36548e34f3389424942796c76f1ae13c8e02f8015002e004c5424f218aee15e42d985269e3f07146724f17842635ea783cc45181e31245d9843910960ecc55d4efd809e0a7a77cc30700f93bbe084866e9dd32f7c9d28b8c9dcb4e945cb407d80be01f2771c05f0ee2415c00a80132486010401f839a9dbf3f3447d4edb973e4e9460b48b3877222ca75cc6291d713ace1e08eb29d9718549b74d998d3a3662763c34d20111cf602f818f00e11ce639c806d0e793b0e04c91ac9d771fec9e148b3900622ca079c02701e507ae01381ea9d731a448a84eb38d3a40e274ec0392159077604a81dc9d27139c8014e8d9196404a745c61920b53a0e57890b29b330f0c6cc4e8187664a42734c6812255397e1d9909e9caf1ff48e54e558c2a40da729c3b922a53916340914c95831fac5604e3b8bce40f271bc80b208d36764648f649a0f1fac8a541b3813206ca5c3c7b12625)) (q (ReplayFast.packedGroup 6 0x96477c4d7d91a231b40c681f91f160d9460b83c7238631c45cf8c5d0d3a5014083842108ba05bca168bbb100e238454c8d5911fe344c37b8d7d18a550b67c59405020e50b28e1c45f279624c456584d086cb23446018f8b031a2e7c0fc8c5d0d3a2ce45789405020e03bc46f84a703b60d9423d8479264e31b4a3c8c530ece3e7c492887b129e46eca3b8a1314ca2a2c25b8421084a109c826878b11421bdc8e1547991a207e462e818d173e1a740ed9405020e3e2c601836508f611e49938c6d16722bc407791bb14262994a3b84b7084a109c82687890f161d2437d8e82a8ef23446368f8b280a041c18f9475977650b6a39906b27371dbc12c51bb98da0d046c191bb11c20f244038bbaa64f076c468869d138a3e7c62992f3980624a44918745125a31c421490f79a261bf489b436591a2300c7c581f918ba06345cf9405020e0d9485294731776360463689c51f3e314c71b8c7b18e10d967c588d103f231740c68b9f280a041c07783410ede43dc6368d8117760f241b24d89929e24926c0c69d100e3604a15436598da076c34e91bb142612c4a15842117760de41bb823b017a31940908d8906c946ee63689a31b06048447080bd18fe201c1bd823b177543de4e289289f1723440fc8c5d031a2e7ca02810701de0d0423a849b094212441c58391180641ac60b876f07863e2c66b8c710852451c71b8a1118a635644e0861d1ad60ffc37b90f69f17317460b81db07861a746368f8b06f20ddc05e81211346269c5098aa1285623845dd823b18fd3e2e6368c170786108457584b11426268c6c1812511c201143f18807053a2eea71bc429228e50b450841f9a80a041c3ae81f9127227144904dafa64e1e943d186a1033a039a4e2c88b111241aa2e2c5530b8a155a0fcc18d11a22e7ca02810701de0d0446f8c6d03f219dc35486a1185230e440289c5287e31c471b8bbb10520f14a358f0b017a2a646c68d591b5e084c7c592f318c93e2e1be84211f6e23f26d7c805078a3c2c54f89d7008e0d046d7827f048e0c7c1c983c7182d38de4689405031a041c0fc86770d521a844e2875d28e6096483549c580a630a46368b9f01de0d0446f8475094212441c58391182e27145dd8ad7273620824e2c80507863c2c551896d153e275c023831f28d609fc25780bd042610841bf41f9a80a1d740c681070682237c0fc8e370a7a180c3368e990c3e021c4e2838b1a6a2814116882300a215e271bd4050eba429471ac4a125f9273685284a11df224a20fcc8d118da06345cf940501de234c46f8c2900a61a7c40281f918ca20844e690a5094250fca398c711776212c1e2946b1e1602f454c8d8d1ab238d447d8c390dee501c32849cd91a231b43ae8107068238dc4e68bbb07920e4c12e803f0c3e3e2a71bc08d11a231b4248838b07222b5c4e68bba95af0a7414d82d7067507e60c6805311a230a463694050eba041c1a081f9011a27345dd83c904760ddc9ae8e990a7e021c12e8393052e124457549cd900a06344688b9f0d3e03bc1e289c509220e2c1c88c17063e51ac78580bd154625b456b49c58eba0966446892883f31ecc4688c6d185220140c68b9f0d3e50143ae80ef06820d5446a90a505ca1284a1f8c7128e62eec1e2804728d63c2c05e8a99153e2a846ac89d7134e04940e693cf127a305c18f8e3704fa096410981f9139a0df44e28421237608aaa39c34107924022a38d08511fd51be69a80e700d60902a36cd591f6551ae1e2804711c236240914daf878a011c6d788e0a8d30b5c19c540591a65012a33c7031ad51ae635c93790ca1519611a837a9d2f253c490479b847a2a1c3ec43c1a0ae187c33a418d831a0f2c1a088d111a6311c85086e3020211d425084910946283c3b790b118721e6c30f804104ba07fc5dd837b06ee02f406e84210782015409e8de28783234460b83c111a6311c30e8c530ede3a5c3568673029214f40e68c290d26202c2588d819b02238274bc8d1182e0f044698c4718ba07c434786f9029218cc3588d1d18522a6474b479b91a2234c62383cb0682428425184a1141e1dbc8588c390922305c08086e3031a519485786750cee1ac4356853f16c630a462e804104ba07fc5dd80550782202c4708a991a3a1e6c05e80dd0c6605bc37b86f90dda314a3cdc37f0282065c0f8418d87960d0446888d3003203e40698d47072e0e54251807f188e4c54310876f017619d42f2818d05060dea0c6c147028206340f8879b1241519646888d307960d0424d90a1188d4d0624d892885db1d649a0425783f20bb415f8256a8c708241018298a8c30be419c4f9b8b7a250ca3084d3099e06641f4807105aa106c20b8f9b036e0d4438e8170a8c316f416d807119520bdc42f8338a8bf0f9c26784d1065e0664038545d908620fc10782b8a8b70f446ba54599ed6248c44490a4a8ab2434a2a545781ba0de2a2ac37901ba34c2a29c7030db5514645d88b105c5116e22e845b00e1513e7af92c7033616ec03849c393861bbaa26c6171c46270e37581650b1a01c212bc257138608a2a25c8c9108e2c1c5b34e518c46189452146838d1e1a0ca038c389bb7376c7288dcea89312bc6ca835aa88f252c6a6544587b20f5c02854438d4a3a62a20c4571f5950fe4978f86a87b207c35d83d711e150ee46888d517d950e61e48341150d) (ReplayFast.packedGroup 6 0x3582376c8d1133230a434988d3188e4abc3ae947714860d2c12e8d4507360e5c60b8475093612841ea8c03002a2e7c21186ed01920d7433a89ef13ee23244ff8d2d07fa18d41508505042251e61178c64a8ef234c4688c470eba38d4a3a52af91a62344623862911be31749578a430c3e51d4250825f17060e6460b83d5173e1b3c33787450ece404c37c8c52a8eb005c29f83c0a55f0d2c12e8d4507360e5c60b847509360f546019183173d266646988d1188e50444cc8a43069609746a28d6107360e5c60b849b09420f546018015173e108c3b7853d0d2e03241ae86731a2a27dc3548c531a5a418462e499991a62344623862128e251d43b8866f0d52317425188d311a2311c3b881a3069a028c13588d527ca3b1c5cf83cf0d2e305c0ed93a518e24cac63689990dee1be43b48c529333032485a8a511a3a26a45318121255e03d44cc8970a8eb004c29e91bca8e30d34250825f2679504646988d1188e187c29d86710cea0f0468a86b10d521d145c18c53173e317460b94058df2404a9f0c4a302060e6a9ddc4a301fa0e629d1c0c9250d470e0648bf5241e30728dec2730ede004a8c5c6970d262e4a6b0c4a31ac1453e21c84b0992f0d7464b83fe93e313d44f851138212123c1cd4fc792de1e227c5c2fb1185356e2f381c906120052223c1d5222509ce08386210ce908ae247807f06820f1c24690a5072d07e646288bd05b60cda0c6c8d103f250140848d47182e0d040fc84a3280a04241ca83c9073a0e6c1238d470ee202240c6835511a2237c139844718e22494494894f10f635045cf8af116f22eec1318c6d1872201c18f81f70d2e238454c8a9f1ab23c244eb938d2316227c13b8851109608ac4e3897a888f0d042518109072a0f241ce839b0ee250fc5cf844718b909ce0fc84a3280a0d040848395079223445dd81f909465014084877111a24f8413986770cde1a0c62e427391a2356c1398c5c9ab707e425194050ee24cac1a08109072a0f241ce839b011223449a08925115222ac1318c7104163ee40ff820708421f5420f8d3d0fea05ac6ad947084e706344688b9f11a207e425194051f1609cc6294f8b91063e7a139c1f9094650143b8932b068204241ca839d11a231c446888d511a609ca787c1db078a201c18f8d811b32238423c8f8a88bb16549b741f991a2234c0fc8c46857b10a454c8aa31ab227044b68d6b26e2453c1fe84af0962060c2d482e7039e26120fccfc708ba128424d81f91a8e063415e43c3863e3e0a15ecd410eba11d44688b9f15e22ce45bc8c171806283c61c83c30d2e1bb468a86730cea46ec62986a90c4207dc61482bd18e224bc94d85db1b5e504471087a31226065c0f642bd8d2e0f0c214870325d62abc5548ab5149627fc4b6938b25d218c41fe84af018e030427b82bd19551bb64688d4118721d7423a8ce50a7a175c2ee8c29253631c421486ed0c3a2484629893925d631b455788051e1d1bb6468875d253631c46a08c390cde1d7446884290dda284454c84af11c24e8c18687e318da24e446246ed885235644e08d6b25d60ffc37b8c53029a1bb27e3c45d0942126c23a81f91a8e063446888d3173e311c60b8c5d1806283c1e1876f237a31c48a38e371422314c6ac861d1a2a35ac2ee8fc6a37b1dbc6a38c1718ba2e7c1e181db0d3a0d0446f8cd718da36045dd83c91a5e09748dd853d0a7e30a452188050c4223843378aa30d9e25b406d93bb096146ee1e086750c42290a6bec01700260054552445d868207e41cd845d11a2234c623875d28ed11761a081f9072a0f241ce839b048e351c0c688d111a611743a28b9f188e305c5dd8c5d0ede1d9c03e8ef918a60b9417f81db0d3a234446a88d3124646ec63882731afa105a8ddc1db0d3a2ce4578892d263231b46018d81100e0c7c23d88e11b323e2e54f8aa115461bfc4eb896f12da09dc3c48e49209911761a081f9072a0f241ce839b1a8e063446888df173e305c62e844708b909ce37e869d03b62de459c8c03085238dc689847b08f22abc5598ab51346360c4b7896d11c21e1425b874904e6261c0928127133a357e05280f488bb2494494894f11123be2223c69d03b62eec59c8af1265624a4636887b060e3604403831f04c623841038a9f15464c64784896d1806227c91184b708f611e41628365884e41320fcc18d06aa234446f80ef280a041c5cf8af116f207e462e869d1f160d941fa845d182e0f0c0ed8d5f07922eec8de8925268221ec4e28c6d129e201c18f88f711c246ec5508a1314ca2a2c4d384b7113e04840c293a9058a111a8dec7450cc6199c3b38c531afa3b840a68171031e064c8de86f90ca230e28dec78522f61b5a6bec42108aa43dc6384d5f820e0d041c98d5f0ede1d9c85282ff083e4f9c5bb4d5f86820e4ca16934088bb041c1a083c708920e4c20b8fb905fe00fc835905704b10d964688f8b031a2e7ca02810706ca0f14a3a43659f1607e4a028107031a0d044688365182e0f1c1c98d5f12762714493876f214a0be426784d508ba07ba6afc8d1031a07e47c58365182e0f1c8e18c7106820e4c5cf8c5d0d3a50146368d7d237a238463f88071abe2eea8decc0316f22bc40838a99154235644f2896f237a3894a3b87450ede1d9c8528c5304c21bf47d986d5007e1e0c42885c309b21612a3bc929285b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce4578826b0cda19bc67280ef020e0e2c1c88a4303ee0edc62e828318e20af447087e30ffe51e414d43b78d3e108c1de81db1fe6284c5088a17134627cc6c18d59138225bc726835b11c20ff415fc2bf076d118e35189ca876f23445bc8af1100a1ffc636822919ae2724638897f2752327a1c3c8d1024630e44698c47031a2f541c3846308ea126c25084911806415c1e08c17084642c474c838b07220edc5cf86770d421a8c62e80531fe6284c4f98d8306b6238410987e30535118e46988d1188e048c61c87b51136305c1e79283138a31c44988a6913c21dc482b8463065207bc26a49c591a2234c623889b182e4a0c62e83cf031a2f540918c390f6a2e7c1de801b280e27143b3905718a6097c5c183290dfa259c3318c03115e40a4287821300a60a5a4e2c8d111a6311c0c68bd5024630e444d8c1713da4a0c62e87b5173e0ef41c3801b280e19d44948e99021227143518c6d185220147858a991ab223fc47e86fd1096314c58b8c6493db0f3c3da842113c231c42178c0312ce35d412f810920ae096400b49e1a50624c4534891309a21dc4565489b831a23445ea88d3188e048c61c87b5173e0ef41c3940716f22bc44f0943f18ba1a740ed889b0cea24a474c932b01de21ec3518c6d185220142fd8f0b15322a7c5508d911e12269c4b788a3113a39343c5831d10924ea437b8977122a108464b489b91a2048c61c83870036234ca038c47031a2f543b8876720ae097c44d943522ae05dc0b88cb70e6e139c32a489b91a22e7c0ed869d077a234c623889b14ca29b44d189f31b0625b41ad88e1096e084c3f1830d05320114029812501de335244dc8d111a6311c3b38c5320ae1d140ed869d077a501c135915d0f0a1e2437b86ff0bd6226c4f68d9106ba0d6c05e822518fe19524f6ca11153212dc470831d0fc631b44968f6691370ef44688b7915e225dc4bf89ed192e364450884b705d2226c7434c97877a1364469940711a22ce4578835d240a0d6c05e89510caa087463fc51718c9278625388d111a6311c0918c390f6a2e7c1c3801b280e06345ea88df18e210e439787450eba1d9c62e8c530d3a076c87b472f8cea24a44928e9902121a844e2894e8cc3097c1cd438791a2234c6238123187214fc1c784ed280e0e1c467438f8942128c00b438791a20d2460188d3188e14ec61484e10a7e006c0918c39280e06345ea87b5173e0ef445786650cc224a41c38655017a455c07281950396283c5c1888b182e31b4211880506ba27847854387803613843da88af0cc224944948bd5173e0ef429d80530692300c61486f7070e1cbc62e838f18fe31b2457c653201a0392397c6a10e5e459a1c7c8ab115e24b464b8298870f1ed45cf83bd0692300c1c7825f070e350482b8c5d1252249463f8c6d115622bc496829f192f31c4109902898ff1a7c1de88050bf63c2c54c8aa11ab225bc77a878b18e2076c4988c168f6b040485883d50f23415c2a6c25f07310a2e3c8878d0c9d0a0e3b0929a824706344688bd502460ef41db839d0c52063446888d3188e305c5cf84910202516c76393e507322e0c74d834b1eb64a0ca0894750782138482b8c5d185207847088a69039624ec6388fbd18da3aec0a08c6505060a343eb412391a2234c623828b01de04040848b9f0d2e31fc3768c71024631749d28c1709220f3c64b412391a2234c623828b02022e7c34b80ef021231fc3768c710192041c9418c1708720d7494389f71b22212469689a7153218cc31a92e90246238437b84f50f6a314c3f1854d18ca18743758c290fb61aa4117866d09d200fa64bc0c90d2e1c3431990bd14a2347410989a91532048c47080450fc624a4a16829a98ff03243ae876f0ece31745078c5304be1be431990bd14a2084c4d490050246305c02283cf13330ca414b46ed91a2234c6238101173e032434b810901de29a460b86ed1806108c1ae89f71a5a269c319900502421bdc62e81cd287e4a6c49784a10f46176c85246ed91a229a460b80c90d2e234c623849b287e4cac62e90051342269c68e8d91154242d41ae88e10dee10847e78c7e8517234c4688c47133230a4349828b00360d3431094711de61504376876f0bca31c49a08a6919ae300c4948c1718da11d4211880511c22a646c889c1192d3bce139877123791bb646888d3188e2664614869305161bb462e870d0c420d3400d862911be15042e0876f0bca19bc9a086cf18064f942178ef508ea12445578aa9156a305c52589f313fe25b49c590d125c60ff486984af05ce3a0a376c62100361d74139866f0a822d8c35685e5173e4a6c9a08c7118064a8c62986eb0f2e2482145c8d1133230a434988d3188e18a446f86ed0112128c3b88d45148646ec30f852b09da2d8c270866f28ee3bcc1ca93e505020f3c1458b9f0d9e305c064943f18e210e4943835d109236443ed8a9918ca1ffc4704ef391a62344623877109461a4c1a48929124a300c43d92af18ba51ec638932b14d231b460b88050bf6108c4708a99153e36447848a3106b62274779821310921f64632547b8d26234438690291dea084c5578a4b1b0618c447085050fc61f5c63252afa87e1ab43cb8c71255e2e7aa3bc7710cde02246a291bb16c6128c3148d6107320d241ea892518062e7c367892f0f2e31c4957c9bd2546314a6a2c34b04ba) (ReplayFast.packedGroup 6 0x4a0c60b84391c5e2abc4f98b2718ca17045cf91911872501c6a086a1020e22bc28e8c2910163c2a2e0c1010d5a19cc7c38921094633921e8c9f3232230e215ec20f031a23445ea812317760eec4698c47077a0af43a58749076e0f4460b84910b822a6447088070e5e31b22e0c8d1041e0af43a58749076e0f4460b849111a6311c091818d17aa2eec1de85c1058e2e7c68e8d59246a3bd47d98c391806501c1a48df5127631b44258dc518c917061dd88d105ca37dc636880711c22a646ac8fd31f6610fc4288e8287a3234410788d3188e0ef40c68bd502462eec1dd8b7916722bc421c8e2f155e2ad452589f31b0625b472f835b11c2085413884b7160a07645cf90b107a230e4172916a876f234410788d3188e0ef40c68bd502462eec1dd8b3915e231c45348c17076e0b94250932b125231b443d8807063e238454c8a9f15463644784896d1cbe488c826877b086e12da1dbc8d1041e31c45348c1711a6311c1de818d17aa048c5dd83bb0d0631b440388e1154625b41db89292682160623a908d18050ede1dd88d118da201c4708a991b22397c551896d153e275c784831f16f22ce4578887b2446227c2fc877b096e12d421b904d12fe0bcc54082770446216a15ec8d111a6311c10783bd031a2f540918bbb07760edc2c08b9f0b8223844038c6d0d0631c415e8a630f0a076c60b84910e5f24ec4924683a656335c2518a0e8b832a6455082bd12de31c43c28a6903b6305a2c0c3b711a2234c623820f077a06345ea812317760eec5bc8b3915e242c461c83d111c22a645508d1d1b22279415e896f0c66445431886d70daa31c43c2878302fa167c0a681a509ba29a460b94351cbe44742bfc9771356055a1e8c10117761f8c403880b0fea31b461486b10ce642bc29d853d119223343108a43141e358425181ff1252249445487d4877b19dc34e868322b50ede1078e34857f27cc4d9420f831a23445ea812317760eec4698c470e8a1d743b8876f0ece31745078c5305ca12841078c710dfa0af45088a6315320afc5cf8101076e305c21c8e2f155e2aa44f989bf1cbe0d741ad86d70daa029c0be8215029a0ef460183490e5e107a1decb7916722bc486983bd0b0615fc88e43bd96f22ce457889871d0616044ac43b782021bf41728b7916722bc45ea945b07a2300c8508ec722b210bc77a90291eb62abc554821509b227cc4df835d0dae1b548b280a702a644744ac857f130d0afe34e87850f0623840ed85eb0fc6201c60b8c6d111624ec19688c4857b35644f288ff1dea1b5c2108c03029a368a107c8d111a6311c3b78771141e083c4988f32850704041e88398841f048c4688bbb11a6311c3b78771141e12841c38c6d100e1d9c629875d18ba06345ea83bb182e083c5cf810111360a0c37b86f91872501c3538d4b057a193c2a084f50a3a0ef463289f5044633143de428391a206345ea88d3188e1dbc3b88a0f0942305c1078b9f0202226c0918bbb070e31b418f875d18ba201c172876718a61d141dd8b7916722bc414182bf1872352c2a083b70b82284454484af096e0ef40d3878113de488c4df86d50b9e220244dc4210846300c1a484170e5f0bfc1cd45c18ece314c3a28d9113ca1b5c0a69435077b0d7459380bd18ca14749f743b7900e0eec4708a99154236444f2896f1cbe1b5c3c2878302f6069482642bf8776234434782bf11c10e1e4458c7a850723444698c470eba317460b876f0ee2283c172876718a61d140c68bd502462eec1dd801d057a30e434782bf11c21f8c40587f51852144414142bf95322a8468e8d9113ca25bc3188e5f219e1b5c36a87850f06166c0d285c31d050af600d88d311a2311c1078b9f02021d7462e8c170ece06345ea812317760eec3538d4b1d1614ec05e80df1852412434c880b286a47bc470420f91a2234c623875d18ba305c3b78771141e12843a28123177606345ea88df022a0fcc76391591486083c75990131b32319461c87e30a2e0a0e3d590a6841f23444698c470ede1dc450784a11d8e4564521875d18ba076c34e876718a61d140c68bd502462eec1dd8b3915e21bdc37c8c39280e083c1a48c0305060e64123830725e631b46c0847b1e1d0a0e5dd80ef0cc6193c32885170a1e02f43fa946b1851083e1ca88cf0cc6139c3274123831a2344469812317aa311c61c9407070e0a0c3a2875d0ee21dbc3b38c5d141e128412f947114860d2c9f28e1907260e6c5cf8c17073a03bc331869d03b6233c66c820f25de300c21182bd0dee194405e835d1b3e048215ec8d111a6311c46f8d99264e3202141c8d311a2048c61c9407188e0a0c15e8c290d46118c337810925fa283a15ec38711a623446238549057a022c04481091a8a15048dd42bd91a623446238123187242c42a4805305060e1ca0388df057a1504507827304be290c1a58e19057e4cac4678cd91252081441082fd05310afe46888d3188e048c61c940704e60a0c46f872e857b0964141c18d11a22f544698c47024630e48588b9f077a501c13584750936128424884a31806283c60b842308c630a434f82830d4231740ed8ff31426284450b89f31b0635644e0896f06b6390c47083fd03f60afa141c8d111a6311c0918c3921622e7ca0384a30942283c2318c290d3e014c2e08491182e126c6018475031a2f541de838716f2)) (q (ReplayFast.packedGroup 6 0x33b41bb53698cea19b43598b5ea64f16b42718520a627048c63b50e9a1d22f92979c3ff180d4bbe1a0935d072d4bb621183fea5c7023425252af86820dea8a8d15117894a2e35091e0a447185c37890490ca147be4a58d08a3c319bc74c90a5020e14fc02151c7816204328dec013003d46ee3468c42991700fc98a4c8399062fc41cf8c1a9907320c64551b38ed61bac8c8c6230c4a021a78cc01700263c642935049815641228b5c6230c4a02128b3c06d00de11ba8adc55d09c21492816cc1508722f4a6d7cdaf205a45748ad8014a2bb07240e08e22a2b71ec498e511d863e3052816cdaf21a240b2158c34f060a0ac410850d1893a127c00a502d803a006486888c90f86149c236806d205a1baa868cdaf21a215742b5911d10264c7400a81c9263a00540e286731de544766d7846d21ce0054184883ea1ef25b4a1550d1803a149429087ad0f9e01b42d690d121cf07240e086f0a1a3006400a807f02de0c0437988cd0421432e25184a1002936be6d786170f62164c41f8d5b0dd541ee1188070a093063c0b74c85990a30b4625868118c136be2c98dae9fa72eec6018c17211a2f527b3c147029206540754f0f98ba300c60b8bd51fe62e7a779c1231d173a2c6254ed9a7a62eda74bc4911d2d3ace30e866c9d3715ac2ae866c9b5f36bc045801d00321dac743816f00da14842ae8569111a17a2745c12311ae31ba6cfcd9f186d3a1e3b586f09c9b0f84a144e1187c20dda6fbcc711b8f23645f94daf8b262e1a6cfc70d18b536666cc8d9f172a1a1461a4d9f8cf219fc5cd4d99988630c43488b969b0750ac6c0c96d14ed35168908c9797ca235c5f64c7f8b5a2e1a63dcc9f11f630345bfc70d18252c5e0918bf111b6312a55bc45900e12a8e09191389543212447d4a998b7a20fa541c1c5037e107a540cc710e06314a4fec06d00de11c24f6c14b1ff2015213dc223076609ea4f0c80f1b51120e3119368890312042418c98939708ec1ed837e9393251c8f08ab683a307443c281b1024927162328873122126ce1a192ec91c31c8c86f48c5918622f417b82cf10220cda454c8cf068a0d1c021489b91960dea42dc22f19d1202e7848a31113a37842a848078d4e1cbc07086510b723a5483b87f5846e0dfa3bfc1d903b627f23b4c6a7265d1cbe07093ee8ddb054483d4683832205ca091c123287517063b885c08c5b24b443845c18ede01f21dbc05d1506216a15ec4a30ec624a2107cba518ea40ac631418380820e6a091c20f057a23444698c47076e31c4091818318d90f462178965031b26e41ff41838dee220c49489210942128c49c8a0f18ba1bf4629861d1949048e46883b718e20af437b820f031a2f540918bbb0776234c62383d10306305c9418c5d0dfa314c30e86eb1f3e178430e88370b2a223c5078769119e0ef61a58082830723440c68bd502462eec1dd83b718e20f4444882bd041e2de457888d3188e237c2538439063e0ef45098aaf095e12dc64f843f034e060c2d4825912f224a449289bb111e253c50787750212077c834811507e50ef60c688d117aa0edc638843902462eec40382bd0dee083c1dd88d3188e27cc6c1835d11c202f431683bd1872491462e43d188ea126c25084910946300c60b8a0f085e42347fb8a1118ca35644e08c9f07fa2124150888d1b8d0ede15e820f031a23445ea812317760eec4698c4714d2305c1db8c6d100e0f4423a849b1806108c8468a1313e6360c1ae88e1017a18b41de8c3916fe31721e8c8d1041e29a460b812317760edc636831f100e0af437b818d17aa0eec4698c47287e24a462e887b077a238454f8aa31e1225b4911889f0efe212486584b6857b083c46885c118e20af463683b7a656128434142bd8dda234410785c118e229a460b83d118ba234c62383bd057a314c30e818d17aa048c5dd83bb100e0c7c4708aa1154625bc4b68b05095e12dc5cf81a7215e0edc3588ed918511bb6468820f0b8231c45348c1711a6311c15e8c530c3a06345ea812317760eec21094350846300c1a49341271205ac50785e50bc219d437586ed0e4630e22e0c8d1041e0f4462e88d3188e0ef415e8c53031a2f540918bbb0776170460b84911bea24ec636880711c22a646ac8ef511fe300c210834908324e2412c816b141d1706468820f07a231744698c47077a0af4629861d031a2f540918bbb077610e47178aaf156a27cc6c1896d06b62384405827118522c148d98b9e87a3234415e8c53041e06345ea812317760eec4698c4721ce4a0c5cf8c1707a231c421c8e2f155e27cc1ae9191017a48f461c43d18c3a50fc38e929b2626128437585e1141d0af646882bd18ba083c0c68bd502462eec1dd88d3188e1cbc638943f125e29a494d84750936128425185c1182e33946018683141e2e7c8de842318da176c8e38daf14262dfc1e8472f91a20af462e88d3188e06345ea872f153235647179283182d1cbe46882bd18ba083c0c68bd502462eec1dd88d3188e1cbc636880711c219dc3fa8b9f02021704945893d182e10e4717831f155e2ad44ea89f312da0d7425784b7017a11d40e6839b0286091c022827c8feb2f545dd83bb11c219dc46f81150d2e3c2c61c8c291a823a6429d853d0212041c5218a0f139a0d2c250839325060fca397c20f031a23445ea812317760eec4698c471272) (ReplayFast.packedGroup 6 0x540e3b386eb1d364c9aa80cc1908ee2fbaa7dd4fb17c5447688e8bb8a9ff1ec4a7ec0a9007d53ee23b8c0ca9f31c3462e54f7907e0c0c422505d911e41729fbc01327ed53d6a6f8084a7ef3c8c5078015143e007c42593f6a9e7301477a8bd6a9e3223c1548840a9df05a404151c798d231dc2e48c72877b0d341de506ba38e41aaa76c7b929d732544b251c784be0e4c1cd83d5238d53a611b8376a9cf25945e854e585a60df2a68d4d129c7187477954e1885e1002a6fc7b1283a2102a6ec7b1055a2112a6cc15f02d2536403854db8ce2233c08387b1007d530e37594c30de5536686a8082a9af41241be54d1a9a253562b5855d29a73acc77954d1a97e533e3b38ef2a99b3134a65c8d718e153262008403291e307423b8bf2a98f23341cd8393079647faa62c395072600fc13090a4a987070c8244687972e1a1c5c9506b802641ac03e839aa59f31845d1869118792cde0a58b37259e051aa60c6f10f3e06dc91154bfa362148c2dc86eaa97b088c5ed5487865a230a927c01302dd43966048c63183a2f6c7f98ba4880b43945e841118222521c2024d839d52302a373c7450de9101692781110dce16e4a5d8d830f861f3c40a91950c2e10149f84d838dce16e492794bb022213d43f191e50a4e148c38c87250c9a1c8c9f8856f0ad2207c23a849d0916127ca5881f11fd6004c90990a51e46024489e801f143e2bdc42587b91b0647f2a57c617288652bc3384405893a122c20254bb901a2064291524f8222521c92754b98dea064c3a1548789ce138c3118845263a324c20986f50392521aa59c2af108952be3b290a4a93f1f0c467524f8dce527c9f887230e323c9408885b9093a122c24f94b30a3a52bc4088613129e52dc2a18feb249d52de3b38eb319ca2482a57d49f29661f3c3e181110916127437393f10c2e1014373949f022252cc3e194af27e152d662688db17e552ce37381111e4a16e48f294b2a49f52c4009924f1af952ce24d8eb3162d52c63b5888d1fc5101619e8405119d52be15794a991062102759c7671d6551ae1a1946aa94b0714852549f8dce0444a4c945a880b103c20282e2a9331d9ca4c4f258c8e3c92a4dc03d052d044608887c3263a1f3c37385b90dee5294a4d8f19293e203440a91950c2e1c94323872327e2233ca5494ad295e12547f594a0a95f11d4235833d05c60a848878f771bee524ea479492a95b527425294ab926e364aa54c47509461244794947706960d348bf93671e46523c52b801f143a4234a53d30711fd529636e891f107d528e6038ef517b152861a98f2b1aca004a78cc6231e31527ea4d8ef2a93b233c81383470105526e08887c3263a1b9c30e88cf1e32526432393f10cde07140598feb007d3c6600d85951e3152667078f250aba3acaa4bc71f00e152561a283471ed152360ce819f06f9522e1e492ae9397116c4e554898612248233ec6970cfa2e5aa40c3cb255d0446373811103921b74a0394811926521e2f38016a9031b9c08886dd280e0724a4393f11fd652042dc84f50fc6148ca45872303921bdc3b59488a917206477954878b7238249ab801d1c76005a7f5c2ad002a1ec47f55485838a0704041834d017504463738daf290e143c9f887230c9a15a42b7856b290216e48f286f709ea1f8ca428111092a124ca45888d002a5222088d3f10e46185ca468b17103e0444184891b094a452c47781bb0382050c1f686f5204e20dc805808282234fc439187250e32185c37b847521aa24844728111038a070404180bb166e232c42082a11bee443c8bc842f29273bd44dc83fc822307c4252814b263a501c042811111961b9405d5491a04e020aa47c42f08522f1aa46c6f70fc6128c250948b111a432ca44548b9fc64354a44cf230026007c2e48a1ea90f11b4704801b0c463c62a42d4811106338c7795483980235ac60a4daf8b7214a48d885230c2e1c9437a801b1b5d520637385b923ca52040e486dd0eca501c00b90a50a4e335429154818c3a1b9c2dc91e5290215ac33654818c3a16e429486470cd951fe22d83789f170c247c5547d91b231c2a3bc34b069a021a78ccf190de950d64a18d08a65b250c8604f19832636be0e0816e8dcf4cb43e18f191b5e247ca1a88410dce103c6e24daf9e32126c6d78483198e00fc0218d151a8951ae985837ca65b4cb48ae8f1928d651dc24d876b28f7490ca3cc8d9141d51de24e8f18a8d74cb430b86eb236236bc78c8cc70906010c01f856b0ce6516e24d8d44a65b3c64236932d123e50d641f88431192104c379532d8dd61bc4464932c9e3350d48ae8f190f864c746d7851728b638ec00987672851516e30b931d1fda00fc02186eb0b263454a14d429154950d678c87c3263a36bca1a81c91c76005ca088813039250ee0098aa2a86b3c643e1931d1b5e120ca088813286a4b7c7f6c6251fda004aa1ac1c1010618943775411a64e504429050e7a69e4dba78cd0e71b5e3c648ae8617194a005c00990a500863454a16cd7d2853235c50751af8c2e1bac37791b1209215ac32850e79b5e3c6430b8309280e324c8d780850ad6157432880a919aa12846a24f1988da439ca038f1923221bac71d85e726ae01bc9b14f1988da3c6400b86f30a4e2324a08c06f26dd501e184905d26c54f4e00985df269b18949a64ecd868e3b32676c341078e))) (q (q (ReplayFast.packedGroup 6 0x2d1c50e4a73924a1dac3b689230c2e194453994c3107720dc46746e78c2e46c429194bf00da16e49b9876d0ed6530c9278651111e238c491424589a604444e5813929761b9c27a87e3103e091468c8c08848b272c40f81110272134ca5d86e708d6185c27a82450dee4fc441d8dd1180245446018c05220a2f145fa8d7b192a0cd26e8c46b2a6a2abc4f994211ba2319c5de8c1920be2f5aa10cc651776305c82f8bd49ba31f8ca10905d29ba0cf4131824305c637448bf834d143e287482f8a569ba3233c1c9883911ca248a41dc6dd107624a412188370406233a122c81f0ad652ec373861709ea194405e94c3048a30045d59151180630145e28bf51af610e41d98dd0848b53446368c651776305c1228bd4a9a353446338bbd18322f5c8fac22323ea417aa68c7e329a2443c89d884b29d9551e64a87b8a9a35344056834b143e3d6c50e8a57073a3fdaa68c8cf106e1ec449194fd11ca4c52a5dc617103252ec49991d1236201b49b989230eda1dac445924e8dcf185c37391b10a46209403685b922ce0f84a6894c306f154de46b8c4c8dcf15742b58eb3103e185c373864d1e4a3512a10c5c9227723645f54f2586820f3495788cf040a2cca373c5690aba15ac30b86512962409c06d94fd010a020c5218d6d11b2490a269c9cb0272185c08887c30f9e147c46784d3126e2494491876d0ed61b9c89d8d0914e64fc436e94f729ba004c1a94a738c2e1944056942106a51b9e6c983dd08b6192c1bf44d3939604e430b87c3119e204c40a880d0f9e044494b84d308d629cc37b8f250e4a4fc4a99883b0dce540e60189fd91ae2fea373c6e72a6e37da373d533282227f4a9986e729ba0d4c05b86f50eda1daca7880128dcf0e041a5834d077a2c6c52b8aa51e5617ec34086e7230920ee36e8929111e20ec19e82e294e7272c09c86170f86203440a88cf02224a5c269881309ea1f8c89d8a729e03305c23b8bec94e7185ca998651017a29cc5fb8bab18122ffc6018c05178a2fec5fa85330bf61a0421c8f0094e702b45398a85069637da539ca73282331b4950c8d7189129cea4780ad017a29cc5dd8c1714862f541d9834b06ba2fb46c88a11163d44ee47188e9124a248c3b6876b111e54b4009801506a529cea4780bd13fa4a848878a7311b22f92539d13b175e2eb429985fb0d024534539513ba276302c5ef85330bf61a041d08a72a27723641d98be106ba14cc2fd868122754a8605680bd070245fc1a58b1b143a295c55285330bf61a04780c3b314e744ec1ae49fd98ba54f41a5834d14d5134e794900b068a29ca09cc11113964a5c27a87e31e023824293852508da456c036806f0ad6206440f8eb3027224dc6c98925124627f43b692a1099e134c1f481ee82734a5ca818139282230048a88bff17f2550c5fd5411a82230dc61f85c918755046a08954718d62f046268bdb0446550aaa3d535155e292c73c8c452a8b17246245411a822317aaa1c6791e95540e94b95270272540c61b8c3f187230ecaa0cbb1181a2f2c4258e80aa0754eca08870d1a3331ac5e08c1d17b6088c68c905ea823318c62d8bb717a209146094139a2ce01b4a68806f02722324a61837d040a1cb209cc06f119e189409c824104022112780c9cb02221f0c4098f01126e24943b6876b28213c063f184f50222272c94b880d10261f0c70793270f9e465403694d1119e187440a86250272550478051bba11e2fdc6048bff18062fe4602950317f53c068478f010c625422847d08f184246ec6184f01949a292c5188aaf2a6a3c02aa0c9cb0f86204c70793270f9e465403694d1119e187408892972a0a235ca9fd4f918715416a828c4caa7b23645f4553b98ea1c3462f54f9a9f231c209cc06f00da54e48b3893707ba364c491837b1a6a04e495084d4aa730df41bb83e301cd534646686f3137a3caa94bc935252d52662a08672939704444e58f2529a2526428e95331de554de1a5834d150954d647f948f178a38bc5fa55339d663e7ca98c5e50a813c066388c4d18ea318c7808c2eaa5f523ca878bc4a933526477951f9868a0d1c52f468b8c3a1d5437546878d0e47e43458c20aa5b01f48528398aa5719bca94c5e30a8102c6058803eaa4f30245ff870d17f154860e39520aa4b28c48635521837e1bc23acc7592a421bc2a91c8c5108154860db87a2aa3f037c32853038b264c0a6aec03f0082357291ec34107920dda4e5d4cf29c632944e589150dde0644878923d1d363bcaa8ec8db188d28ae466839b00fa542c02043fb87f627fc515551b976e317c9b28c12aa332e545d8909d1819390661a8bd11c822e6a4e5d4e3139519f633e8c4b187a19fc5d1467d8cfa30c43458b94aa2f305c9b28bba854f100415383feaa2b2ecc6249365181d544e41d82ad0de254360af8070aa0717ec299931b1a3e15424e5c9cb0eda1bbca6881bf0116540c28e923d8a82345477949cbaa1a272c3ab8e23209248f477955118026058ca788070aa1f10e45fa49cbaa1e543430b94d10a3a147c3e18111119e54444a794cf0c2e32947118929209202dc77c888f1052005485289cb1aba0d4aa88d4cf1249543e44181111f3e3bca95dca0f0736236495d550da9c6540aa85c8cd04c20e6aa84cf911871540ea818ef2aa0f31bc46c8bf0aa0b310c3868c30a8234c9ca0894f70029) (ReplayFast.packedGroup 6 0x556e16e88650f5208d483b858d26dd556637a819320a50f0e21483c2aaaf1af4646555581f200fa373c3410fb20dec3d587ad0dcd554e3e68867150d554606e837e991b185c64645638cea158c3374ccd9b2235644b28cfb109233328d5d54527e246aa773ce511dce290aa5cc61701c652e2aa7c61d0f521f644678aff04060d346578a5eaa9b10bc1fe43c587760f145c5554b8f96044267cccf906b955260a692f2aa8b4fc4711553baa7630ba551c49f093a004c551553b983e1c346124aa3893a127c55155218ed64b42a6ac4571975534e24c8497002952ee503823d197552e69f88654a92f14ec2794cc782da331c91384190dea4fc495d819f0b5e1d0a89cc01322714c061a49300a6af221c15a8840a5771c6ca4b51cb8cea03fc3675107a39608fa785cb630ce932ce00b90a5249522162c98885107d2bce18c8e8293731c6432746938c9e195407086cc8ad70f147854529842a09244c5452780de441a273c4e70d1e1a4a236c7ab0f5a00fa09cc623002e05ac37a411195e604442938cb3137204e423685b90a5215ac8f294d28a4f11b42dc89b90272149c3118af302224aec94b9038a57726e409c846d0b72149c31191e515e6044481c92bb1de5362660d843917b104e6579811126ae32cc9ab8d890272138c31189b915e611b42dc8111252e52e28add15b04c54d5e6c4813909c2138c57993971de536263e787c313722bcc23685b9022236244099195252e24949938623125652e29a6c1232a0d4bfe61a85fb183d3626a6a87c313722bcc23685b9264e362429052bb9f0e1e5c7594d898c461bd40c994b300e126e6579846d0b721bdc08884f50fc6185c32693f10e46362449291d111ca24dc9ab91e528864aec09c84e30dea053465782a105a60b441bf94cd25fe26e446b9544937331b460b8bd5180610e44dc92bca5ff2f4c6009483137326e4a7052bb9b122bcc23685b926ae4794088892511ca4fc430b92bb0ad2143ca5d86e502d605b497f94b129ba54b49a68a0ea97752ec9138d5786920d446ab9300a57746c49a792bb0de953b64f980a0a6af04446c4846d0c8e185c4098517293e54cc09c83491a89493e11b837a9b1311b457985b902224d5ca7688210a1e04e49f88d8911961ec49279226a6af11b457985b902221f0c28b813929da362638c872327e20abca5986e526ae3622a76c11115e64742a68c043007e19caa5ecbbd18ea319c6028bd71742088c1dc9028a6af112c20d4af38eda1dac23686dd0b7252f4a68935715e6149aa6bcd990c61534623685b9299e52f43b6876b0dba1f0c3e78af3232952f623693f10eda1dac08886df0dba52f409c905d002d52f691388cb2965456e17f915aa443488455754bb869e0aac20f5429a8522f6aa57c6bf265d521e35294aea85330bc61f8bc118d6318c4598ba4a7a72fa43868be2a6e7105c17b84cea60719ec33f8b928d332b7ca6b44e7983e1a6461a446d88da139c2718faca4af2f2c1118bb0a2b70be41714c8984be0c2a349c69318490ebe64483ab075e2eb27d7c5d90bce230a7d6c623137a4c0c579d4f7002d1ba61948fac8a4b24cc7b5446d88da04e408885250dd21bac66e883b12511ba608881390dd22bca292cfaf08da04e429281111f4e24548ad8cc70dde270c52b803f010600f40218a8502ca0abc20b83490cea4a5c936892514d62a5492b88e311ca4cec0728a550ca24e9454b515b822204e47d38af38ece456c579534d91b22a3a98dc41510894aee4228415119d1ba65c386e91c353cbe46586e91e5d3e9e1a78fa6a49f05b496f4fafa99e3eba70dc34f1c35456e3b6835102da4b549e94faf88da04e437586ef0b26331c0b592ff15453eb612d830a9c1f09741c9829304213826445893b290d37e646d8d7c88db04e408888c9119a185c3128df908da2e1ca7b8041007e021c04192ba9bf3185ca7186250c3a04e44099327170e530c7284dd1850a0c2a68cd4bd178131fea9d8c3a8a4b04e408883430a4a31fc2dc864d27e24c2c7d7946a98ff149430b8139068631fc68c8dd10ad6192c35288e923620dec467934d137a081404280872851374629286170ca204e463f8d19022237448d894bf0c2e194406d83432a661daca5d8d449ba3038c1a18dd09a330d0ca4f4c7f8272149463f856b0c9634648d8924e9a331f3c28f946a98ff149430b865101b64b7c09c85250c2e044432880e318fe0d0c68c4dd18a3234669858fad00e1149609c81110a4a382468c8e0e8a4b04e41a181111ba237e42b585250f863e74a684df9827204446e8934d140e13d43f194ed0a4a456c9b98819252e2e1c7598a97143e007c5428a6b154a212c33c8df9263553b609c81111ba24dcc409953329a34d345c38af2a987235c55254bb9ada0f34a9094c4a6e704e40888dd1249f4d345c392dea4471bc420688449a331f3c1a1851b261634626e8c3430b5a11b498587cf1a33105c770946b055e1cf2539d5210219272e30b94c30ca11b9ea7e931489a72fbc5d4908d17bd0916306808b0bb2488a09cc139139624ac7a7890f122216e47048cbb05ba1f0c8ca41398222272c09c84d329761b9c2b5855d103e09147598f37126e0e741ee83d3124a248c3b6876b14e61bdc9f886dd296a45e468c8c67177a2f5c11190289a33400455789f3111e53740099145143e)) (q (ReplayFast.packedGroup 6 0x24c44904d2fa6a657c44948ca50942128c03f90a51a5d57ce0488477248557c665d890b2bdf08dc91e55ed9832108c5eb55eb8c2e1c8c37791af09061bac0af858d194e5362a0fc93d24a51c7e829882d0e3e507aaf4c6f529ba53baaf3c7971b1d3fa64468fe885db4aec17686eaa83f057c37846cb8d96507aaacc483292b149caac51cb8f521874a4b8563119e42940df8105007e1bd4101882d0fb10b4630b955910d243241688cae81cb185ca4b86a30ac634f4329900d292a429407f80b301c91e8e8e58cb30a4e1bac37781bf0f45472e30e8cb32b8255642a091cb2a6555662ca84832ab21172af2c6172bb64fc4aa292b10dd6163439e55e391961f141bb4fe38c3a578c29e90471fc55446a6f95110109560600a8013253a5602af1c61d1242548c4a74f9d8f5202342c995df108e20fc15c820d10ce007430994b11f3a150aaf0c72527e2414c86482d11081548e7cf95232b82124c2b18cb2abbf164c58355dda0a63cba74bce971251576e11c90c8a7334e6449255c3924a0c24ae155d9911a575e2c98e6aa7330c2430e95c10ac633949cc90a4abab32d4169846eab7f4d9c048926b26e143c6acd94828f3f1bbc3cf90f103ce2d7aacdc8fb11fe44144258429183149ae009801524d6287aa3fc3db28fd55e66368c652a7e4f2254cc58d153155d624984951e4546be8d7881caa47124cae090a49fc3187429e8fe0a3e301b42de8e728d27048c63786930ece22ae46b8c4a8d2722ac091934d23e21a4c4588884a3e347c48e884a3227147c625091d09edb127c04186252ae922163d488849a771ea4441885d1eda34ec42094df2a4647c470482b8aae330e4a7c957caa93064423754b7837612929b6d145085e4d9a9abc88310ba3cba9a4ce2325620704824481d903a388a797c7a9263a22ee4208ad30fb11a4e349812311763d6479788b11ed53cbe15a888b093a4d5c7978842917747440918693093a127c89c88bb2a414bce2c9959a9177048c349849d093e44e445888851192164cabc95708d27048c34988bb1c7a0e1c7ac48bb82461a4c4968e3d1eb2247c18093f50dba3722349c693127622aeae38ef2910f10bc9a446938d2624e4a5b8ef28d27048c779934d0ece571c8e888b11156128c2509139110e048c9a68ef30ece474425184a12272571c30e8c6908c6209c3b390b11746128c25091391162044423a88ab1172318460d8c0711761a4c2c98d6727e22844421904905a23fcca458bd8910f221c2c9919126c6149c37550f5885235644e0937107fa212487a4fad894244e245dcfad26da388ca6c881da0924ac2349c8b10222220c6038c77183610a46ac8d91138235ac37b8fad2a924bcc3b6891d1eb2221c52f8693177e417caae8bd88d2722e4458811126da185c40e869308d622ea979ce23029a56fc97955498ece3e7c71184752a914f661a493d8aba72de4ac18b60a7b3126ca2c93d8aba3005400b8a1eab9b21ec9a055c78ece5734ae355cfa0be2ec2ae6c61d2b72158ca9091d111165292ae5cc652b93235c62255c78c3a1d9cadc952123a2222cae08cb2a96f1d5c30e8f872b725704a5b952111161aa465955c58942248aae1c4a31e4557063b381c503821e8c37a403183b600c2adfc47523a11e8e2b18f0a83d31d5c38f81e90f4556f61f284d4a8a31274abb80849ba3523c47e48bb810a22ec03880d9256122ee45d945105523742a28c2a928a134ee69d876b0c153db6036806f1ed93eb63d785951f593cbe79791d0a97301aca5c436786ce408aaddc7852b6156e63b389209edb3db40384b138c462c4aadbcc4d2a0a303c6b58bfaab6b127c868801700262a5aad9c0fb007d3db62c68f6cab63304c6b58bfea7fb24749fe86f4ab5f037c74441a990fe224c0d48c98ab5b030c0f555ab994e1ca4ad4ccb91225569e3dd81eb0f711a768ab86508d2f1a7434b8c34ab4b40f430785db107d568e0b68086ab431af43274e898c2e3a22acfc2dd05b20a5aacec60f0ae54d4e9a99350ab372c1ca265591a7724fc24ccc6172b260384aab959127e1096e12d8998ab3306540cb83789f433e84a4a5597971e2e446b58ba4ab2b230c8a48842ab271af49975591a7720442ac7c34f083943360e490cc9ce71bac73986f0922f1c8c6e4487390e6118448b558d802e484aac5c6170c9d562621192ed096607640ac5587829a4bb26aec3cf0dc23b1c6ae5585813202543c546e186961b82ac1c09901262da42998554aae355c437a48878f622214443801488bb00743d7845c910f221ca6f558194363bd452b557f8f5e1654583557d980635ac60b557b97ee35ac605529d952e1c345354cc786a2331c94e8012aaf31ebc2ca888526ae04e2ab9ca3f2ae555de3d8834f1ef555d61a88cc6aae732642ff81d30f0d55c65c3816d14bd51369f8944ca92f1ebc2ca9496aadf012c13f460790c2163430385190e4216faab5c095012e12d289ec01322792adeab59441156d55b683b8914aad7106420b81652acd55a6077812096271ebc5895567855e01c2ab2ccbb13854db62c685be86330c649b649b98c2e1ad44dc4eb18fc613d475881109ddb0b44776556383b21e2a933c71924cd5586083918b8a76010a34fd18b172a1a7c60f555f84560e523cdc06f0f3550e6a1c91672479557606d92b0aab7556c11e8cbb1f9d) (ReplayFast.packedGroup 6 0x575c30b85892a96493c2c4954b2bae4fc4935c23d219140963d69024a49f193c9a488e3124929ce30b8a7299db0e3430b902707c24cccb0a881f2b5a1f8ca5c87c50f82020c5428087010a007c0208a5b14d600f440e926b0bf61bdc9f88eeb046e567c43d94e906fe24a44658649295929ce8d894bf02221bac28988790c9a4ee23e2d55d068e036c92793f08f832c4cafd85448b131624b0a8d448f37010c043959c8b13575c30b838d079a0d04b10954b102a52e4373879b27e201c4963955d0c9e238c35f87c108de0ddc11a9315007e162453947c18c2e0d041e6879b27e2193c35f955d258e52e403887c1046a1f642d88cec8f830d041e6931524220432373c7c50f821b9ab10c38d2bae587e1a08617204e472c811881f297e5874471865301b653f40208cfeac3b24944908f33111a1c6a908c3410112123c1319210ac33185c38c86b70c9d575eb0c838d2bae204cb0e8a991a895876aeb87a92c320e34409961d0c3a1e8caac88cf0d6622a4a4e8e1f1a295876b0c8d44ac370e3449088e50f520e34409954b124224a47ce88e31e5e1514aa98b13119a0d1c1a28085295946f600a91bcac330e34aeb9617902a0f341a0954b0f52554c79486e70c4a188c645c235191528161a28a04abaf575cb0ac61d071a585440f95c18f46238c49289212b823cb41848cb2ac2b18741c695ad104a1abc2b1866d1f4214ec78f88cf11ca1ec4b09d4fd1665575eaeb838d252e24d4490888f111a351438dc4a31df2429467f42ed80da01bc2c6871b05da39caaebd5d72a6d53161a083cd219635b490894c503fe03f44d75575926e2494490888d2ae9575ead6838d2bae207cb07d60d2b91574600995d0ac1b235caffcc491886308461895fd90964d2aaf5cda51cf1575eaeb89fcabcf22349b355d7ab5a0e34aeb8c3718b6367c622867922760f341a091cb2bca232431286232906287c5578a4b0c6602f4957837903fe08c48b3921110f23fa486555d79a8a0e34ad687e3079a472caf286230c4a23241a088d718922eccadb8c0f154a212c55783c30e8221ec6bd89290426432c1bb91672bad579649b8df4abc3084c05e92aeab5b375c1c6554f8c623694abe4b3781c20f8c35f8b36aa471a943d154ef8d8a41f2a71c1ff00814e4e1a0822b29891e8e30e87a30cdd472e1e6902706823c9446793150f5e53f27f1c1db024d33b683f8ced0e421bc4539816f038235b27d6c01b02152a66355861d1b1e1e8e3368b6308b91ba630b87231ee11b2e43a8727121d1a2e34595e708bb1bac9c986f4871b0e34aa581230d2631bc3d486e910ca3fa43ec955b08ba20a457f88d9195e21044228bf1111e1634aa791390a8e128c1de8925119e24bc30b86252b4a297c36581ff01fa0e6a22ec7a910ca1f64aed822f1976117452f936f0c4a1634afc46e9a9c60e3434986e91052472c3498fe3194a048c54c46e99fc61bac3778ca5090653bc091838d0dd2223c89c84950f451ba62c687a91f5a414c41a815f02c644e452f84930dd13f8e1c686931fc6548c41491cb9de6223c446954b2395548ea7781231fc622344479139092a0e343d1cef32a96579440b920b0f453f8ea77838d0f52552c34995e12a4620a47798921127a3f8aa91c38d29de1a4c40b8ef31242548c49e8f9ca9df0e34aa5812329de223444791392b5a120c37786eb02d2057c2c68a5f00e208cc86455ad824653bc446888f22723bcc09186932b8224944a787971b1e0424a8354ef8246306c63b838d0f52301c34994ef0906329437786eb12ba05342c68bf1031a21247d654ef871a048c3498ef30f522484aff894f257621a4aef94f122710e36a7181230d260e34446888f22722084779856323f304249a651c7890653bc3774fbb88ee460a697c63307b7032cad6438d871a57c4a7181231a5e32941ed4fada9b2544489c43dba69a57f41ed4d2f871a32ec43681231a5e577ca7891392bfa4d32697c38d197621b486a8729024657ac61e86931042208c3d7892914be11d49a68c1b253631846038d2f2bfa58045ec913903e2460c2c98ba30dea0f5407c90491f750e36a71838c9e2b124c24a9138871b048c349838d194a2a664ae934c831b10a49b884770319257674b82bd07b73eb4494438d824631a43498c7318ee212c603882318de1f8c37b88fb238e2abc3a08d7b04260e344ae83db1e2a2a64735845b0b2a47e41bb4f159196248478a892892bb25747f0cf292699257627a882310421ec43d78921129e3bcc52f8fe112ba51c49a6438d98ee31a4637869318e6212c37b88fb155e1d046bd8aa913fe13d44108bd9043a583c4dc8c3d09fe3bcc7f095ff22720b94b068f9f0ac6233c1c6934cac230c5c43f8f94ac1f1a4c74b934cac1b2d0457c87b10f5e24a452f8475014655344ac89df2265582e43b82330fb158266028bab1cee2fd2b03c4771fa5581611d948aac071c8c40e403197fe2fd45ee8bfb00622e3a971c08b25c558062508928abff57047cf55fd894624a2afdc08b0036163c0b786f4abf33f3c377951385ba41ae0c880709c1f22347078ca7105a1bc40af819120d6246c4894e0f911e2234487891512363c6c8e690a5007e544c707495d8ac657e4173c1052149069625784b105ce06944ae55f9a92e00fc2b155f78a562c4aafacbe917c62f0c85a8b8cabe3)))) (q (q (q (ReplayFast.packedGroup 6 0x383e1c6881f2b8203944958f431ce63dc446488cd0c4a188c7074e73871a0f5c072892b124a128c40d8f4319761ca4184888d1e32329c7aa8feb00fa004c57582dd293533b6072838d1e8624acad68825273233b46a246f192563d0c487882d0de1380611194489a7357a4464884499db29cc072838d1e8624acad6882513720e94561c92509460c2423a8e53111a4b841c790cb2426004c04891fd23062a5a539c0e506c60e324dcc0e5071a266649593528eb332ec16e90c88ad339bc38e8e011a52337c2db87591ce50e96363907c86c7250c7b9424588460d8a072c38d2b5a03946368c71074a0914aa588150ad22eec5ea92bd180610bc30b87a9119e3334508899917da26e458f8c16933357948964569848a03941d2954b0c2e409416887a91dcd09161c683a501ca31c4ad68c6d18061f8c6328245109631742b48bd512ca2abc5588ab313e63c244b79349103e30a4ae085fb188e2274340887b124224a449b915d182e1bdc69c93610f1515a6ad683a5071a03946018c71048a31742b4881f07c229ccb0f8cec8ad331b4632884b0fc620945dd86bb2956305c1e1937110f62ad4490892912da239423a942b13322e7a122c7190d6e58642b491b1022216ec12294c0874b03946388c032b5a31b41c6928917aa10bc561954b1026205484595c11776311c95e83a5252e24d423a892106121ea44468a0f0e3e507c3ec8c1704260c7ca2443a5987219ec638842f16f22ce45788c5d2a7e3bd46908aaf0186032c52589f3074a39e295ec3a107662fb4af28c16958703946018c7125122f54217838d187256b463292bd252e24d44908ac3103e30a4ae08505188e223449a89210612283c251941f03762fb460b93cf073e1b149188b9e95870e3495e9297126a2484184887b01ca31c4ad68c6d18ca212c9448bd50fc62eec9868c17283e2b0a95ec0e518ca4a245ea8c71180656b4636838d2a7e3bd455789f32692207c61495c1257a311a9a4cc6517aa2eeca108ff72bca0e845f65289871a0394944954b102657049dd9297126a248418487a9111a283c2a2871f26914eee1c680e52512422cad68c6d18ba17ec638953f10265704aa587e32c2e1ea4b0d887b111a3bac2a2884926932c4c3ec82351dcd4a261c680e52b5a31b46329615188e4a2440f8c29257a24d4b0e8d44a57b30e4638953f25194a260728c712b5a31b4632884b071a300c3f1882517764a2449a86c11242364c43d83c3182d4a2607296152b5a0e34a9f8c39188e31c462e867918da319442588fb155e292c31980bd1a8a0f341a095e523962ccc1bc88c90c4a188ca6291672bb146be3a085899d7e2eea072c38d01ca204cae085891a8926e630b8937124a24849a48493092a22343928015294116261c680e52a9626e4b0c86172b5a204cae088150b121f8caf291af181230bc5e08c4d17b6318c60e85330d02108c10786bf0c9e194c9f880d505a243241198a84a35f0e34072954b1372579440a8589225b185c3d482d1119e0d2c1a683bd22fe287450d8a57103a0ecc37b93f1225a40a24dcc38d01ca204cae089b92c5e35127cec9212c564a5a6d7c8d71af926e61c680e5102657046a287e32b5a0e3407288132b82423caf289b9185e20545e08c1d189a14cc2c48bdb1812108c1078daf1f39083e63a831f18c62e941078ea19d422c127ced5c3124126e6ad6838d2bca039440995c1102a162446b8c4917f62f345d98c311886303c9d289b91b5e2e5a729c92512423ccc25195e69b5f0e34471881507b236bc447891b111a41a407e952c9b5f0e341ec8815102601544948f9d0942128c4ded0a500263d9a4dcd5e5124a2484799847509462234048908d071e4c1cac040e58b120e34b188617137219643528ceb28865894ae08f1f103e3a6c231853b126e193c32994fd221e4fc405e87b11bee03948bc94f110920c54729914d175926e61c696310b1256b44de881f0ad226e46048c6b17822f6c68c8df718c631ac63a87e32bca307482f83b3063e108ca2489f51b2211d44eb8a1125f224944948277160a23944478247174a4eec79149b99a8a56b42c489bd071a5794b1145698e3226e42b492891a6e06dc8d749bdaa6e57244de8d449a7310e430b89211252238c8ae86f71b5e4af43298d39155d45768ae91ae937b58cc425838d2c6226f430b85890fc6579446b8bfb1842310c6e885fb155e2ac43a08f091d62227443d89211252238c25084a30ca635f48248d64ac6756b495049bd8c2e1c64b0c91af236226f2b18c5892b5a0e34b1896330c3a570440f85630d5e19b478f8935126e37dcacfd13b221e45e4acf884b1ba22abc3a08ffd2c6b23645d455c18c3a57041c656339a8a58c61c685892b5a5794b12959d2c5f4a5c49a962b1241570e44695c2ac57128c250962aac5b004c50f562b91ae58a64468d7cac4b0e3430e96250ac61abc08381090cda14f429d8f1f214a5344472962789424562b12c61d071a1e8c47189251e663cb42518cb2ab3b5674a9b9623903e588646b95d79e0e2f32acfcc05177a31fc5eb8c1904460ecc8145541987655045fc559dac1e54da8c7cc3b18ce30ac63f8c5f231e2f5ca7985050d1a03245578a4b0c714da630e86ef0dd62d8c9b454e987423fda856d0ad17a552b62de8878a77323645f7524fa2b6501c1cd4589871a) (ReplayFast.packedGroup 6 0x322c674515d81ca15a47208d4524263e44847928915a22d645ff952717f62fd45e28bf7180a14cc2fd87ef237613d428087a90fa6212419a8aaf15622acc5178f0912de1554730915d0f154a26944923191ae310a6f0c0c9076a48c46f08314a51315a47208d451f221ea4386908f01ca235c6078bcd2512189431189f1154a33a41d9822f17654a26467955906960d34552515d9e824572909ce7b126641b4364518f93b62a4a8aec31d0efd445e60788db17bd440e11a8ce8a1931f4c856d327208f53dc4dc503987d623b2800c3e3233139064fe8dd70ad203946a28a73291e3e4471c9039119218943118e4129c64754a228ac311ce464c28d87d12b4a3fa42a385789c8336643eb87d509ea212480088fd0e1a2abc5258e40a0731ea4aac88cf22fe0d2c1a68a6b14ae4e9452a4a73879a466453990158f523ca2561cac3124127c681489f120033ce4a9a4feb837607ca7e5c3eb23313ec63d4955929393b9e7d88c308ad315a47ce94cd0ad23b9c7cec61d1ee71aac33791d7126a3c7a773c5691dce25340728d0d1a893b9eae595032a12375c7738f7318da305c614884b0ff61414aa393709ee715a46a289351f3a15a278bc3cd11d93b9e2b486c11bae03947738c6d182e311c425842911fa2abc4f988db17da24d44798d9707ae5082773c5690d82351449a8dd701ca23cc6cb83d72c41383e623930317aa2eec5cf802b185137be35588ea910f1aac6a24759873e0e8c5c845698ad255d42b495e51bae1d641ce83dd07ce0fa48bc8ced1bde31fca9f8d9f0e1a4f4c4258bd1110e2eda6f7d1791fd6400455789f32692236480a4ced986e2f2c61d8ff717611d662b48937219115a66eb856918e230fc3ac8a7f17b60f346e34a7f98ea30746318c0914fe2e941ec8df694ff108c1ce81db2306032423b835d17e636441eb8a1126ca2f023acc569183a375c07288f10cee29fc5d287591bde51f46768bf29bdf375c2b48c1d01ca23c433b8c3f18d629fc5d2875918c6076c6388c750fca3abc7078c2f0dee149c2fd8505277e1e2c6cd8a65017a1d041bf821319e929fe63886b32a6d1d666048bdb084631ac6388c750fca318c61f80e5230603240ed83b508ea11dc1ae892917e627d44fb8d9110f629fc4d38a11200a049c25b80ef008a0c3418f839507322f044669463069a091c81c8f5b2bee1f822b4cdd70eb215a41e683e31dce37bc89d4ee79806317460b9579173e2fb4706cab512da43626f7c7590ad20f34a9e8dd70eb215a41e68fdd25e203946a2861d2072411c86e8def17ee44149a54def8e1a0f8c1e6959b156a25b46f78ebb17262f8486c8c0a9bdf30642148dee8ad31d646eb80e511e215a46328e0d0d661b1cb074e0d9b3e520c55a896d156625bc5578a4b18b6305461b8c0118ce23c433b8b9d03b643643c58beb0bf60d046138f251d5e29cc77386328ad303944788dd70ad230d45ff8c5d18be304c4259371155e1d0471988d71c1915a607288f11bae15a435986c71e2e1c34b068c6d188e4a346144f1781ca23c4772c6b32a1115a63ac80e511e219dc6eb85690e1a3b946018c6d182e55e45cf884b0852076c5598ab512de25b43c590d90bf62fb461483411d5e3c946238a7315723b9e37780bd0a4e3b9a772c5690e1a1d6407288f10cee375c46c959b155e1d045258e750c6602f47728eaf1c1e2f8429383411dcf4efc1bc4ee591ae35146248f17255d33b61a08a7319da3c9437a85270b5e4efc9a387428ad31d646eb8bf91872303461d8b950852212c47e8aaf156a1d044b68d7b2a32084c2b48341247a522c69a916701ae18943a18cec8ad33034a7d856917c51d666eb8ee51f963b9c7b98759173a305462d93a517a51d667b98dd71dca3f2c773839d0eb22ffc8818c5e9ee73b941ec90ad1a891d666eb8ee51f963b9c3869535155e292c46c88d701ca1d64afa83d7288a52f43f285c909ea575c30e86af1ee5440e5e88b9b1096440a856cdd71dca3f2c88b83eb2b3d3f2e1ce8c0318da31945ea909f1fee0fac5dd4ee797f230dc61a8c0d179630ecaa08ca107ae0fac55a94fb1dce2e52772cdd701ca1b4477286591d5e1e8c359909f11b2463c7e5875918b62ffc8568c129f97014c61b8c35181a2f2caa08c1f10961f946508aaf1562486478482131f963982856cbd11736523c42583b527451d663ac8c1517a64e945ce47598e1a1d6455794f32bfa55ea3acc70d0e82292c8568759274a2e847198b929dcb375c07288f10cee3b946368c3918ca54fc62e8c1717aa3cec9d28c290d8e2e7a772c8d7188a30c46218c0f179a57fc5b58ee4a1bf18743578cb30382071478586f4a19303944764feb97ae2fbc5d094f3085e0e8c0648cbc9ee7411c2bd4f2581ce0de41bd91672a25388e16e80709c1f039447886b30d5e18749b48ced86821bbc46780e711360de479282372a9129ce1a086250c464754a718d3481cf02ac0c780e693732b4c422475998162e440648f268ad30ea48a3438d8b7a16d446340e5871a03942b486171e9e1c8c47186511c46193c0c78ca7022115a6072838d0ad21d6449590de8eb30e342b480e5125640fcaa587588ad30e34072892b137229cc38e8e6f0a9e0b842b4846903221bc2539c9b9071a33b440f95c114e6383c6a24f71aa3a2fb2773c96d1fe539ce29985fb1e8d)) (q (ReplayFast.packedGroup 6 0x4fdc636939307b2500462e92130cf253e46388d6b230a469c55785f90be617ec0e681d3149627cc7418c290c66397c36380bd1fbe2eea9c9cc03182e108c61c8c5d06aa427c5cf8c71076a076c716892b1b224e4c50895168267174c9f0876b0eda24dc6a288d707a612446848d7d12463be417e8393073213541a68133203d49462499250a5730fa436392b8a7f7124c9fb53978026005c9cb53e18ba61d141aa8d4511ae1dac3b68bfb181e35f421184a127ee4f849fd940192563cca9fdc3d91886312461895052b6e2acc4b78ea918421b1c71c959d11e14f866218c0f18622e5c1da93a503b638b46268d9112564f829fbc93327e7222c49153e991b22f8252dc013002e005452d53e1a7262844a8a53d19146397c82653bb9e6647f29d5c3b517194e8e1f58f96a72f005454b495b873e027c1ae821d12b54e4e1eb93210d9223ba990c81f2641293e52786f71b914dce2118e2d20be2e2281cc93f103640e29b4c8190d8e39ea9b2d1152b4d4d8600d801d06a516de2db860ea69300541a590cb2a16233a2e9c0f91de5171e2e985c711414d1e23d92eca67b032c3878632a60b032c3195303909e08943dd52d998ee1c7463440678fd6019a4e6c10913994af633c9430a5170d54a494fe580324a2a5adc69b27551f0e00c8b5a8dcf1f0c373477f812a1dfa486c90d1f81201e1ef88069f1f0d349f04e1780be3f924e4c34d267923864708f8e928f251c4e48e171a51019e91d80669d8748ec76152b3802e4fda2b0c6a90ac134ee3cf8d3a998f05b46634e7d8d8e39f2263c3c7098d39ce3468e729a7332bc69c479b807a1e6a94ec8f729914a2ea008174a5130e9c9e84b5b869a2d6a925c7e52c2148e61e39392891312249b951e18c2a47827cdc61525151dfe011877e93db46644f6490d921a3e6a771c76f1dc5484e38792388e370c2438d402b8d2a00aa403c615100d40163489004a34b1be48d251ff8ece4e5a8ddc49b27d13ae63ba8eb8a1273e3c8494fa1919a3e820f4c93d03d145b639295aea2bb223ca2851018ec6507a86fc623292d3c6678c84829c9b0d1472641e38ec6078a856c93d28353f96170944e9f3b186c9fd4acf8c2a118a260c4c1159d237609188dc8953129c25447558eaa3e72439c94510e53f4e3d6960a9f631c8cac54c8386aa320a343c8df0d0d3bf61a294649cdf06dc95946678cce47fa577c4e315dd017e170805e9bc30f9477e4adf812a025c25b4ac390ca3ed254cc6e104ba128456b4a7f8e9e22a60e98784910b21f464c479f90ba221238fc0a7054d1c763d488650fa642b43ea46f18f522194aad87d48ad31abc33795610cd915664638fe50c1503e607c892b26a603e47a1892b124a0c24072855914d241b42518ac3111a1c74737801315be1bc22acc0f901ca24ac475871f1a890a665f18bc317d244045c640f98ad203e430e82990d5615643d48a991f42233a2acc0f90ad2039414c86ab11e2187433785590712041c23688ce8ab303e430e82990d5619bc2b480e523ae1ea454c88cf01660d4c10187d70faa156443492bb0f3d0a6607c829901ca24dc53f4299915203e430e85690532378447387a31f4237126f0c0f901ca29fe475871f92422494796888f21bd0a66454871f053230fc53f8bda853303e42b480e5053222a41ce861d0f5255644678ce91bc2084c1018a1b14ae4a74814471f853215a4072871e9ca7248449295211116437a14cc8a901f218742b480e50d5e19bc336853b1ca611743d488cf071202cca68820304121f5c3ea855f109221a4416892908ea4b6414c8df7221e134ca9f8c6d2afa4c1c7e944d3a2a6374455a896d11b2134a729c0f90c3a1abc336853b0ad2039430e866f0f52217446787d50166080ca6844c7847648f4263829e9c8339043fb87ef1779390661587f1175d322e4dc823b053e0a6c19482689153322c07c856901ca23c4359861d0f5240547d89559119e387c4548d149bc3187405b80b31ace492a645cc8b0ad2039407c88f10c3a1ea4aac9169119e0d2c7ad9477010a437a645c0f90ad23fec30e80e50f5255644678ce904060d4c05b80b31ace150468a4a73847648f24dcc235260903e607c80e51a8a26b649b8d0c81f303e4a66471f9c8226b207cc56901f226e407289351e2e1c7a4f8c6c5270d26e607c8569252e24d449083090e3e128c4dc888d012126e607c89350ad2039438f88eb252e248418484a30d8a394cb1484a312420c24072948f0f5222348b492e1071e47f48658de1152d1c7e072893511d61b0494b8921061212943d4871f0fa61f5499389b8935b1ea442e87d30faa4c9c8b6462587d623ca254c75907522e2a07cd4cd0ad203943688c8b187254fc62e8c17188e19e4abe8ab312de29cc6148dd718da3aa42fd874d0e9e1e2c0ed8b9f01f20f8c3128d4481f3317460b8c470cf255f4559896f0f16076c5cf8aaf149618cc05e8ab512da2aa44ff8ab11e12553c27a8c0316f22ce45ea91151a8a0f6407c87d313e2212425484ad292656249f989ac81f3232446587ab0f5a290c07c8395017611d4ac34a73991654fcabe8ab512da311c2b48dd718da457453988db17d9457660b8c03213e466471c83eb2c0e2fb2720c7a910ba1f4c3ea9327047208bc9b74c8b9c8215a40728d4522ba0f34312c7a906823ca49ea86250c46) (ReplayFast.packedGroup 6 0x40bc41249c3a576270aaacc84b1c55060e0308349196e1eac2368182a7a71f5c16f87d29d670e7ca5d41398112022c09c499987d63fe2365c9990c3a1d9c07c86cb0d5e3acc337853d1e3e24acaa794632149394e5f98bdf17de2ea49e9955912091b2e4cc87670d9624ccae38e5311d5526e24589248d9726643b380f90d96526ca2789990ece03e4a4d954f0c3a518c659554f811651f2365c9990ece03e430e86cb00c2518caa78f6d1965553e30e8dc525f210446b3448d81163db2196c32d091a553ab08c06d00d621e2b07c307108d58365768b3516ea2612b05c043007e19d21d1c3a31d55581e1f3894b103623b2affc269053957f63579264921b250c4868deca7fb04041ec93fd214156ee12f829caae355c463855978e1a565c0ed95baabef206cad640618f5a0182af4c66f0cda03ec29d846d00c23da217ec8c7117a0bf419b48b398162e445d68c1511662f1aaf3c10921493e967b4810b1f49457e1a7915eabb324fc99155d78192049aae4d5c9183e1a445c955c98d1a1a6c5ca55c38af215dc2d9860eab6f0f8c6ec55b597fe30d46098b9b17a2108c71655af903e56b61f58dd8ab5730345ca83a917c5569e40a83e122e1569603e8ad6ab3f0f5c9324e419c8231b45dd8809185156760ce80ecab370f5c7cb558b87ae3ea2804c349092e4022ac4c39f074e2e9aac3c9150b7e5052ac0c6af2af7207c475557985fa0a72aa4c2e108e537a60808de8a7fb01fc1cb4fe9807e01041cb46e58dca52ca4ccc13313323fa424593fd2a91553e26a84cf032e07baa5dccbd11fd3fa64cc8fe9129652ec09953fd891624dc2278ded0e4e517c4864fe9a7fa26640998363126e513ca318fe8a9774feca908fe9a982553a728ca4b24512de646d9242933304cc5bc8e511fd252eca318999289e46bc7b68d7ca97714944999521298235f27f4ce5102662de4a5d8fe89c2308ec70855759266336aab1cd270c6555869838b04aab7126c37055599efe3de2728c1331ca2518c4998dd72a421db4aa740f781a603dc05d4e519ca204cc5bc94631332513c8d78f6d2a9f236c7a451afa8c6005486891ae9ca304cc5bc94bb11ae3942a9fc7a9068608d4a04518fa31e09da988c3e32621544e40a83e127a94c461a1930b26220de411e80dd00e152ee3d4886529761f6408887d496f304cc5bc953f0d963fa63d494632a92127c6be876b1fd2164c446892110d2544aaa4d46325f246bc6be46e58dca106a972c7ef25c955068478e391b3154fe5bc93fd8266235c3658e518f52518ca93849f141e1dac44695df0b2624844238ce71ca24ff2a93d46325f246bc50753019c722e7a7a4c07d002e429492193011e9154768d0878aaa2b10d4826551399ce211c8c893fcaa1753e4826550588724272a7cc47d062e12d2a78c84904263ed2a64c5fb299153561a48392a99333dc45154c589ea2124798502b8a6640aa1bac80d06e953063b6903f893e2492389c8d718711c46389871119ed3c7644f8f1d096d1b2e495903f0d9650520ebc1d70f095286ab18978a43f487c7fe4b7996f204cca4dc92b27ef56ac9fb549788ea4f72a49c317113d4fde48794d512212de69fb813316f2518ca27947d22892de69fb813316f2513ca318f2328fb127c8d74b79a7ee04cc5bc944f18f646bcae89463a8c60d440b692d4a35f05ac70d8f6c98f71274868849f002e58b25bcd3f72a1231ec59c8b79188e317460b953f18da19e421c884b120a2abc52589f316ae3b6c319850507b630a404f86c717da0f6447887e3103e46ba63dd2a1109651f45578c7a9edb02243b681391ed951f64258741149635ec79f947d181e304c58e8b5d0cf21c34697547da462212c3a08ffd274a235caff8bb3172e51963638323903e0c8a09cc5950271518e44782b522ba1ebca28c595108d513e3b592f90b262234673919123661bd429394ad0826210aa0dc49d2b693d961a483951eca0e6a5b5c81916d54fde0998525126654846eb93f38eda50b29bbc815244904ce0998ef2a4271c3468e8d5926ee2d5a78ac93b242654847ac8f1527e5484e49d89252a423c528b8c23b1372174e14f829b05f209a21bac7a922e104ce09985d301f2484c92c80f90ed61db46a2893707ba12449d083752a59367e49593508ba704cc2e993f718da311c61c8c5d0cf22f5460b8c0301f21d143b5876d141e35141e68341094251cc8ac93a117763944183831f124624aca7c8c710852367c5578ab3156a292c4b7896d0c663a9c58280bd18522e7c71c8b32a7ef506c5ea45d38ba627f29a9c76b0eda4fdc9b345d382663e442e9892b11ae4d4c5e6541f87c2207c476516b91b62faa2e9c0f90eda1dac6a285d317b63c8c1e684a122b251cc8b594308ba703e43a2941f0ed61db46a288d7179a310c60795051afa3124adb83cd085212848ac8ab3156a51cc8b5896f12da2ecc754831f18422c145cb8e390ba550c680a91ca9b3f2dfc6b5884b202a367aa0fd259283703e43b5876d1a8a4fdc852807d19fd4fde25093f696ff4dc45bf88fa8ba751cc8e5413382663bca2a6c3d50a9904ce2e9875702653e361f38f8ca7c3058c0d04625903618929c9cc151c5a2e72909c76b0eda24dc9288a0e8267174c099876b0eda283c909893724a1484e60b8c03188e30e43a2876b0eda283c1728d450942))) (q (q (ReplayFast.packedGroup 6 0x2a495886f727e252f48ad884911f62abc559896f0f822ffc5fb90b7171d1f064f99621284111760188933034a185c4958711064a4bcc4789161126a02dc9cc87c523963364037806b0c261f042a194b114ae0d348b4931508ba040c41b96012149295e00f8a1d143e295452b8a1b152a0efc7fb47c5806224cc0d2861712561c4419292f311e24e648b0918106821f148118fe8a733185ca5f86470905460605b81a5006224cc30b892b0e220c949798053153224d466c806f00d6184c3e0854329624e64a4383bd2302020a9ccc4a309425692979c8251eda0392192c617006224ac0d2871112661afc1ec88f1104a03943b5876d123a2464597952d1396097c19293f08e230e0424d946322be4be438851ab87662e2289dccd904720a7c16d87da99b3185c8d546dd869633620c1c1a50062185c35f83d911e2552c327865301aa060c072876b0eda247436e85452a5a2dcc8ac80848307126c0c14f6d8ed61db448e952d04be0e641c9834d203d123630b946322be12346fc8f22834b0694018892b1a8a1d9c675954f0c2e518c8af8df921493ace21c8eb2997b10e419a839f19793d3e6368e411e822eea744ccbd066937e630b8df89cd31d046bd4df98ed622342c992f30dea1ebcad14dd183e206540cc86508e233db47a444d38bf6298c5448e690f121e2c730874f0e2106960188933125602dc30b939901ca069435f8c8d11e20fac8878df71a8a33aca21952301fe03ec096845d09d2118c852803f1d124fbc44794df0dee13d428e8929109211d4269913b18d906969cc80e5006224cc4958935016e185c3688d450d4a33aca918b5f08ba1bbcaa286f7057653cc6fb903d0d4a23c41ce81a5182e306460a884b0fca172427a86530af602f49788f4e834b069441dd53d18b9069635288f1073a549c3158dd1155e2aa455a883b1a061d044ff896d017a194c27a81a5180630148828f3f180106962029579034a37e423b884b17d5069621c914f2a9a37040ec81fb014e0692abccba121b22fbaa93d03d00a2437427a9521227744ec5dd8c650ffa172289dd13b0fca1722a90d3b918d953ce3d493449bf311dc6fc8beca98757cc9b3469d8c2e55149f8869ca983006c00e83532045521e49480e525f2520ead28ef92af10c961548325061550c606a8652991b1afc30b932f01c20f8cac886bf07c6323408888f0a7e7310c9a9c8db17d14b8630b86bb22e614749a2872126b2183c2b84df9a6e22abc55a883b0e8225b405e865309ea3cfc5ce90d917d518ae35d8d7e806300c431592e126a63ccc1eb88ed01ca1dac9f9462b8c2e457ca3194c10062163c6fc8921111a3d240098017196618aa6fcc7670ed637e29fbc84b1f013746a4194f310963742681caaf156a27cc4b68d0308093d3e7a793bb97ea0c545e34f4f9ba220ee5578ab513e625b4714840480634eec1c08f330062530424d92f91e9100c630b93bb1e6641fc01880b71e9e4b8441d892525f24fca41dd4311e66128c9fb892101ca22344768013070a20ec89553f7894611d43b58757123e4d9c79180910026563489e8017228a432c8fe8ff3003e0efc5088ff721ea1ea4ae853bba6a6518c9fb94c127764be4a9388d91e914eeea2d892127331d9c6a253539a8a4b866a8876712421a949cc87a2a2d746c4b1888428063530c0188d3ba6463512018cdd70eda530ca90803127b23512018c883124611d46eb87570eda50dca908917016e185c69d80310942472c83f935327763c8c048958d227a574497083b5228e088c9018a128063375c3ab876d286e34ec441892308ea530ca908917016e185ca43830105f6565442488631b164fc4b1894b90c9e195433b80bd0d7e494ca668f7122d600c49b889fc80632abc018874117123ff45c54dd19ba20cd45e25631a3621f1c42355c78d7e40baa61d5c71aa1521e67189230eda1292018d019155e2ad44d1896d0062451ca9e5253982e426646b8c0e9f6350846014d71a1323ec26b2c517214e23a44574d0388720d6a2c7c6bb2af502de49b858f016e494c49b92510025290e4098d02816f02dc92989370f621ebc9288043010e290ca438dae816f24dc92980b724a200542c7c76b1ae102de30b88cf24a624dc2c780b724a2004c3b58d648b1f494c30b94c30ed6021c2c7926d2255530e30b88cf24a624dc9288017141e2b8ca61502b8d0a1fc4815562f89220f4c8345253926e1db4929562d99d2429c11f806f0a4158ae4a088eaa8df51bc59946238c46165489555fb8dea1bac0c995faac5356640f854799efe3d029c9cc352a3230ea107cc1d1782083c61752238b6a183a3c9c94b1a191e3e3c7879311d545ae8b58c449fe3319c5d08bbd005630aa6f6d393186d3376157886310812ade0368ff085570aac20e48b3928637b2394c017002a582a393c8b318251b9655b8727282a32ec3948ca7055e1b9255bccdd119a2adc435858d2446245266ec8cf2aca33744368914a8b722349d5c49f093a51e47a4475589524eaa365c3e319e103e636587570eaa03e294bc49f093a37e66fc8f488eab1d54a2d9296ac4b013c1f58f66ac471fc473b561f8fe24c32b0ecc7118d631d460e8bdb243e2f02693cd271e7d36ce1a88db2ac372bac14f56198102107ab0bc7a9055e414c42256158d8a40bc41288ea9c1f235c7078c64a577) (ReplayFast.packedGroup 6 0x210c5ec82a11e2a4be423a928a834b069489c41e98f8a2cbc4e5418d8926223c493415f8f8a057c30b8719194a06340188a6b1de506360af87c50c2e2cbc1768719194a18340188123091a31dc69b814d0906301c89c888f12ba2fc41e887a92a222124829818d03d2306a1e8c0310246185c0af8719194a1f14246895d17e231dc69b814d18e62cbc6038c69109624840c6893d1835057e0188123165e301c3e280e50c2e0f4404484010f52057c37b872527e21c8c829823327a631dc3ea8517042608f411c8a5f17b22efc1318f8f20520e845f8415f89061bac377858d02be05a403890530466297a200c3d1034600c40918c2d18e631842fd8c6f0fde2cbc6038b8116822be43e28c69097a1bdc9f88723057631dc42585c90de623ec775850315522acc43d887d10fe27fc4b784bf193232144ee89790f1644cc219817b080112f6018812318de0f4404587c50c2e29ac45543d18c2e0f443d489df194a2234aef93f087a3048c0188c73165e301c3e2861718d2277c0468ca5111a164c2a187230dea12f47cf8c77029a2f6423a884b07a1277e01881232272277c7794b2f82461f14018944d28c62a5452a8b1ba8fa44e216bc61701162a8c39293f10e42362c86a860b11820b3c16c82d7195e3b340414b13a1aa185c04685932bf6021c421903b01b62b4ca724aa389061bac377858d02be362ca6c49cb8c2e120ca5f881c8c932a8c49444bf9f3e248424a894e897b1f140728617204e272c3d1803119663cb46528d6725f2253c39286491e5612f425f83789397185c39191c713952a960b486f495371ea49e94a95911a164c6738df894d7120c3778541037e345252bc6170dde455c95845438f8a185c65285932bf61c842a1861329612956391886d08ae24524efc7c528c603944478089006256e47cf8493129e272e30b87232c06120ca5f851f2bf22b0a402c843059e23023e2c031299d1f061e583948dd30cc411b829e84671eb411987d4864f24c437441a5864e06923b6c4a10a991dae4028c268de730b46398c69195a31da269c7fb18d112c64908493129d123649786e888bb24b448b438598d231dc5df8c0717e253a45ec433d98162f8458f8bae864b539c5ff42d197a22f5c7308bc8841f078454d41a58c16230205bc0b717a1060e0ec84b08223356426940b788723a22018c617034a00c43b380b722c215a205bc0310ece510c35281a50c2e548c24d8cb709da54ca018c1a5006224cc4958935016e185c0c186bb287a0c9438891cb02220e741ec88e5288a083c27a8243194a4be42c986f708ea52f4171876b0dea053416842e3983a2f046358c091e6a2f6a168c2e305a22fd460a8ff717590b8e5ea8bd30fca0cf2168c43911fe2aa455a89ff12da37042588bff03b62e3a121d22d2b85083e0d28111288a00c447283d9126a24cc0c18325287a185c8e5916104861aec45782e30aee006c8184111806224ac49a8933034a060c1928617287a472c8b087110d7602dc478820f0ed61db448e89191ba254b41c2845d0a1e0444042884922d220c44e586f7297a0b4427a87e3067a12342e48c14891b04444248439066a2abc55a874112da3ac462d911d173a2c145dc445d8ca622bc1a680a907290e161c2850f0ade021406a814a870b185c32786530e422cec06a87af0f350c9635d8b0b10261474a228b4b25c10b466388c1d178231ac6048e8117b508a6040839a841f03949a08cb712ce082c9874183834a00c4499892b126a02dc30b822918e231d460e8c63189a30bc29986810fde12348b08c09064a40543d4818317b645a42118a85041e145c16883d71ed90c96114803112561234604893518c63134617868118e214cc0d28933016e185c192838507ae3db43e2438598ea31c461787ef183a472c107842317b508a60d28381006224cc4958935016e185c3889161045240543d48183119e45a422e83d711ca0e147208d65214e4be404283bd22fe2c6c00f8a1d14aa29ac55284f526da1a042fd831f1d42431a22ec2290306014c0d287a922d2185c467901522c200c4495871108ba1bcc48e891918f23d6a379c0311266390430b87a9119e06948b4901522c224ac3888381126a02dc072912d11e213d428b867722fe3d6c58d801f143a295450d8a6b08ea246c2fd90c721ea28b222ec1a5006224cc05b88151eda44ec28b808500822b5a114c617034a4584018892b0e2224cc49a80b7064a11741ce83d711ce0f34720824308d608a43a2876b0eda246459789cb0dee4fc43908b3b297a232c3d7934f14ae194c00980bd0152493c42493bb0de62f445e98b8b17922d6c5d346f3862a0cd46009221175508a6018892b034a0f3430b916107ae090c4998e4111ce0e741928711070224d405b869d05c613d4a5f91b100363a4c24186f50c4621ec37b814d297a0cf41148bf51826422460a948f27ed0cf62e48bd284530aec21c88ff155e2aa43a089f313fe0d6c8a8942125da538423c82a103f644cc69c89df1092271c9868f3f04510b8e34e80b70c2e00c449581a50e2211ac4998653115e455c8b486f5106e20c441e892905c6128419e445d864a185c0d29161006224ac3888933126a02dc97988f108ba1d143b5891d12323db42a291cb0f8246c43238e930de6295c040834d26291f0623582431626295c1a693150726)) (q (ReplayFast.packedGroup 6 0x2eea38cd47d0c3a00c407f86ef1a2a29aca4a85408d2f1a5c5ca868f17351c4601886cf0f451bce30e949d204e20dc552960a8ddf03fc94c46e59e023c3a34cc82d22f91a4e00987288cb724a432d892488c72234af8859312524b8c4908f1928ee022c34988c908c6329437a884312164124569837c8d27164c446808b2bbe211c8b48cbb15a61a647434649986a30345e58ff31729181e127827c82d71dec45141398c9244e409c849f02d6181a324c88d0c9224820b5c16b1c361b9404188391b6519262c98ce7232246ccab28907055e210a323c0d32c09188e251838f00263fa2305cc3b2656335c25193968c0f127c4944595868216522d2c21304ed165607e87c089a7076c5c944c98efe155a25fc4bf18e6200463344bfa03a47b45df4433886631cc63387ff185510ce21984d3185912c6616850518d1123661a8c9d18b511c601880f9026638d49a6440180361002231c83122f911765ff8be908ee304a219c7f90ed5100629d93ae87570eac64343ef884a25e21c2c31f2add04ce01880f902650cce4419232826704cc2d2432b8852430a099d4630ece00c40994327899e1354225845b05c2065c2384169a5fe30ea0afd23118b903de3198c348063057c07b80310eae24e4933403181ee220c018869307de1c949f88d8b02d224ec195416987de4fc407b88830e4a362c86a957f0f8a057c303861702d20e1404194d9068e036c05d81c5125105a61f793f101ee220c3928d8b21aa55fc37b83330f8a00c40af845d08020e140418123125211d40dd84a322960c9c35e80d502d10e16018815f01ee1a4c3e2833307de220c9f887251b1610cc86a957f0c2e44e4009960b070910ce30285931009100607b888300622a5432443ef8c2e329401883330f8a03dc4418aa322723fb42418015214a010c68a838591a635f2199c7c501ee220cb00803126990cae19988be864f31845ec8c0718ee306c5d194a3260e3fca0b7c4a104c20d2c1cd4169828a2bdc02783ee82572d448e98b4c820b0cac64440f781ee1d5c0af8d370d6a041405591e2820b03dc3ab8d3702be46fc24686170e3232942418105006250ec0df8d411de50416044888f0c1602143d8859481ef057c01886170256147428c816f0f8a0c9c1a380db080210cc0728463096212fc0458169070a1bbc07b80bb0dee191c08282430de6014225fc0131fda223458993f08963057c095851902de0c9c3e28401097d118e23188788803006430b8723238e1002193c15f025605bc2878617292204ac0b787c5096200c40af851d0a1e1464193862309ea185c89c8f2325661324662871124722ac4adf44c9a14a44e400a80431a2a3dd2258c15f0a1e146419386230a3a185c0449463111e0214a6f834510f20b8416f869906fa1934377432782be00c430b8723064e55b483b9593194e2b14071834522c20df41bc822d07e1118e17082df1d99100606d815f0e465064ab690771f3a07cc9f08ca682df1f140b7815f0062185c20084c908c61a8c33781050962004a219d463086510063e2816f02be00c430b87230dde02ac200919a900320045de479b90962f5a390cc6718b62e745dc911d160a305234ecbff171e392c5fa416f8f8a05bc311c617152a19820b7c03102be04ac28786170c4605ba173cc7318d231dc42582e6870b5434aa2416f8f8a057c095850f0c2e05bc26486a329a219bc8b0810a82df05bc3e2815f0256143c01886bd070a53442588014870b057c09586bd006214740b787c50a1e185c34e80e507091a76a31943a82df00c40af812b0a1e185c0b78623810645849a6416f8c2e1f1439186ef0256057c28c803102de01ac8b6869d08031a8c779416f80e229540b74385848600f4027916102460e12173cc7317b2301c6348c7718de53ac79f412b82be00c430b87c508021bdc9f887210e4604acaab82e700360d1c06d86530d46188c0728a9b0dd61bcc3cd888d16251e6e307854706611bce06d8347046e51fc766948b0842048c6308c0718ee2e8c5f88c1b1c1a23fa375c05f27bd188e30b9463152a331a173c12b0f8a057c30b84c90d46437c81394d082571f14200862302be185c09584c908c61a8c173866e88672a54a3e80128257185c09588af02be1a8c264412b8f8a100431187230e42057c01886170d7a10cc330860f1de640dc09546618116164c8954385870a31ca219c15f152a46bca3e84328c471c8c25fc0310963223c2588928825703940af86170d7a194c2b8857b01aa04ac311866f0a8d10063e28617194a120c37784bf29725574305840129222072200c03102d6100489c460b8112518c0b744bf82be1f1425f459580da01ac73588790b2a53d22d2c1231eb1163640b942e8a87128433044c980623bca262c3e51fdd12fe30b95a114ad12f611a92dc8867005c3cd440191aa3d221e8c5a50b3e1e0a198c82305db01442ba42d7898a132499d41a597d22e347f18bde82bf06940af88830f8a4b4a0d2c15f11061f1459780e5034a1ea442e879f1c3a21043ea88c105ee2b4a0d2c03102461f140af8e3d18ee220c5978c0701ca185c63481a501162a8c16b86f70e4a4fc43908bd92946362c3058aaf117a23044f9893b0662306c0f4d05f177d069601881230f8a057c71e8c7711062cbc60380e503d21bdc39293f10e42362c0d285931626) (ReplayFast.packedGroup 6 0xfbe21383ee9bd757840934de39886313437e8c409bc32ccc054946e9b67236c6214d8f935204926c3cbe71acf236c62045c5948a17126b2cc35091a295c3184d3997be4c945f94635a5d218d469bcc2f0a0a31aa697cb9718863a3c6074d158852240267cc9491bdd33b668881268c9718f4325948499b3206c68d4cc784be386265dc3152a1e4a1a659d2271ffe10620dbc197036e07c2656c22f1585329663c938e993b108c86b8e3e821724ac0854c8ba216510a155c34f055532265ff8bf7216e3012643c6a50c2a321a085c6a50c2a163c6a888ef2b8e20541f083d71696042c643d1fb19d5042e3528615021631e604581c71b72510a085d38f0216194400d87350a452d2e30a8653115e02a400d8ceb2a5219c259dc6bf0c3650c2597c911122621b474a4b238d7e052c0a38657033249ea58dc84d27392c4e489886d1c412bde0808f66958b06e40f94aa5847a01c2551c2230ffa212c90c452d8a5a14c464d4a9b8b6a23248b94a959296361a0ebc6ff03ad29ae95a8c3c94bf421462c8c630df230fa52bd5c9184a1a545cd4791923a1e4252acbd318a2501462d49df8aca01524e5c911121e115c71049c380be50ca493d24101c2242c83b86e98a32195a2d9c8d718d9132e5b3960e88b7071c3b9432f80e2358c7be42d791962334279404194aa010212dcc3f189a316437c8dde825336947d9404182520f9402781471be6116c26280d303c2010416b825b0996249c19793290aee570c2d986e900e1249e094804f07ca051c0698041098a078416b825b0996010c00b8b831a89132e339853b29a10b5e02081291bc6023409484c503c20f940278ef3103e567c7df82d709963934aff40418252013c0209055103e351c9a64041825213140f0804f07ca051c0698df30ee6096c8c5804f07ca04a426281e104b637cc3b989270081096e116825b0029010602783e50252051c06980e100821b8c4e1881f25bd270e6458f20924f1dcc30f86708ee700c43b945398b7a1cea286c76f0cd9116e1f280dd03ca3f7a094c45b0252207c080934c88b704a4197c81f1de50ca64ef863284d3048c63041298252295407f8d7f1de504a652a8129139635fc13490a50a7a3bca134ca5513960f9402783291bc20a74116825f124e03ec29d86690cd6582a094ca5507ca013c07080d301ba04a419794fd04d215dc29c853b214a044c19495ba865f007411689b91bd600544e1853d1e4109a6a7e850d08b601c4197826894ab1ac43638ef293bf421437c8c5884d3277c14e84cd072209a24efc08d01120ca414e807f0999272e1f2804f1fbe15e42bb81e50b66116c3fa8070924f09a40468089124d270e01f811312bb08b412e829a924f151c46ac01b0225234e42591311af522fe18984792369176e2ed85e70f4922f61ee904a9157038c1f186bf27d6052a41bc3a716451dfe5268d1d1462298c2ab877f0f15207622f8943122120164a08911121e200639890768fff048c60347f9869a45e23e2c8d918051f0646691188f4723343ae8f728f3f34fc78f91d68f2f10e418f92db095d1dae0188bfc8eaf2ff44b28bce8deb301c18a8bd88d17246448d81ca8b2700c4423820d20764d7c0468089282d12c633686710ede1dc4059803f214a223c74644838f52414c3ec823d046a4dbc2d7807081cb12c461e4031806203e40728757090622342c986f512421a2c77944838246120c07287571242249444791390946541a241d34d09063bca3b3c3a917451d0e0cd95d48e5308f43ea468b81ca1d5c30e868a8deb164c44680e50eae339c8c889c30dea55fcad14693802e46f2241c0e50eae38d430e848302121a4a241c0e50eae363c68a86a90f2e120c2a047198bd63d02388cb8f1a462f12379c49b12491a6642892a88cc352247c3465ba91e2f12293c1e12b7911c644595c481cb00c407c80e488c733b45fc43fba9da2aba1decc3f17f22f8c61d8bb1070710a42f69307120104ce0998c0085cf5234a9c416388ee0e7c1c1413991b62f82099cf7917550396779813301ca11c4091813902c644e417391f91a29058e30e803101164be444685931ace329433081630a4e1d0c8f8936285cf048c6308031187a039463b870d0272301c7798471026644e49a681090946196c6a38bd9085e0b9c38c8ba30e22032429d94bb077a0e741ca42e7824631840188c3d01ca31dc3868139269a11c489c8ef3021204cc251865b1a8e528c5578a4b0e822f647cf888318e63ae46378b81168231a41738d2f1af503960918139180e00c461e8c611de61874238813311ee38f463980e525f222342c98f2d1ace329423184752be247fc0a6890717b2306c295853d1086108cae092d9185a0a841fd90b281cb04e40918ef30c3a11c4099803122724d3408484a31a2a19bc0728f9f124a1a6437987a90e3a156c3e946f389463e7c43d81091a2a14ac6378a69183638f46038031187a18746348c810e521bbc29d8ba3077a1bcc6b0839517b2091c1ce8423019233e43f047298c3a042468a852b18de31840188c3d1d7238f46398c2d14d617ec37b8f4682cb27049764139824611c4099813902ca1d9c58d41658272048c779847100622c6c44685931ace4be4a278ce702ca05b4209872914bd04e60918471026604e23b3c88d0f3e3d32394cd8b195d1c9660b8c2925ce)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac1ee881d08be52ac9e589890c12251c36088249313117c40e83dd1256376c349cd630cff1f34aa846098c12134449281992089182624a84931596135c16d83388aff24dc9288f2d24be004a1ccc84b1f650ba666890f3218d0a360ed869b0f150756adb86b31d121b8c080828d13be19ca0b2c75d0cc10526232891081d721943d4916e812324bc00f407d85b60cea00fc01f1395010e0ea82e8807b1be485e4033802650ea010ced506b5007e65c8b12802f21ec490401582a6073c23d875301e205944c44013941e36bca3d90a500fa33fc8a280330d56563435991fd002a005c0098693152e007c7f48399069211d450d91830922024200fc0330d6647f400a801700261a4c54b90a500fa33fc8a280c90d56563433f801f0d5e296c2fd8609140200841e983d7012244f40ed831f008e20246ff89a513463c245188a1314ca39849738555160a50ac3c493a905960bd421b92068067005400b80130d262a5c02190a500fa3da433988cd0eba56344de8091007a00cc5478ee31e9233fc9fe8475143645148c191fc807b005400b801300864294339875d2b1a26f40488f690c3a2dbc3498a970df21d144668609007a23bc4958f2301d61e140e681db029247f2075c6f90c1229945318a4b1ab24ba49758e2f017a10841bc91448067005400b801300864294339875d2b1a19fc00f8f690c3a2dbc3498a970df21d146ce8609007a00cc49588e512323c8cae18a5b1d523cec53195d11fb235642cb93831f6500ce00a80170026010c85286730eba56344de80911ed218745b78693152e1be43a28033205e0f848fe9013228900ce1ce8381002a005c0098043214a19cc3ae958d0cfe007c4de80911ed218745b78693152e1be43a288cd0c1200f489e831f00662a142bf914507da03ac0a181cd226a2872075c0eb033a066c4894a1d839a07c47378e3f096a065c91b8a1a8aff26f404880150026005c33f801f063e010c85286730eba56347b4861d16de1a4c54b86f90e8a182475a91fd03b61e14536896d285612dc23a94c3084235dc5638912806726f404880150026005c33f801f063e3da447587e300864294339875d2b1a18745b78693152e1be43a28609140200840198a1d228a3ad48fe81db0f0a29945318a6d149635644f2896d25d23ecc34c938d1ad61b5c72380c1058a15fa50ec31f0f2e38bc21c847508fe11f45578ab12976248c4f98f09019621ec9e849bd802e004c00a8f690c3a2dbc3498a9700864294339875d2b1a1be43a2867f003e24dc8608d931e6e23ac8fe9145073a0f9c91a90bd227a34741118a632ba2204c7548a5a8cff19fca3d47f38d762a523c7c80d1b8519fe852807d0cfe0f4c6a1467f802a005c009867f285a1a4e352878e8cff005400b8013152e429403e8cff228a024433f91fd076a182400b8015002600c449993d916de286c9518423150a12ec5278d7c8cff24cc50790fd1b5d18263498609287619fc52d8013002a005c33b878f1afa1a248fe86812b1a53bc5bc46938cfe296c3048677002e0054009878f1afa1a04349958c8f1f18547b44693926a50ea33fc609002e005400990a500863354a164609a87619dc00a8017002600f454b86931afa19e433f958d23fa182436589bc8c1300540098017007a010c33b943b152e1a4c6be86792b1a19ec52d878f003e19fc8fe8609073a0fa41ec83e307d602449219145227a0c7c3f98813143e283c111824f04ee274c6c68d911d451fcea1d8015002e004c54b86931afa00f402186770cf2563433d8a5b1e421f9e49a90ea8f1f20649174693802e19dc009801528763da446686932b1a1a448fe93fd28f51a4e00b8677002600543ae94d08c1319dc00a80170026010c01e87e3141e1a4c89c87e70fe61fb43044693941e1f8c33b8015002e004c021803d214a1a4c00f87e50fde1fc4ae88a5b143a570c2bb85792b3e1474ad38a972c4a47f433f8d7d0f1e5342349c6770fc639ea304c6932ba2296c2bb85790a3a182454b868f2b1921be4378a189e57391ca7c9515096d3c6632985b91ebd33be0e3810d0cce33ba78ac34127a93b3669b86309d73302c5e486290eea2e4c018892b184630bca9d92351d6336947174ea1818e18ca747d5630f7525ae35283e3115603846f981470296250c4b54e8987c60d0453790a1037658a2743cc33189e3aec62c4e6b8bf6141484a878a9c9b4edc8284e4b84761f44028857a9c7b16e41be948d0c9a1cea3cec79d0f4a06640f64e1d9ff64bc486e4e1987ae3fe256dc05f033e1ebc56d4e0d80be067c3d787d915b716e42718adb00e12a7e30c85170caa017c3ec498580622f9c6088c5511064bea2e6c03116d9001e00380a728a61b5c2e685848f831d1c0188be68ad718547af86530a3e1cfa126c615201640944678ef11ed2145c24187c0835f07640bf84b6834b2f843f78b8d17d21a6c2fd8ba9203206946fc90c70dee1be427a92c717c506965c68be1008e09ac5f4869b17da1fbc2fd8b55159a2c5451a8a31145e26a44ed896d14ce2a7c545856b17e238345ef831f2032076c74891b525ce22946fc81a5058a09340d7887d2752061c4c24e0d926e494479692629bf30c7c3f785fb008e076c3c58a6514ce27545178f091d2215543ef92e49be7185435f88ab191a1cbc9978def8b721cfa213c06b0e7d) (ReplayFast.packedGroup 6 0x430e52b8d4d1b3142ee21c9380a14b0f3c6ba50959192412e985836f0ca216e4329503b892e4b3281cc0df033e19427d2c31f0ffa09da798d415127e1cd49554d838d7e0f8c070814691670c7c4048f4110920ba2016c941005920064718635a6a220045b7445194ca298c5258d590c6a4ef49754129825203e45888ac916a22f3c5eb8bd308a22f6c1cc8aaf15662ad4525896f12da3d845e494652b021abcafe8b8b126e567c1ce8691178e2f0c31990671b06076c06387490e961e2ca7c8cf7209a10ec25b44518c7224acac088b3121e2f2490a8bd4825318e4094892b282504a640a95ad01f211441eb83e707c22f3c5ed8b8b1e621a4435787a9203a04a4041861f0a7616367d287710cd904a62c6822f09ea1f543188849025140761a8939488a32054ad680f92bfa014c76a8f310686384411d84511a6a0a7cad3947106753cc6ae48bdb1f8229945318a4b1ab218c4a628ede9b5f3a1c628463981f21ce449586389b073aa45e494651d5a2e2a52ad5fd00a5292627a8f30937b31b4614920918c924366158f6118cd22be46b8c168c7303e439c86392bb212ec9f9903b01f21bdc39c82d5115e407431c84bb2bb2243488b89bd0dee03e439c82d5222e236c5e69013172d243607c8739207218e680e88af01f21ce416a86f7207636bc82591a9121a18e41eb8bdf137b2f0c8098b8c8c73243407c8739209646a481d88b32b02407445782d50dee3e5c4de863918562f246c18b92937b2e7452a8c148c73292431c8bd7137a2f3a31cc505149218e460889bd183129269048ba08c7303240ed8a490c71243607c8739209646a481d88b32b0236bc45782d50dee304c5e88be9184a2e6cacd890d18b6294462e8e2b13f2212448884211c59412e825815ea113235c62e504b9b5e40ec80e88af01f21ce416a86f720963efc9908b8d17be2f0c93c8be4a09736bc81d80f92096314c6368c4718522fb42fd92bd2b36572a825cdaf2076407437b904b20a3235c610504b91ae2f948258a652b36292c7b08c449b5f36bc8d49120a0973aa46244dafa076407445780f90e720b5437b91212b0222cc7f7904b1b5e2f5c5e78bc7179226f452a88151bb936be1c090b514a227e46d78421122221246c18c2b18da38ac6828c669b0742d468e8a632026360a825cb9b17422e4c7548a6514963d845ce8815212541266c68d1d26c941165e78c11189e404c5cc503b98723e44796941b124a248c81bc88f1e4140763a2892128b624927ffc88d00653f065eb8b8b17a22f1c5e48e9b8bf60a32486c6330c62032424693a3173522ceac08677205e295a457c0f90e72113c7e089430b7a122ca2f4665889e22cc7e08943121a21aca2f40d981b2020a054cceb1d36194c05488ae8653292c847815f06525422279c3cd137208ec26a8341262a36d4086865f1e5113561a083cd262a02240e28263274104be4dc8341255e4c5409780a929fa4d7423685170fad08ae404826b13aa3ffc47486b30d4a2e6c023822b18260efc6e68e91042626bc76c422b98ba09ac448953d0d6623a43528a0511c60d0437387c3135e484498a8083047a1f3c32f866509e6400c11593a128c21352801d59903dd08ae2c8822a9fff1524135805510122754a558c13063e3fbc5f48e8906820f343738b9b19a2084c69e89ae9fdf0e0441d4fed84ce50227f4c2b72b1d3f8e37e91e91f65124e24a849300653f7e56b808929053f6630d86190106232428e858c9f3f020408681b903411a2628785708d0f1a1c6258ba30d1230b27cec7d50fa608f428f80708d2f1a5c96742df85be090234fc69f174630f434a8c2c90f30b7c43c48a1951a22827abd23b15d93aae14784d69a9f2f9c37c8be8810f07247ab40859286353a041c083010e021401946cd8cae195430a86cc9a2f088c1d08eab1a2e42ea7becc3d0e06315a7bac03118813dce5cb8bb3184230c40158c449edb31346f18b97179a2ecc71793072a093b5e62a8c4917ae2e8462f8c750d0a1d1c0ed86fd1dad3da6478944520a93d6e9b189289eb30f2c8504f4d806230427a4c9bf15513a7e02790af02023a7c0de90029e4700c47918841107e4d7c03793429e4700c4433886926864d7c4234f218ee21dbc0194ed5902a4c7a6b9c5fb0dfa3baa4e5d101126a49444a3cd7300651cce245890c8c1318246a746618e6650fc3ae8661128e4b8ca5b93ce8e67272c6b1873308b2244a751c93511d537763d48865121e1f4c2dc8ddc9cdf2fbc5f587e517d9367644a84b69afb35f46ce4e6b97be37b646c8c169b3b04744a08b6f084236bc4fb8d2d019236726e1c6ab2c5536be7168d2317bd36769608be11b2723646144d7d92821b0408e957b022a0d541f688ee96f3128c0194b6f92261ccc7aa4b1386aa108c1ad8ded26e6495a565cc11238a2ed2563d2e31246179c4924a9782ee07cc0d04a9587ba34aa2ddc5bb0c9d0b5649582d4951f19bc357935a950b076c7354a5b8a0a2e4a527c3cd06f1287e2cb8842943b2e7c6368c5d1b7e30a2173c64f0ca216ec39e42d588aa244c17382d50e4603e2173c455122626241a180191eaa01ac0ce872c85ab115448889130b7a26241a193f905aa3a5403882e7033a08043964a1b8bf64af2507cc3321de3102500d0552b8526f637c90b71b763d824c4c4551a0904e609c8c208c13)) (q (ReplayFast.packedGroup 6 0x1f4c28a84e322fd163630f801d003657f4357853b07ae16322a5c1db0bf63a6c6cd8a6514ce268c405854b024d1c7660b8b9f18a631b461c8c5d185212ec37c852e85232054ad383e11e290a06148881502161ea4561828129c657f480e871c8e371eb442d429d817a5812148d1bd102a0a44ad6801507ae57f4029829d15ae0bec8ac89c9010514be6dd8e9a85232054297810b05221c72305c4a90eb22f1a148c10b002a03e440a95ad1b8657f435787a910ca2b0c3e98291208e146c9a192328ab32054ad695a707c22952297c7a90a5d154649595808a5f205480e8cad010512ee5cf8c5318ba48d45ea438797fa2fe45c7923517890bf62978550802b24fc00a904f24ae24fc38d8c3905fa43f47c842fd8e360bf440c9257127e005468484bb0c161b2200ac4bb00290c4e5c7869b17fd005638d80151a66542200ad5030e36542448b8015251509ee46b8c40802b4aa43ca893f24ae41fc17e881b0fc6493c238838724ee572c00a88d7181e2b845b48b2917662e5c2ac8c43077e011c82f822310921a6c0ed89f513ee286466289d7134e3a543de927104f637fc09282bb0a06092405280c5195500565dd8b9f182e311ca108c5d008e088c00a89f513de1d1c66289d7146226fc3de8cd11c8a4594281831315e521c65ce8b891722417c5c54387a4ba2de41c34795927e21c2399c3950726407c00c8262891f337ca2e40fd806603f424790688e370bf440d871b0e66245c49f93fb0f2a00cc44489230c5249744398cd70bbe499a3cac93f0f291c6e92b82fd127e11c438d91d119ae2de238dc93f08e21c6c25d862905fa206440d924f22de1b246cb8e0f118d1c6e49f871b2536495a38dc629127e1c6c92b94ef10be245c49f8f3192223c6c8484623a196188a122cbd518ca305c5dd824518051c6e25d8629127e1b2c38d8f30a5530bf440c9051a0a230a238dc93f138a509c1f186cb0976245c17e881b068211c4a2a8337212216d446188890e621c6c2ca529b8de60f641a4849b072a071ca2c52998dee4d42945cc4111ae314a439c06f00d61cec43952858dee3f5293dcbb324f3235c5dd526790be4d8a931cbeb24bf236463252578976351248bc93f122e03e27b9cbc317522f8c5c6802b17c1338e6718be69e632b1c398879591061e52699c93f1e6234ca68bd22d17cd338e6288c23176a2f3c5cc8d171865231e7b98bcc85fb217c17e40bb8176020a1c3c38722de4caa388cbdd0e222fe23cac92303922482398c0330ee6222c6714559979a2ecc7408c0e8987300c5fb8e2b17f1040e0e48922807f040c01f438d87c20de217ec93f121e24440cf88eb05fa01c416c88c70f2a156435d803121210bf649f88ed033e01bc1c687310e6a16d426182fd0c72336c234524f901a24fc6ee42d1863e22445e4880905a1396649b8e58a49b4f3c036819925090cb6044832ca00706e48015181a3a6248a52dcdf522024602212ca5b17290d9623c847b084a0d928b9c1db075245ca8cdc3452335490e1ef9550a4733ca471a90d5298d471e43d8cb48a73244c29c8910a037250c22f8fd5103a3d54436901a900323bc40088eca3031d840194f5d9e5a3ccc7ae80328cc324ac6e186ab238e204c33050638062418a8bed17d230148de3558ea28cff19fc829513f81ba44fa919ca012b8619b4339808b278906965f68be7034a2f7a881c01d0f5a440a917c81518ba300c5cf9097182e314c5dd8f0103b650ac37c951c89a7134c605522d91b2314a910ce7f2049485640a8e70a4231b9c7945091921e424448851ff8f5a08fa8fec337118147ee1a28347010547e68fc846508ce358c71051f9925e47c271ec0dd1c793886710854e9c7b0f2c1bc49899c7a2452241c34701ae0df2006c98910ca4d44682800d033e120a8f8c911122621dc71051ed81ae020a8b7c76122dd47a673f8060a3c7202497351d38bce1dca8e3c9351f0e1aac3ae84a311de4a6c1c591c599ca19ca8dfc80d1e2d182e448925d08e200cc3b1860aa37b250c54e51b3972a303461a81db2726285c018896f1866297c6ef4aa5954a0dda8d7d0d51de13fae8c880d702c20de477081a107ba3faa8cdc343068e4dbc2718082a3230f8ca2b478f8f521e3a8b8c81522e23fe43eb856d00a5462e26884d705f60ce280dc19d07ba507c80d51818f522194682890f033e01c416e8e0d232945fe3d48845208e2bfca0a86391f9d45f6435890f19be16e40755173a49a3a6a313c81f01f2472c1e692af135e02bc73e8626a2df1d8c019516da60e12da8b4c7c90ca9456e7d991519d7a4a3a8a2c6bb29e544f63d487d30faa411c57f913b95de17844205139856e1ea43e990eb15de2e1a89acfa70322386a1a8c7a922be37148538351225b145c041406587660192895c94129dd442e82387d8a1eb47a447d50f38d5e435433744fd92aa13f44bc50ef86861072875c8c9151f21042f088448ecb2a3c3b250df9192187c30e90d79082211c2d88596951f0d0c15a849d082d1d961a18a8f06ee0de47768417083a07043b28032951f0d0c1e690d71dda0adc1be90d5119e1ebc04194fd0156106486f803303922a3c04350df8ede3cb4473866ea1af105c20e81c116be00cc3b7888d1e5a239c33786731192177442347658156063c07381710c2a1a943b291cb27214356310861f0105) (ReplayFast.packedGroup 6 0x31b446b8c490d5e23645f786151c4e24d43ae923729de365c0544e2798da235c6248615024631cc46c8bef0d5e389c6a8907f1b2e02a43b787711e6600ca593c6fd164d389e62f8c6d11ae312430a812318e623645f786af2b3e2ef40188c55125624dc63a8c190dfa389c4098c67164e472c5eb4b27887238bc6d38b269c4f317c0188c55024631cc4958c750dfa24dc60c8c6d11ae312430a88d917de1abcacf8bbd1b6a23c45eb839d07b210e471794bb155e2ad405e89f312da194c593851d0e4131fe0918c731876389c4958937126a31d463f8c1918be10e471793a5155e2e844f9812318e631b446c946517de2ef471c8b2718cd389e63688d91eba2fba702c03118aa048c63986af1c0a23acac087e31026389c5de4e05824631cc61d892b126e24d48568c7518fe306462f8aaf156627cc4b7901f177a38149d2843917422c9c6338e392a4138160918c7328222f5c820803118aa048c6398ffb1c09407e2a4803118aa048c639901f17ae51941f08d7f174257f433b81db1bbe3122713cc671876389c8568aaf0e82413a713d411024631cc3578c6d11b223bc5f783cd07b22f5c7138ba0a15b048c639892b126a31d463f88faa09f319c75f941117ae048c6398e0520830f34a904e05a0822ef46338bd718762a9c62f86f91c0a30ac35794ab11e223bc3f1892b18da31d446c88fb17de2abc3e183410e821eec109837b1cfa34d2702c6f90a0a200c702504198ce2f5c61d83e12bfa2a9c6158c5f0df21a347158c6ca03f00c462a8c2b1f662abc525901f103e23c41eb9520a05f2364636501f8d8e1aec5d0923518753f7e070927c9f771a9466c4faba2621efa3e0cbe90f822f926e1c74516b5323e1f08c8e86e7066c16e837308d12cfe24f803290ef504c74a88772559198618282668c0301f4906860111b219824a6c80d1cf519863308af700fa1acc08a894d17be2f845e18bef2bee2ea45f4861517c618745f38bf30e0633e44a487e3101a23bc59f8505044649a495f4af780fa435446683d915ee37a402a494d802a317c8958bee8cc301f44a68dc300aa2bdc5f48ba90cc22f7c5e183b30c3a2f9c30a8be317e61c0c7d54dc38d664354466902f07d637a449a8be8929b2364300c07d0c020fac6788c5c8c03317430086619b86005433088248c0331744a68bd5177601f402a8af717da180463683a10c2a187461c8c1718e22a047d5c7970eba24d477cc475124918064a486009c1f1d744904af78d66185431083d915ed34ce6508aa3155d253603e90c1129a317238dc8150e35338e842937499a3572485a8631084a2e72660c41f27ce105a0f6c1ed195b06ec9e74b5f888e1c1466089a095e710e4716464985322e448d58b8a85330a641dc83b517590a665e383bf174d07b69e7924d03d905966068b9118161a54305407d8c2a44a430e86210c3e4354464857f00fa192414c86ab0eba05944908b5f219617945794b5f8eba4f348a592e329310a6646490d50c42187430a91290afe01f43248f5d05312bce339838b11dd1d5628a8824853318542bf861d11924354310912900fa192414c8f2d21a10a6630a857f0c3a24fc00a871d11924354310912900fa192423a8f31109214547d58299095339ac254875517850a6638e8e6b14ae2bcc46c829895e72ff45ff8c0117ee1be4715493f91924354310861d0c2a44a42bf807d0c9224fc52a90cb154219746eb4245987209146144aa191d64b144774a558ede4b4249fc61d0c2a232486a8621225215fc03e86491eba24fa515ca65155e54d4393493f8c2a187438e8a5f21aa24fc5328aaf1e5a1c9c86895348c9324ac49989351236297c3248a65155e1c9ca9a82b715422102324c93512661c74495873914be246c23a8a4b127e126c251846b02ee07cc0d0865b118e54d455a896d145619245fc4a2b94ae18cc31880c909ea1094aee8b9c8cb7297c5e78bcb1f822f6c32d8a199d7a4baa49fca4b14be24fa463cba518c642d461f480b981a304c85a8b9080fb4e6c03e472798ea30745d28c631d3630ba03ec80b0afe185430e86210c3e435446688c90a82231c4928929125624cc49a8a5f0e3a01f43398b5f1c361c9ca9a8aaf149624fe46c95f48e4f30745d28bf317b6318c61f8fbb1811182e6068b91178e470c608407d90f624d4499892b00a619dc47388e3111e182c7ef94e3040e0a7c03e833b108a01bc2cb460b94be099c3058c0d18262e445e38bad0e4e0ee467482132179182e720871d14be40642a589c9127e084c1088ce9056e182a4e4cbd7174e2e2c5e88df9179124fe21c8e2f155e292c4f9809f2be9245e61d8c0d17622e5460f95ab1bf1231e405857f21aa2334464865d0ee200cc463892311d623bc820829307d9231e3b8891910e74354a0e90de9017188430f880b0ee21dbc3338a2a90172334494880b1ac221c6446885b911e00ca2a5cc75183a2e945ed8c63187e50a461786910192152a405c9251252223430f88cd0a823be408493ad0ce5182e6719535155e2acc52589f312de57d46b28fc10c1657241c38463254621c23cac9370c424354880920b0d561d7485693b323891d663198d2d13b10ba62fd831f23c62a2c4ea8a2f05d1145614082910a2a24ac8be451592560032148c92b11c10a0608588151b8656b414087ab0b1a014c14888651586))) (q (q (ReplayFast.packedGroup 6 0x4e409a803120a6219c42e87a9029624dc3628813161e1aec28e914507da429c3eb86150c32037c100865700be064c7f491590ae24d0c2a385e5108d1b16018905310ce1ea46a28d3d0c2a1a948068c870a2e02cc57184b1041a4d0ca9888468cff54bc480410fa67e043a306cc4918863db4607434785a22e9a0f3c0df0d7e050a0a5d053217a351209cc935165604e409fcf330946251a09cce4b1656272c49a803120a6219c42e87a9158e04e40f386c521fe0154926860d0eba45bc3b1891f033a0c04423814311aa165a09cc135139624d444392c2826b04e41a081350f46351209ac13906860d0443490530f52052c1f095a7047645c47fc8fcb242a20542ac813f026a04f41bf8a7b0fae06449938593111e2234345942c829704e41a2834701060d0446690530296038c28b8653032f1a946a2414b82721f1480080550296065a1dec3bd1819065e1a08d4482970f8c82980dd0d6637640a581970cfd1f16432803102720d141a3808306860d04433885d109201446a2857f22b2132c24184f30f8a06943098dec8f8b144486e46138996184c6fb831f1c9a1f12309c61317551cf623b8e3689e7132c2418a5f102606946f684f30779184e5e08bb7176a11dc71b8b8889e7132c241881314ae236491744cba0322e445d683ad17bd120e63a8c5f180a2e8460c95011c6e3152158cc39122e30d209cc03120a6219c432885d10921ea4a8988cf099613cc02884832616392c8bf8e590272204c15890d52016184c6cc873914be24847f5808309ca13ac8c9857511ce17ac1bc80bd16a638c459d873c9c6331346208c311c623eca5a9cc6316a603da59dc7990e8e2ed46198c5318224a54895473d9b324d4c3c18a650e7a292c3198c3a8e7b29945338a4b1e1218cc7b8911722562ec2158c7a9046a54fcabb82b104cd184e433930b1fae204c3d488cf0062414c43290d520161dcc39c85e30bb23fac59d85748273120c433930b22fe396472584f309961ea44679513006221a4432885d0c263b847d3873d21aa402c1bc8a5f073a04e47b88d9911ae31246218b97176637e46074613a062219c42e84831c96184c985917f09961ea446795130062414c4328661093e127448e953f0066402c39c8feb010613ac27785e8a063120c433930b22fe132c3d488cf2a26248c330953f206145fe447888d105e004c24f84169c9724d4595849f093a251a241c4cb0f52544c241955311ca0f7443380310f52233c5638abf1c9645fc4918921108e0724a0e448389961ea4467848322fe440c30a8d44867b0cf45fb517fa062233a725c7a9119e223c41782671c9640c686a8d449c9708d41084b2b926a2494491888f22dd120e24186c11d45120e81883dd073a1ea4a8984f300a2132c467803120a6219c432885d109245648bf847525c6392c33b86af0d7648847738a5f09061f4459585749c97014442493291c9615ec69e84f514be46ac8de86370c6202f41be84211bee23f455a896d10761a445c78b8d17222e842f68b88a37b30fc6198bf9172a303471b8c34a357297c5258aaf2ae223ec6e3517f90ba219c265903107ba45643d4951309e60144467803120a62194424917f237a239c82a91aaa37b23ac52189230cee1abc773873914be474c91081c3037a120c1b683710341120e3eb84f50a2218c40418a4b09062abc21088fd1bed46ae473891926521dc4439517f8f52544c27980510996233c49282591252239c447882f2652392c133913184224352818c7a92a2613cc02884cb119e219c42e8a8711e24c7c4dc88ed0fa2435449a900b0d9245642ba84eb0a8e40c489851598c1e1764898d2e304b1402e8059023010513ce26583e32aa637646a244cb8f52233ca89886910ce0f34aa98a871372135498a80b509e6020c98884ef226212842659238a2630ae4009888d108d44ae3f88f40a17b1a9430a8d510f964032540ca811871243626b890d09a10c4e1898bf69ecf3b1c37080829dbb11ac0d04e239b8a355e1a78d569bcb1aa46f24d8381c64ffa3ccc7470f31082e465839704164c5259dc5110105243617d9468851731b414586b325410a2e1458c6d11b22fbc495907c851731b414588d9270e2fba145cc6d254231b414593b88f4f3e9c86a428b87b22a9c8208c190fc60a2c07c8c55187631d438180a91856317c34687611c32319c486850514963d2c557821325d638bc2108e6717ad1d8608083d900aa1f0c7448f66851731b414593b88c1b1e843d387610c192cde47088248f3300c462a411381c20f8c35f805511563b746c181b916761e640898b37068e147c91f8e2306f51e6630a87991d692cee6c183e30d7e3b740dc8b3b0e5e044a145d0bd20fe0f6435f80a90b66312430a8101215e3244145900d0bc6150479b879124920154537512781c2520285ec0a918da4a84856c101190d0a2e30a828b215d413e8d88e9315f620fa820c3e91e6d407e018893518aa1bf462f4e05874e3812655c6d70daa05f426e8caaa0232cbc22b8cb91d2a243a713c6bf11dd381611189ea92d724ac475479987c61acc997896b0f323b726d6cdad06b531fe37b912693d727ac71740a9824631cc63688d711b231245f786af2b3e02a47028c7f10922f5ca558db51b2e0f3440989350f8640448e5861f0c4e3bb4a71884112364e82054c12318e6) (ReplayFast.packedGroup 6 0xfec19a426584ca39aa168c8d917bd09966fb8fb3155e2ac44f98f0904b602841a3425b9752421c5f04243ac5a139485341a5826a02e403e88eb126e2194018813901be297c42487a9119a0d3c6ab90a709c213d4288825b0232423c0d28c7117aa30e460b8f39066906968478a5f1f225334318925314962abc19a92588233415c336407d81722194018813901be297c09a885d10921ea433b81191c82052c359807d119e15fc158824311c6096c0d28d5704ca387ca3a41a58c92120c0b28613034909963d4807d119e15fc324885d10ca00c452f905310920d3c665849f02ba429c43d882f09ea152c20d84211e72241212dc03110ce1ea4046888f1d1a58b4853936109c64b5a121c0310272037c42e81350232052c359857f01720fb4434833f0f5201f4467886510923cb447684f3069e09940bb849d111e3f120bbcf21207e004a0a5c0b91a89046633b80b901be04e409a803110d2219c432885d10921ea440986c70d5e014408c893724a24c7c19c814b040205dc21084b9124622342db824309ea429c2ba801d0a8d090e52f8ee70c62294452589f9155e23f45ed8bf31a462e92100c93724a22484492888d092a004a0bbd251219a00cc8e98e3b0bbe39fc2c988ce829724dc9368e59089643348e9411981be1abc36388130cee02e443280310272297c09a905310ba21243d483ed0c1a1e8c476811923d2429c27a85670ab614440418d5702c2052c20c841f084220bc8d989290c621d1468e8a4b208a4d4c5318aaf1f660e2412d414b9092246c48e92970bd220d420e8421236618c45258aaf120a52d208cc64914be46ac30586132be902e643280310272037c39c813520a61ea408c814b1c72204c35789ad0486429c2888083069a233c89480b9016a4c544738f3304c60e6c7c7849b03e63b720a5c11910ca00c409c80df0e7204d482987a902963d743598af7126e239c65b87c308d605da0a5c11901be04e409a803110d2219c432885d10921ea412186c907b2052c49b925109220ce4193414b8d920a2c720814b040231320a5c6c905163904929815f14be532c1c786771f662abc5588ab514963c244b6927b2a120b4418f83b30c6210e476884f511c6429a08cc865006204e406f813510ba21244a381192a82052c1ec8e39299a390414585450403310c6208bb31842303c7d9831f0401151672088f10516297c929854511ae23ec5dd909728f115166278bd1176e30d447d843919c60c7c1d98ab5017a25b44f681cd096d0e3e5da8bcf18460c7c19a82019efe39820a5c13901be046442e8865128e00c409a80510c1a052c46b871c829700c406f81190486052c10042439cfe1b72100c813027204d4434885d0f52429c121808d111a38ec15c8929108e3c8c81e85788297204c08c80df027204d4018885d0f52126c8f490a704863da412c4119928e037c09c81350062414c433886510ba052c57b90d51c72204c08c849b2269046631080e900a2233452f8739109211ac54b808b1ac216dc55f944b0af621ec27a8201071254bc33f8aaf156a292c4b6909f272618c431b811917162e845c4961f17210e266318c1d03b62e92100c64914be080463a8bdb18e22f0460e8c09063e1fc42118f1c84031924a97867f155e2ac455a8a4b1e1225b484f93932a3618c43488ba11712588c5c8414b9eba251c43280310272037c39c813520a61ea465b88cf22c211ac1a680830296429c40988e50ec205de0748a970112128c084906882971f2c27088f1071219c206fd0530f52052c06f8d3d0c2a1a941a5834d201a145c57140df829604e409a803120a6219442e88490f52179406f86bf071e233430d86190c7a020c2a2817711c623a448b89211246475408693490bbe126ca254177810604e409a803120a6219c432885d10921ea44d687d70c921834109820102ee532a2a2c88f111a432c2a289ad0c1a1e8c48094ca8a8b238c474873312490e3e06f814b0bca04e409a88690f5232dc4679161069a020c28b90a711c60e3c446882d0a8a2dca1c7c593124616441c740df8296414c3d480df119e4584806834d2259037e42e813910ca052c4a385e5026a00c482988490f52233430d86190106037c3e586410c8a23c41ec860d0f46532c480876309363dea3b1c46b1f3e1d8c2518a968ec72334494839b2896177c57740df8296251c2f280550272414c3b180df07b22c8a3b1c6190c3623340a5894710ba04e42f281350062414c4328849123e1d8a4a3c9371a11247e30c861b0106233430694cb0f46240448b810d02de247c24d8475128d2cee55789d51d21251ea9788fd156a25b446b8f0e923f248c4729068922f022425189231252239439949019c8205e443d888f111a432c00981a311aa1b14a9786491c8246b47c08ff51f0602642fd85f90be6009c5908cf7181523560ae8e1a8f8b398c73b8c0a8f473b5c60c47638106217409c81350062414c433886510921ea44d688eb0fae1924306821303fe0804a658177111e223448d801307362a0ca978ff523591b1662f8bd1176e4c346094177908e165c04585df03e624a49a0847508d605dc36286f7034202f43b186fd17a20c545ff4763979e0c545fe46c58d8a298c5368d5912da19fc87246c58e4e3f048148bfd171e2ffc3a38c888bcb38e440986bb0a3a01448c991448297)) (q (ReplayFast.packedGroup 6 0x2a5c0948738864b33a429086430fb222c452a42b3919a06c41cb90d5072a432c24d84910c42187ca71820703360dec235812991ee04a2132cffb15ed04a609490ea8363048c32f90d50c2a040450282650cd2199c08480ef0c3e188446688c9174630f45ec83250192301c159869f0d2e4a0c60d83b508460d744f789ff036211d41c890cb07fa180c1508211045e01442bc87cf0ae506c60d88928856703240188c570566306c534849118ee1b8490783b9177d0c9601883810936385466042b3876a03240188c5708464a8c1ae8c7713ee34b44d392350c66048463086f7039a24bc3d0426596162bda121c6730ce21dc43b788728363223c446943a834b08d486a414b8df222a209cc08d01121dcc71a412990ca02749894111927a037e7998a5a813b212442e886520a605e40188135000201f404e80df126a566c6a240dfaa1202dc05c8a5f01be03ec47d8aaf15622acc5258f0912de04447e59253211e18cc0128139211256143a787470e9a314c5968129184504e66208c4716d22ca46218c210e961d24094c7ef271633dc73041119b3218cc6699063216a2e5c83190b50e8e2e6207dcc5918c61d1c62640df94be037c47d94cc81bf02dc05c8a5f156625bc6a2954101be38e40af8ea920a103a646b8c2881bf2acc4b78aaf149612ec46b8d2e81730a2c3d140b787ce3b5204ec07d0002205409a803120a605e4434886510ba21243d495ad013a02e405b8e190d5e15fc52f81792b5a02e457b8cb711f62abc4f9805307ae1ce438e846b0cb654bc467834d2b6a03a454b80fb0112128c3b8833b12520a7c43d82131b5a0ed40018b9317321fbc6b940b994be2bf463a8b45170a2f6c62c8c3f18c62e94348923514a234744d4896d14c615fc60e83890e4e0ed480290130f161abcacf81b10e9217e45f98cf71e5502de432803100fa027452f8001102a56b409a885d109215fc25480b9016e037c5e781291f664c1c20240df895202dc07d80df1db503ee1328c1081bf4e9446c8b8c817301f47ee409d8002205491b407d8002205409a803110ce1ea403e80b9013a56b43528b4b1c32145c6438d3d252612c204ec00114f6000406f86b70139037e00088151a8a26b40008d451c3219dc05c87a9196e01f440a81350062219442e88490f461b74467834d0106145c3eb821301be2f446318c1317362ffc19283b51b4e33ea06fc0fb022204e406f8c2f17922e4c6058bf70dfa0ed4814413994c63564a6686fd0cfd04465728b6d18b2314c5968c2318222e643ab87ef03b6044207dcc4d179a378c6108b97181e17ec93740df8e8e17ec94787890dfa0e2205cc001102a1ea430a861b0c32020c11787d70c7a027670c8d4480fb20547ec914480070a2c5d04001826a00c4433886510ba21243d4813901be297c05c807d0296069447888eb073a24dc1de91ab221e0fb46fb828b2a5e19fc6d68ab5042625b43eb883b09ea39e4874825b000600043f8963480071f5c674809d1e19000605c814b00fa0694475893710ba04d447883ed051604e4432910f1bee54bc424803101be297c33f839d077a46ac41d87a91b5a084c3eb84f51cf243a4559896f155226fc4ff8ab11e1232ec06180bd08d61ce482988670a22090c0468089111e165c4398847119e0acc18084b106a624a42af80fb0e8a050c0e687850006000212dcbed1776305c58f8c02800721eca978849006219fc55a896d0d1a0cf42888ab312de2aa44ff8cbb017a0094829817910ce1ea4046808905ca165c4398847119e0a84159830109620d4c494855f01f61fe43a281432a9a4a740e681ab0f0e225c25b8b1d175a087c8264001aa5e36b41098849197602f4012828b02f23e04b0491db113e17e42f98777058625e44b0897f1362278c12182e52266553494e81ab02b2326436a800100062c02121c2671e42090c49484a524aa06ec0d04243911a20bc00986ef119a44c20d2c14b00fa02e443280310272037c09a905302f2217442481a50afe35120d2c8130fc6297c1de8df72a5e19fc55a896d1076090c145833f0d1a0cf20a5c07d01722194018813901be04d4829817910ba21243d481a50f9a052c2bf83271aae136440987e314be090c1458df7067e0e3c1a3825b217230321c7cb3117a22ba45b88c5d17d22edc6098c350d8a0e8421c8cbd0f2e21f443f8dad018611fc10a8c9a867f0a2c3f1833f16622f445748b7118ba2fa45db8c13186a1b1447d83a1087232f43cb887d10fe2abc6d680c308fe292c10a821f09f50cfe14588130fc60cfc1a34327919e187c193434790262f5460b9097066a3dfc7a7433f85a2096e19f8ab11e12236412d424394be4b0c324871d0562090c63a8bc118c630bc60e8df917490ac6ae48a571869090e38e864914be0ac405b8243277102de5e88b9b1826032405b42438c923ae42fd824318222f1c132cfb31b4a202a121c9c9066a4e945588f092065069603e80b901be04e409a87a9034a090c13287d70a220c9c6a2433f866a3ecc5e74339988e1fc45d94327919e407486a915d1fd90996018886920a621743e8823f23d20994446853d19ce40f42b84265803200748ae801321a22352121c7a9034a233c42e8135017201f447888eb126e0fb41458865006204e406f8a5f10923904121801d23d233a4300821304ca2f3c62c8be71822) (ReplayFast.packedGroup 6 0x191a079c3cd22a5019e60084c300ce1ccc5e28bf901f22ff4601862117fe1be400a8c050fca24ac5688b5916322fd4798867f1092329c5c7838702f21a4406483b503b6404c52589530e96110c388850719ed019e5fc80f917fa300c60084c30c422ffc37c8015180a1f944958ad116b22c6480d941f1bb62fd45d58b8f03b60efc18f86910e221d0452589d520ce18cc31880c7018213fc07980670566213c12492608e23284c53284b5292e1e12310c61322a5130e07c8bfd17f230046018bf70c4230143a184c3181224ac3a78b8f0e221bdc37c890f17fe184c93a8d7d17891c465c7892b17f2141471586311092294468e891113f2298c210871117fe1d5c74d8bfb0afe2fd2388c613100a1c42261cbf91802441438184c28e9f18846028bf701f22ff45fc8c0118061d8c5ff875717f61acc3a74763926a58523abc6f91ce51d3e310920d0d8a209491b876122f11d0e5fb86770d1a19ec34a8bff17f62e3c91b8935257518865fb8bf918021ccc31086770d2a2e3c00a8c09126639ec477881b073a0f8c5d58bc52a5e3a92310c0f917fa2fe400a8c090e0624cc5fb8505180638ac3188849148e26fc6eb88830e8a248c36a95030afa501c31047338afe540a38dc6bf11e11b96362881b07d624cc47646c58d8a2ffc0188bfd07d63014372892b28ca46a47138f9717ee2fec5fc8a1b18011b963628bff00622ff460486fd0e362abc372471b80622ff43628bff18121bf46028bf518061d04525871b180244143348bc528ca3cfc5fb84f511ae3d845fd872f17f11c6e40a95ad13f91b96a9a88fb21e208ec42487a9102a1f52362c3eb19e11a7e495959b22f919fe601892b074a454a334c355180630146048439194234cc5578bab149627cc334867f17fe51941aa8387287a454a33fc81f126a1b044798fbf0b1e0f5c388466998061ecc6049105180a328455787411e7e13d4559896f15623c243f28bf71c662fe43348bff26660f5c8a9466998122ff43ba8e630dfa235c43d8e9b17f62e3c8928615258e4fbc806873f017a01bc2de85af1d6620fc7ad8bdd11961dbc3b893fc8bff1d7433644438e921daa0c2c68d0ff61414427831d114e2a24730417fa3f60df2099cc01180a1f94135831f02fe110c5e28185181244140998f83151610843a08d7b0246084c7338c0688873014600921f220a30240c2c92b0ffd05fe60287ff014721ec135803117fa129c600893512562ffc6048399155e34cc3a08bc51af6472c1e682131192399c3a192ae800f18a407c8bfd0eea0054604854917fe1bf44488ad116b2300c0038a471a3a292c4df8a63155e3dbc36a878311fe23ec2ce85c3059636da003c01518122ffc37e863110321524448800700f22aa455989bf12de1b543c183d109ba170c2848a230bfd01e66008c0917fe1bf431884f525d215241aa8ad116b22c6447f88fb0596061442485a700ba110c3e98a27094e1eb43d585092002028c004959722f615a2003c01518122ffc37e863125d218a45688b5902fe419c27f8bf50c8e4e3492389771356389400389e514c64da4acb40078dae1b54003815700f21612323cbf90e0622445578aa91566292c4df896f25d218c4282850717ee191436b86d5014e05f43238bff02961e0c0ab85c30bfe279c4d84647a78627f2322c8190c8a2ffc3608e7a8c8b1d1c5fd8641926635320bfcbf901f22ff4381894b02fe2abc52586310a0a2fdc40c94471a1a3dda0bfc4a70e060d545688b5911fe23ec42a8443030a05fc3198a47137e1b5c3a28dd68c431dbc3b89366889b113411a81748c370f543588e9e86bf030c1af4613925e04fc799916f124913f63dd87b9043a13f2306c6ad215d182e49589228bcb05d446745c199da18ca2c9cc630bf631d22bad09718b915a60128caa8acf12a4681455f818e2d7a258c0310961156e2538b128a971b9460140d79c82035a2a3c0db29b5151631490c28a430ecc3cb44f3873e327225cd1fb2c25046630f811888db007438d4405876a42ea200c61f08010fee1a58de8871f1f949814353868a323a1a6c3411c790d1e86a8568867f00c48dd433d869240ea19dc3411eb10c9e30c911882eb186419340db869605d2041c0db010505860b0808282b7056c041416782ce020a083c10701050346068808281ab035404140d381a6020a0b6c16d010502b60568082816702cc04140af815e020a193c61b010502ae055808282eb0d3404140b5816a020a051c0a30105006e00d817482e3006c0b84019803205d20d8c01902e1043600c810c81af2eec5cf8c2918da373460b407f868204a406b87710ede01fc19340d7868204a406b81b1064f0e54763846d1e510c9634f8aa705610ace1df90e284e70efc6fc41b1894601fa06bc1b1140a0d0404680d70a7a09cc69a823b04c5035e06b839104b1035e0d88053011a022c502834102520e54a3a8d470cde19d424d8b6319ca4c5411d837701ae3e5caba88e32c35035e1a0823b06ee2814041960501ae1b3c8fc846f28720996169884283630d040948f5902021b8c25184a128ea40941318647010505be29e86b10ce504a686a88cd03620e5c1038395219604a482990ea825323340d8839509461884018849b072e43540b785c12196124430f94e3040e1854464806d05660ddc13283251bca14f433986b12252)))) (q (q (q (ReplayFast.packedGroup 6 0x7b638185c8803f250400f418f831e06fa09fc19b083504c60988935027e53bc44388ef07d23a8c40983751c962cac04e87a9158e4c742ed413f939604c44438ea3102624d41ba8e4b165604fc04e87a925c64c748b781ec8c0321fc44245dba2de00cc0458cac826304c449a813f1a89158618494a4826322a444389350eba23bc3008561011614f43018de50bb619b409887950f391586300875d246e24d43cf8d3f21e624943ca90d1219615823cfc8a910b607145954601926a221c45492370f4a23bc3ae8775104a0f84300879e8f4b1d744458889115a00cc3d281bb1f0d23564259370915322a449a89210eba3512458c9212b8a45ba454c935027d221e49a813f110d0036006917c91272e9c5da8bb125462e22434cc231792307c9518b92906b048c5ec432d92960f4c196962f2bca4bec405c5e708b5201644487ff967e24923fcc3df1fbd1a2629d86888fcf1d6c56747db8ebe3bba3e6c5b9269d1f2e1e5923e8f874d5447f41779266149452a81768f431a941ec83cd169519fe4a5907f0cfe206c08947978d4a381a3b5c9391ed61d8e8b789208ec326c495b4759819217023abc3412abd1d3e07086bf20fe22ac4a4927c837f1d3c0df81b08e9f02c40df8170835321f444994a103511cce00387fe8d971ab464846c588724baa34fc4931e42249234ec0c91a4919a60648ce2839f11fc0e784b48c8b0f341a0839319fe071499c4387838a0432189d02701050a764048f40847f250c942407983fe08fa033d1fb119d001e033831317f203e45fe829d1026001c38186f918122ffc4a08ddc800f019c14e8813062603e45fe8bf90f6619145c7869d17fe1a440038a6514c6292c6ac83870cd21abc5fd87471eee01e44958f168cd30c4c322869d17fe03e40038a6514960e1c6018067053a204c6da9152800f0c4c07c8bfd000e1ccc34e8bff17f219145c7869117ea076c033829d10262b4458c86690f0a1e2c47888eb0e960e744958c090d3e2944525896d155e54d49c692eb1b6a10eca858bdc8d3f0c4c07c8bfd0d3a2ffc3998bf50c8a2e3c0ed8bf90d221e143a38bfb0f1617ac033829d10260e1c31884f51c391a7603387e70539191614e80671c7245e2003c29d180a4da418980f917fa2fe400a8c090e06019c14e8645171e1a745ff86910d3e48045fa9013000e2f1234fc067053a204c7bb86af1cf51a7614e802f929200ba14ed179062603e45fe8bf900ce0a7438186f918122ffc8fc869e853b1a7460291790e662fd45fb831301f2019c60186cb17fe235c5fd829d0d8a1c463598760853b2fe43468b8f1d3609cc5328bab14960e1c14e86328d970c4c07c8bfd17f2019c388874f0d96108497591f918111b2e8bc871106820f3434e8c050e662fd45fb831317f2019c73383791c22084c05e8bab0eae1b2c5c747578d2a1d649bd474fa2f20f3434e8c050e662fd45fb831300ce2abc4ea89350d9648545c789af1756084c9bd4711a2f21ccc5fa831317f2019c5e2869f181238bc55789f315e62e3c49a94ee8d3b45e43998bf5062603e45fe8bf900ce00544068c090e061a745ff894919f227c478b8bfb171e2f1475892288d3b019c40691790d3a24cc78b469d97ee0c4c5fc868d0eea03e45fe80151812019c40691790e662fd46018bc519c603245c788d707b237645fd464784261e3a189cc0322f20c4c4fe86a5128d18864098da886270c4c49a9179062604fe09f8b2a86eb203467e431397ea45e4033869d062620343108db4862745e403383130c2e4052189cc0517fe0dd43888c090c8e01545fb8bab18062ff437e88d717f637cc5c7831304e51c468bc834100ce11346e2469d8c8e2fd41ba805522f22eac0338bc507661c44602831f2a061854352803117fa1a74604892b20fe1b745a585170c1d1a765fa8bff2a5e344c55a896d0d3a12dc3a1c1cd14dd1c46310894d00cd183e0838c8686eb45e432380671c721aec28e881300a236d42bd85770bae0dd42dbc51d0b6e183c6d487db00de47fa372c57b0aee175c2db860f153636a233fc6bf0e15191e601915300ce3864310c6a52a05130e78a9605137204ce3d5808280cf300c600806700622ff4099917907ae50f49998bf717fe110c60284c3126e24ac5fa86e518122e3c37e83991d7a3a6a261c3d711de1a944fe444392664c8a099c13317fe019c60189fd126a1d746a08f1f288504ce5d5803117fa019c600873317ea04cc00a893318121bf422186bf20fe373c5ee8e051789110e0188bfd0266005460486fd00ce50dc5fb873317ea1dd45d58c03171e0c4c1df81db008e235c5fd86150d4a375c3a2878514ca268c092812701de02f4643865282671ccc5fa8c031756110c09991528887300c8a98f5d13f903ce59789c326a1028e27a8b4a80cf130c601806701461abc4fe40a3928e45e2033c0f917fa2fe40338c090e06130c6018c0117ea03cc3108bff0886191c4998c05220a43c43f28ab115663c244b786691afe2eacb0480a322a519a633b86c70d5e2e3c5fd81db1bbd191e5fa88ef11da19dc36386af10322e3c5fd90f103b61d1c89b46218d824cc2079cbf501f2019c2618c0101e62ffc360893511d600bc3348bc5079a2f742b0912081e7019c2618c01180603cc221cbf518121dd407c8bfd17f21c0c6018bc52a6a19a449993690a8a) (ReplayFast.packedGroup 6 0x23fc01881591b220d7405e863d1d15037e00280df1836078c23b8bf11ab210bc47f80311efa1bdc1ce83b51746395477941e39ab225fc00280df00622594639884b18d21ea460d884902b22704aa68dc1054205344208845111a223c5778033199a0ed464181e31745063649e92510ec5037e0ac893d01be1d740c68a9e8c7b1bdc9228f7c81bf056449e80df0c791d8e49e876322023ffa54fc93d1e5a4404019497f82b224e444188b11c1e18f2405cb4115f2326a31ec005162d188e3d494a88b53048c62b418790860a8476983fc82b300c40028d59085e23fc0919058800b00146ac8965006204c44e08187109210bc47f86f7085a05644258c5b1b423142216c131126650dc6eb8883124611d40e4954d0542210c8b585df258e1cc20c3c0311ab223dc0988b72800b00c46ac8ef5085a061c5f38005026223dc52f86a511b6378a216c0050262061c47b914314be1bf435293f2830f00146ac842f11ee0d54098818712ca23fc4248a5f0d7e1ea40d58ccd0fa6205432441ab8a2e18f454f41879ab20f4c76a8491126e04c447b88ff14be1a941008f33018b248c405962e800b35640188131018a2034002815998be368462a4005800a3564217894711fe1bdc09888f70062297c19380db12ca16a442483f506aa11ac5af89c11b2210fc3d48a9f1a7a05d409c81f702b20e741ec8d0b06ba10b466680bd12fe147c4f185e1054e0a8410382ad029a0ff4038847503422b141cd415982ea1ea406d803102b243ac2f086230a3e0e4c0ff87d882b30a841038f1307f903166c88d59018900166c88d59000a0316478839d12ca53c467d4005971e2d7c4e08d911ab210bc47b880d102a00c44b288ff026221242d48005203e10fc062835d229a245c60940c591fe1ea447b8a5f0dee0c9c1fa8025017a061c32b865112fe258428f817513c626c42f081f7054e0a8405383fd08ba06ac6898158800b00c447b81311ab210bc5c7880d11fe297c31489650b522d7c4e08d9106aa0fd447792c3073a031408a8d0b06ba10b421f897f12c2278c4ca8004971f36442178f37073a0d7405e81310062356447b88ff0dee297c7af8d4496e7297c77a4b5f9ab2048c5c085cd026236845b84763a4a21d8a5a9c97112e626ac4bc859d0b4e4adc31b4b4f8d324e9c7484b3f86821b8c7f390a09657143c9da86529647408c0414b1f8be61d243c14b19919a4df486a444782ea1a8c397919f0ca64034028808300e214ec2234b1389ba1612580c4dd0a11174622688771d09052e3a5814a8b9714dc2e585d10da92bce328865315b6148a571c8cb199d2826ad4890e888b25844bd89b112b2137495b438592fe25ec5048975070a1112568c0d50ca52a9e00e87b10bc12a7e06d88ce9537236c5f34a97813a296e3d487d50fa62bfc28d85110bc11bc640986f101f2295e3d48ac310ca2bfc3e9913b1089293e4098d48805b204c01646f190260b5437882d5133f204c3d48ac310ca411c3e98aef0a3614440468ad30bc11996243866485e70bcc1cc499b9aae233a2fac61520961d92223c5b50ae50bce7348aae847b4f1c6f040f581c208f2052c42f2975023e1df81db008e1a6c4d089d3142228b453184471436049c0e88553218e1e1405280f50ba217d44cd899f12f225f404782f30631288e05e88ac9437076c1df8124940f1a943cb8b4a8c07185435294430ce2071c30149fd81aa19424f8c5171c451e8630a87a10a2e458430749e7838206c24e5c3430f624254041837c93930d0c80582b7196a3fa22f0c841108a17842cb49c3869232dc8118175170e0adc8758597156e269e20b8499092e00ca4c4c5ed000d255e1f08ff8899f01442db44c1902614746aa813b27dd06ee4a183dd08be133c26b81bb098207ba4a9c3bf008e20240ed869b0bf6269c519896f024e431c74d80bd1cb524d61ec871a8f9b18543528f5f0f9a194a3e4c3b510f610e40ed914f096e11d444b89290e8a1e1a18dc3431aaa1a9430a8d3d212a1a9409986530f920df20dac8090636214c73040f181e206d248fc6b721c1245e60886fd183922ae1f186bf11563f7a482c69b04e5240630a8b4b258e40341098e6722ce1cfa3d1c3490202428498a820b056e534c0b78d5b169d09c6355861f23ae19c43af8fac84df455c65940c58062000c0038c190262317c9d28c3b03b610e41aa88f716fa2bd4145839d18aa1e8c2418d130dfa38dc1eb8aaf15662ad481494bb08f22ef4a5e86150d4a28bc4b7896d0426087c05e80c5160a37c4329826f04e230ac27a869b051a154c8d385f5240d23ce3528813169508f6445823d1ade194c1bc851723f5222e1bd888b06fd1c7e44e88a505860bac4ab40cf8e8e3d32002c0cf000a1c7a2dbc51d10261aec2bd85770bae16da456c341149d22a63d58a9e9117232c54f91fa90ef3a54232887682671eb409948778e6e3a546b1823d10ee0df446591fb110f145c3ec48779d2a08f439b8d630c9a221a43ac877068621d474a8723120e08f44c4837d110f1f647e9813290eb0d0c2268a071ac621d4071946b22d2233a442cba917c2478c5ef406980de21d4034485b9242248c24e8f208f4b45bc3ff479f91b62f323cecc55000648d45eb47958f56041a301d38f1f5a148c32945db84be51cc17d8297046e08b40388513020d0dd686a902101a5)) (q (ReplayFast.packedGroup 6 0x2d9437c86910eb103f60178b85125600c42e6813116e201cc03a805900ee015c02d8e83002a2df43f88097012a026407e887b0c163d0c3a2812b16ca1be455e8849122242440378cdf1086101c9b1412b805e2e1407e887b0c1611d4495809700ee01d4039805b00ae016435d8a43283203cc59788ef2c1a2d745a88421073a380207ec02f170a24ac2e6813116e201cc03a805900ee015c02d8e83002a2df43f8826b23b62a2c54889d512de03f446c8b55074a2d240ea8b650d76365c4a382990255075604a80990d221be43c540fd8132290c5278b65234a2da2017c02f16d201cc03a805900ee015c02d88d71d0500be0988b7101fa2d440178b7d00e601d402c807700ae016c74187f111ee09ac04b80990b9a1bf40ea83bb2b0a299c78488a304f207c20eacb710b9a1bf40ea89d5090e03f45a8802f16fa01cc03a805900ee015c02d8e830fe202643578ffb295658345ae884b04f23baa243c0fd16a201cc03a805900ee015c02d8e83005e2df43f8809701260e741e6827d049e2d5213cc5cd16e2075451789d501fa2d440178b7d00e601d402c807700ae016c74187f111ee09ac04b8093013221ec2438a6314ce35647848399114a2dd442487a90cf62d841dd91f30aaa13d43ef82790fb119ee0ea89d5005e2df4039807500b201dc02b805b1d061fc47fd8813073a1e3c10990f8890f2dc42e686fd006223dc04b809501321e2c3c38745125211d41dd8487114a2a245498d5912da0e6476f84b516ea0e7458744879092212c5ba87a9200218845a4869116c90eee5b08055153d075607e8b51005e2df4039807500b201dc02b805b1d061fc404b80950132284c5328a8b114621ec2e681310afe2dc45ae86fd0f0e1d144948475285612d45a483a703aa2d5207ec02f16fa0eec5b080fd14ca2abc2e6813116e21bf49478e2f16d207c62bf8b5c81fb09ac1dd8b61005e2df4039807500b201dc02b805b1d061fc44ea8a2f0c0e2d5424386c101fa2d9433d8131128e1c4207ec02f16fa01cc03a805900ee015c02d8e830fe20eec5178b6101fa2da409895830d022dc207ec07300ea016403b805700b63a0c0178b7d0fe227543038b550d820f641dd848704d601541aa8097012a026457b8ec5215a42bc0988a6f02022d8c327900d0e8a178c5b881bd04161bdc0f88abd01fa2124a7b46c180e601d402c807700ae016c741802f16fa1fc41dd8487145e268c5b08355012a2d243608b6501461a6c503c13116e1028e8f980a32ba51b0606486951bfd121e51789a30126025433b95d30d661a945a48b650772575a1ddc8f707761abc35d86c70d822dcc5b48b6501f22d2452f8e5114c90eee0178b7d07762dd4409807300ea016403b805700b63a0c3f8848704261e3c5458a9313aa25b43038b5516160e741e98b5d0f2710e456f478f96fa025c04c8fb71149121e0178b7d07762dd4409835500e601d402c807700ae016c74187f104d6025c04c848713aa2a2c45288490062296a243d0f9073a23c21ddc07300ea016403b805700b63a0c3f880970132088c4258d7b243a2292015c07300ea016403b805700b63a0c3f5822304d61524282802b19ea49cc02a8b4914ea1a341f48d2d16e218dc05e92a6805f00bc5ae894b00e601d402c807700ae016c74180950f1e2d445af879316c21fdc1dd91f32ba613d48608a0716922d9407c80c916da37fc68892e8877701cc03a805900ee015c02d8e83005e2d743c78b510f262d843fb8a2d146a037c4ed8b590c0e2d541e99201090e5354b0682470775181e039807500b201dc02b805b1d06025c04983a10c0d1e4e40c94470f2635125afc07300ea016403b805700b63a0c33b91ef134d1e3e039807500b201dc02b805b1d061e3c4d3c8d916a909e610982788f1f00bc5ae849100e601d402c807700ae016c741920106820f7413593a11ada1d3c19d879704791d3e46b8b68805f01cc03a805900ee015c02d8e8304d6025c04a84a716be2d44017839d077e0e9c5a48b5516d62d8402a87f70e9e2d9407c8b6d0f1e4bac5578ab5145e25b42598475067619ea3c7c3a716aa09ac210842916b2126c13a402f96be2d440178adf2ad61084214847516b20d0c0bb8131126624944918fd723a509d61a18e67274207fc131808d05fe269a017cb5f16a201cc03a805900ee015c02d8e83012e024c5098a1713aa25bc5b787e30fee1fac5b08b75005e2dcc3c78db504262d54127827496e72dc447b8095013219dc35d878b0062297a097c3cd025e36d25b7ca2f13aa268c5a8807300ea016403b805700b63a0c04b8093012a43e413e8213048e093c5aa8341079a33fc1bd80ef017a047c5a48b6b01c21b8c5b08b650cf72da433d958296bf01cc03a805900ee015c02d8e8304d60d541d9843915be284c4ea8b5f2c1a1fac0954b5f88720ecc56f8a1313e63e8c3c7450f8a1e193a562c42108be2b7c5ae43bb8446025c049827504f20ecc1dd83b910062d745c08b4925722d8254fcb710d1a1a6c3408b65169237cc5b4497f92822dba4b2c50f0ca51ca63d48728927b4bd43c2471f80e24de46c24321826a4dda161c8cd0ca5053e161871f064227a471289830b0a053c3a586d88ec70fac070923f265e323432990391bdd18f640a84c283c702c433a40df8246078c31e847501bd18f66ac842f000a) (ReplayFast.packedGroup 6 0xbb636182ec870f0e5c1c383928d73220c458467ba6f24912304c1c323a5043667f93a1094604322f1c8ed11de1abc4124553908e177c86b4493837e19c20a2c0d32b660512129d5b30cdd052622f918b09260522125c24b04a62eea26bcc330e8e30d208fd1fb119a1af408f449389ae0b6c8c54325a3f6233408fc0e112c900ee3ad875f006500e65318782806b00d459c403792a6276201ac8d7165200e408f88d9162a00c409890fd165a2cc45848325149e566c5908b0d006a354c4768b25101a1be459e89050afe2c7201ac11f0072235c5948325149e2c8446c8b152b362c343fb8131166243f4584869b00622cb401a803700760f341e98b11163a286c4d089a51a3a28c491a8553164a13d44798d50864b047c01c88d71652236458a90fd161204c45988031165a2cd41928b0d0fd6124c1ce83cd1622088c8ee803d13a63b045924493864a2c343f5811f02622cc40188b2d11ae2ca401c8d5311de2c9435786f916423d8468f8492864b047c0988b3100622cb401c88d71652236458a90fd00764c8c1eb958b167a354c1928b210bf62c9437c8f468b9b248c490931d1e41124e46b8b29023e00e401a803b1aa623bc5928677221112264418f2d0926248a224c4490686526c2448f2087f70f541fd40398072047e0918b408073047c59a88d7165200e401d8031125604c44998937165a2d145988b3d163a1bf43f2839905e62abc5598213145e29f44b787e111b221ec58a85cd1622399c1e68341255e066c2f191cb11924354303ccb5056e57522f1cb31007657f4590907921663a6c33b8b25161218543b145cd91ae2ca44998039023e2cd459e87e5007604c4598892b168a00c45968399155e29f43f088d9162a2ad44b68ab312de1d0442586fd126e2c741aa8ffd0f922c3458483d70d6656bc0808af70ce219bc092c5e30f22150208fc039006a047c5868125162200c44958131126624dc5968b4516622cf458e86fd0fe20ecc59d8e2e824b04944958b44824b04940188131165a1bf45984125823e2c3446b8b2911b22c540988933126e04941e68b31167a2c745848ffb120a2c82092c11f126e04c446b8b292002015474488d91629047e46b8b29102a56b45848281168a00d401b8031246e24cc49b8b2d16622cf458e86fd03b613cc5888e2f076a2abc5598a4b134625bc91a811f024a3a6c59280bd0cee450459044f3902a56b42ac83e1047618f403f92ee891f1f64227c8c90f5a1eac568426d879a23346f09314825730c437c8c4281334114619409798e22a04abe4095a0c62f4203bc49f08323e9c0b38fd7124a24ac3d788cf21aa3bca03ac2b7055e059c0ae858b00e101ce42f8945122201cc69489450b6a3f52039c4611a52113c4a2885f11063824247405b98aa005462b40599476161202bcbf304da2faa026c84b18b500ae38a90648047007c01191a30099007e039807500b201dc02b805b1d061d3c0918b8100562d3404a860716ba025c1ce83e107d60f5c5a88b4916aa02645c2810b16ca03e40648b6d09e604ac5ac801f16e102660158b4d02462e0404b83e116a20fac5a4839d0c0e2d7421c8793142628444f98d5906ba38b405e8b651dfe3d7a04bc123170200ac5a6809700ee01d4039805b00ae01643048b710132355408595fd0fc6205440d8b8516c258345be884b0b9a39847bf8fb2813318245b8860716ba048c5c0802b169a2d9407c8b6d0df219ec5b0868d013256145ba8a6514c60a045258d59170a4ba46b592eb1c5e02f45ac842116a20d0c1c6467b82462e0401595fd16991826091813117010266282807300ea016403b805700b63a0c3f4802b01321be4346877f1ec1181e039807500b201dc02b805b1d06048c5c0802b169a0f9c2e681311daa24dc5b8960d1f522d843f48d5316ca141437c868d1e8a47ca0bfc8770caa147c28b907702fd130e49c876b1ed622243d2448782661f5a1ddc16100e10eb68068b2a84f34d74336822d21a907c61e488170985028e07e80a283ab205c78a40fd941a08b40ba40a381c2283411b86b881270d24a01402f86822dea015c02b170201cc03a805900ee015c02d88d11d0500ae039807500b201dc02b805b1d0609ac0178b85002a2df43f880fd16c2024c5b280f916da00ac5ae813112562dc434686f911ae2414ac28b69169229943888eb513aa2d543038b50805700bc5c2894301262d9407c8b6d01fa2d8400a826b026218245b88b510df200ac0068b748127281c3ba80fd16c201cc03a805900ee015c02d8e83005e2e1400a8b7d04d6024c0ea8b4911ae028c5b486a50c2a2a545ae890512a61bdc50b8f5f158a360a0eac0550d7e22ac08989431b2d028e0178b8500e601d402c807700ae016c74188d7075a0efc5b48b5516ba1a94a1a409396a2024c5a483b90145024e3ba826b01fa01545b0807300ea016403b805700b63a0c0178b8501261a045b4932d134e06f630a86bf216229bc0de8dd0812701cc03a805900ee015c02d8e830e9e03f45b0807300ea016403b805700b63a0c0178b85002a2df43f88093013207542aa852b1d8a269a0eac095013228d451889db14ce181c3c48b550e8a42c2051c0fd16c201cc03a805900ee015c02d8e83005e2e1400a8b7d0fe2024c04a8b490d36235c5b486a51696028c6438a3501de363a095c093012a))) (q (q (ReplayFast.packedGroup 6 0x2dc44998c5505f22e644028c410d6626645da831f02b22f9c1cf892b18b210e40988c4f15ca30cc52f8e2f1b5a3acc2908aaf15622acc55a8213042a087c05e80cb018611f423f8a4b1e1225bc4b684fb11e612dc3c181cd0b8e27b442488e51f6914465b8893318aa0be45cc880518821acc4cc8bb5063e05645f3839f1256316421c8131189e1df47178dad1d662ad410980bd12da12dc0e689ed11ca4bdc0988c4f16e224ac499835505f22e644028c4102b22f9c62c8c55073e1acc4cc8bb5063e1df475980bd0a4211dc00384391c5e2ad44b684b7039a079c619868d184636b410985110a3615ac4648001232915ae0988c4f16e224ac49982f917322014620815917ce316462a839f0d6626645da831f0efa148423b8e23000d079e35989990c2a13049f7856b00c2015428b95b303cd1df621c813114be1df48b6874c900b056454d42f982b22f9c6b38131189e2dc44958c5902b22f9c9d28c33073e10e44998c550c2a1a9417c896f0e9a2abc4f98e29013e02f410986511be21bdc74d8c228e9b1a9430a843911fe327c37b87a91092193c7af83271a7a147c2f0820d01590be61cf8439156627dc47f8c7f1c5105660988c4f16e224ac62c84a702b231041748b9905f24e9461942f9894e04c41748b9906aa2dc44998c55189e24ac62c86150d4a38645da80512a0a16dc50b895318450ba671c86b31c3201540de871082b31d3461982e90a3a308c27a835516e224cc62a8131189e24ac62c84a718a61fbc7828a2d02b2001c3d4807d13850ba63a68c330cb20d545b8892b094e237c62982f9173220141748c231ea2204c587944516910ba65b8893318aa1fbc1744805826221ec3d4813900fa270c45d42e996e224cc62a8131189e17ec4958c5908723e0442487a90fa60ba440a8bb485f30d545b8893318aa04c4627892b18b2129c53d8e39176a308c3d4813900020be43ec800715a600144208a8910f6478a3a6cb71125631644998c550262313c572870d0cf238bc5578ab11566292c784896f274a4cf453f8b991c72308c9c58ea70e9a254462987ef25ca398442981a884171eb410545d395fe441a17cc7a90002270a14dc23b102a0f8414d829f05f22bac73385d2899f38e42674525800e1494402892096e3314c68b8f5d04f52dbe629857f04f503162bf9251026212440624b6d9aa609ea565cc1108462ed46b48aca96ab24845aa892492fb243c488819f1e3611a484882d329821782470c8e112f92da63d4872c85af0b5c6ab4773811a02243b949cf9cfe409a12ac793139e09525b2d30f1085075e8b2917b03ad2d860ed83bf1436357c09349cd939a4e825afc933237d28de5cc8747173504de26e859b146e04da5aecca5190d0ba634d82e896b301745134b55911a2af21c3c34b070d2d4e1e68efc96a358646b64b4f81b6041c98a4b4d8106135499c4b498a3a15dc2bd85d726b2464c9a24b459fb253ca5a1cc79190d2d062dc91e50c052cf67af92c7017a55a46434b3b8686339c985872c96730d0c15b85e481eb1afc1f180f4962b21ec305426584ca4d8a493c62b0d7600546ed811f124d06ee4a1906f037500b601686a50c2a2d2c58a949f190e31e470f402d8216005401685b70982014259ac88517dd2cc606d839a965b038474a890b0fe92b3e3b78ace965318548ce4b258c2a3ca2105c7ab2aaa082a213c08d111247f216dc06f084d06ee0dd8db105b63a52590c22d29151f2e1a087ca8feb0f7c3fa4229893608a46d14b1d8106194207ac0e101ea3bf40ba4b1b83fe0dea58acd51021635544a183ec9623241ca8f8ca68f331e646244b0d972e303c6df8c2080cf1f4c11a851702ea019a584c7730066522449248a191421e22260c4c10b6d2b7e07083df0d7a013cac993ed028d2a7646680fc928b25143fe8b42928b2ef43f58c6c8b33076c81a87850b32170c34d87591289131e53d83e7161e014c54e84c72b4d2b1661087f7188d16d628e85bd0b6a3d8c8914abd89422de254fc8c9284605d254ac7a922152a063c791de94df0dcc3ec4a5b838e387a51dc1d312a1283628c919e940f1ec442249d99e52420c1cd83c904c504de2cd850a825b04dc09686528edb04043b693da934f21fca49498798c2312c3a3803118ad260e02e8058830710dc0c1497da1262054006497b8f921d3a0a7cc67002a31aa01ac78f0e9d007e01a801f029d202e00f880a90b3007c42c4979803e2d4a4bbc01f169d111601a801f08890e1600f8384811f007c01a808e8353007c01a81a88c0300d400f860089fb007c01a84fc8ad300d400f856887df007c1f74365806a0d924b2c01f1635258601a801f2091257e00f8035223514b601a801f0a59220600f80351101256e01a801f24c1256601a801f2991255601a895a876f007c1db4951806a007c67b43db803e00d41ed4945806a007cab94481803e00d424046ed806a007c37641eb806a007c0f541b3806a06ca0eec03503b913ee01a801f09f523ce01a904c918700d44af400b806a002a458c03512a91f7e01a89588f9300d44a847a5806a007c64c4793806a007c4c3478f803e00d44c1476b806a007c4be407b806a007c03d475f803e258202ec01f00b91d6e00f897a8eb3007c4bc474f803e25da38ac01f1d39033e60980cf181d1b0e5c385af154d1b064618f8b066d) (ReplayFast.packedGroup 6 0x3c8413d423f98a624cc78b82f882b300dc5da800118a21fac629414983220cf2093c84b261104762108453238e3e0a02dc01512860f7422f814926a2066429c4037824e00dc0ac8c22806f049c629892b047e049c46f800118a20474619850500b6304401b86f726a22f3c48789131092108446b8f3f188229dc8d489f9063508fe093823f006d0c6e7168b98824f047401b813114bd047608e8127173223d440d8c550002314462987e307d60c6cae380370dee24ac62c884b066a235c7318c41151629c49634335824e2e6447a881b0002571c495803718a6519437b887b04f60c9e9638f5f190e413c74994fe824f314c0938d1707ae2db2093c327023a049c5e783e106361a6c08a862b00a6314c13d800118a20f8418d8c530fd218ac01b86f702163eec9638f5f190e316462a84f501c617ec4258f3f0bb629d47908a3319150c9e0938bcf0c56045401b86f715363104190d2c716ba3d7a093cc5304f600dc37b810b258e316427a8c5306420004628884b1e7e331449b8ab11942304201bc11d18a600dc6198327024e30441f38b6c824f00dc61983272b8e2e642c78c230d3611fc629833518aa049c5e78001076a3a6c0ed8a65134609ecae3858f0d4a354c5a58b3d07ae2d0223fc03718660c9c6a888ed18820f5c54d4335806e30cc193881b264635446c3432792660c9c4958c58864f314c62a800118a2212c0938bcf006e30cc49b8c11066a2abc5588ab30e823c244b78f3f09ea0c9c611943d05f10c9e62a800118a204c462787e5109623dc7318e9b11ae21ec5cc91251882185496382b905b652b42d7883f0f621ebc568431b91be308c7a892648573185435292c7201a1cfa093c0371866000462883e10c56308c093928b02163eec30a81311aaa316462a8c4f126e304415c8e9b173222ac39780e1295e0a542dc873f033e0dfa15cc84b236d049e01b8c3307c2354c94540378262313c01b8b9906363efc611868d024e31640008c5125161acc31282b886370c6c190c93318a90c6e01b8b9906365194611431b8262049c31480011b5d049e49580371732519461188df00b604c4627800118a246a46298e73188100de01b8bcf07c20c6c62c8127189e25044004127806e2f3c1f08327188257f461183210e8a0c6c62c88df00b6049c100800118a22a14608432798a6237c18d8c5900b600dc5e7800118a239cc611892b283d0c86629827b18a60c84532831b18b2237c02d8037179e0f84afe8ea918450c8646f831b18b2016c0008c510fca00dc5e782d5000e0f845728741149628bc46b8c412bfa308c2828cf51e4e42cc79f8213017a031c2988849109a213c1bf92af0eb220742108be7090245cc608431b806e2f3c18d8c231afe1abc945431b806e2f3c18d957518a90c6e0008c51063623dc3148e8700023144355928d18810c6e01b8bcf024e00046288cd905733154aac8c52824f19dc34a8d7f184500de01b8691023b04c462740378192000462888df024e308c7938a511a3a27e4531811d18220ed401b8c5900b63a6c627917512fd04760008c510192049c6118f27023a00dc62c411d824e0f9c08a86291a56047413ac57f0d91049e0938c5902b3154462088db17ce04be4959320824f0324319803794962abc01b96071c5e304201bc00118a24f2462a400196e2000449b8c1080032dc446f8131126605645e780011846204c800803700a2049c7a8851d0dc9049e5b88933006e05645e780011846400402888130262049c473812f09ea073e3d49176825f2b945b8892b18b204c4627893318aa05645e78001184640045cc8037176a297c6198691024e0f345f38631077e0c7c0ed8a511a3a25b4531909d2436073ca7c878b087623ca093c131189e00046118c3316e224ac4098c591d5e31043d492130002308c4098eaf188204c46278159179e40045cc8c330d222dc44958a5f006e2ed41df893318aa0c7c0ed8c5915ca2844531909d243650ac3c58a7f084210a421d847511e6001ca7c827517cd00de0ac8bcf0002308c800881316e224cc2538d7f07c208ec3158a05053615b497b400182b22f3c2a4800101ea014c01b83e10c7a569a01bcb71126631546298131189e05645e7800101ea2e6434d81db176a011c1df82730dee04bc47188e5064e47ec01b8be70dce2c94620902b146a26a48058127017a2d4a01bc3bf008e0c7c3f788d7049e310413e8615006d04be0ac8bcf000203d45cc8bb5008e2dc44998c5518a61fbc0988c4f125631640978be711ae093c62092890636001a097c3cd025e26e41098175006e4dea000c54902b22f3c5b8893318aa04c4627892b094e30cc52f868d027a2ed40008b9904e6314a000cb711266129c0ac8bcf0a9204f45da87a907c6314c0008321264e1f649358213046a496c23f884105f204c4174896702720ae223fc93318aa202418f8131189e21ec48d91e327422a2c5f389d5106d0c862538b71126605645e78549027a000462987a929ee20fc48d888d0066165417cc8d917cd04f623683e10476255c14d8053027a226c190422f8f52205403e87d50fa608bc28b8d570bc9079e1a8817500fa44e20accb711256316421c835512663154098815917ce0e7c17c8b99100a31043598999176a0c7c23f874d155e2ad44f9896d1c5217b425b80bd000e07340f3447f8a22)) (q (ReplayFast.packedGroup 6 0x135c94685fd147a28fc3c7875905e210ec11082cc8b5300c400087470e8a01ec2a084fb12660284839884b019e14dc47d8ab11e123de443d892908ea1ff47a0831f0b8e34cc04a87410b523b0c0938549077e01544558a368a6f01ec2a0803109f624cc05080cf20e634cc04a88f70e8a1bdc8428de30a6e21ec49484750b52049c1ce83bf146e038438d88ab0d7e20942e5c56f0cad16a60188527019d14de01888f71bc601ec2a084fb126602840678d33012a1ff418f8f950a4f063c29340a18f32317a03dc03100f641cc40a80a1012a06ae11d81fa814313ec0188933000202843a38c5f15d21d443a9807b20e6033c0d58a03155e1b1421f8e2f09ae1b4c3838709045e1d3c003878f08f237020d5c0cf087200c403d9073102a292c4f981ab0f82089c04f41ab8062028403d9073102a06ac70c44db832206fa0d5c6770f5202743e984f50356421431884d6814300c403d9073102a033c47b8de309b61ea404e92250fa6025427a8e2f155e292c4f980a10f8238640d586770c6230c226dc03100f641cc40a8227842607ee3d4809d0fa901ee2b5826b0062000427d8933019e23dc0fd80b9012a212c3f28ca108722abc5588aa924961d0453e8f0913fe3cfc6bd936b043a235c621874b0f2628a411388d900f6278c2b587450f8209543f0887b226617b2113c4db0a6e1f746b941fb8ad600c400084fb1266033c0fd82130b1e1f040c782270e8e234c62f422798860bcc624418f884210a445680070936368c0c78d6c83f715ac46b83550ad61ecc1358031000213ec49980cf11ee1d146218c491bc61d2c3a4809910961f941798aaf15622aa43a08a7d1e1227fc4df89a70f26271c514858f0f82399ca458421033616a4113800912c607ec2f6887b1ae6172c3f045eda68224a400385db88ea0ff22d4c8f705764e14ae6846e8b1f23642b5456d8186032c4bd456b98ba14946234541976e14945d9453191b21f02293c8db0f8114963a3851180620002047c047117e023c5b044fb82be00c400087470e8a2d548744495924a248424f88891611120624a852688ff1f147318bae889f4d0c82d8540889314fc7c4442d8e6e34c2155c7351d2a1c8ca0a8fe505550f7e28e844f13c10e8e3de84f515a10dd639a8e950e460ab45534205919219420acc04f07be44fc3fc4099989a311462483991ee9023e4ce8792806f16a4000c08f18aa00dc5da8b6f18220c7c0988c4f040a3164495800118a202640799011165e2f3c003842104460ecc5659449173211dc83f8be6813304c41028c59125602644898539033a05645e788ad1a2d05661028c591256026448981310a72064c0bc8911109230cc0478c55006e2ed45b78c11063e05640008c5115ca088c1d982f9084610d40038da317ce0dd43a089d513e6395c87683a307090dd61028c591256026448981310a72064c5b78c11000231440ac808f18aa313c01b8bb5063e2444424822307660be421180071b462f9c21a817915ca284c5458e471cee3d04479887f18a502660478c55006e2ed45b78c11063e081462c892b02b200046288421013221244359077179e088c1d982f9a432284c5458ed08133023c01b820518b224ac0008c5301322f3c6ed88d917ce472c7ae8e7f04d90266000820518b224ac098909118a6243c37b808f16de00dc1aa8f1b11b22f9c37981bb0e8a02620ddc3a5104a41b202dc131103a06ec02d420596de023c62a8037176a304418f800118a2212c09888f702b2313c57282051866297c76f8ab115662ad4784896f12da39dc7a085f906360be45cc431b877e3ab4216921b236a10ec3ac82f503650be60988c4f011e31540008c511096081476f8ab512da2abc3a08037176a30446998bcf07c6314c6bd821305f2399c1bb8be70686262217cc037176a00046288c11011e31546998bcf18a60c6c1a082f8863704c4627808f18aa0004628884b040a3b7c5578741006e2ed46088d33179e0f8c47b8a5f18a635ec109815915623c2473b887b14960dec05e80dd141e0dd413dc7b10c0d081601b8bb500023144608808f18aa34cc5e788f7026209ec45580e107c61afc02a871b064a15bc920837b1666195c776820519e509ee01b8bb5000231440478c551a662f3c18f884b0262056462788df173209ec43d831b1cc23d4421684210852001c3b28335188229dc662896d156246d447d84750dee24a446d8cef1ada2f9a216d56111f90cd61a1902308421eec109837706fa272c07180831392279c7d3431b863e212c5448a931ab225b446a88fd236a001c2108475068655dc20b90232016020c1578b6884f70c7c1e18e771f06001c5498421068625b481191b508ea106420b8fa701560abc396423f87ba24dc0988ca3293611243048e58811f00dc5da808f179e08fc608800118a2005462c893302b204c46278883124609ec003849b1a2d09ee1d98223168e40a472789ef0dee3f3442489ff085908fe44884a70afe310446d8984811f314c13d808f12661222047cc530002314400a8c59126605640988c4f006e2ed45728c11047e2064611831b000e48b45f38d97066a2e6446b8c410d4a30cc52f85051ad63564047433598220c6c0038037047e206402a8c230262313c00a8c590002314449988ab1d6a30cc52f8c410a0a57ac6b5431b98a624cc1fa8f6b0a4a) (ReplayFast.packedGroup 6 0x21f443f8df7070226b4a668eaf0d5e0f5ca2283cd05c6302424d834909ae4d04771905514020ad496a853b16ee058455b9549143d14c609880310b1a18545678ccb1aae457c019849d056a4b5420b80ab02c22adc39f8f5e842337dc63882112a6d08863639386842308044d68c1d18d631c463a87e502f604c40188eaf073a0f641eb83cd174a2f045ed8d19063e084452f8c3f0d3a231a108ceaf288a0e7435781310c2a2b3c8b08abd2b860d1c295853b0cd6036c1cd824704ee33843f0420198e208046e341458062332c1a19629028a00743d882b72aee339c86b88410cc2161cb08907b0421051686a81450f5e3bc2100c17b103e088449b80c5818a0802110cc71044254da293c0310682472c2938e6706f608c40cd849b12ce35b413181bf1c35149e8e588c91dda10fc9d0891b108e21042d88878887f07fc131423191920d040188e6706f6066c8b395d508de2a1c44682d3157e2112110c22111ca05ec40f8813087e472c86a861f0c2a08c44478919123622344e690688463207c40991cb1192206409886271dda08c4423940f1081135e24d9576887f0884472817b103231d4638881f10261f8c2a4813118c610fc43d887d10fe0b8c604849b069255dc86a9021169d0b8e60e8bc117b60ecc6358d19063e0fd4211905f05c627d46c8847b13ae28443c7827f213a473a21fcc1d02f6207c5e08bdb0766204c6358d1904422394471881918ea0c7c63887e30262318c57e961d109e10fc00382e30846417c23d847913ea36447848a11114612dc0ec88f2887f0c7c3d1896700a2091c7d289d313a227546c68a7915161ef43f08f99114508867ae94cc82f705eca664181808e286a0bdc17b110605ec638893314aa248c55e8dc682f706046389537006204c4110817b09ae0e2460e8c75185e31ac3fd8c63174a1a6c2c9861507fe0ce444e8a9112de3a6c3c486f70e8a0c84963944322c2138430743398c2a1a94098803110920ce4446888f00663c845a19443258e2d2c5b1935b05b6409c778936e867321240988031064e0ce430a86a5087d135e6318c2f174a1a6c52f8c3f0e4e36ec76643ff826221ec01886a50c2a0c9c16d94ad07fe10fe2dc85af1696194c41f90270f5e020a1ffc13110f600c419cc2b9269e413a110cc710442307449b90c12a6d088663a8c2f0262318c0188afd18e20ce452f8c3f0d1a0ffc1108c6b1d9a38ac0c28d1d109a298c0d443ff98e230bc0988c6318ea00c419c8c3f11ae313452f859307fe30bc34687ef18d63b3469b8e2b030a29344268f0923c61dfa1ffc4a702620ba46e34339a99a0884178c2f10f9a1ebc3d880d485e30bc48278b4310e10bc6098803105724b1c03785af295a20fca7b888d1e4200cc07f8cea84435334253813105d237da0bdc17b178204c45d28181183a0e241df813118c630bc34d8c751012164c0188c7104e6235c37b8a5f189a2cf496389a509ea54920c0cc7111ae15fc626417b902a5334ad68ba502f630fc098803114be02dc60e8c63000213cc5ed923514a234744fc8a630e4e110c0bb8bf3000e108c691417ba99a04c440a88f5016e35546a883d7126605ec39386f7064105ee09888151aaa0f845ed83d717e602dc47a8389183a29b44b68e3f045e30220b5c7ab0c3e3bc2067c7ab09c61f4a050c34526f9025603d8745040101ee47b80cf09f600c4499807b0a8202840bd8aaf02d6378c0c090731a66212c110809483030604018800102d61bf457488f71bc61d443a990850e121c1c0bd8aaf1426033c03d854109f624cc050831f012a10e41d9843f193e12bc3d4874f10921e3c23e84790f82270c0034181806205ac47b8de302f62abc06781810443149c47e418180f61504067803111ee05ac6f1908501ea28dc1df80010dfa2ba43a887530e121c1c0bd8a1309f624cc050831f10a623e43a784af0f521e3c23a847d08f21f04003834116722d420b5c17b155e2a2c50980cf00f6150427d80311266028418f80011c5e02540c085250e961d2457088fb11fe214c428843d031e1d3c3ac87c10ad60ce43c783a70c0205aca7c4181806205ec55780cf1c5e0254621852711fd05ee0bd88d70ad505ee067807b0a8213ec018893301420c7c47b8c431bc6060443d833902f6025421c83b31c5e2ac455a8f0912da228c3bd84b682f713ec0188933014201ec0c08c4710f6310c47b8de302f6033c2a08221031e14c2110c31f294e2c145cb90011842478c7bf88fe830323dc0188de309f624cc050807b0a82033c3a2892908ea148404a8181031e163c3e0418189f600c449980a1019e01ec2a088f71bc61d1449484750a420254621817b14960c7ca53942b095e12cc5cb83a70ef203d43e08c31268218c427a81351e5d05ee01880cf00f6150427d893301420c7c3a290731a66212c3fe80950a6e23ec5588ab51e1225b47bc8f4110f624a423a817b18861dec25984b5031e0e9c3e0417b80621d1403d854109f624cc05090731096033c29b88fb15623c247bc887b125211d418f8ab512da2aa44ff82f1044210f40c084b3074e05ec3e0934107fe001a178c07b0a8213ec0188933014241cc42580cf0a6e23ec5588f090ffa3d042cf85c8844300c400087530e8e033c27d8933014241cc425807b0a821ff429b88fb15623c247a0831f0b8e3de43a0923b0b52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2abc5258633017a522c590828519fe4e840838abd094214fc08c423d84f6251c0a38215104a36d411e427b828e085401880f70e1a23dc3578f5d126624dc47382b304f608f48e585270cba38d2166cc19182a3aec605423d80620004314823d0a6e2f1a11ec0f70e1a18a4668823d1fe22944425896d205a1c82159c62906820d2432d8a2b1496334213dcf5d11ce24cc49b81470d5e014c4718a9921aa19dc10a80f70e1a18a447b827b0936128425190f115ae2abc5598391149625bca3a8cd10c663f0405e8f25017509ee7ae88e7072a0e4c084866304be096401941ab8c9206aa11ec03101ee1c343148cd114962abc76f41478d66410408083d90c5243f40a3871107f643546488125215d051e87e83d91bb21acc820810128ca39f40a389df048624643394215842a48341744215842a3fec1e683d702ad085610a862911ee08f41a48dc5127e0f34094423d847a1ea47ae857f0062089c47281291e5219240b242278f520274113423d8f52027440a822b044f43240fd42158c52089c1ce8129042a13cc502827a842b03dc3148227073a3fecae484a7042a1c3447b8649047a20545158a4b0c62027452442278c520acc1138677056238640ab42b38c5213cc1e68a05025209ee5a787ab1e51089e31482270456055c11ec34915ee3712115c49b06920f5cafe846d02520e543ca8cb6844f03dc25382150cb20e0438680072a6a2acc4b7822b07ae2054afe8fc1044e40a2115c4a701ee00c4003800102ae06aa10ac659070200c400080f7088624cc4a68b5f101a48046a688ed21fa19dc1ce9337000e06ae314889310d223dc0b2952f0e1a54d45578ab3156a292c4d1896f12da05f44c686312716052c3a484f7011e2e2c8149115267a257a0bec70d02fa4434764417d8e1a18a436284392026338c5578aa91b5a2e245c980c3149626fc10f8215271615a431840a7955e2aa45598a4b137e25bc31986d71d5a47dc05380cc827b2f847b08bea823b2f0c7178bde81ef03dc5e8811d027a18a40188001210a05f405b8fcb18262e6c66986691d6619dcacf8be882fb03dc09e811d02af00c44098a9681ef055c5db822b027a04744098d01182618a4018908501ee40045cd8c5f18ba3b643f8809d0f5207ec39487d3042608d427a919b0566233c4e990d51a3a535a0abc13d023a204c0d540f78c5204f408e83cd1ff602544098db50cee08ac8008b9b0f66317c2a48ae90062340400090851826063c9758aaf15622aa455a8a4b137e25b431880f70daa1b5c26e859b017a029c0be8509255e58145108a2704262edc4d5805d063e0efc4298319059a12dc0d383f902ad04761158c5f027a18a447b8c5b1096163c3f1881f176e03e462e90850abe3fbc5f483cd047a304c0c7831f11f63e54557887b0e82472c6bd88c90426399c1188453023a09ec4b3859385fe098a11ec3cd068224dc6a3802f037608f22afc62901f2316c62e90850abe54f22c7cc5b0c5203e462e953d0c52421409e855f1b6a235c705455f8456317c425813d17a248c42af8aaf1942240c609848d885e12322afc6af17a21d047fe959f176d12360498006845704f4320815e827b04f4115920d02bd08ae1158bd1027a18a42d4422b86aa164a049ce59126e0f4c37980931aea179c79e413d8c52304c09e8bd104560ac466980f90c52338c000422b8c5204f41158c5f02be24cc35986250e2220ea09ec48d0c5203e462e8001027a317c5af953c891b304c31480f918ba0004842813d184a316c9188c5f0fd218a42468ae9126655d45db8eb517360ac46b28047077e38ac526855f10aa215c518805d0b8908ae6098c250c522f441158c5b091a1fec650884b2a8d08ae62e858f02be0ba4a9e413d8e063094314813d18b612348ec413d8b1e22443818c250c5204f45db815f07c656dc1158aaf11fe56c421083432bc60ddc11a91ae8b1f18a45cd82b10b3e2edc2c78c5c8b5309d4a5545938062313c31482b117362f442c986690d92304c6d989371a122fa22cfc031189e18a48428c251e76316c448812318c202dc609813d0cd22f422c7c269246200c431482b1210a309479d8c5b0b26163ca9e4593973600c4627862917a219a42bf8c128b1f09ac5cd8031210a0f3403f89af005e259c1098c132b62374c9bd43a98a2a03ea14dc477094e18a402983a91c6e03ec00a85930b1e236c8c1846d05020a6c5e64593875211dc71b80fb002a40ba2c7cd930df23a6c5328a4b1ec2497a2c6d1a12855150605e86f91ad64bac003842106860e341be821311b2035a29bcbd117ae2e2c5e48bcb17a612e637c852f1ec106560ca81f485df0bbc31780648713059c20c434b8a0e1c021a3c64509710b8e2fe805d1489084635d926484031854a79417ba00200c40f340fb98e203ec6e34121846a07ea07dc211040205ec0988c630062000471c89ad174a30741c480fb18ea5334757839d07ae51141e68bc117b616dc52f8c3f0d22404c91a80c90e8a29441a389a912da0d2c090942b213a03bc23a842108460e6c7dc8c0881f708044d68c1d02f6084471c8ba50262318c0188933286e35345af8a5f187e03ec8098bda842308040bd8131042224cc6a68dd71106248c62687730392236c3988bf30c0a26b422181f8842331ac638820102f615240988c63006231d43f2821110f6) (ReplayFast.packedGroup 6 0x18c426e80590f661c3455489bf0daa2abc525863109ba26344cb800b014e086c18d4097800e02e401880010c5223dca3382d1012d07265328a63149635644f2863111f643c436a84f5109215f454a4177835224ccaba8177103235346808299092a07e40e48d78853306a449981771a9a206468080b91bae220c081c933158e040c39841f992663dac24a88190e62474c30281f882ef24cc0d4862902ee0a644a6880d16050a660bb81a92aea24cc05c803101ee1c3431488f71bae220c49181c90e62177c14c884910c6362c43082df139e38ec59d80bd0652375216fc8cb0f621ebc16f91ed254a2cec97142999bae17642ef89331106248caba883f10863ebc3d882cf26be08fc3604177835255d449980b90062000407b865902ee3ad400385450afe375c4418f2d09963c84491847505f60c04aca8849053223645cf8e37182d0a6605c84cb000e00c400080f70e1a23dc5ef8ba9171a2f8469c8b7f03b638dc7648aaf156a11ec3a489a312da023a122cb890e7a2eb20d4c299048a09ec05c8031000203dc38681a917da0e4460b8e2f08720e7c9d28ab115662ad45cf8f0912de25b4359894d13320a2c5dd95170a42074c23e81570e1a30a472087250d1a2c7c44043918afe09ea0d4c27b11b215fc05c8acd048a09ec07b870d1dd204745ef86b3155e2ac45598439129a266452589f31e1225bc5f7914d17520d6c3f8831f043e055c5f088850d1a4e2c0d48e60848b09ec05c80f7053209141c8893724c60e4c46c8bef1dd22f7c75d86b31a662f841918ba8872703dc6368c171d7634cc9d28c29177656bc5cf4391848a0a6413d8031000203dc1c88c6518da0e6475d884b155e30a43a09581128a16221c8c0b90062000407b88d917d62fbc75d82f317c2088cac08ba8848b09ec2bf827b02ee24cc14c80f70e1a02e46a6824514962abc7178ded02390916314813d19a22364afb824485673dac52a8f210ffd0a6605c910e84f702e46a241ab8d321b5426e8b590a11061e5c98ebb173905f623f884b184e478c5dc41478e1a286475440b9817219dc0a380950062000407b870d02fa572c0d5827b0d8e414473a8ebb148e292c14589ff137e2abc49993370daa240c003857d1092220c0c3427b835602e433b8147012a03dc38686290d9208549298ec903b608f65cf88d7172d085649b9321018906ae0a381ab042a49dc21c848d24a50856210803106820f340c79253092224dc26890031a8d06ae05c81470d8e414405c86c70842051c0be95cb0cee03dc38685051d760a2c99b8443000e37ec2178f4b1dee49da0bec0b90cee051c04a8031000203dc386862911ee1ecc10a817d084208f4364811503563aa45328a630652279405e86d7115a053493b8da3085e001a11ec0f7006200040a38095017219dc3d9821502fa1c342a48813035626b4929818f202649da10ac0b90cee051c01880010c5208543648549102602a40d589ad16be4cdc221927705324a8c003421587b20a2c49990da82fb1c349758aaf15522acc52589bf12de18c436a8b1f07a23aa40b2c4dd20e102e60a380950062000407b870d02ca251c05c92eb156625bc0be8ea9042a06ac08a86911d5a22bc69741ab8356235c9808c28842b03dc3868147012a05944a38031000202e49758ab312de05f455787412b96212c1599277042a08f46d642158566051c05c95cb04f623dc4a3846b093600c4000809501ee1c340b292eb155226fc36b814d0692489c239817924ee2abc3a08a4b156625bc0be82150a0e00a442583810c5208941ed874f06522ae446e959f1e0d0ace07b870d028e02540b2894711ee00c400080b925d62acc4b7817d2b96212c55787410c520f346da8d970fc61eec10992af017a0ca4acf81390a4d09ee07b870d028e02540b289470062000405c92eb156625bc0be884b155226fc36b814d155e292c3a08da3000e45940aa827b24ee36d473387e31e0509ee386884b042a07ac814823d8f760e748c4421590962d5c79f8c468173051c4a38165012a00c400080f70e1a23dc2108215047a54bc8168da3029a1b5c4df80b915520e6211ec421006200040c78e6704260c6a10ac421128e0254018800101ee1c3411e8a6302fa08547548a47137e1b5c0a68da3000e54bc21483cd1616302a11ec421006200046ac89e511f61b5436b88490afa05346d1952f1b6a399c3e78a94842b108404a8031000203dc386817d1d52085491a8439172238e46054215842a1a44756863314462f1a10ac1ab0cf218cc05e88ad179238e45c541ab972e38e4610417d80063ab460c4165a3de4cdc0a389331b2e54bc04a8031000203dc31488f7088639ec83e8649103236640be8164828f0e04018800101ee19640a3827b128e085422189331cf64cdc40c85451b2e06ac003421584f6251c0a3821511ee08f4acf82b3079a365c8e585272c4e435218dcc19182a0bcc60b42b38062000407b82b31832305460b8bc7175a088c17942b38062000407b870d05662abc5588ab3156a292c784896f12da1e7425d831b08724e943908aa317110c6e3868b8b174e2b245e9869103b61fc418f884b00561e2c18d889e85673ecc47f8e2f0f3640b211ec27b128e051c10a8031000203dc38686292b920b3411e82b30a6e33446d286c485670f5c4788031000203dc386818f25d6)) (q (ReplayFast.packedGroup 6 0x185401888f71826245c1aa864f0ca61ea415c82db017a16f465f94bb00c254ba04bc2b71f4e2adc5534059817a32ea021c439155e27cc9f183b50e823ff455a896d0fd21ee49018e5d09f2089410e87c913d2010c3a7405789d2211a005cbcd188a2ecc6998c0e801304c405c81772a4209ec0d480b901ee1c3447b8009001613cc02c868d1d76497c02b4059984e2f8475d8d92801709ec2bf800900161d1407b8177035202e401880010e1a18a447b8059059a2094adb84cb0562061c02b81db0e7a001c3b2842111fe033455a896d0e4101662bf809d0f520164113809721aa233c8fd81210cea19b435988e31c3e021c492412196c6138454a40978f52007411a8345204e465403691671d960f8c1bb40598f5246bc15b953f10820c1c133400984f606a405c86af295639ac0d4827b0d5e002c3a28fa10012204c3d481fb034a233a004c0f70e1a002447f8aaf14962ad44b689d5035209ec35794ab00161d147d08d7f02ee02e404b8633017a01643908c6517d644745dc83e30fe20e9c12785a506f5016638688ff155e2ac478487411096251402c877b019a0e74781837a819b1c3447f8ab11e1201644258ab512da18a447b84b72a2e225c46c8e52812f1c3447f8ab512da2ac478487790eee01645f5911d17720e9c25b4059909625147a08298801306a4005874504f61abc7d08d7f01ee00c4000874b0e9205dc05c88f7084210a421e843b000e4e2402c80090732212c4a28aaf15622ad43a08a4b1e1225b47ab80970d221ddc8f581452065025e425870d0c6600ac05e874f12a20de43c788a5113e0e743bd82f50969002605c81a902ee09ec00587450852001c3578fa108424e2402c8d7f01ee23dc5f58bb9074e025c5768008812f1d143578fa1271201645f58c651afe2ee412787f1295644743488777173a05141f183771146084c8c740598d5e35fc800816b10260144919853d0066048496590f2801306a4005874504f61abc7d0842102ee03dc386800900b218cc31880bd09ea0de41f192f1173a204c0e74059801210ec21e81a904f61abca558d7f0a9203dc018800100161d2c3a480b9149a294452589d712da2abc34c874f0f1e0164255926320022e345cf8b8904961fc44bb4059812e0f8c02c4097971a132ca7c40098852001c21d843d084206a413d86af2956002c3a28fa11afe03dc01880010e9602e4386811503b6132c0048a511a3a292c4b68a63155e1e2c47d88f3113253e425a8beb08ea1e9c6e2400984f61abc0d48d7f295602e408a84cb00a203dc0ed843b087a10a42a480310002002c3a587490e1a18cc31880c109ea002452e89e512da298c3c585eb11e64374a7c881317d500263868009156625bc3c585f90ebe05943b040098e1a1a643af874f088a26c471280090b0a4ada005c0f70062000438680cd0d22002c2a480971d5a076c5328a631d92292c6ac89e5087a10ec4c68631073206aa005c0cd022a06a40058343047e03dc13d81770062000431481c918160b340a38dc50842435458c80e71fd1072607b80cd0d2204540d4800b068608fc0bb80b9006200043868ead03b629945318ec9149627546ac84210c6602f42a0838d17da2ea44828be0819b033405c81dc819b06a4005834301ee09ec0bb80b90062000447b86b307c6025c06681f903920e644258ab11e1209f419181451ef20a665d488d9177505161f186b3047e21ec0a2427d8e1a4fa44de41f98e1a23dc2a4868d08a23aa20e4c0cd012e06a413d95b70fc60f8c75a86b300160d0c11f8177017200c400080f7184e0c8c0e4842123220ddc776841721de247463d81bf02dd07265f58c651772093c1d3911d15da0fd438688f711fe2abc5588aa9156a051452589d51e1226fc4b6887b04fa1b5c44f9385009606bc4bc40cd835209ec1f186b300160d0c11f80f7017200c4000870d0ab24004988816b00aa01b493e80d3046a0ddc21088ff155226fc36a809d0afa2e1a04bc1a9001608fc05c8e6a801703dc13d817703520d5405c803100021c34003800b0cee1a3434894ab012e212c429885103ba56dc066946721e2400460540cd955e2aa43a08a4b137e072436a86d722ca05543af875b132a28940668b010c6d07765c680a791b22e7a04bc1a9001619dca5580f70d22001c05c870d0c52025cae48b8d172235fc1c18b88812f00c4000800701ee1c343148edf155226fc36b815302aa4594559896f15623c245578a4b0e823f8c00586910d1a09ec0d483552b6e1f8c0e481f90532029c04b91eb0f0e22944a882eb03b90a6638681f90b3617e431b8eeb114a033417589930f2507e62e185cf1dd507266e58ad8814f06a413d95b70fc60f8c01880f70c523b7c5578a4b06aa02e438681650c6e03344c7899513221e3c3af831108623e0c02c86011851025e00580f7006200047f185c30bf2001c38686291dbe2aa44df86d702aa459455787410d2248ec04b874f1c4a2c4c2e44097806203dc3148edf155e1d0491d8a4b03520d543868097131e033431b84dd0f76086c3ef8a38812f48ec2e487bb09ba086c3e44059a332498a005c27b0afe001c07b817703520d5401880010e1a07247548783163e17e404b8aaf1552292c4df86310daa05943868aa9137e1b545578a4b0c6213748b2898d13061c3455489bf0dae055436a8aaf1496) (ReplayFast.packedGroup 6 0x8435f80e1191a03d45f38beb028e044c5f68819064a249c5f7837b17e6084c09882f317d1051e01080f517d6038403280450fc61afc40d835317de05d499786530dee2cb427a85c917e504ee2538065008a23940108147102a206c1088beb17de04c45f481a30275051e032804511ca00840c58b0f101a2fb4098892b17de2f845f485fb229a2ea42538acd17e610e40188be70dfa38bc5588ab51e1225b459a81b5225636740a3885103b21d620c5cba900ca2fac0c58bf31a6624cc5f7404580421afc02288f0831724ac032c0210d7e41bcae38dcf11d62f7c5d48bc300ca2f8440c90ff17de2fac6998bf32022008435f8d7100ca2f845f690ff17d6373c5e195c71752088c8378bdf11d604c43f18bdd1d02417ca60884913ea243c4be8cc506ea23241d1406580421afcae388eb00ca2fcc00a8549166d01962a4813117d2008435f8dcf1786571c83788eb00ca20345f78ba917be00c45b886fd1c5e148455884751e123b3c59a406582622fa401086bf1b9e2f0cae38ba920de2f7c5f58031164e2f9a010c02100ca2fac0c588ef0d8e1acc5f08be300122fcc00a8bef02622fa42fd8be5257a14420c5cbe3001204ee4958bf280cb2f8c0048bf312562f8c0048bf327460032010cbe300122fcc1f5892b004200345f5402197c600245f9892b01f20fa45ef801517de0fac5d4831f02620f8c5e1839d04461ff40108bdd08460be44248f3080431ecc5f1800917e624ac1f5801500422f8441281dc80432f8c0048bf3002a2fbc1f58ba90ffa0f8c5e18223125603e40988d4f07d22f7c18f839d17d20454566854917da008403287bd2a8629d453b8d8d17ca34b44ed8a8910b618dc13f887b0196012c44f90c512e6213c3ac40658ffa088c18f84ff0a0e01944e98a1104fe012c4b889750f920d7c06189f513ee33141c7875b035e076421b818a80cb141c27f8d8d00ca0e3c2b640218ffa088c1248fa513a636346c880210f75011601886bf1d460fac5d483e317860fa45ef81f917e6073c5f78d3317d60c7c5f38439073a2fa437e88ff155e2ac44ea8f0903ce16dc022813b1be2084c5f687f104fd079e5ef8ba917de0c7c5f088091cc221240f3913c83f31afc4b541dd802a2fbc0988be90bf623ac35f86b317c62f940188be7257a37745f541cf802a2fcc0048be303922ea435f8be70e161c6c4758bdf073a0f8c4a48bc317d21bf44f5864704462faa0e4c81b11e9068e3d98be117be00245f188f711222fb40188be70dfa0e64559896f11ae3a6c5f282f1171901660188be702622fa45f5800917c650dc5f78399156a25b4559896f15623c245578a7d0e82212c35d8bdf171a076c5f68e6f134e0bcc79f84f503562ea4315881f178612a421c914f043a11d402c887b111e22347c080330bd617cc0d1857104aa14ac3f0405980122f8c31584a917861aec5ef8b8d02622fa40ed803117ce1bf447b89290e8a1e143428be50c2a14c402c8652835700c45f3813117d200245f1943717de0e6455a896d15623c24557874110961aec5ef88f71a663de484e8bc310f60cd469c41a98d7a0f7a0d3c51f0ba106968c08df482f735e474a82d305b210b439b817b00620694971888304ca4ec42788e12834b2af40c3cfaf19ad05eea06940a82ef127c24e80331112217c66b85df1086101c488416591f623fc9c682cb0b4e21620a3c8950c02051625781a7096d04865e5833b1861027e07b813118ba00c46298c39013e1be4004856b18e226f449583a51a89027e61c800918e224ac08a80f718ca305c6368eb5235243f435985e317aa2eec4a28bed12d60e744128549013e284c545812110f63b3c42d85808243305c18f8c39001231c4495813100623de442489112122108478d84af10b640dc77c409f97aa2eec6328223182e2bc43a089d513e6395ca10809f1cbe433c1c240f7826200c407b8c39001231c449588e081ef305c0908b9f052204c462e803118a631c437e80f68243305c636813118ba00c462980f514f62f545dd829118e204840a286fd1c5e14846148ab1156617ec784896f0f06478c58f874b05ea22020a2cc1701ea2f5453d8bbb07661afc636813118ba00c46298c710dfa38bc21c8aaf15622acc55a89f31e1225bc4b695170f0204846148f4f251e212462387a900fa2b8c69e4121982e04c462e803118a631c437e80f517aa38bc55a896d087229ec63688131c7205ec12d40f7826231746388009187203dc33b86850d36311c614908b040103de0988c5d03b631b40048c3901ee1e143c58e9b0e8a02542f5857518521a9430a8ceb0d1246349a287ad29f903de6368009187229945318a6713aa28bc6ac8f091c5e2f540988c5d0f520274310937718522eec2fd88b2819b186c05cc3fb21a9018613786510ca616e439f81931991007e0008933182e494c7ae82d08003305c56a8131182623dc60c80310002245c0668061182a0c6c1cc884b0fca17241118ab115522eb478489bf0172302c2fd8d731cc2140c27c887f10fa007a05cd59f05a101860988c17019a0024606835500c238642678131182e03340308009181a0d5484c80b905d22d2a066c009181a1a9484c4061982e42645ef80cd026202e403040cd873a0e847fc8bac81730024606807d8a3e145c28e8615006201f43d488cf089e12c2030c009181a))) (q (q (ReplayFast.packedGroup 6 0x30c409592091841022e495849b141204c407c822b011623243d887af05aa03ac00a81bb2b3a0d5c1a48cc303450d5e50483490176064c6538f550e7610242068cdf0736210c0c58262811708ac07c80ed0692233c73f808b262a2394504849b06920e6c92d8263194e0ad4654408b81f203b473f801501d608ac4128131016a13ac2728357068a0f64474944511ca4ce42b98a090116488a1abc0f901da39fc05a80eb002a08ac24c892b03764ce21a2c22b01f20d240d194d5056a098a075c0ed02620b5411580f9069247a44708a571b8a1ea443288e524b60e5c05a84ef09ca03aa139cc0d176230ec61a8c1f04e62e52076c0ed0d5e03e41a28357196e457c3d781070a8e14f41af80890932059c7b2435fa802004a1abd0d5056e1b0c194434599720d1486a82b716ed0d1665c8ca7069232dc8af87af1066058420e40ed86be0b5457b8cb7045604c4332871101f20d241a2915f0f5e0d5c47381071222424422c8cdf01da02ec204840d16ca0e6a1afc2d515ee32dc09880f906920d7c1b8890700be14e4419922a86e32824473834486bf32dc1158357a2be0d3e3d78b4e845708ac098863906510d1616a8af7196e457c3d781072a56151a115d337026203ec004822b186e30ec42580f914be23ec5578ab30e8225bc07d8009186a03e452f822b186e212c6588c0d07ae0d2424d8c391e7e235c61895fd27ca307c74d8424845703ec0048cb12b3624cc1158c3111ae03da19ac7e311da23ac1eb86bb1bf90ca64958a08864b001c603432388ee38fc8aa92ec862304cc0bf43079d2a01620a1c9df02850c0e1a08397278e4c520bfc65502fe147c3e8956c85f31d64520406390ba018a17ac85d0f5221044f0883f25222312175c7b11cc90b7e1e5834120ee0d3455242d18d464632166d5b31a950b2e19d8abd02021dbc0b742b986860f2c24d834d1b4606fc1ca42ab8a7a00ca14cc7ab110d05de441892d02ee248a13ec5af107d09ee4988f2d24a21a7a13ac4012b65099e2fc919684b70d0c6e241e38f621ebc41e85df0bba078c877425592761222127d0d5056e43aa125cb7726820ad479042498e6e0aaa0e3c4911262350c0e381a4847f17c443e889c817302e43064227821219d202cc1750a1e0162100c1750a1e01120fcc9390d71079e15a87a91c0507761e58d7701ce26ca0e7d5670bc10566058839a80eb0ad415780750066161c2c883ba8083010435e815915bd06d63dd835711f906be8b7894e8357205c5a241a3882e107c22c81be83170d241818307067a105c26d839a828f228c44f82c90b461d6209dd32b19ae2af208ec031006d02ce0188c5280cb0d3ca04405982ea193c328851901b201c2022c175163900b669e89291082103c30a8841107e3cbc1068b630a2e02cc33a402180b2065c0328bf3005a04c45f4803117ce2fb45f580451752008449b94ab1786088c1798bef09123512010c03117ce04c45f4806517e61bf40168bed008a2ea45f587eb00b200845c68bdf0356068c0ed8be117de1a6c49988d7154223bc6eb8be50bea1d1469c8ec880cb24ac02c80650d7623bc0228021283224ac07983ec80cb0054495802d00b22fb4022882500c9044e6aa86150d4a2d2c3298371090d00b602c8021008a0144098802d17c2204c35d851d286e1b92016c02d00b22fb4089880d126601966a88064822701145d48bed17e604c45f4803117ce1bf40108b8d17de235c482811d17c900b602c8bed00420114028811311ae2f9419088770059044e09880150b6e1aec28e8877089a193a02cc059008a2f8c0048bf302262f7c4a1800c822701645f18021171a00240988be90d222fcc00a8bef01f2353c5f68045175209cc3788be080b335140898beb0d5e2fb40228ba917c600245f9801517de1fc40108b8d02622fa434880f91a9e2f9c566811d094e04ec16a805912561d143a5874927ba248400b84750612452ca158673142614ac5258a7d0c6218cc3f084ff01821c5209dc045004240645d48be3171a04c407c8d4f178657d4111869c823b15fc5ef411397d62f8c0048bf3002a2fbc07c81311a9e2fa45f68045175200845c68be1104a3dcc482808517bd01665f38be9008a2ea40108b8d1a9e404c7568bc314c629b416a89e512da2f7436b942b07ee4272022c04502622fa2022cbed00b2011403240599a8a044c37b87750276008408580590641044e3ba813b028e047464b86a500b22f840898775028e047464b805917e604ec2ac8fbb17d6068c5f74059827618543528bf30042084440f803100b2447c28e85b50571047664b804582761a94022411397be051c5f98021171a2f0c08e8113156639ec4b78e9b17dd051e09d810b1a8904ee0108b8d17c603e40048bf302622fa46a7813b17be051c5f0818b1786404c2a887c083172f8c07c80090262353c09d8bdf027a2fcc4958e70828f2f8c07c80090262353c09d8bdf027a2fcc00a8bef17d200845c68e9b125629947388a4b2be904f60048bf3002a2fbc0988be900422e3440a881f17c214bc09e413b97c60084004813117e60f9c6959317103e09d2089c81f17c2206c5f7881517d62fb40108b8d17be04c45f481a303b61a6c2fd8bf3006201940858be3019214146a78d9a80cb235c5f2404587ce3cda010c021008a2f0c09d863f17bd0116032804511ca) (ReplayFast.packedGroup 6 0x4e46068c35176203e461c8c1f186e3f346b58aaf134627cc82f88d91796008474483cd06062e540778120827302744998f5c822731745db91f518b502760988031002615fc30a86a50206027408580ad06420b6c0898139295a0674326873f169616bc81383130f5e4dba089c6a5102a01f408940ad821629ec178409d8026185435281a30f52027403e8d3d201a194c3ec8203049a530405641a38d4a1854081882512d63554178813907da0d9c18941038262004c6eb89331106040c79682f5124618543528f2106020bec8b59595201a362a0cbceab121903f607e876282db1aec4098b48808b30e46328009008a03da0b3c2b101f6297c004827318710586531812c82731a9430a807b0ca6148c2708602825b1e0c3c285fb09a5011600a80fa807f21242be90f48027011400980fb001200fc08ccfdb0041004e0b6892b10b6004c81b8924810323640104013911a004a022c04502d90186622928f184d011602280610c2a457c040812d023205840cb41198c2a1a9480687af09c61384a7b8118825b020430a915f008a0184096807100f604e40b381979aae3adc4cd41678c2a0204096807100f6011481187af0a26162c1a1844929ee4ed401980ff206e33aa09cc0ab20461ebc2c5931a825b020430a915f0d4a0184157812d0c9e3d7c09c88cb1aae138ca59412d80c218543528081027e115c157806f007e059c91388cb1aae52cc6578adb09d21cfc338866d04e204b43c688ee82cf018430a86a5010204fc8af80450816408c0b38870827f0abc20b841b1196355ca598caf09d2124a040c61522be1a940228061105604fc417882d1c2e1794778899b083602040388ca71b16414c0cb81a305ae194c29d82f122ad068e352861509c204c433686df05b5065e35286150c9e138481b866c810301ac65482e6808b0184abb817501020abc15a80451196355c0b686a5012e04fc038900d09c2046209fc5bd0b75025e41f8c930b16403403840598c9e403c2de827c808b0184abb8081055e05d481185e51b8a025c20c813f032e01143278059269e068c72c8ab6834701843054197807e065a09fc061012e1064abb817501020abc0cf8071027e01ec0b6c03f1a8904fe04080612aee0abc74a809702ea408c1898e591965025e040803f00c255dc0ba9023055e0584055807100f63512040c0612aee020404b88cb28a2355a04bd02302da107a040c0612aee025c0408139a04602ac20f40818102025c030957702ea232c1a18d57108e138c32786bf276a455c09f4081812e018465481a30272329c0404139aaee36f4420930b282a112c46587af015632ca04bc139012e068e2de85af1085025e03081391952025a09cc0612aee05d432886550d7627c48b5409780c255dc0ba8071012e266c9d88cdd1d26195432986b70e7d025e03080712aee05d446587a9288204e4040c1310e7d018604b8061082602040ba8411204602ac2f28dc5038221c409c816102da004c098873f0b0e4f5c4214139840a195435d916a8127165c57785af0ca90206030841322be185c20890230f62279c03685e1038221c42a98dd7012e024a030c08122be0adc03090eb21a1018624580811fd232e415b87b1003a0184018954921a222342a98dd701270274b0840818102408c20787af0126516c423409381021644009c49f093a004a040d45b02ea266c711848b00c200c401b803f0262127c24e8033012e03ec0498933123a020437b86fd27e62b3c193408181f6008409c80bd29fa0204675879e8273351456787cc8127516c01f885b1a890206759801e80f71a9478c406180c223240ba8fe908a6516c4e440618686408c8af8ef104b60c4c05d81c500c221c403d82af080e1cb203dd0ef10864f5c9854061907a43bc98585af0b5a195201fc031006e04e407d93370126126c1a4806107ae0e54040955b02ea50f40989023045e06040589555007e53f403d841f1b46014c4388aad0842248c0dd86550ca213d433b88e3053e084c0d186fd203e405c62e884b0fca3eaa0ddc4210dee067c39f85b90ca619dc0d1c8ff156625bc697925311ae287209cc097010101860408061012f24ac8084061812e018424d809302620d2416d81a3033e04e49d08d6d037e44420d1c49b06922ddc6d18193037e164c1cd409780c2126c09880810692092404b4139833e11ca04bcfa70f620adc67940618936024c1a4832900c2135c7d38e1b056e21c40c88a831ada552404b406181020d2481183290936024c09881750bca068c6e291cb04de01847af86550d7604e49a78263156e08a20d1c1750d7e27f2032c7b100c9053e07d8015128a053c63287f11771063e2d7900e831706e40f741818c2a0d24811915f020d048634d818081172f4462d8bb71c9e304a040c08101f6002407c822b0262024c24d8a5f181a4cdc61d808b156a25b40c5865903462f2c090818f2725068e0048c0d186a2ec46998439186e0ba4a8c418b810203ec076c0092a11022e0048e2f11fe063c5e540818102126c305408181f203b40d1808b026208ac0c582630102126ca6a83d90d9225aa040c0f90102062e24b818a810308ac07680f90346098c24d834901020e6a0d1ce7f22c1020607c822b0116088402880ed069202040d18e1b10720d1446780b50cce13948c988e70de503ae6248c43188a)) (q (ReplayFast.packedGroup 6 0x4b43298651236216e4a5690e6825b0dac591410f8062004c09a87a9046a1f3c8238175031e193a033c213126600c401b80550cee238c08781350f52019a087c0fb0262025402686fd0026001c18d90f108522acc764896f03b604b4001408381f6013401880370dfa24cc00980550262020c33b86a511c602540fd80eba1e22acc4b7812d0b6634ba041c93300620154098801301d6065407180831cce0ddc04e88cb119a47ec087801b023e3a4c02c411f8d1621c2041c0e30062004c8b3836908de408c54382d3154e020a075c88b06f60dfc466816280ab04c400983e301d622ac38d86bf01c203d4713892b023e015414a835306fe05d40b1d16715e5047e07086bf07c61c6c09888ab0026047c2b7923f06f64f0432b40eb806200dc1f1804d0262004c0758b6b233251941458ddb1256027c07d8a5f001230dc42582f3077a084c11891ca81d7058c4958eb501d61d145aa8d4481d7058c49581311d6a00c44708015006e027c46b80ea82c7004c0038031006e013409880fb14be002461c8c0d15ba307c2148d6b155e2ac45548ab30e823c244ff896f11ae30c4adb86b3011e1f8c40d8957051605a461b8d7b249647ac4258e5d10f621f4730815f0f0e1d143a589290f4a254423a89dd02a244cc201415f83b228ea08bc0fb009a1bf426580210262004c0038483048a0cac6b540fd81f600240988013000e53ec8de408b91b60082026c13102be04c4609816317a2022c5db811718be03f4026811507da00140d180fb1a66055c62d41a381fa022c026811502c606ec1f6416381fa0f34098883a822f04c4045801501f6002461a8117286e04e208bc13101fa045c1e693f2822f04c400a80fb001230d4a1b808b009a04540be8c1281fb01340988c1301162edc1df8013000e045c0e48d530c2a24cc4958c5f01f610a407e8c5b1a66049c5e891cb08b903f608b81c902621854045804d022a3fec62e80ef11b203f4010413d86822ccc5a69314822f04c40af8131011630d400480fb002a24ac47788ed0d5e1d52086ccff021a0d1a07ecd5523961b9c592408b81fa022c0e4804d0262304c08b803101fa04c40458c5b0392013408a8c130026001c07d8009085230d43528d5504221f8c40d8c5d0672317c46c88fd00422abc3a087b91af613d4480411798b60454085892b0aa230d44768c25056231743f18117250238ac94c8cd2822f042c61a892b1092243c37b8f5d11b204f207ec13107ae3fbc010408b839209ac02681150262304c00980070f660a0440a80fb001210a461a86a51aaa386468d839d004211745e880df13f6284471f80310e9a2abc554856713e627fc1ae83fd022e058c46c8256809b04c40d1808b009a04c45cd892b2351022e02681311826004c0038bb7011603f45e88423076600c4495807d1092317455d88e118b5072609881a38346317207ec04d02622e6c62e892b1d6a068a045c1311736013462e892b20fe0202026c1310116013462e408b82622e6c07d8009186a1afc6098013000e29ec0e48c5b0006317446a884b155e1d0479f84f50116038416180fc811704c40048c3528ca309453d8c5b1096317400980071826235455787411e7e13e427a88f50fc639746bd8aa913fe00c401b95c707d61afc5748bd1071e087437692ed08ea117446b86e11886435456890b102021e42026c131173603ec0048c3510760f6449a81d1009a01540de9230809b1f8c0988b9b10324664001804d0115074649a86bf0262004c45580e1224e015445693c10b95068e098923082fb04c40af8113806200dc0988013000e044c2b58bbb188e30a45ea8b9f0d02076c0908c6d002a03ec37e91a6824322445ad80f718c9044e01881310026001c46b8bb3179a30845cb8ac508461a6c0ed811318923db418f8905213a24ac37b8a1512d2243a089c0310262004c0038015126603ec6f184fb234d03be06b86a516962364643802101de071406b88d9004204e409880050026001c62f8bbd000630ac5eb81211342037c07d892b03450016018803701ae01540988113037a074449580fb000a2e9c5e88bc917161bf44824113806204e409887110376059a03ec13100263cc2002c013000e03ec3528b4b09ea04e47208131000a2a2403e83ff02fa044a0e8c139034507165e3801f037f03ec0ddc92b1eb9068e6a98d510f4220920c4c3cd1256354c4778f170bc60c0c32f921081af04e402a81310026001c60b8c5d177631b461485fb063e068c0dd81bf17aa3a2406b8b9f14ca2a2c1df942b03b61a6c1468b05117e0a7423d82c5275228740c480b30e923a0a0dfc1311776317460b8013000e108c1d9909d2a2e1d0c5cf41bb8026001c5098a1113e6035c5ea8fb101be0ea206bc9d51346068c6148bbb0262317460b813900aa3a241e68b9f01ae0efc0ed869b008e37aa0d1cc29026204e46368bbb18ba305c7208013000e3c0407b882518ca068c5098a11142a27cc6ac8f092842235439295b701f621ec5cf8dc31e85068e18f8013000e42348da8bd52b6e2e7a09cc01501f6002409c81bb034630e20ddc01501f6023c09c81a38d4a2532047c0090cb204c40098007181a30d45d880f9183e3f343fb8d6b155e2acc55a89a3145e25bc4b688d900421c445ca82b1077e011c9bf81d1011d04e600a80fb001201540988013000e) (ReplayFast.packedGroup 6 0x152457b8005006200dc02280671832000c5eb95ed15ea30ec352810b1c3203ec19c8c670086344a033c0050002005c3f780831796019c60640838016152400b8af7008a00c401b800f009a1a940858e1901f60ce41ff8d7280cf013400085fb0016152400b8af7000a011401881310026001c5ca8067125603ec52f80df14c60a32033c00b0002152400b8af7000a01141eb805582620482022c3d702021acc64890af024a23ba002c0010a92002c00b800f038a001414580ef18750006007808300ce02a4005801700aa01f43248045178e00040df40558106019c02a800a808b002c3578031006e003c00b81310c2a01f402885b7037e003c00b804d0262004c003952f0dfa344c55a896d0e421f9442585c909ea194c05e83150089020e01880370016003c00b804d07ae57f460f8c2b0d4a042c6aa8e1901f61f8c61386fd0b9213d40568b4a80fb002c0988935037a159476240678016003c00b8c0b000a30aa030c1bb001501560dd8017179630345d883b3001e004c07d815708c5002e0059509001e015400580f9006e005c026813100121be407d809f1256235c1d2807d211e30844248e2b11c2572a02ad253001604c46cc80f9006e0154009800700ce2e5c618812b076a0182033c00b009a1494389800b00aa03e401b804d0df2404c11e4061972e303c06484231a41015600b92768017005c93b8055001e4a84005806711ea1f8c53d95c700aa50f4007804d0262004c0038031006e24ac07d80950dfa000406f8ef514c62a2455780610e82235c6d5884b0b923084730823f0a0617ec0af878680cf004c0038055001650f41eb800f009a014c00f806711da566c3f1808311ae2e5c6078ae1161a308462283b50846076c5328a6314da27cc53e8d5912da4f8c1ad80991fe6434c25b8213043a11d423c830d052e2c5429682470fc1020e3a28b5480cf013400f81310026001c0188037125603ec04a86fd01be058202ac00f002e31b45ea8013000e002ca1e800f002e01340988067003e305c578856b188e30a45cf8a1d084617ec1da81db14ca299c53680b301e227cc5178f0912da03dc02a81d71e1e319419a84751d9e0d6c73190c50f6e0bf44ac4067809a04c4ae3856b188e30a42fd868100ab004c0038031006e24ac8c380fa8017003c00b8013000e015435f907f0516494c0188037125603ec0058bd5177603dc1d98ff718c9002e02680fb0dfa005c009952f000e003c14583d91ad62ad44b688d7179a2ecc005831f076612dca5d81cd017a27b202ad253002e49dc02a927900aa005c028800f02fa05b411e80a9009a004c0038423002e427450989f311ae3ec202ac051001e005c0268013000e2f345cb8c0f17663124211909d02fa284c0b689f320be3112022cba7213a2e2a00fc01f00aa2e5a00fc6810089003e007801501f650dc49980830d4a1afc69d8017009a019c089801f221d020e499800f286e39ec40d81390206019e00b804d24a641fc089400f802a03ec00480170262004c0038bcb01f2297c6068d6b155e27cc4998067013a2e541da8083129a003c2ad4083802a03ec0048c0d0262005c5e580f914be004c0038d6b155e27cc0338083013a24cc35793230271019e00a80fb00123b94499801501f600240098007129a1894ae78c3680ab1a6c61040458d0a2e4a00bc067011e00847ed8055011e008402680170d22029a00bc06701f203ac02a808f013a0434495941f01f2027447b814f006e24ac00a801300422b1c07e874527ba248400b84750ac223643a280f9006e013437c8131182e2eec57880450ad631b45cf90f3285607dc5098a1514963c2431986311cee031c060884f12b503f602686f90026001c0408c17177631b45cf8f010b1a3ab2075c08f004237b402a806701f200dc0478021014e03ac6a280210026001c026829b11b2035a075c067011e046204ec0fb01fa0024ad5408f80ce03e402a8131013a03ac00a80fb14be00240418c392aea023a075c09d079a004c03380f900aa013409880eb021e048449580fb001243c46068b951876307c97f8ab312de0a32090c8ef1eba1b22087c6f71b3e297a075c09d06820f3403380f900aa04c43d48a052a260c0c26a81670a2a371499c80b4813b0f3403380f900aa0274075810d025e03e44e7826d23950436009899e81d7015403380f9079a027400a95fd031102760988013000e03ec52f8009181a10a46b58ab512da020cafe8eaf10324e4a041c1310012004c0038c0d1ad62acc4b7804d172a076c6cc80950f09019e02a80670c561aec028808302da02741e68d971b6a04f440c838704c224ac293409d8106008446c8f708107019c30a809d0106019c04e862b2395027635d881329e5020e02a80670d76020c8fd8fa10a76296c66a408380ce1aec30a9027040204c481183130106027401882da813b004c9df872c80cf019c041c92b01e5019e041806700aa004c04e80eb02060f345af91cb027a04340ff823081d7027407d8031006e04c404a810f01d6365c040410f809a305c5dd8c2918da04845cf40eb809a1bf446b8c0f1842449462489051765027607d804d006200dc37e8131012a004c1f092152aea23bc33b80ea8107019c3528d970139019e03383cd013a3512033c9330262020c08786a500cd043e00988f1021e209411b822d02ea)))) (q (q (q (ReplayFast.packedGroup 6 0x24a4031847517b236241da87c2809b00c42d585d51172019a00fc00115f21ea4441885d107e15f402287b300622244026880f003e29ac61e805918fa01cc02d833318ee015449d8a59136e306c5258ab302ca18c2039c88310ba1ea441f804d101e00c40394059901e00c412a805900e716ac2ea8067819e165a02cc6b111820bdc1678337009e15e42bd853d15dd01360008c610f52220c42e883f006230b4948805b00c2013433b868d187a185402c8ae70bba1432030c0011d15016e022885d110624b403988c480ab00040188037130e31dc82c86d4809b0084023c0012a0d011642e86228043000412a8c1b110600c46168c611eba24b463b9059004224a49a090b1180e30f421488ff155e292c31884f526ae0392010c0011eba24b463b838104aa306c57c87451e4224743b682e506762efc5ec8d8911fe3b241d98021155e07640e98a1114c627cc85487830bde1e3c3b5874f141610ac24283188087000444192fb183607e46308677008632146168f5d02021a341218c3d21623c843b7891d0eda31bc9ad8b6306762efca7b8bd9109221747408c688087000433b81f911064bec01880251eba0404066892d04862efc63b853d0a76416455e80db12520cec1cd90a11e422f6417f839d0aa640a43d49074804b0004779401f90ba06a2001c00117b224b444192fb18ee362401881f920b223fc55489bf155e27cc0108a631422306c6308af9112200dc5d1801f00060ed40ed8e430e8a11e46d68e490b321b52010c0010062356406f83250986416447f401f80024bec018803712524d044908475180e24e400140178f5613943ec4015850a0a4c4b340138692007424f816b1e52165427287d90476496c4b3836d0451003e6ab8388801b210403a883e8017000449181af1251002615a84970209001e0009312800b1ccc01b8123000700046308c1b17462f6463b83b51c6d000608e80010012000c005801318ca003c623800d18da00040038009123e317400286fd22a20e62009c00b001e311c00080070012247c62e80050d02003463685fb002e18a42a487b301ea004c00a8b9f1c822eec07d80470dfa4a3c5328a63145e27948638e45026e1b5200bc0090002001c00b86a52955005e0058001000e002448f856a8017002c1358001126e23640628020802b0a44004400b8016000400380092956235c892400b822a00040038009123e0f7446b89371a0223646a98021176600bc1a08491051222f40054013902a131a006c001000e002400285490cfe252c66d8797123e0cb46a240098002001c0068009002a252c07d8eb501d9002600080070012117c042894306c6003409883dd00b614e40f2819724850026009800d051604c400280fb001230d461b884b002e30c4018803714be456a00bc00d241a0002009c00d0002004c49b80fb001200340038eb52a11004e000800707ba021422f8693103900360988007000a15242d48000800f00c40068007001e5422003c001284a00dc00b80fb0dfa003c3ba8095000a1524000863f003e004c0038045009a009495085fb11ae010a026c00108860cb2022c00f1a89010e8c28bcc804b00dc00b86fd000a004c0038bd5188e31b406f8a63251d005e0068001039204c461a8c5d0d4a23644a38020801b0004006857f001203ec0008943002a04c431480050a9235141e984911a1e29a409081c7034a20941448480801b002407d8001128618a405b800c800b00042bf80171842236c0028017183e002407d8001128604c42538021213612446878a690c16179c012920d034a116c3b981c703c23e4c83440258002001400b8c1f001203ec01084a72136250c02a4017802e008410a8000802f003c890400b80020f4c1ca818b1df50016002800b0d7600043f98013000e24dca558f371f1a290c1ce800f179a31245d98c451fee000a007c57f0001002e00080050afe3082002c001011603a435d89468007509407d400180023514000802111b20014001800f002e04c407c809f0e39001602180010042236400080210026001c23b86a50006002c06b89990009002e00b8bd50006035c026800100420e7c0098007084611dc30a86a50c52000c08580fb01be28448a38183006200dc37e8d131d662abc5548025017a27cc4ff807b0ca63704291815509b225546324003802e004c0008021001e001c001800b008611dcac480451aa6293c1f6828b00c22f546328f35177501860008080808b005c00180010042002c02195890026001c23b8615006200dc357800f009a04c449580fb022e443ca9786fd29760a2c2608521017a2ee4329894524fd010e0008ded0041002e00080211bda000c01880370d5e0004010800f002e002c07d892b11de0fb446c809e801700040108013000e11dc0078017009a002437e8c3b179614845d84003800200842a880fb00123f6c02680130aa2005c07d952f006200dc6898ab512da207c0008021026223d446c854a80030004004806101f500060008c3900060004005800f002e0134009800717aa305c07b842300862e7c0ed83b5008a0f5ca1e8d5518521f8c0414045aa2e36547d8404380161854007893500fa01144124005802e2f5400781310026001c7878a13142227cc06f80fb0216014406b85b71f61000e000800f18d90006005800f002e013400980070002) (ReplayFast.packedGroup 6 0x2ce000867c81630004a5140ad80023212055c0010c8502a600091c8814f0004803409f80020fca04ec001177d02660008c608127000457c408f8002306a045c00117e1021e0008c72810b000463b40818002253a03ec001185901ee0008c4a80cf000463e405b80021b3a02cc001187901560008bd8808b00045d14043800220a2020c00118dd00b600088208057000463440218002208a00fc001190100264688c5c800700040018ef2800b491c64a8d068007048c000800500aa011402c801f006200dc4488c7718d2416401680731eba00246038041000600ac021802080130014441934100123c82020c001005a001460380731eba000c3b690b0805b0004018804500aa31dc82c801f18d231840028059110600dc448802d180e35ac2148aaf15522ad452589ff12da01046168f61187a016c5f8847721b20ff45d182a122d61cba02dc615204e00c41e483412046041c18980bb072a0de40e086828083000463b905918c2301c6b58ab512da129c015861500821a8c8138ba30402436416d93bf17e20f241a0923d025a0de2015c0010a9231846038d6b156625bc5578a4b155231bc57c84a7187a4d3406686971746052c015863125d2076c75684ff018e030449e878b0e9228f417c878f0f920a8c10d8251131500b60008883005a1d14033402d8002220c02d8343056600c4022805518ee41640338031006e3c8403182b525aa1084421814d11fe15f47a486d8800b000402d8055008a220c0188037005a0234044887329be0014494874500f60ad46de88411086108446587af0afa4b540a680ab0126297c36c89b71566048c47f8c7680f700040228269000200140188883003e011402a8059005a24a43a2807300f601f419d8923011a016c04494df10e6048c63b8c07177e2e8c6b5842903b62acc55a8ec912de25b433b8697200e021481a8b0504021ebc2f5830d0a8e0b6c460855d088d01f600088350002129c0039535155e27cc0918c6903d2301a03dc001006200dc0228055011e1bf49894005800200b4046805b11060224a6f887300b2129c02a8045003e00c423a849d263a128417d940711961ebc2cb91670b563e2c460891d104e158cad994fd07e20de4002402d91063c84494802d00f62af4039407b8002016c02c84a7003e220c29e85dd0bae209c42188c1059e109a016c00111063c840168067a6824d32016c02d11063c84494805b00b2129c02a8045003e01ec252914b25c6021c1e090df1192435477682ad107e0cdc0339149118101ee441892900aa011402c8031006e2af403e807b0ce901f602d8059094e220c46490d521d620fc15685d5084d01ee23a807c805b00044418f21125211d4490805b00aa011402c84a7003e00c401b88b9104e00b400e87b105d6210441f8ad3041a081c033807b00fb04040918001177e2e8c1df807c80f700c44948abd08ea00dc0b78397073a0202033cf21125211d401884a522964b8c04382430b2e1ac403691671d960012016c001104e3c844948475094e00c486a85630cda021c35886a303e600cc52f87390bd2164408380b129fa12940918001203216442c38c6118ee31a45df8ba317e2076c70287c317b210840f1802c80b70004779800100f6019c0918c6f269a000402d8c07003e31a443188611b16212402c84a7008a220c045804317b2008474080cd177d025629e853b157a2cc2045c1011eba00c419d83cb01ba1b8c1a0891d16ce211c9a1867516364352033c00100aa4c4c0008031006e007c02280591092016c047808b00e63d7403d8d8b02f2224403386fd155e2acc55a8a4b12de25b40918af918d2301c6378ba3000610a40ed8341096634f434b8c3d0f0a1e2c9a5814b00561d2449e82f9147a0c3c3c7408f800209a2045c05b0e66220c23a89290ee21dbc43980731eba01ec09180859e52000a041c6510caa1a8c57d4081824601f60008c6118ee301c71b8ba280f7000403d8f5d269901ee0008883008a015402c84a71b16016c46488cb0f621ebc03e8831116a01ec3b789290bd24b8c29e81070f8e19bc33b80810176064c32a86cf02460082040c00101b20344367407d80624b2c3b8815b125202ec23a80d123da001203dc00100aa4c4c0008033116e20cc3d787b1119623244318d8b1092016400f888300e61284083810506164e7c0918c6918de2efc3f58e4f17b247b41be8191017501ce000934c80cf4dc47d98bfe80b7000477980011b16220c02d934c80c73c8448e8fc280b74d0412581491e41016600088830246306c97d8255162d01564418177125a217c6e48e6d00b2118402a8d2880b324b46e4805910be05dc4418031033e11a416c82d3030e4ec43d78e1327e9016642f892d02ee220c4e2891126a241dc02ac9230b5e4d8a022c0010089013600083b117e21d9c60d401f8002007c022c9391106383c0fc8b16805b06840e7401f824600043d4888310ba20fc0188c61003e2e8c03082550b9a306c49681db18ee416402680451182203c4089007177e0efc02a8bd9005a1dc43b788731fc100b6000888318c2018412a8c1b003e2e8c0ed885d0f5217344968c770062416441f804d008a23044078b63125200b499386cf26ae19b424f824f10e5015621c87c3253e3b22022c00110ba220c3d485cd125a31dc12a8c1b008a0bdc1678f21066e)) (q (ReplayFast.packedGroup 6 0x62c02281db240a390c07d8a15142e3c2408a80e505ca21fc18b8f2101ea1a8c0b3866e822b054c9a340e580560874043809301ca1edc4b2878f0f9214d42c189b481f736440228e430846481404c81db00560d6c10e835d017a021c6c6809321a603cc25b80e5109a1edc4b289510f9214d42c184de81cb021c015838f0c2a02643dc813509ea18043d286530e921a8c07240f388f2479a04fc2a10bb501ae0358615004901ae012809f01f61a8c56794152756457c183806b10da04fa04fc0252022457c04f86a7162203cc08a8db909c21dbc12941158d4e0b343369037192503b601a878b0f121bfc07640f38d4e4044588915f02fa04848068e951216043c9d5813e813f0094000809f00e503b63ac81ae813f126c65b834922be060481190830736027c12f81931e4254c49a040cf8f0a1e0c58f85f90069020e3098082811316b4a0a4083925e351430a86a10eba04ca026c5ef0e921e22000c12300e603cc000890900320182000c0730c2603b403980f3011e013408a8001120e009400cc089003100060158341204618b4043811d0f96011404c81db012624549ff884910da21ac071837d06f2020c10983c9242e03bc04e8001273e3bb41208165063e04bc3d890270bd60c9409e942b142628543a08f090f7e39dc27a887b108e051c2ee80ce81db01cc3168613010e01f43e580450682023c04c8115204603b437b8e952bde0274482804081db24549ff8afb01c603b20b2c789151a3d0209ec475298e24a443d8f1d06ca2282041c615010504ce3378f1f0cd9039604c808700fa039405385fb1f92398a092c6150ed1045643b844d23f20494188811501c6358cab689150a3e29ba026c123009902ee029802d053d0136026808f017605dc02283bf013a581411d8a730266038c82190768177023c02680bb027a02741df8045224e03843e586bd05ba41dc74a86e8827b0e7402680bb027a3a541a081b502ca038c03880fb068204f474a81b502ca2b7c0d88b2282cb0de432a851920ed02ee0b2809d0176201c01240bb809a059404e862d023a023c1a0839d00a6018405d802d15322c8a0dac61502ea2a740d8c25d070d059608e808f009a0efc02280e10176009209ec4652bdd02ee30a8341073a4abc1bc82dd08aa41dc2338e951652194432a80450a260efc04e8b211ece041c325813d017501360268165100e35120b2c165075e023a0d7c74b0f49066e0388e950ca2066c48a41ab8d4606aa0d2c1e10349053e3d4811d108a16fc20a8d3d029d06a615a888f108102b6a368a628073021403e8087013203bc05685fb0dfa51b401c41a79b1a35640da41a581fe1ac426241a3a5fa00ca04dc1e1041e03fc170906b0395013e0278817013506863f887ed0139065e86a807a832b2364020419381b6041c2a18f210ce9063e30a87d9196e08e474a891506e619520c5c0eb2161062646b807a830f3b14a9490b082f724b4437817b1555060e0ed8ff322e60c8c50b86d31f8d05fe3d585170fa505f630a90aa82ef069c16f4119a1aa42bc33786ef04e9039e22a93191aee039c1bc837d07923bb2069c3b9008903063878ea0806b07640e9803480b7054401a402f800621240b4805b011200ba046c0c1005102262509473011202341a0811d111e537c43988cf0f5e041c5a7839b05fe4c64421814700da16bc09e891506de02ea017c4a128e602240468849111e3d7471a94df0eba020401783c7069e496a02dc00302d2016c00380d3024600aa069c84b02e5016e42480199e420d0408e8f5d0032185481191610626041c05d89d90cea070455e849b1236177409e806b1eb500663098f5d1e4229a41a0811d00b62234438891b1ac216540848395079210fc13181dd003a1ec41038845028e01b40fa8019023d016e3098f21068224a49a08abd00b6232487590d5107e2b4c156858700e25234ab6405b92522af49a0834122c2233c3d781070cea19bc29e85dd00b609947ad811901a61fd20b9c123010d05ae37d816a82e3047456780fb0d462af4183892910da3c8482e82a9028e1ebc420413b925a04ec2388f2082db435412793ab1f4d05ae37f895082d3048c02a41679e420424083866d0a7e00ca0b2c3ab01160e9c04e4163913e168c451403b8d5200ec019853d04f1058637183050675004e3d48012812f1ebc04b400d85d60032092c44d0249057e035961682b71b4439f401b8da2006a00cc6d10031055e36881b082ab1b440b8414f8da21ce20a4c6d11cfd051e3688596827b1b440b940378c3a00da04bc619012d04e635895e8804f009c0a34137900649ca09ad23b09f904c646684b0825f0d24114412d8c322caa095c6b50e3d049643b817e806300c415c412182ea2b4208cc3cb167d045e1768570822b115443a40298052256a089c03b1f35043e3d78448821b0f240ea410b878e1d5a082c3c912b9040e37c8f6081fb18541684075856e01d207dc735141903e6091809281ef048c04e405782020fec86a860d0d9600ec12f854d01ee0c0418488cb00ae036a07bc10107aa0e5a07ac08701320104972807c81e304042a64001800212fa077c001130d03b600086cc81d700043b640e98002202a072c00108650376000868681b3000434b40d780021bd2068c00101c9033e0008330818f000496c40c580023a5a05bc0011b11) (ReplayFast.packedGroup 6 0x1a34080807d019a21943d480188053184c00a401980c214ec04a853d24b6081c0ff8a07217e005e2d68146802b011c004c00d00020054004868f1f09005600a802300320474497802e802b0064006867700460474000809101b2019c27388650f5206a47908119027200741758b87049e05b4438903d2756051c22b845901fe386c2d6832f0c7619cc0db804f0285003600180010246016404780230f6600640b488f7010e01cc30988650f52003400a89d3142228b45318a89002e0aec02482c9058201ac047831d0576026408e86f9163e0c9402584230082348407984af007a0d6c0618475008a27bc0148529013a0f5403440498246023c04388f70002006401187b300e6184c43287a90132003400a8a11145a298c54480170576047402c89d302d20c94020804900d70e7405483b501ee0114034c0250f52040409483fb019a03ac785936e80930c7437c8b1f0096108c69080f3095e03240618475008a00a41528219057e0d6a014c31d01d2136406d88d700f604049f2839b013a0684123821f04ed005e08e8169011e016404c83250052108c37c80870126005c1db85f90b4e16749d491a50f0618c40e681db00f61d1452380451eba04044ff89bf0db6053408f8841013e24a200bc08f00b2026419280290096010437c80870126012405483b501ee011400b88f3019e1e2c07784ad019a22943f180c68093026437c8b1f011e012c21180931a4203cc06488f3019e1e3c02280ed225603bc4b8809d019a012403e85010fde155a014c4230df2076404180cb02a2039200bc041010e023c18b887f005203d200ac01902d2048c04780730c26026400683250846047401188650002016437c8d1d1b222794318923509ea011454a90bf0afa40f410986d506b61d14077839d015203dc080804f02523c2a006c04100461ea443280010692126c6e29441001a116400a87d3065e4c9c5c388d7032d005601188650f52003424d83492882371400b8019023a000400a80430ba601a403c8d61029100361a48da300ee21c4006404b829604544ff8a60802f008c56190bf0f5221941a4849b119e005c0258fa701122e1a025c0b50736473492d402fa3e23c6c43287a90116153c710888d05a601aa011c019000200bc09180230006026402c868d00fa019c06c86770056023c0b48087003e012c4e98073019a040404e80a904460c7c13b8247012a018612190370ce5012e020809900b21a3403e806701b2023c0b48d8d00e60334030809c8047000c091802b0082047401780990002016437c808f003205a4043801f008e030401180a9076a03dc022804b145a298c01280cd00fa17ec046878a8097048c00c8169011e008c1da8045015203dc000811d005600bc04c804700b23474081807d0053033401240238002047400c81690246023c015802f0132007c02380590df200a44e98a1114c62a2401280970132021c08e86f9163e023c0a580410182024c4a8807500461d6c3ac804512ea18044ac80f50096033404e822304fd030642685071a4e0d2a03ac38f044a10d47a940238df2076c064803d097217047248223004500a6000811d003205a4091808f005600bc04c8087003e011c02080590df2363468e8d91071e020c88a863112c207ac014884906b607dc2108423064a0d2424d8da316ee01dc03a82a110e220fc0fe87af048e056204bc0cb086e3482046c505026e17ec0c284c8805f184c039401980320004091805900e6025c06c80670132040419d81610d1a2af4790816f00f90066012802f00e6219400c402f804a0474000812300b2023c04983550056025c04c86f900e604ec01780c1010e007c02083251eba0064653890902f20d3406a8045013a039c5328a630e82292c4538ac10f7618cc10b808c81cf0efc18f81db0df2052c3c580e71cee3c74549836521ed039e2fc887f0c0223cc1f78ac11b024272072ca4b130103561e4834106f248f405e82131d1d02beb02823b002e02ba03fc3c9047601fc37192ee81830d040008455093600c4073408d8182023204bc92f0c69022e432890f1a0a067c3d48841107e0b4c66f807081071c14982406b908a051c16e8e0c80d31ea4a0a84590a3601a40ab8e1a80c3088c177404d82c60b8c4514001824600040ca808b01f60092000c04d02f621943d480251a7a025c02687a9004a34f430a80010106048c047817b010e018408e832510ca015404594c101ca1a9c035873506ea04c4ad9952a80d700940418123011e000402a811d009a05ec0438061064a022c07286a729821ea469e861510ca3f3c5948f1b01aa066c0988b6329b901863d4886500c218544cd851702fe043c021861100d6561c7e7858b2829039623b8423013201f42fd8045014e060a04bc0db0a2e05fc0c7804280d71ea4432811d1d2a1cd4157815f2bb62a3c28b8146809b000c0398123000205a4047804d07660ed404e804503160092026c123010e01cc0008169011e01ac19284230106026408e80250c2a3d740728a1114c6434c07d804d0d4e42c47628187162240dc2768b63160e025a07dc61522c21a8c0b890371dde21c2026c099008a076c049807d014e01340ed8e9b02d612da072c0730106000408e81690246023c015806b064a007c04380250c2a45840208423013236346c889c120be0d741ad809d017a))) (q (q (ReplayFast.packedGroup 6 0xee00181728067013c3518048802700ec0194001823a3c440a4800080170004433806b011204bc2c98b7680033c4424d80030f5201740d4800124b6002c1cd8871002602d200dc05d0936006a00cc06b00ae006200ec05d09361bcc99a85e510e2070c70d401b9f4e179200bc7a9003632dc86a824f003a023400b8b8680630174025849b072a01c443884d70016555419e803103220552000c0af000101fe03f8000811b12f4000408b953e0002044ca730001021e0da80008027004c000403180620002042d26b0001020e0868000810307c400040798146000203bc105000101d6881800080e31654000406faaa60002036d473000101ae985800080d32a1c00040679a8e0002031c3c700010186071800080bf0d04000405d8686000202bc4530001015611a8000809f0f24000404b87960002024c001036a0d045678abd0dc251cc0b383948077000401d8de4808f0004af3810a807f00041e481b51e5100f600086ad0eba03846a0872f024a3a6433d84e10e5647ecad9852301461bac0218232806f000428e80e10d7a463432b8175153e017c050402f85960002014c00107960d0489387cb01c208d401e931502ea195428b9554804f11ec87d401b806e1ea400a40198002147c03787a910ce006454f812a803300047ce87d90476010a00acf29000301cc0008024801b079c0054001824601040018087005200040478169023a006c00680590d8a2abc52589f300321d740138015073a0ed4094860d0089009e3ae811d00521c0c3f181a10172011420280c9042618dc27a92f6802b00643ae877500060004091802902d2023c08e801b00b21b1455a896d15623c2455789f30e06021c05b80151c5a36b40228057013a0c7c29084b7028a11d40ef8929137621ec013401b80321d746a081090c2a38d48b081128033000c000800f80463d72000c18d000100263ae86a10fb64782000c02500320004039839d0246006c02c800f0012082c01f400f82460264014811d0dfa00040398055008a018491a809d1496003c55780b0803700040398019073a04a409180990052047437e80410006021c02a8f11064a037c5168a63003601f42fd87ef0f52371436e80db0a2e011c0048045014e42dc3c58745023600bc2aa88710a56089a023c0030086429a00dc1230052026408e86fd000201cc00c839d02523c440588aaf13e60154192842f01fa147435181ab017a467c806809d06c2011c03082130b7a123a00cc123013200a408e86fd0006000404380550056007c42585c9034e13d45448025024601540158003010e0474014804105e6088c04e82131096007c006800100e60e74004801900fa006c05d4019800201cc248839d1ece1b840ba86a3075900060c68019024602640398491004a047402a802900961ea401f80450002016406c92c9009e108400783491f4e018c9c4825904c6444c0194001823a048c01480990dfa00640018073004a0154000832501be40a40528a89042602f4024403f823a048c01480990dfa1244004828321460b1c17f82091c6a223c92d8745007e211a024c7a90082021c30a8d3d01fa01f43f7804880370c3473040018246015430a811d0052026437e80030082021c71185170002006c1a8804301fa1a8c8cf819d0259006e02286151c46145c08784d90f52122c314811d0052026437e87b3012606ac03e85fb0fde029c033887b10e240dc6b9801b1092214c14c87d304260a3c1498dad08421104266805d039a06e4513878b0cea142c532852b2101019e08e86fd199624a40198745035242dc42480ac8003185471185170d4e4fbc80680bd20a652ec210800080931ea424880db0a2e0a6445486550fae212482980431cc206641e791c0803721442fb8eea801f0f3c804849100923c8412c40018f5206a42458fa702da3c84494825910e2078407f86ef001e072c1e08b630c2236e4000815d02be01c2004c491023a0f940048101225e0a0c0788d5d28ea3c843da83c109c207840e5800d16c63ef400d8a95028201b4143809a80c30f140698054809f00a41928055008a4a8c02c40198032000c00f40198032000c011802500973d74039401982460264015800d0052047437e80550006021c42583990b922abc5588aa90e8227cc00c8f0913fe26fc75f87bb013a0874012861509ea000c0438029023a1bf402a8093008201cc0c584911aba011426c810f1fa2012419280d7085e02fc3e488b111861d3c4f182670b360a9c30081ad0da901261a490a5198e579a000c001029d00e60008038808f00040ad400b8002002a01ec001278100be00080c4800f0004003402980020212011c00101010036001812300560154043801f001a01cc000839d010a016408e87030056010442585c911f603445578741149635ec7fe8359013a00949748023011e0ed402280eb01720332011c677092200243708f6701b2435429d85fe801b021c000808500b204743818041109601542e488fb155e1d045258d7b1ffa0f6c04e80d700e6003405b9286801b00042458085023a01649748677079e4024088800d01b23c846f34019844a486200ac4410e2e032ca5d4001800209ec012400d8132016403390608013040400481a517060aaa004c3fb0d62435464840018006003433b8023023a000400a800900b200a404c80d900ce) (ReplayFast.packedGroup 5 0x1c091803b0006001402f8015011e010408e800900b21c0c00088fb15623c24007832509361ea4041809d2c4621ec006400f800e00ec091800f0eea00540478429023a002402c8703000223ec55a896d15623c245578a4b0a92001402f80411b8a1ea4041809d0342588c7a089a710f621f400881490026005c02280b3077e009c2d08a80802f00ec0038123000a219c004811d00be37140008041002a016438188fb15623c2404787a901060274b11887b002205240d08f410bd6012c037931500d255543e884eb022d004e01d8007024600040208015023a002402c870311f62ac4784808f000a1ea4041809d2c4621ec18f805f1b8a2ad44b6883f24b613bc05a931507360e745294011857a017c6e2875d025221cc494838b1bc900060918009000a00544248011064a005c0004011800e00ec091800f0eea005404780050f52020c04e831f0082068402f8dc510a2214c424811d00120164381946715622aa455a8f09137e25b400880250246001c07c803b1146023c214811d0a9204a4017839d008a486c07984af0eb201340d985c30da9004601d800701f21c0c43d887d10fe20fc2be94530daa06b402d40098076048c002805f002a023c04080370a3a0274022831f077e002400886b51b8a0214024808a8023000c0038123023a023c04c80230dfa076c00883250f520072008c123000e023c214916d1a290026424808b1b8900160128003000e00ec0918015003e00ac08e80050026002404e80111096023c3ae833f007a0c94022842907860efc093887b08ea24a2009c123000e00ec015805901a207b2004c003008e013c0088005005a017c03c808700a601dc00480248023000c003803b0246001408e802b109600540118f5d0071001601280030246001c01d8011013a0014010811d0056212c00f8015011e00bc35480510026016438188fb0b922ac427a8f090e3215ea009c12300220274002875d0d5218543f387db157a068a002c003007603e40918007002a023c18f811d008200ac425801f0132008c37e8399000a2ac455a8f0912da588c4d38f4110f621f42fc8923266a00d423a8325085212ca008c00f004a011c027805f005e00cc00984a30021011e250806c801f0094001800f002b01cc091804100c6011c3d4801502520622023c03b0006048c003811d0222026437e849100ce00ac00f8399156617244b784f5008e008401280070076048c08e86fd02020424022805110e224a43a2866b0cc642dc2bb807c808f00ec00380030246007c015811d0222026437e85c909ea019c248806300be331c3708025020e011c86a810e8093414c9bc80610cad)) (q (ReplayFast.packedGroup 2 0x3e0018005000e1ea400a801d003600640114007800e001402f8dc5004a00360018001000a01fc86a804300e9001e0018123000e00ec00a808f064a0104000807d0fde001402f87a90bca34f401f805500f6027401480430a66011406e87d50fae212427a9163237228b2004c00300aa01d405580648003) (ReplayFast.packedGroup 0 0xe6000c00a8005000204740038f110062003c004800d0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h64 h115 h117 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2662,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3591,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4083,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2035⟩,⟨⟨(R u71 Z303 71),(R (R Z2832 u53 53) u63 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z3816,Z979,Z979⟩,Z1545,Z2228⟩,⟨⟨Z510,(R (R Z3182 u61 61) u64 64),Z510,Z510⟩,⟨(R u71 Z1150 71),Z3939,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1704,Z2334⟩,⟨⟨(R u6 Z647 6),Z3380,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4009,Z1322,Z1322⟩,Z1857,Z2453⟩⟩,⟨⟨⟨Z35,(R Z2694 u115 115),Z35,Z35⟩,⟨Z858,Z3632,Z858,Z858⟩,⟨Z1481,Z4103,Z1481,Z1481⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2883 u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,(R u127 Z1578 127),Z2250⟩,⟨⟨Z550,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z550,Z550⟩,⟨Z1184,Z3955,Z1184,Z1184⟩,Z1741,Z2360⟩,⟨⟨Z682,Z3433,Z682,Z682⟩,⟨Z1377,Z4028,Z1377,Z1377⟩,(R u6 Z1920 6),Z2484⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u117 Z2748 117) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3691,Z894,Z894⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,Z2148⟩,⟨⟨Z425,Z2908,Z425,Z425⟩,⟨(R u6 Z1067 6),Z3901,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2266⟩,⟨⟨Z574,Z3302,Z574,Z574⟩,⟨(R u121 Z1246 121),Z3973,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1795 u115 115),Z2380⟩,⟨⟨(R u71 Z726 71),Z3479,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,Z4046,Z1393,Z1393⟩,Z1958,Z2568⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u117 Z2782 117),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3758,Z935,Z935⟩,⟨Z1522,Z4144,Z1522,Z1522⟩,Z2201⟩,⟨⟨Z463,(R (R Z3078 u58 58) u64 64),Z463,Z463⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1670 65),Z2307⟩,⟨⟨Z612,Z3327,Z612,Z612⟩,⟨(R (R Z1294 u25 25) u58 58),Z3991,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1831,(R u127 Z2416 127)⟩,⟨⟨Z771,Z3522,Z771,Z771⟩,⟨Z1416,Z4065,Z1416,Z1416⟩,(R u71 Z2000 71),(R Z2617 u49 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3603,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1457,Z4088,Z1457,Z1457⟩,Z2054⟩,⟨⟨(R u71 Z311 71),(R u127 Z2840 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3827,Z984,Z984⟩,Z1562,Z2232⟩,⟨⟨Z519,Z3199,Z519,Z519⟩,⟨(R u71 Z1156 71),Z3943,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1716,Z2339⟩,⟨⟨(R u6 Z653 6),Z3386,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1351,Z4015,Z1351,Z1351⟩,Z1883,(R Z2460 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2698 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3645,Z868,Z868⟩,⟨Z1485,(R Z4107 u115 115),Z1485,Z1485⟩,Z2117⟩,⟨⟨(R u65 Z396 65),Z2887,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1034 117),Z3873,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1593,Z2254⟩,⟨⟨Z554,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z554,Z554⟩,⟨Z1194,Z3959,Z1194,Z1194⟩,Z1745,Z2365⟩,⟨⟨(R u7 Z695 7),Z3439,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4033,Z1381,Z1381⟩,(R u6 Z1925 6),(R u121 (R u117 Z2519 117) 121)⟩⟩,⟨⟨⟨Z162,Z2753,Z162,Z162⟩,⟨Z902,Z3708,Z902,Z902⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,Z2156⟩,⟨⟨Z437,(R u121 Z2942 121),Z437,Z437⟩,⟨(R u6 Z1076 6),Z3907,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2271⟩,⟨⟨Z578,Z3307,Z578,Z578⟩,⟨(R u121 Z1255 121),Z3979,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1799,Z2384⟩,⟨⟨(R u71 Z732 71),Z3495,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4051,Z1403,Z1403⟩,(R u7 Z1968 7),Z2577⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u117 Z2786 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u115 115),Z3762,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,Z2211⟩,⟨⟨Z471,Z3098,Z471,Z471⟩,⟨(R u7 Z1118 7),Z3923,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2317⟩,⟨⟨Z619,Z3335,Z619,Z619⟩,⟨Z1301,Z3995,Z1301,Z1301⟩,Z1837,Z2421⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,⟨Z1420,Z4069,Z1420,Z1420⟩,Z2005,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3615,Z840,Z840⟩,⟨Z1466,Z4093,Z1466,Z1466⟩,Z2062⟩,⟨⟨Z315,Z2859,Z315,Z315⟩,⟨Z991,Z3831,Z991,Z991⟩,(R u127 Z1567 127),Z2236⟩,⟨⟨Z525,(R (R Z3206 u122 122) u125 125),Z525,Z525⟩,⟨Z1167,Z3947,Z1167,Z1167⟩,Z1722,Z2343⟩,⟨⟨(R u70 Z667 70),Z3413,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4019,Z1365,Z1365⟩,(R u117 Z1890 117),Z2467⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2732 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3656,Z876,Z876⟩,⟨Z1490,Z4113,Z1490,Z1490⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u65 Z405 65),Z2896,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3877,Z1041,Z1041⟩,(R Z1610 u64 64),Z2258⟩,⟨⟨Z559,(R u127 Z3294 127),Z559,Z559⟩,⟨Z1202,Z3963,Z1202,Z1202⟩,Z1752,Z2369⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4037,Z1385,Z1385⟩,(R u70 Z1941 70),(R u121 (R u117 Z2532 117) 121)⟩⟩,⟨⟨⟨Z188,Z2767,Z188,Z188⟩,⟨Z911,Z3715,Z911,Z911⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,(R Z2166 u122 122)⟩,⟨⟨Z448,(R u59 (R u57 Z3001 57) 59),Z448,Z448⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2276⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨(R u121 Z1261 121),Z3983,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1820,Z2393⟩,⟨⟨Z746,Z3508,Z746,Z746⟩,⟨Z1407,Z4055,Z1407,Z1407⟩,(R u7 Z1976 7),Z2586⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2793,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3778,Z964,Z964⟩,⟨Z1532,(R Z4156 u115 115),Z1532,Z1532⟩,(R Z2220 u123 123)⟩,⟨⟨Z481,(R (R Z3102 u122 122) u123 123),Z481,Z481⟩,⟨(R u7 Z1126 7),(R Z3927 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R Z2326 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3351,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z3999,Z1309,Z1309⟩,Z1846,(R u127 Z2427 127)⟩,⟨⟨Z789,Z3564,Z789,Z789⟩,⟨Z1426,Z4074,Z1426,Z1426⟩,Z2017,Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z850,Z3619,Z850,Z850⟩,⟨(R Z1477 u125 125),Z4098,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,Z1572,Z2240⟩,⟨⟨Z540,(R u127 Z3245 127),Z540,Z540⟩,⟨Z1174,Z3951,Z1174,Z1174⟩,Z1730,Z2356⟩,⟨⟨(R u70 Z674 70),Z3422,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4023,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1909 6),Z2477⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2739 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3665,Z884,Z884⟩,⟨Z1494,(R Z4117 u115 115),Z1494,Z1494⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z412 65),Z2902,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1051 u69 69),Z3896,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2262⟩,⟨⟨Z566,(R u127 Z3298 127),Z566,Z566⟩,⟨Z1212,(R Z3967 u115 115),Z1212,Z1212⟩,Z1773,Z2376⟩,⟨⟨(R u71 Z717 71),Z3467,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4041,Z1389,Z1389⟩,(R u70 Z1949 70),(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2776 u53 53),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3737,Z924,Z924⟩,⟨Z1517,Z4138,Z1517,Z1517⟩,Z2170⟩,⟨⟨Z454,(R u59 (R u57 Z3014 57) 59),Z454,Z454⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R Z2300 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,Z3987,Z1283,Z1283⟩,Z1826,Z2412⟩,⟨⟨Z755,Z3514,Z755,Z755⟩,⟨Z1411,Z4060,Z1411,Z1411⟩,(R u71 Z1993 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2805,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z974,Z3784,Z974,Z974⟩,Z1536,Z2224⟩,⟨⟨Z503,Z3178,Z503,Z503⟩,⟨(R u71 Z1142 71),Z3933,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,Z2330⟩,⟨⟨Z633,Z3373,Z633,Z633⟩,⟨(R Z1318 u122 122),(R Z4003 u115 115),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1850,Z2442⟩,⟨⟨(R u1 Z795 1),Z3570,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,Z4079,Z1442,Z1442⟩,Z2025,Z2658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z826 65),Z3593,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4084 u115 115),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2042⟩,⟨⟨(R u71 Z308 71),(R u127 (R u117 Z2834 117) 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z980,Z3817,Z980,Z980⟩,Z1546,Z2229⟩,⟨⟨Z512,(R (R Z3183 u58 58) u61 61),Z512,Z512⟩,⟨(R u71 Z1152 71),Z3940,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1705,Z2335⟩,⟨⟨(R u6 Z648 6),Z3382,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1343 u25 25),Z4010,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1863,(R Z2456 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2695 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3633,Z860,Z860⟩,⟨Z1482,Z4104,Z1482,Z1482⟩,(R u121 Z2107 121)⟩,⟨⟨Z368,(R Z2884 u64 64),Z368,Z368⟩,⟨Z1006,Z3864,Z1006,Z1006⟩,(R u127 Z1579 127),Z2251⟩,⟨⟨Z551,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z551,Z551⟩,⟨Z1186,Z3956,Z1186,Z1186⟩,Z1742,Z2361⟩,⟨⟨Z686,Z3434,Z686,Z686⟩,⟨Z1378,Z4029,Z1378,Z1378⟩,(R u6 Z1921 6),Z2485⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u117 Z2750 117) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3692,Z895,Z895⟩,⟨Z1502,Z4124,Z1502,Z1502⟩,Z2150⟩,⟨⟨Z431,Z2909,Z431,Z431⟩,⟨(R u6 Z1069 6),Z3902,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,Z2267⟩,⟨⟨Z575,Z3303,Z575,Z575⟩,⟨(R u121 Z1249 121),Z3974,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1796 u115 115),Z2381⟩,⟨⟨(R u71 Z727 71),Z3488,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,Z4048,Z1394,Z1394⟩,(R u7 Z1962 7),Z2570⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u117 Z2783 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z947 u115 115),Z3759,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1523,Z4145,Z1523,Z1523⟩,Z2203⟩,⟨⟨Z466,Z3095,Z466,Z466⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,(R u65 Z1673 65),Z2309⟩,⟨⟨Z613,Z3328,Z613,Z613⟩,⟨(R Z1295 u58 58),Z3992,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1833,(R u127 Z2418 127)⟩,⟨⟨Z772,Z3524,Z772,Z772⟩,⟨Z1417,Z4066,Z1417,Z1417⟩,(R u71 Z2002 71),Z2647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2667,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3610,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1460,Z4090,Z1460,Z1460⟩,Z2059⟩,⟨⟨(R u71 Z312 71),(R u127 Z2841 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z3828,Z986,Z986⟩,(R u127 Z1564 127),Z2233⟩,⟨⟨Z521,Z3200,Z521,Z521⟩,⟨Z1158,Z3944,Z1158,Z1158⟩,Z1718,Z2340⟩,⟨⟨Z656,Z3388,Z656,Z656⟩,⟨Z1354,Z4016,Z1354,Z1354⟩,(R u117 Z1884 117),(R Z2461 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2727 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z870,Z3652,Z870,Z870⟩,⟨Z1486,Z4109,Z1486,Z1486⟩,Z2128⟩,⟨⟨(R u65 Z399 65),Z2890,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3874,Z1035,Z1035⟩,Z1599,Z2255⟩,⟨⟨Z555,(R u127 Z3291 127),Z555,Z555⟩,⟨Z1196,Z3960,Z1196,Z1196⟩,Z1746,Z2366⟩,⟨⟨(R u7 Z700 7),Z3441,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4034,Z1382,Z1382⟩,(R u70 Z1935 70),(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z163,Z2764,Z163,Z163⟩,⟨Z903,Z3710,Z903,Z903⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,Z2158⟩,⟨⟨Z440,(R u121 Z2943 121),Z440,Z440⟩,⟨(R u6 Z1077 6),Z3908,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,Z2272⟩,⟨⟨Z579,Z3308,Z579,Z579⟩,⟨(R u121 Z1257 121),Z3980,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1803,Z2386⟩,⟨⟨Z735,Z3498,Z735,Z735⟩,⟨Z1404,Z4052,Z1404,Z1404⟩,(R u7 Z1971 7),Z2579⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u117 Z2787 117),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3763,Z951,Z951⟩,⟨Z1529,Z4151,Z1529,Z1529⟩,Z2214⟩,⟨⟨Z472,(R (R Z3099 u122 122) u123 123),Z472,Z472⟩,⟨(R u7 Z1120 7),Z3924,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),(R Z2323 u125 125)⟩,⟨⟨Z622,Z3337,Z622,Z622⟩,⟨Z1303,Z3996,Z1303,Z1303⟩,Z1839,(R u127 Z2422 127)⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,⟨Z1421,Z4070,Z1421,Z1421⟩,Z2011,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2687,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3616,Z845,Z845⟩,⟨Z1468,Z4094,Z1468,Z1468⟩,Z2063⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z3832,Z992,Z992⟩,(R u127 Z1569 127),Z2237⟩,⟨⟨Z526,(R (R Z3207 u122 122) u125 125),Z526,Z526⟩,⟨Z1168,Z3948,Z1168,Z1168⟩,Z1724,Z2345⟩,⟨⟨(R u70 Z668 70),Z3415,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1370 u123 123),Z4020,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u117 Z1892 117),Z2469⟩⟩,⟨⟨⟨Z88,(R u117 Z2733 117),Z88,Z88⟩,⟨Z878,Z3658,Z878,Z878⟩,⟨Z1491,Z4114,Z1491,Z1491⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u65 Z408 65),Z2897,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u117 Z1043 117),Z3878,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1611 u64 64),Z2259⟩,⟨⟨Z560,(R u127 Z3295 127),Z560,Z560⟩,⟨Z1204,Z3964,Z1204,Z1204⟩,Z1754,Z2371⟩,⟨⟨(R u7 Z706 7),Z3454,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1386,Z4038,Z1386,Z1386⟩,(R u70 Z1944 70),Z2541⟩⟩,⟨⟨⟨Z189,Z2768,Z189,Z189⟩,⟨Z916,Z3716,Z916,Z916⟩,⟨Z1513,(R Z4134 u115 115),Z1513,Z1513⟩,(R Z2167 u122 122)⟩,⟨⟨Z450,(R u59 (R u57 Z3002 57) 59),Z450,Z450⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2280⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨Z1263,Z3984,Z1263,Z1263⟩,Z1823,Z2395⟩,⟨⟨Z749,Z3509,Z749,Z749⟩,⟨Z1408,Z4056,Z1408,Z1408⟩,(R u7 Z1978 7),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2794,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z970,Z3780,Z970,Z970⟩,⟨Z1533,Z4162,Z1533,Z1533⟩,(R Z2221 u123 123)⟩,⟨⟨Z484,(R Z3103 u123 123),Z484,Z484⟩,⟨(R u7 Z1127 7),(R Z3928 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,(R Z2327 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3352,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z4000,Z1312,Z1312⟩,Z1847,Z2430⟩,⟨⟨Z790,Z3566,Z790,Z790⟩,⟨Z1427,Z4075,Z1427,Z1427⟩,Z2019,Z2655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z852,Z3620,Z852,Z852⟩,⟨(R Z1478 u125 125),Z4099,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,(R u127 Z1573 127),Z2241⟩,⟨⟨Z544,(R u127 Z3246 127),Z544,Z544⟩,⟨Z1176,Z3952,Z1176,Z1176⟩,Z1731,Z2357⟩,⟨⟨(R u70 Z676 70),Z3424,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1374 u123 123),Z4024,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1912 6),Z2480⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2742 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3670,Z886,Z886⟩,⟨Z1496,Z4119,Z1496,Z1496⟩,Z2144⟩,⟨⟨Z417,Z2903,Z417,Z417⟩,⟨Z1057,Z3897,Z1057,Z1057⟩,Z1615,Z2263⟩,⟨⟨Z567,(R u127 Z3299 127),Z567,Z567⟩,⟨Z1213,(R Z3968 u115 115),Z1213,Z1213⟩,Z1774,Z2377⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,(R Z4042 u115 115),Z1390,Z1390⟩,(R u70 Z1950 70),(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2778 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3739,Z925,Z925⟩,⟨Z1518,Z4140,Z1518,Z1518⟩,(R Z2192 u41 41)⟩,⟨⟨Z457,(R u59 (R u57 Z3015 57) 59),Z457,Z457⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z607,Z3323,Z607,Z607⟩,⟨(R (R Z1291 u25 25) u58 58),Z3988,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1827,Z2413⟩,⟨⟨Z758,Z3515,Z758,Z758⟩,⟨Z1412,Z4061,Z1412,Z1412⟩,(R u71 Z1994 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2806,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z975,Z3786,Z975,Z975⟩,Z1537,Z2225⟩,⟨⟨Z504,(R (R (R Z3179 u58 58) u61 61) u64 64),Z504,Z504⟩,⟨(R u71 Z1144 71),Z3934,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1698,Z2331⟩,⟨⟨(R u6 Z635 6),Z3375,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),(R Z4004 u115 115),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1851,Z2444⟩,⟨⟨(R u1 Z798 1),Z3574,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1449 u25 25),Z4080,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2028,Z2659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2664,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3596,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1455,Z4086,Z1455,Z1455⟩,Z2043⟩,⟨⟨(R u71 Z309 71),(R u117 Z2835 117),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,Z3823,Z981,Z981⟩,(R Z1560 u63 63),Z2230⟩,⟨⟨Z513,(R (R Z3184 u58 58) u64 64),Z513,Z513⟩,⟨(R u71 Z1153 71),Z3941,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1707,Z2336⟩,⟨⟨(R u6 Z650 6),Z3384,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1349,Z4011,Z1349,Z1349⟩,(R (R Z1875 u5 5) u53 53),(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2696 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3635,Z863,Z863⟩,⟨Z1483,Z4105,Z1483,Z1483⟩,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z370 1),(R Z2885 u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1009,Z3866,Z1009,Z1009⟩,Z1581,Z2252⟩,⟨⟨Z552,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z552,Z552⟩,⟨Z1190,Z3957,Z1190,Z1190⟩,Z1743,Z2362⟩,⟨⟨(R u7 Z688 7),Z3436,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4030,Z1379,Z1379⟩,(R u6 Z1923 6),Z2486⟩⟩,⟨⟨⟨Z141,(R (R u117 Z2751 117) u125 125),Z141,Z141⟩,⟨Z896,Z3696,Z896,Z896⟩,⟨Z1505,Z4125,Z1505,Z1505⟩,Z2152⟩,⟨⟨Z433,Z2910,Z433,Z433⟩,⟨(R u6 Z1073 6),Z3904,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1626,Z2268⟩,⟨⟨Z576,Z3305,Z576,Z576⟩,⟨(R u121 Z1251 121),Z3975,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1797 u115 115),Z2382⟩,⟨⟨(R u71 Z729 71),Z3489,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4049,Z1395,Z1395⟩,(R u7 Z1965 7),Z2571⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u117 Z2784 117),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u115 115),Z3760,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1525,(R Z4147 u115 115),Z1525,Z1525⟩,Z2205⟩,⟨⟨Z468,Z3096,Z468,Z468⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,(R u65 Z1675 65),Z2311⟩,⟨⟨Z616,Z3331,Z616,Z616⟩,⟨Z1296,Z3993,Z1296,Z1296⟩,Z1835,Z2419⟩,⟨⟨Z777,Z3530,Z777,Z777⟩,⟨Z1418,Z4067,Z1418,Z1418⟩,(R u71 Z2003 71),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3613,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1462,Z4091,Z1462,Z1462⟩,Z2060⟩,⟨⟨(R u71 Z313 71),(R u127 (R u117 Z2846 117) 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z987,Z3829,Z987,Z987⟩,Z1565,Z2234⟩,⟨⟨Z522,Z3204,Z522,Z522⟩,⟨Z1163,Z3945,Z1163,Z1163⟩,Z1720,Z2341⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,Z4017,Z1360,Z1360⟩,(R u117 Z1886 117),Z2464⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2729 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3653,Z873,Z873⟩,⟨Z1487,Z4110,Z1487,Z1487⟩,Z2130⟩,⟨⟨(R u65 Z402 65),Z2891,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u117 Z1037 117),Z3875,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1604,Z2256⟩,⟨⟨Z556,(R u127 Z3292 127),Z556,Z556⟩,⟨Z1198,Z3961,Z1198,Z1198⟩,Z1749,Z2367⟩,⟨⟨(R u7 Z701 7),Z3443,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4035,Z1383,Z1383⟩,(R u70 Z1938 70),(R u121 Z2523 121)⟩⟩,⟨⟨⟨Z164,Z2765,Z164,Z164⟩,⟨Z905,Z3712,Z905,Z905⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,Z2161⟩,⟨⟨Z442,(R u121 Z2944 121),Z442,Z442⟩,⟨Z1079,Z3909,Z1079,Z1079⟩,Z1634,Z2274⟩,⟨⟨Z580,Z3309,Z580,Z580⟩,⟨(R u121 Z1258 121),Z3981,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1815,Z2387⟩,⟨⟨Z739,Z3500,Z739,Z739⟩,⟨Z1405,Z4053,Z1405,Z1405⟩,(R u7 Z1973 7),Z2580⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u117 Z2788 117),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3764,Z952,Z952⟩,⟨Z1530,(R Z4154 u115 115),Z1530,Z1530⟩,(R Z2217 u123 123)⟩,⟨⟨Z473,(R (R Z3100 u122 122) u123 123),Z473,Z473⟩,⟨(R u7 Z1122 7),Z3925,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),Z2324⟩,⟨⟨Z625,Z3339,Z625,Z625⟩,⟨Z1306,Z3997,Z1306,Z1306⟩,Z1840,(R u127 Z2424 127)⟩,⟨⟨Z786,Z3550,Z786,Z786⟩,⟨Z1422,(R Z4071 u115 115),Z1422,Z1422⟩,Z2013,Z2652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3617,Z847,Z847⟩,⟨Z1471,Z4095,Z1471,Z1471⟩,(R u121 Z2093 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2863,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z993,Z3850,Z993,Z993⟩,(R u127 Z1570 127),Z2238⟩,⟨⟨Z527,(R (R Z3209 u122 122) u125 125),Z527,Z527⟩,⟨Z1170,Z3949,Z1170,Z1170⟩,Z1725,Z2346⟩,⟨⟨(R u70 Z670 70),Z3417,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1371 u123 123),Z4021,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u117 Z1895 117),Z2472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2736 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3660,Z880,Z880⟩,⟨Z1492,Z4115,Z1492,Z1492⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u65 Z409 65),Z2899,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u117 Z1045 117),Z3879,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1612 u64 64),Z2260⟩,⟨⟨Z562,(R u127 Z3296 127),Z562,Z562⟩,⟨Z1207,Z3965,Z1207,Z1207⟩,Z1758,Z2372⟩,⟨⟨Z709,Z3456,Z709,Z709⟩,⟨Z1387,Z4039,Z1387,Z1387⟩,(R u70 Z1946 70),Z2553⟩⟩,⟨⟨⟨Z190,Z2770,Z190,Z190⟩,⟨Z919,Z3733,Z919,Z919⟩,⟨Z1514,Z4136,Z1514,Z1514⟩,(R Z2168 u122 122)⟩,⟨⟨Z451,(R u59 (R u57 Z3003 57) 59),Z451,Z451⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨Z1269,Z3985,Z1269,Z1269⟩,Z1824,Z2409⟩,⟨⟨Z751,Z3510,Z751,Z751⟩,⟨Z1409,(R Z4057 u115 115),Z1409,Z1409⟩,(R u71 Z1988 71),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2796,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3782,Z972,Z972⟩,⟨Z1534,Z4163,Z1534,Z1534⟩,(R Z2222 u123 123)⟩,⟨⟨Z500,(R Z3104 u122 122),Z500,Z500⟩,⟨(R u7 Z1130 7),Z3931,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3353,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1316,Z4001,Z1316,Z1316⟩,Z1848,Z2435⟩,⟨⟨Z791,Z3568,Z791,Z791⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,Z2022,Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3623,Z854,Z854⟩,⟨(R Z1479 u125 125),Z4100,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2880 u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,(R u127 Z1575 127),Z2242⟩,⟨⟨Z545,(R u127 Z3247 127),Z545,Z545⟩,⟨Z1178,Z3953,Z1178,Z1178⟩,Z1733,Z2358⟩,⟨⟨(R u70 Z677 70),Z3425,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4025,Z1375,Z1375⟩,(R u6 Z1915 6),Z2482⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2745 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3689,Z889,Z889⟩,⟨Z1497,Z4120,Z1497,Z1497⟩,Z2145⟩,⟨⟨Z421,Z2906,Z421,Z421⟩,⟨(R u6 Z1060 6),Z3898,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1617,Z2264⟩,⟨⟨Z568,(R u127 Z3300 127),Z568,Z568⟩,⟨Z1214,Z3971,Z1214,Z1214⟩,Z1777,Z2378⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4044,Z1391,Z1391⟩,(R u70 Z1951 70),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u117 Z2780 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3741,Z926,Z926⟩,⟨Z1519,(R Z4141 u115 115),Z1519,Z1519⟩,Z2197⟩,⟨⟨Z459,(R (R u59 Z3024 59) u63 63),Z459,Z459⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2304⟩,⟨⟨Z609,Z3324,Z609,Z609⟩,⟨(R (R Z1292 u25 25) u58 58),Z3989,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1828,(R u127 Z2414 127)⟩,⟨⟨Z760,Z3519,Z760,Z760⟩,⟨Z1414,Z4063,Z1414,Z1414⟩,(R u71 Z1997 71),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2812,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z976,Z3787,Z976,Z976⟩,Z1539,Z2226⟩,⟨⟨Z506,(R (R (R Z3180 u58 58) u61 61) u64 64),Z506,Z506⟩,⟨(R u71 Z1146 71),Z3935,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1699,Z2332⟩,⟨⟨(R u6 Z638 6),Z3376,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4007,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1852,Z2448⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3575,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4081,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2033,Z2660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3602,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1456,Z4087,Z1456,Z1456⟩,Z2049⟩,⟨⟨(R u71 Z310 71),(R u117 Z2836 117),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z983,Z3825,Z983,Z983⟩,Z1561,Z2231⟩,⟨⟨Z516,Z3198,Z516,Z516⟩,⟨(R u71 Z1155 71),Z3942,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,Z2337⟩,⟨⟨(R u6 Z651 6),Z3385,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1350,Z4012,Z1350,Z1350⟩,(R u117 Z1881 117),(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2697 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z3641,Z866,Z866⟩,⟨Z1484,Z4106,Z1484,Z1484⟩,Z2112⟩,⟨⟨(R u1 Z373 1),Z2886,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3868,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1587,Z2253⟩,⟨⟨Z553,(R u127 (R Z3262 u123 123) 127),Z553,Z553⟩,⟨Z1193,Z3958,Z1193,Z1193⟩,Z1744,Z2363⟩,⟨⟨(R u7 Z694 7),Z3437,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,Z4032,Z1380,Z1380⟩,(R u6 Z1924 6),Z2487⟩⟩,⟨⟨⟨Z161,(R (R u117 Z2752 117) u125 125),Z161,Z161⟩,⟨Z898,Z3707,Z898,Z898⟩,⟨Z1506,(R Z4126 u115 115),Z1506,Z1506⟩,Z2154⟩,⟨⟨Z434,Z2911,Z434,Z434⟩,⟨(R u6 Z1074 6),Z3906,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2269⟩,⟨⟨Z577,Z3306,Z577,Z577⟩,⟨(R u121 Z1252 121),Z3976,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1798 u115 115),Z2383⟩,⟨⟨(R u71 Z730 71),Z3491,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4050,Z1402,Z1402⟩,(R u7 Z1967 7),Z2573⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u117 Z2785 117),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u115 115),Z3761,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,Z2209⟩,⟨⟨Z469,Z3097,Z469,Z469⟩,⟨(R u7 Z1113 7),Z3922,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1676 65),Z2313⟩,⟨⟨Z618,Z3333,Z618,Z618⟩,⟨Z1298,Z3994,Z1298,Z1298⟩,Z1836,(R u127 Z2420 127)⟩,⟨⟨Z778,Z3531,Z778,Z778⟩,⟨Z1419,Z4068,Z1419,Z1419⟩,(R u71 Z2004 71),Z2649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2685,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3614,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1465,Z4092,Z1465,Z1465⟩,Z2061⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u127 (R u117 Z2847 117) 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z3830,Z990,Z990⟩,Z1566,Z2235⟩,⟨⟨Z524,(R (R Z3205 u122 122) u125 125),Z524,Z524⟩,⟨Z1165,Z3946,Z1165,Z1165⟩,Z1721,Z2342⟩,⟨⟨(R u70 Z664 70),Z3412,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1362,Z4018,Z1362,Z1362⟩,Z1889,Z2466⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2730 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3654,Z875,Z875⟩,⟨Z1488,Z4111,Z1488,Z1488⟩,Z2132⟩,⟨⟨(R u65 Z403 65),Z2894,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u117 Z1039 117),Z3876,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1609 u64 64),Z2257⟩,⟨⟨Z557,(R u127 Z3293 127),Z557,Z557⟩,⟨Z1200,Z3962,Z1200,Z1200⟩,Z1751,Z2368⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4036,Z1384,Z1384⟩,(R u70 Z1940 70),(R u121 (R u117 Z2531 117) 121)⟩⟩,⟨⟨⟨Z187,Z2766,Z187,Z187⟩,⟨Z907,Z3713,Z907,Z907⟩,⟨Z1511,Z4132,Z1511,Z1511⟩,(R Z2164 u122 122)⟩,⟨⟨Z443,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z443,Z443⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2275⟩,⟨⟨Z584,Z3316,Z584,Z584⟩,⟨(R u121 Z1260 121),Z3982,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1817,Z2389⟩,⟨⟨Z745,Z3501,Z745,Z745⟩,⟨Z1406,Z4054,Z1406,Z1406⟩,(R u7 Z1974 7),Z2583⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2790,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3776,Z963,Z963⟩,⟨Z1531,(R Z4155 u115 115),Z1531,Z1531⟩,(R Z2219 u123 123)⟩,⟨⟨Z474,(R (R Z3101 u122 122) u123 123),Z474,Z474⟩,⟨(R u7 Z1124 7),Z3926,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1684 65),(R Z2325 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3341,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z3998,Z1307,Z1307⟩,Z1841,(R u127 Z2425 127)⟩,⟨⟨Z787,Z3563,Z787,Z787⟩,⟨Z1423,Z4073,Z1423,Z1423⟩,Z2016,Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3618,Z849,Z849⟩,⟨(R Z1476 u125 125),(R Z4096 u115 115),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2869,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1571,Z2239⟩,⟨⟨Z528,(R Z3210 u122 122),Z528,Z528⟩,⟨Z1172,Z3950,Z1172,Z1172⟩,Z1727,Z2348⟩,⟨⟨(R u70 Z673 70),Z3420,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1372 u123 123),Z4022,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1900 u69 69),Z2473⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2738 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨Z1493,Z4116,Z1493,Z1493⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u65 Z411 65),Z2900,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u117 Z1048 117),Z3881,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1613 u64 64),Z2261⟩,⟨⟨Z563,(R u127 Z3297 127),Z563,Z563⟩,⟨Z1210,Z3966,Z1210,Z1210⟩,Z1768,Z2374⟩,⟨⟨(R u71 Z714 71),Z3462,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,Z4040,Z1388,Z1388⟩,(R u70 Z1947 70),Z2560⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2771,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3735,Z921,Z921⟩,⟨Z1516,Z4137,Z1516,Z1516⟩,(R Z2169 u122 122)⟩,⟨⟨Z453,(R u59 (R u57 Z3013 57) 59),Z453,Z453⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z3986,Z1280,Z1280⟩,Z1825,(R u127 Z2411 127)⟩,⟨⟨Z752,Z3512,Z752,Z752⟩,⟨Z1410,Z4059,Z1410,Z1410⟩,(R u71 Z1991 71),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2797,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3783,Z973,Z973⟩,⟨Z1535,Z4165,Z1535,Z1535⟩,Z2223⟩,⟨⟨Z501,Z3158,Z501,Z501⟩,⟨(R u71 Z1139 71),Z3932,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,Z2329⟩,⟨⟨(R Z632 u69 69),Z3372,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1317 u122 122),Z4002,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1849,Z2440⟩,⟨⟨Z792,Z3569,Z792,Z792⟩,⟨Z1431,Z4078,Z1431,Z1431⟩,Z2023,Z2657⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2693,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3629,Z856,Z856⟩,⟨(R Z1480 u125 125),Z4102,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2881 u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,(R u127 Z1576 127),Z2243⟩,⟨⟨Z548,(R u127 Z3257 127),Z548,Z548⟩,⟨Z1181,Z3954,Z1181,Z1181⟩,Z1736,Z2359⟩,⟨⟨(R u70 Z679 70),Z3427,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,(R Z4026 u115 115),Z1376,Z1376⟩,(R u6 Z1918 6),Z2483⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u117 Z2747 117) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3690,Z892,Z892⟩,⟨Z1499,Z4121,Z1499,Z1499⟩,Z2147⟩,⟨⟨Z424,Z2907,Z424,Z424⟩,⟨(R u6 Z1063 6),Z3900,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2265⟩,⟨⟨Z571,Z3301,Z571,Z571⟩,⟨Z1215,Z3972,Z1215,Z1215⟩,Z1783,Z2379⟩,⟨⟨(R u71 Z723 71),Z3477,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4045,Z1392,Z1392⟩,Z1952,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u117 Z2781 117),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3756,Z929,Z929⟩,⟨Z1520,Z4143,Z1520,Z1520⟩,Z2200⟩,⟨⟨Z460,Z3052,Z460,Z460⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1661 u41 41) u49 49),Z2306⟩,⟨⟨Z610,Z3325,Z610,Z610⟩,⟨(R (R Z1293 u25 25) u58 58),Z3990,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1829,Z2415⟩,⟨⟨Z761,Z3521,Z761,Z761⟩,⟨Z1415,Z4064,Z1415,Z1415⟩,(R u71 Z1999 71),Z2613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2813,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z977,Z3789,Z977,Z977⟩,Z1540,Z2227⟩,⟨⟨Z507,(R (R (R Z3181 u58 58) u61 61) u64 64),Z507,Z507⟩,⟨(R u71 Z1148 71),Z3936,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,Z2333⟩,⟨⟨(R u6 Z641 6),Z3378,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4008,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1854,Z2450⟩,⟨⟨(R u65 Z821 65),Z3589,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4082,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2034,Z2661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
