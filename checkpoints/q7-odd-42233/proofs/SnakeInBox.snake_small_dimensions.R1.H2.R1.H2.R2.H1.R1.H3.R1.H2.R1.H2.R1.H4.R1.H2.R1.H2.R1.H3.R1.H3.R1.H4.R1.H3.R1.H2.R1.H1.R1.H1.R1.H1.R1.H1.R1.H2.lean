import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1833887 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 105015911276699) (lf 1144037465621479582) (lf 123157382692916)) (node (lf 102814874558611) (lf 9371806279240076607646) (lf 1071986469458493610) (lf 131957099724906)) (node (lf 1368103) (lf 129207314784459) (lf 1085497268139327664) (lf 1368103)) (node (lf 132504104607919) (lf 15101272277) (lf 3309885) (lf 132504104607919))) (node (node (lf 1695919) (lf 139101174472891) (lf 15369789635) (lf 105565599039546)) (node (lf 14832378013) (lf 869299194036617376) (lf 130307900350669) (lf 14832378013)) (node (lf 129204361732267) (lf 15906513101) (lf 15571026104) (lf 129204361732267)) (node (lf 101716973740181) (lf 122610379350219) (lf 3440993) (lf 101716973740181))) (node (node (lf 117110136283283) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 139650862661696)) (node (lf 14966841503) (lf 125908377215173) (lf 1957999) (lf 14966841503)) (node (lf 11611234469) (lf 53331750412361) (lf 17114710206) (lf 11611234469)) (node (lf 105015777091735) (lf 53332555767837) (lf 3482023) (lf 105015777091735))) (node (node (lf 84628054252200188107194376) (lf 106115691372703) (lf 16175145189) (lf 1917034)) (node (lf 11476967587) (lf 119311039013061) (lf 1080995317913600174) (lf 11476967587)) (node (lf 11879702695) (lf 119311307530437) (lf 3391779) (lf 11879702695)) (node (lf 12953526455) (lf 139103322218653) (lf 98966247473176) (lf 12953526455)))) (node (node (node (lf 13020446866) (lf 855787295844221082) (lf 12986944728738600517664) (lf 138550545711156)) (node (lf 120407194820755) (lf 11806208975238511067168) (lf 62129722712165) (lf 139654083887216)) (node (lf 3691372583) (lf 129207314768067) (lf 15168323762) (lf 3691372583)) (node (lf 131954281685166) (lf 14564368537) (lf 3473729) (lf 131954281685166))) (node (node (lf 12013707411) (lf 139100906021037) (lf 1053967672365564066) (lf 128655343566906)) (node (lf 1302559) (lf 13624713411) (lf 139104396091621) (lf 1302559)) (node (lf 102816082649251) (lf 1695823) (lf 16980476124) (lf 102816082649251)) (node (lf 103916265447573) (lf 999920078253867210) (lf 3359079) (lf 103916265447573))) (node (node (lf 117110136348821) (lf 69823350956091) (lf 196819964198982) (lf 131954818023496)) (node (lf 35736342732825) (lf 1026937276696404162) (lf 69826572574767) (lf 35736342732825)) (node (lf 12685025453) (lf 123709085573321) (lf 3195139) (lf 12685025453)) (node (lf 855785096552431766) (lf 123709890977997) (lf 3187075) (lf 855785096552431766))) (node (node (lf 101715094446217) (lf 105015911309487) (lf 131957033566408) (lf 123159932829786)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 13577312605488510992432) (lf 12013854883)) (node (lf 12819226795) (lf 121510599237781) (lf 3424553) (lf 12819226795)) (node (lf 12953526425) (lf 9298167940976408625308) (lf 1245208) (lf 12953526425)))) (node (node (node (lf 147339658756124) (lf 1548349) (lf 123710025212113) (lf 109963377180726)) (node (lf 981871590655615122) (lf 106115691389105) (lf 68726792478821) (lf 981871590655615122)) (node (lf 10920940896786848202788) (lf 5436448843) (lf 827477) (lf 10920940896786848202788)) (node (lf 12148170899) (lf 14564270233) (lf 3490121) (lf 12148170899))) (node (node (lf 14161207443) (lf 139101174472885) (lf 128108474425509) (lf 109964048269376)) (node (lf 10805829783) (lf 14161633475) (lf 139104396091565) (lf 10805829783)) (node (lf 837765199746654370) (lf 14966989007) (lf 139104060407996) (lf 837765199746654370)) (node (lf 846777897163571348) (lf 999919527894007962) (lf 3506535) (lf 846777897163571348))) (node (node (lf 30238247673875) (lf 34638576148511) (lf 7584161893) (lf 123159530176596)) (node (lf 123708011454617) (lf 5302198343) (lf 132507192090831) (lf 123708011454617)) (node (lf 15906349229) (lf 1080987069898670284) (lf 3547567) (lf 15906349229)) (node (lf 4362543159) (lf 139103053766869) (lf 3441021) (lf 4362543159))) (node (node (lf 7969822190145161576584) (lf 140200551866527) (lf 1630363545496281130) (lf 125359358771296)) (node (lf 99517413499043) (lf 1663051) (lf 132507192107185) (lf 99517413499043)) (node (lf 16040583343) (lf 990910679573217428) (lf 3359031) (lf 16040583343)) (node (lf 1414164371881812010) (lf 140202833862875) (lf 131951596797976) (lf 1414164371881812010)))) (node (node (node (lf 13691617436) (lf 95509714830349899516968988) (lf 1013431976714764448) (lf 128655075131446)) (node (lf 12684861595) (lf 106115557171361) (lf 139104396091627) (lf 12684861595)) (node (lf 58827831877675) (lf 14832738507) (lf 1900760) (lf 58827831877675)) (node (lf 12550824099) (lf 1558297154291458122) (lf 3490139) (lf 12550824099))) (node (node (lf 1220629) (lf 139100905971869) (lf 128108474179749) (lf 125357211287616)) (node (lf 12819095707) (lf 117111478853827) (lf 9298240007368016167084) (lf 12819095707)) (node (lf 1417261) (lf 16040714439) (lf 210015244501054) (lf 1417261)) (node (lf 1499191) (lf 53332555816989) (lf 3375473) (lf 1499191))) (node (node (lf 100065759912082) (lf 106115691405495) (lf 860233) (lf 139652204838996)) (node (lf 1008911880453062808) (lf 1646665) (lf 140203773485263) (lf 1008911880453062808)) (node (lf 7449485359) (lf 14698569923) (lf 3162383) (lf 7449485359)) (node (lf 3825639449) (lf 123709890928845) (lf 3441023) (lf 3825639449))) (node (node (lf 50031738740763) (lf 9371810785588751548590) (lf 131407411962027) (lf 128658162139236)) (node (lf 98967590576290) (lf 120410416455883) (lf 1085498367919587504) (lf 98967590576290)) (node (lf 7583703085) (lf 1777753) (lf 3522871) (lf 7583703085)) (node (lf 105016045559963) (lf 140202699612367) (lf 105565196386356) (lf 105016045559963))))) (node (node (node (node (lf 1335443) (lf 105015911211163) (lf 1144037465621381278) (lf 125356405981236)) (node (lf 120407060603027) (lf 1581121) (lf 1062978719843958954) (lf 138554169589866)) (node (lf 319523) (lf 120410416439491) (lf 1859795) (lf 319523)) (node (lf 132504104607917) (lf 123709622493337) (lf 3375425) (lf 132504104607917))) (node (node (lf 13825851550) (lf 103916399665325) (lf 15369789603) (lf 109963645616186)) (node (lf 12684861589) (lf 869298094524989600) (lf 130307900350637) (lf 12684861589)) (node (lf 102815948431523) (lf 14832738501) (lf 2072701) (lf 102815948431523)) (node (lf 103915996995733) (lf 122610379350171) (lf 3473761) (lf 103915996995733))) (node (node (lf 99516339658901) (lf 9298023808193998979228) (lf 1062975421309026468) (lf 1638472)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 7584211051) (lf 8191210140627843104918)) (node (lf 12684992683) (lf 53331750395977) (lf 17114579134) (lf 12684992683)) (node (lf 855785096552530086) (lf 68725987057741) (lf 3506545) (lf 855785096552530086))) (node (node (lf 119307280507029) (lf 140200686117047) (lf 132506789388489) (lf 1966192)) (node (lf 12013838499) (lf 128107132035269) (lf 1144046262788145326) (lf 12013838499)) (node (lf 12819243183) (lf 119311307530389) (lf 3178789) (lf 12819243183)) (node (lf 12416639129) (lf 139103053717709) (lf 100065759117336) (lf 12416639129)))) (node (node (node (lf 4899151881) (lf 855787295844155546) (lf 12986944728738332016672) (lf 139650057355316)) (node (lf 120409073901723) (lf 11806208974138999439392) (lf 68727060930667) (lf 139654889193596)) (node (lf 100617059360931) (lf 981897982156300482) (lf 1024101) (lf 100617059360931)) (node (lf 12282405043) (lf 15101272265) (lf 3522881) (lf 12282405043))) (node (node (lf 14161191059) (lf 139100906021021) (lf 1876069) (lf 131953878499386)) (node (lf 4228112407) (lf 15235326147) (lf 132507057823949) (lf 4228112407)) (node (lf 129204361715875) (lf 5436465227) (lf 16980476092) (lf 129204361715875)) (node (lf 101716973625493) (lf 999920078253867162) (lf 3408231) (lf 101716973625493))) (node (node (lf 810733705035423890) (lf 35738356211759) (lf 196819964198950) (lf 138551887888456)) (node (lf 53330676293661) (lf 1026937276964839618) (lf 8523735147) (lf 53330676293661)) (node (lf 15906250925) (lf 123709085556937) (lf 3219847) (lf 15906250925)) (node (lf 855784546461073558) (lf 139103322218715) (lf 3219847) (lf 855784546461073558))) (node (node (lf 6789122479188201341064) (lf 105015911309471) (lf 1925227) (lf 125358956118106)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 13577312605488242360368) (lf 15235113123)) (node (lf 16040452267) (lf 119311307415701) (lf 3457321) (lf 16040452267)) (node (lf 864792845495992472) (lf 1826911) (lf 123155503644696) (lf 864792845495992472)))) (node (node (node (lf 1417373) (lf 35738222026805) (lf 123709890961617) (lf 1490998)) (node (lf 981886983818403986) (lf 106115691389089) (lf 68727060930661) (lf 981886983818403986)) (node (lf 10920940896786177097736) (lf 7315497035) (lf 827445) (lf 10920940896786177097736)) (node (lf 12550856883) (lf 1008925627771322520) (lf 3178833) (lf 12550856883))) (node (node (lf 12013756563) (lf 139101174472877) (lf 130307497681093) (lf 116561118134336)) (node (lf 12819112095) (lf 15235375299) (lf 139104127590605) (lf 12819112095)) (node (lf 1053937981860438178) (lf 16040730831) (lf 2089087) (lf 1053937981860438178)) (node (lf 828761849185206420) (lf 1810525) (lf 3539303) (lf 828761849185206420))) (node (node (lf 30238650343447) (lf 69823216705591) (lf 860261) (lf 125358553464916)) (node (lf 864779649745649816) (lf 13423403202) (lf 132507192090799) (lf 864779649745649816)) (node (lf 8707709976289488486564) (lf 14698586323) (lf 3178765) (lf 8707709976289488486564)) (node (lf 35737953558553) (lf 121510733455517) (lf 3359103) (lf 35737953558553))) (node (node (lf 7969822190145161560200) (lf 140200551833775) (lf 131407546245291) (lf 128657893703776)) (node (lf 125905692565667) (lf 58829979623499) (lf 132507192074449) (lf 125905692565667)) (node (lf 1450033) (lf 972894631594852500) (lf 3408183) (lf 1450033)) (node (lf 1414164371881811994) (lf 123710025195679) (lf 138548666662936) (lf 1414164371881811994)))) (node (node (node (lf 148439304618014) (lf 106115557187765) (lf 1013431976446263456) (lf 131953610063926)) (node (lf 14832345243) (lf 869299194305118384) (lf 132507057873101) (lf 14832345243)) (node (lf 58827831894059) (lf 15906480331) (lf 1900728) (lf 58827831894059)) (node (lf 12550824083) (lf 1558297154291458074) (lf 3318163) (lf 12550824083))) (node (node (lf 117108257235091) (lf 7084401006900703232156) (lf 130307497435301) (lf 128655746220096)) (node (lf 14966579355) (lf 117111747289283) (lf 8855504637150434525356) (lf 14966579355)) (node (lf 3288703013) (lf 16040845519) (lf 1720444884026638398) (lf 3288703013)) (node (lf 1396149973103861798) (lf 68725718605909) (lf 3408241) (lf 1396149973103861798))) (node (node (lf 100066162573463) (lf 106115691405487) (lf 7584161893) (lf 1785946)) (node (lf 2885984291) (lf 99135754527527676485877768) (lf 140203773485231) (lf 2885984291)) (node (lf 7449468967) (lf 14698569875) (lf 3211535) (lf 7449468967)) (node (lf 4362543129) (lf 139103322218709) (lf 3473791) (lf 4362543129))) (node (node (lf 50031738707987) (lf 9371810785588751548574) (lf 129207851638955) (lf 131956697071716)) (node (lf 125355869642914) (lf 129206509478091) (lf 8892402629997261095088) (lf 125355869642914)) (node (lf 62126769446957) (lf 53332287332425) (lf 3391803) (lf 62126769446957)) (node (lf 103916399648923) (lf 140202699612319) (lf 109963242962996) (lf 103916399648923))))) (node (node (node (node (lf 1597587) (lf 102816351084699) (lf 1843297) (lf 128654940913716)) (node (lf 120409073885339) (lf 11806208975238779568176) (lf 1071985919098699946) (lf 139653681234026)) (node (lf 450599) (lf 129206509461699) (lf 1859763) (lf 450599)) (node (lf 105564995961004) (lf 14564368585) (lf 3408193) (lf 105564995961004))) (node (node (lf 10134659219) (lf 103916399665309) (lf 15772442819) (lf 1523770)) (node (lf 14832345237) (lf 1597507) (lf 139104127639757) (lf 14832345237)) (node (lf 129204227498147) (lf 15906480325) (lf 1711436585126035516) (lf 129204227498147)) (node (lf 99517816152213) (lf 121510733373595) (lf 3490145) (lf 99517816152213))) (node (node (lf 117108525703317) (lf 1564735) (lf 1062977070777794724) (lf 125357748158536)) (node (lf 53328528793625) (lf 954875284611965122) (lf 69826572574827) (lf 53328528793625)) (node (lf 15906218155) (lf 62128917192777) (lf 140203706269886) (lf 15906218155)) (node (lf 855785096552530070) (lf 68725987057693) (lf 3539313) (lf 855785096552530070))) (node (node (lf 101715631349909) (lf 140200686117039) (lf 15638241481) (lf 2064508)) (node (lf 15235063971) (lf 128107668906181) (lf 1974385) (lf 15235063971)) (node (lf 16040468655) (lf 121510330785941) (lf 3375401) (lf 16040468655)) (node (lf 12953526453) (lf 139103053717661) (lf 105563317338136) (lf 12953526453)))) (node (node (node (lf 1245321) (lf 846779546229620890) (lf 12986944727638820388896) (lf 102266795671606)) (node (lf 120409073868947) (lf 106115691421881) (lf 62129722712141) (lf 120409073868947)) (node (lf 11678310562) (lf 1053955576194228418) (lf 1024085) (lf 11678310562)) (node (lf 12550840499) (lf 123709622395033) (lf 3547567) (lf 12550840499))) (node (node (lf 10403111059) (lf 106115557138605) (lf 130307766132963) (lf 138550948364346)) (node (lf 86441664369572614550798358) (lf 14161600707) (lf 132507057823917) (lf 86441664369572614550798358)) (node (lf 129205167055019) (lf 14027448523) (lf 16980345020) (lf 129205167055019)) (node (lf 103915996881045) (lf 999920078253801626) (lf 3424615) (lf 103915996881045))) (node (node (lf 954848893111279762) (lf 35738356211743) (lf 196819561267238) (lf 1736788)) (node (lf 53330676293657) (lf 1026937276964864197) (lf 7449960495) (lf 53330676293657)) (node (lf 12684992677) (lf 1008921229322191048) (lf 3482023) (lf 12684992677)) (node (lf 1515577) (lf 123709890977949) (lf 3391869) (lf 1515577))) (node (node (lf 7969714099905612644488) (lf 140200551866551) (lf 61030076604459) (lf 128657491050586)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 13577312604388730732592) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 121510330671253) (lf 3522857) (lf 12819226791)) (node (lf 1531963) (lf 69825498701915) (lf 125354526933016) (lf 1531963)))) (node (node (node (lf 1679517) (lf 68723839311931) (lf 1013431976714764496) (lf 123157516910646)) (node (lf 10805813403) (lf 106115691323553) (lf 68727060930605) (lf 10805813403)) (node (lf 10920940896786848202760) (lf 14027432139) (lf 696373) (lf 10920940896786848202760)) (node (lf 12282388643) (lf 52233044189259) (lf 3391835) (lf 12282388643))) (node (node (lf 14161240211) (lf 139101174472861) (lf 130307766132933) (lf 1572928)) (node (lf 14966595743) (lf 8338874188302428700867) (lf 139104127590573) (lf 14966595743)) (node (lf 1053944579064430763) (lf 14966972619) (lf 210015244632158) (lf 1053944579064430763)) (node (lf 846776247694688404) (lf 53332555817045) (lf 3391851) (lf 846776247694688404))) (node (node (lf 100615582834835) (lf 69823216705583) (lf 7584161865) (lf 128657088397396)) (node (lf 1008894837821505688) (lf 13826064583) (lf 140203907735759) (lf 1008894837821505688)) (node (lf 3288719399) (lf 14295916739) (lf 3195149) (lf 3288719399)) (node (lf 3825655833) (lf 139103053766861) (lf 3383707) (lf 3825655833))) (node (node (lf 1269787) (lf 140200551833759) (lf 130307900137643) (lf 131956428636256)) (node (lf 125906229436579) (lf 58829979639883) (lf 132507192074417) (lf 125906229436579)) (node (lf 7583703087) (lf 990909030104334484) (lf 3424567) (lf 7583703087)) (node (lf 105016045559987) (lf 140202833862863) (lf 100067638165556) (lf 105016045559987)))) (node (node (node (lf 1433759) (lf 106115557187757) (lf 1013430876934635680) (lf 138550679928886)) (node (lf 10805813397) (lf 869299194305118368) (lf 132507057873069) (lf 10805813397)) (node (lf 58827831861283) (lf 14027432133) (lf 1769656) (lf 58827831861283)) (node (lf 6863008549520194945170) (lf 1558297154224209946) (lf 3375457) (lf 6863008549520194945170))) (node (node (lf 99516339626131) (lf 9298023808194401697964) (lf 1062977070778040516) (lf 131954281152576)) (node (lf 12819095703) (lf 125908377182403) (lf 9298240007368015970476) (lf 12819095703)) (node (lf 7315234853) (lf 8781650092566125297862) (lf 140203773386943) (lf 7315234853)) (node (lf 1396146674501730326) (lf 53332555767885) (lf 3441009) (lf 1396146674501730326))) (node (node (lf 100066162565266) (lf 106115691405471) (lf 7047258185) (lf 1835104)) (node (lf 1306066984232058915) (lf 99135754527527676485861384) (lf 1144046262788374734) (lf 1306066984232058915)) (node (lf 7449600047) (lf 981901281160872082) (lf 3490073) (lf 7449600047)) (node (lf 106115288719541) (lf 123709890928797) (lf 3506559) (lf 106115288719541))) (node (node (lf 102815008792731) (lf 9371810785588751483038) (lf 1071986469458690250) (lf 138553766936676)) (node (lf 125356406513826) (lf 120410282221763) (lf 1085498367919390896) (lf 125356406513826)) (node (lf 7583834161) (lf 53332287332377) (lf 3440955) (lf 7583834161)) (node (lf 103916399583387) (lf 1144037465621479630) (lf 116560312827956) (lf 103916399583387))))) (node (node (node (node (lf 1597603) (lf 855787295844221098) (lf 12986944728738600517712) (lf 131953475846196)) (node (lf 102815008776339) (lf 11806208975238779568160) (lf 1941613) (lf 138554572243056)) (node (lf 3154436131) (lf 129207314800843) (lf 1728691) (lf 3154436131)) (node (lf 131953275027628) (lf 119311307448473) (lf 3440961) (lf 131953275027628))) (node (node (lf 10403094675) (lf 139100906021045) (lf 15772442787) (lf 125356808634426)) (node (lf 14832607389) (lf 13356277955) (lf 139104127639725) (lf 14832607389)) (node (lf 129205167038635) (lf 15906611405) (lf 139104127525053) (lf 129205167038635)) (node (lf 103916265447589) (lf 122610245001371) (lf 3514795) (lf 103916265447589))) (node (node (lf 117110136316053) (lf 35738356244535) (lf 7449665575) (lf 128656283091016)) (node (lf 53330676293663) (lf 1026932878649893058) (lf 8523751535) (lf 53330676293663)) (node (lf 11879686309) (lf 12396644407632502292552) (lf 3162371) (lf 11879686309)) (node (lf 828762948696850582) (lf 123709890978005) (lf 3449251) (lf 828762948696850582))) (node (node (lf 119307817394325) (lf 140200686117023) (lf 16175145161) (lf 2080894)) (node (lf 11476983971) (lf 128106595131529) (lf 13577312605488510992464) (lf 11476983971)) (node (lf 11745452199) (lf 121510599237829) (lf 3408169) (lf 11745452199)) (node (lf 12416622745) (lf 9298167940976811278492) (lf 109961363914776) (lf 12416622745)))) (node (node (node (lf 1638537) (lf 855786745484361882) (lf 123710025212121) (lf 105565330604086)) (node (lf 837756402579759250) (lf 106115691421857) (lf 62129722712109) (lf 837756402579759250)) (node (lf 12215238823) (lf 1679437) (lf 1024053) (lf 12215238823)) (node (lf 12148170915) (lf 15101272217) (lf 3424585) (lf 12148170915))) (node (node (lf 12013723795) (lf 106115557138589) (lf 128108474425541) (lf 139650460008506)) (node (lf 10805829787) (lf 15235342531) (lf 139104396091597) (lf 10805829787)) (node (lf 129205167022243) (lf 14027448519) (lf 139104060407996) (lf 129205167022243)) (node (lf 846777897163571364) (lf 990912328639266970) (lf 3457383) (lf 846777897163571364))) (node (node (lf 954862087250813074) (lf 69823350956087) (lf 1908841) (lf 119860995244116)) (node (lf 123705863954585) (lf 4899528771) (lf 140203907735787) (lf 123705863954585)) (node (lf 15906218149) (lf 1080978823360118984) (lf 3514795) (lf 15906218149)) (node (lf 3825655861) (lf 121510733455565) (lf 3416479) (lf 3825655861))) (node (node (lf 7969822186296669536392) (lf 140200551866543) (lf 1630363545496281162) (lf 138553095848026)) (node (lf 10773348927599370608674) (lf 8560262142083443753096) (lf 132507192107241) (lf 10773348927599370608674)) (node (lf 16040452263) (lf 990910679573217476) (lf 3178801) (lf 16040452263)) (node (lf 34638710399019) (lf 123710025195727) (lf 128653061865496) (lf 34638710399019)))) (node (node (node (lf 1679533) (lf 68723839311901) (lf 8302034753247350751392) (lf 125356540198966)) (node (lf 10537361557) (lf 106115557171377) (lf 132507057873125) (lf 10537361557)) (node (lf 1400875) (lf 13758980293) (lf 15638143161) (lf 1400875)) (node (lf 12282388627) (lf 52232909840411) (lf 3440987) (lf 12282388627))) (node (node (lf 7748434236364146507923) (lf 139100905971885) (lf 130307766132901) (lf 123158187999296)) (node (lf 10671579287) (lf 1613893) (lf 9298240007368016167116) (lf 10671579287)) (node (lf 1053944579064422562) (lf 16040714443) (lf 210015244632126) (lf 1053944579064422562)) (node (lf 846777897163456660) (lf 68725987057755) (lf 3457387) (lf 846777897163456660))) (node (node (lf 86871620378770) (lf 69823216705567) (lf 925801) (lf 138552693194836)) (node (lf 1008911880453079196) (lf 13826056386) (lf 140203907735727) (lf 1008911880453079196)) (node (lf 4228259887) (lf 14295916691) (lf 3293453) (lf 4228259887)) (node (lf 4362543157) (lf 139103053766813) (lf 3408255) (lf 4362543157))) (node (node (lf 50031738724379) (lf 7084410014100092207262) (lf 131407411962059) (lf 138553498501216)) (node (lf 125906229502117) (lf 58829979607107) (lf 1085498367919587536) (lf 125906229502117)) (node (lf 62126769446959) (lf 990910679573102740) (lf 3473719) (lf 62126769446959)) (node (lf 105016045559979) (lf 140202833862815) (lf 102266661453876) (lf 105016045559979)))) (node (node (node (lf 1695903) (lf 106115557187741) (lf 15772459235) (lf 139650191573046)) (node (lf 12684894365) (lf 869299194305052832) (lf 139104127639781) (lf 12684894365)) (node (lf 102816082665643) (lf 14832771277) (lf 15571026104) (lf 102816082665643)) (node (lf 101716973740197) (lf 122610379350227) (lf 3408225) (lf 101716973740197))) (node (node (lf 117108525670547) (lf 9298023808194401697948) (lf 1062977070778040484) (lf 138551351017536)) (node (lf 14966579351) (lf 117111747322053) (lf 9298240007367613317292) (lf 14966579351)) (node (lf 11879686315) (lf 1712209) (lf 17114710238) (lf 11879686315)) (node (lf 105015777091763) (lf 68725987057749) (lf 3457393) (lf 105015777091763))) (node (node (lf 1253401) (lf 140200686117051) (lf 7584161865) (lf 1867876)) (node (lf 11208532131) (lf 128106595147973) (lf 1144046262788374702) (lf 11208532131)) (node (lf 11879702699) (lf 1744981) (lf 3440927) (lf 11879702699)) (node (lf 12416639157) (lf 139103322218701) (lf 3539327) (lf 12416639157))) (node (node (lf 120407194837147) (lf 9371810785588483047582) (lf 1071986469458690218) (lf 139653278580836)) (node (lf 125356406571173) (lf 129206375243971) (lf 1085498367650955440) (lf 125356406571173)) (node (lf 11216124835161333678124) (lf 53332287234073) (lf 3506491) (lf 11216124835161333678124)) (node (lf 105015911276715) (lf 1008928926708908190) (lf 1474612) (lf 105015911276715))))))
set_option maxRecDepth 524288 in
private def p1833887 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x118421f47ef82fa075c14247ed88c214623f5c5d70a691fa626586608fcf0d5415e82b48fcb05d427547e384ae09542aa47e18712151e0f1851c80f701ec2a347d587121f523efc7d907ca0f8c34986e30a551f761c8851c8fb705f42ca47d98a5214b411a86928faf065408647d583d214723e9c6670cba0fb432d41218242120225cc12f09711f46024822f03611f3e05a80d48f9b0b0c22147c782d605bc07647c5893611f22f8c021066a12142e781308bcf17c43bf85e68f1b1e343e3460f8492094c307478d8a721f143c647cb898611ba3e4c0bb011d1f1e31087130c191ede3db8681092219ea3e2c2530a711f0e19d84e3003a100a3e0c4270803063c28443fd8802007c1fe47bf86aa109428447bd817e015a3ddc0bf00b91ee60ed81d10bc51ede24584930cf11ed61db865c8f670dcc052836e8f6306441ab85088f5b0f3c3d647af85520aec3d747ab800606443d547af88fa173c25f459981c216623d6c3a107a6173c00c47ab80821ea60d981b1029a03ea3d3c24703a20a123d2c195032e00223d1c41f06a60af43d0c30905691e7e1c2879d88ca147a2e7c47d028a12122d3c0cd03b60a2a2ccc14101f1165612381d1020a06ec2b8828481bb173c06e457b8b9e16522b0c5cf0af5157e2d3859881bb158406e40ad8abe02b23cdc32700311b1e21386c6806b00cc01a46ef831a1bba386c1e50e19171e18b85c68f33005c1214797860e0ea23cac30709051e4e2e985368e1313e419985008b830c1c19e45b78b8216da2dac5cf0b69166e04a829c8937126c24e80188ab3049c103401b8ab2006a2abc145026505760ae815b03750046008859b0aad021e04380088c9f0edc32745bf8b7e17042d141578e12081a0aac15702aa06ea3c8c2210a5503a607480e7040d1d460a082068e0304bc10345b9815e025406a45a98b7216a22e6c5cd0b7512e6107820701321a82256c4ad0e0112de25b8017097100d601a875088b7116c39f478f8b9614dc3c6c2490c1d1e2e00a801309751e261a983d10a5a1cc413dc3a902a20264360801884f309ec00e82788f0f05ac099478587ca0f8c00c478387be0f8400c4781818209f23bfc3450986115424584e68efb06cc0d7877b814601323bcc629042a18ea3bbc32106991dd60e8824703751dce26b826f0a811dc623084448edf145428986528b9302641d745598b9215622e3c2a90619163e05186f28b1b171c2c745798b1a15e23b6c47b041d1dae019808e8ed3062c2844767833a14223b2c75f0b111d8e3a285348ec313ac3afc5c10b7d1d760c885088eb7092429b435d8006001c1ae47598a2e0a822d2c5a70b49175628383090d3208141d845d38ba616e62ea85b88eaf138c23e4755831a08222a6c04700e513b62a684870b7e13b23a9c04103691d463a1850888f311e4107474f819a10223a6c10508951d2e1bd8345080d1d260dd87478bb215d62e385748e8b17642d6c5c70b591d0e001800508511d060be81148e7f05f4274473d81ca142239dc4c50a691ce61ad808e8e170334385458b885214222a8c5510b151cde0ef818b035d1cd61a284e689db0d1427647338996112a15bc3b3056e0dd22aac5550035154e2a98010823b046408e839b073201dc03d82f705e6151a11fc2a9062e0b2a11ec23f002608f2398c35307551cbe296852b07ca1bca371c2350dc51cb639683df096614a2396c6e50a5214ac1f086e28e571b04185472986460b12322c3230595117622e845f08b61912324c45908ae192222ec45d0cf51c9e39184b3096a1aac00c8725846a14b2391c5290a5608cc355445d88ba1922355c3d70d551c8613185428e3f08c40d8471d829a006238dc24f0a6d1c660f3851c8e2f079c28d4715899e14fa389c24f0a711c4620f85088e1f0db40da470d831a086c0d7470b868a102a384c50508fd1c1e04683b08e0b077c28f4703811a083a380c4ab00311bfe118852c8adb15442b645698b8e15a237ec2c108791bce25786f28ddb096437646fb832609b410446e18a6a1676370859c8df305b401146f783be147237ac1e50a391bce25880188de31a542b2455d8b4e15722c1c4670a3115c62b885d50b051bbe11382088ddb064c0e246eb85860062374c18b03be07122b5c54d0ad51b9e18383b08dcb12d400c45cd8b9e1732371c23300311b862ea85d28dbf0e0428c46dd83c2146a2c8c1e50545153e2a785908db7127c29546d9870a146236bc1e50a351b560c581df038d1b4e2ea85a88da30c8c00c46cf814e0f9c18c832709051b361c7851c845b08b400c46c186321b02365c441087e0c9425680188d93110421f832505891b1e09784848d8b05c4011411182221b0e2d485d50ac91b0618d85288d7f141c0fd83aa8d7b09c413780228d77108c28446b989aa14fa2d7c5770a9317042d740018a92000235bc0a704111ad604683aa8d6704140dd46b187f2008a357c3af0d5b0d6c1ac80088d570f5400c46a984561a4a353c22b04520062352c1990d47066c00446a188fe12140a8831b00311a7e18080188d3b136c2adc4d9004515562ad854b8022152c2aa469b8986112a34cc4250612120a34bc425084e00222a3c0010022151c2e485528d2b17542b84693894e129400c45cb84a614da2a4c01b0a92172c2ad46918ab6006a347c2ab055211f2346c0970031) (q (ReplayFast.packedGroup 6 0x1a24127863c9237106420d831f069d24660a680a70481245e0a8814f036d2456349847e86830b441a082da87b30f641ee801892270f3c1d74911890611f40b58130921f11f448784808f8b133c3e284810a82243e2138169026124360c581df036122b61ea83d710b61e2240cc8ad0a511e6e1608819087a11043d9879a889b041422c844c9217001402b4287816e0a1a484c27504e6008a483c26500452416196864e92070d3c20a490187f6008a09fc13f030923fe26588d291fb0c6418648a78a26189a334c5f90bee08544534651817a09da1dfc3b10752026c0474287805a023a0e9c1d3048e0a1a1ddc3bf0ca20eec33448fb8146090a47cc20f01ce043247bc0bf09bd23d613988f091e7136429f48f189b61502477c17109c1137e0b7802289bb137401084de82f70aac0bd43bd86f60ef22f8c33b0be122f626585369143109c45e4851832621423f3c4210fcd10ce21988a0912f038444b488b805a222a476c1e30f3923ae110852c8efb000c07a877c91d3066428442b185620c2a473c19304da070a472c0030095238e0c5877d119a000c3f248e188c21b5a46fc2270a5d0e1e1c3837091bb097c2a046f1837a1bc408948db8faa1bd402548d9800a012a46bc0570fc903fe07f80ec91ab062c42548d383a2114c082844b0b6615e40dd4793898a1e4c22d47af893214a20bdc2bd0f5d05de0bb817a8faf07143eb81c891a30d6428446b586b61ad2467c309075123360d980250ef90abe15782d691970aac16548c988aa1cd2463c08d075d231615582c691430aac45048c3806200bc284407180e601c4012805c91831224237483d8d1e20f245fc60d0c5e1cac31447e5838e21fc0e247a7848e1e9c3f281f0917b04bc24148b5836606bc05188b4917706340d788b98446089400c48b7831e108c0d981af087e11040518325116b054400c48b383ce0032458c327014e0062457c2290a5522b634982390a59123624682f308dd218e133854288131084211800887830d4c43187308197032c1e084089157141c0e181c7017a015a156c2ef055a0baa454c0a30095229e2fa86070bf21f6c2fb48a585ca1ca20bdc17b0aa9228e053809b0415228619282c6913f0e1c025489d862e0c2a44dc099011d226611b8784912f05040984895846202842964893813a0a7a448c0a101a9223e04d8090911b03ec0da488988ce2222445c0b700ad22261c58518910f0ea4442c33b08f9220e26c888187f2151243fc16d021921f60be887b868a13aa43cc05d0f7602f42a1487782e209fa43ac12d04de083a439c0b100b921c60f5851c8a43119c290486f86a60dd2146c1b3051a06d2436c293083121ae1f885428377093c0dd4869818202ec105486780e601bc05880d690cb097c2a14863866a0eba430c0b501ad1e6e0a7879a90bf128c250801890bb011c0d842ad855a0cbc16b485b846e08e400c46d18a5614a411b82390da12166114822b0f0a0064192852890af17241e8852d0a5208a41158325003121561048143041d155e10a87da842f1d5410681690aad032610b80c9051521161ed85290a5a054442280190642105420e829910a702d40694845813e028c422485184da081a427c4a3094206bc0d980a30031213618c80189097077c0e1484986e20dcc05386ea8fa31f441164847870220720c1c18309f921161ed8377083a1064198831d0a320b8c1a742df85be0a9c163484386a60f1c1b848358b96184a412c78907c214b23fac1d70fe91f6639d86608e5b1cb41f0872489930e0428e42338fb20f84119425584aa132429b46e589661b92119c7d90f1208cc3c1481f8e4e196a3fac2490fea1fcc29c47f584261fd21e2c1db103d0d0e0ca882482b70d141bf87fb0686102c1e2883482b305640ad81149083076c06682888207040c225483f855220f618b82c690770d4c1e883708f3b0e443ce4495887e110c23282c482f305e424a84e8907309243f7c2130fdd20de1248538906b03142aa483386ae0022418c3851031209e41383a8905f110c2cc848290530d6c0cb850887730ee4414482d832a20ae2138508905301dc1cd482781760eba412c10b0385208e04b80270095208604b83748fcb15842c2469189921f9212bc25704aa1a4240fc249050d193e18a834c850f08540668286877f0efc32743c3876e196a1a1c3c3068520760f0851c90370e242f4481985820dba40bc2bd06dd205623283928ffb0f44294852d06a61ff413d4813898e181a408c52d0a5612d4355480987222022407c641048e187a406c663098a1982405c4c70c7920262328518900f0f5c392480588c2146a401c427024a11fa400c41f0946110a16ec00b05b91ff611a86e30d820c941d787fd06e909ee296852904f60eaa3c4c6930a5517261e8852d0a5205441a987890b92127c25980190132028c1d783750fff0cd42e345c987a214b4294815106a61e242e480a300321b041d787fd804e1f222e4c15106a60f441b88375070a0c941638019055217221dec3bd06851fee1a2837f080d1fe6295852d07ca1a4a1a1c343080d1fde220843d029e03e23fac17d0509169e0be85a68afb127c2be87850a511cae08287328b2f1a041a286468afb12d420f852b029a050c221847f09060af419b872a823b15f42cb811d03e11b8626386e10e951fce2a885de8fe3) (ReplayFast.packedGroup 6 0xa3e14780711326279c4d8835313a2243c002802307820cec23186bb1079243e038899313ce26c41a9890f13d30ae4004490f907e0ebc047801500262314488483d907a243c16349d186a60ea41d5883f08c61aea147c0711326279c4d88353004205c40b4816302421a3c41e830100120b94171838706e2118c020803f0e6200644e8840301fa054c147885293a301040b1816904ca14a407e89d093cf08fc4c5812100461ab41d485f10676232c487c017121d279600b8910824305c4090890e93c71d1445e49c78d6a271c1d449e180460cd4463c35b118d277e116875383221d4a3e8c18b03ba1f440d749dd8a1a19924edc6830e5618724ecc68b0a1a19624ebc31705520b124eac4c70c55274e11681e5036d2746020803f047a054c00c49cf934a195c28a8608938b122c3304993938a10bc0388993057a0d4c4be8509006600224e6c21303e5272e0108276939314241d583a90066271e1548008938b14a44ca49c3831606ca4e0c009004a1f924dfc041001126be4d78836937b171c1d449bb85c60c741a6437b86f619724dcc6ad075e26de0468008936b080428449a1820a1a6a4c1c23f00e21ab41d7808d04021c7e00482ab0a111be60c5871e851f0a3c20e4463804e268217cc50b0cc90b2600e8021080503fe00a8017048101c603880ff1362008c16486f908c60be237cc423087204a217cc2c900e203fc4d8802312fa07e4297808502c605a40b8899d000e0be423482bf003203c40a942f988ce13f418e82c6859301c407f89b10046058c0b481710df20b24211843908fe03b44c185c7031e06544be82f90132025429784610a2e0a8c4d9c6650a1e19a24d8c0c101721cc20e0c1c10a39260e1a98003130526be3f983c493070dc44d0897c8f6f1edc4d7867c85930b24231c42713550b2600e80ff06a6001c001897d011e268400a86bb058d03fe0388007059203fc21184390d7a04a4011808b01820eb42e38301025e0b1423f846309c504a60cc816d025203b233cc271004503fe164819900e2001c165823f002e19e406080230df204a44c388df130603fa4d7c68309121a1a4c1c5030a5e07e41d746799306261a329c6790c2e22f43a2872a859301c416484650ca526b64a28536935705c40b4847e93531bdc13c473d8e7a1a2a164c00705920b142118439002a0c5c17cc2f91317030405c83ac85f3000c01186f9011e05a41d7850701d901c603882f913160b9400f835300060f041b889a1812e023a4c5c07113160be44d489a0826b004c09a49a986a6007c01082811347108c4d149a78cca269628785fe9347065428449a1803e01c417c800700060b1c00a808f0781262e17c835307f2262a35dc2e506e10be600389a1084610e435d82f909291aee4d08439084601c4010801f000e000c35d8281032a125400a8017011e0eb41f5833b08fa04d407681010a52113c33286670a1a1d8c32a46bb934210e42118071003e001c00186bb011e005424a49a180e2008400f800700060b2c11f82c9002a0b9404786bb133f0a0440e827c8d770fe41d64071833201c41a986bb00e20f040fc852f1329267649786649337132c33c407180e2001c2338461059101c60cc899306a61aec0cc899306a60f040fc80850406000c23482e505ce0afc1b8807100311cf6285867e80e31cf403849998cfa265e2898608932b199414ac50b0cbd0a4633f85130c1501c6010801f02a60624148829504b21c34038804a932714a44c749918fe625024c7c9850cc9263608780ec8ca7194c294866493170ea44c4c3370a7d261e4c2867d0a22195a329c50b0a1a194a1bec65d0c9a0df42f449858a1a19324c1c3ad03f214ba4c0c0bd016e083a467c359119d25fe18e8323083912c611b84b10a5525f61a983c10b8e0eba4bdc957036925e61e88353102214a424f86e50132028c1e083af0b8e0dd209fc4fd02be04fa4bbc9570a1125d60c8800892e714140d9407b80ee01ea11ac2350dc925c626b854092df0354150496d84ea008a4b5c3730f66012a4b4c37500c60dba4b3c25904110d3e1a7841c8d8b0cec06086c492cb13fc27b814b0309258e184891092c3027c069495f80320b0c1b74147828e061a4aec0f50365256e07b88b508852566136854492af06444aac18f0011254e1938953053e0a6c05081e90032051410582070b7202bc0cd83cb0121254e193814b0032026c451820902be06640c38499026525461338540929f1dcc2a084d5004508b6117822c8d3f1a7c1d5494d86a61cc434fc3a9010a1a7a4a5c7170e320e44234455984521562429c41d10a610524a4c6e5086a028c1bb44af8e5e12bc4a34583870a160a4a3c52b113214a23b1c4cb0ec61cca4a2c4c70cc5250e2448660928305f4420493f8a5a14a4257c4af10b50d8e1b1851c8f9b1acc309412b8256008a1b2c365046e08e43e643658a0e06d449e83650dca14ba49ec507009206d210fc21f043a006249dc52d0a5208ac372493985e615523e6c50300321b943e6493784521e1249ac259038524ce0488019017208a4498c123040d24be285850f0c0524b619d8022925713442698022870f00ec1c3488f841a081c05c888e9253021400c492787a60f3c00c4925808e027c050885d0a0e0dc2491c85b0a56053c0da49218a82137c0e5491f8a060c941938374923b))) (q (q (ReplayFast.packedGroup 6 0xdc4be83a506e11c1e19b85c68c1b1884127860c89bb109c095847e811301fc04484dd00311a3600c8655807e00222f8c3a9074a0eba2e0c3ab0d1a009c26ec80300110e9605d8462867f18b4129861c85cf01cc3d5887300dd0b7e31686830c3a132c2e542a78c4e092431c421d907e0b1c19183a8830318a4124863a81fb0f4432240f1830213f2038c3c70c8900de1d489d1003e171a017c44f048a01c4191802f006e0d6415482a7055619541e680fd08720af4230847701e2137416f801305ce008c13f8791043a0fa41f783b1067a080c19f815302e6199c40685370bb61d7c275866285cf19a445c8229139d0b7e1ac82450d56006404283b113b20fac29c85d90b5a26144ed40fd805e00dc1ac8007000a01c407e83d10cca1c7c0c6892e83ff07940d840fd805e00dc32a8359079a0aac154807106b203c40ff898708ee1e44114827f0cd203f428441ff8d56261a078c3590be2170201bc02f00e20c8c35d80f105be10bc21c849506a6249c01b81fe85bf03c403883230d7600bc16f82cb058e0d4c1e8892705c6049c17381ff0a0a109c38383a5041a22e44ce426984d609a40114707890205c4487833b0e0e0022173c26f04e20b9c01140f180e20c8c01780f1085e10e424a83530b171a94284403784de097c0c480370a1103c60388323005e0b2c1a9836d07a2249c4ce818d051e03c42c540fd831a03f235dc46108ce0b1a334c16902c6054a32ac2ab05520d6424189ab0d1e080c1d880c1125917c613786b08b8326d41d8447783261422207c12709050f36060899281fb066407e43878a0a109c4f442e787f213642e0428f831a1aea0ffc9ab024e11fc241830709c507d61148810806f07fc0fa8152805f01c41918037085e10e401789ab051e12541a983d1024a269a149c50f0cc90a3e003883d00b50a361d0847d0676138a0e3c367114906fe334860880b70d6402d41258a121f044ba405b800a0c24147402f806e10e421780710646016c1cf80c1005e0af409281bf07de0f341e5840f004600640b4816302a6273c37b822d04f106fe06084030042071c13e87690e4e269a0cec3cd0031049601b802f057a001c002805b00e20e7c21783f90a1224240ce86d1131d00be02d80c100e200dc21c8125078e0db41e8802f0806269c0e381df138500be038812506ce0db41e9803705820f1c02d80c1073e10bc1fc851d001e241c28481bf01822184017405b80e2016c002835913050a0632a88bd0cb1070605280a70369016e01b843900e20c8c092836d06ce0f440e0828104f2016c4d342818872269c3e889a8838f007c3cb41c180e204941e9803706a610bc4c985090ed60ec44c485c6832f05c429f4125806e10e4217807106461252090c2930835016e146805b12a9035e076800880db1e94284405b83220a3201bc07101ae00dc06083a10242016c496868e80b7035c038803707420484060805b124e04941e883c7064601b4201827d00120cec240889713be2672036c0c10d61016e19186451196001c2f8403781ae01c419182df070e0b94171876706a60f4c1b683d1124e0ae4036819700b6007c00e80bd0172243c4018009006e06444ce405b84f2249c1a9828102e2200c3ea805a832f065c0e08171121e09f409283070f4a078443f83b1050e071a0e0c5c11006008c4d58121001207044f64197905a065a092c1250046109c3ca405b80b60a020cbc0bd017200240cb803680db01c406b83870ece0ae41b682e305ce0b9419182df00da099c13289b080db0d4c4dd853f02e209dc328851d016602e403681eb07621f0423b89f18f6200224f7c213133d016e4d581210012016c4f6c505074a00da4f4c037001126ee13a82731363156c2e080228ecf08fc322800506b20a3a1c3c32313620b3206bc071070e0f1c1b380d7137603043b349bb81ae01c41c3892707a20d9c1b6832313760ae44ce89a903ca08b43d589e5836e03c400449bb80e20c8c1c389b186a620fc1638005051d1e5e010828081af01c41c383d1124e0d9c1b683d3078e0d4c1918797018214f41fc89bb004614740b4816304e6099427e80d71362278615c846893630b1c173802f085203940a98211052a267e316861d0c7e1f6c343402f8a1226c43d8802f133d26c6004805d031e267e03681ea93070aa41474797870e0d4c4c9807107a6260c4cf853f066e1e5a4cfc99300450a3e14783b09327007c05c85c70761260e038838707a60d4c010801d0b8e1e5e1d88035011d0e1e0388323047e191446582cd000a0d64172828f130e0f2c1d880c1070e1d9e2018021133d0e1e1ac8007000a0fe4484852b10b61d9a147c09b0172023a038c07113260a3c1c3842f13561e5c15e89b113ce27840044797870e11944f6828f1326275c4f246bb917206d21c3c98313620a3c4f6838713c2264c03889e9107e27921c3c9ed130626c41a9828f132601c4010817104b609bc35d8797107e0b94171838706e200fc429840293db0a3c4c9807113d7233c4f3c6b50011260e4c1828e93cb1b143cb490f88ce138a3cbc47d0902140c10183ae8d7705c43478008851f1aec4d88993051e10bc4d58071057a17c44d5879700111aee4c9828f085e26ac03886bb107b03042f8c5f100451aee4c9828f085e01c446784650d751e5e1ad879700451aee4eb89e50589) (ReplayFast.packedGroup 6 0x263a163c9d90c4e176422781c683fb0af44f040fb8a52035c154860908ce11841ac8007000a00bc16381fd059a005400b80ff0ed603ec4ba899c83fb00bc06b800506b20aa415581fd0c120b1c230844f0d3e0e243de899302c31cf40b086e913391a7e06b835905520aac0fe860908c200da163c461130e0b1c28b83af0b361f22304c5290c11194e43088da8c13035c1ac8461055614242fbc18d1339170629a84cb0b8106060c085348b8f22e410345c18c761c4c30c41fd86b2209c442882c81af17dc01a80d101ae194c2e083a90756271c30486bf0b8e07f4114814d00422674217869e8b8314a438042918b820a42380c0350bee194c06b87ff075e07ec06889a91339124624886608d3f11dc4c6465381ae17dc01a802f0ca6271c30481991261194e3ff89b90332081c075c0eb0a11035e2fb80350e52194c35a83a907561a7c35f808b029a0c1c004842701ad194e01780350e0226e401780350e0217dc32986a30a111ca601a802f0c5a279c01780350c5a26e41d386a304111c0645083a705c9194e28283a70ed918b60cc870085cb06641724627901a14d2078c4d701e118261d483ab062e24a22fbc52906a6263a19fc91d0c350b96097820e81a300d4017818d01a20b94191836d124e22e43a8828e85cb00d4068835305ca0cfa2e0c0fd0c2e18e4127865287e70634284433f91be2652172c18d13510346068864508ca1ca207ec6350cc223fc30940d1806a237c4c7408988fa1e54271403580ce00d407e852880e30a9c329403580e218b41a98067037e022423386bb107e005400b832307520ebc41387c90806000c01a802109a20342163c5f106e105860b087e9110d0226038862d06a6019c0df8089107e0b1c00a801706460ea41d788270f861f2420180030ece00d2068c13109010226033899d011218b415f806703ca08b43d580d106da279449340d18c5a0b941a9837101a21f1a044c067133a06fc03382e50dee022419f867d0d0e18fc30e8343898e234a19fc9830c4d0b7e406888702c30b7c2ec85ad117e142c1f940d18c5a0afc172835306e2012400c804100e2019c0df85c100121f0c40140898d121a2a038c62d0702210c033807106a6022423380d0811318b41c0884300ce01c41a9808901a320fc2f840898c5a0e040338071037e0b8c3998089108e1074068860905210226171862d0702210c03380710112027420e408980ce18b41c0884300e21f1c0df80670e661cf431682bf05c60e04421807106a600bc2e0808907de0fac01181610f1a0cfc2ec85750eae17da0b0c38102c201b41a1850513811cce3168381108601041a9806700e220f43e3462d80ce261a304c33f13a217da1f9c61704a6194a033c06712f2019c23287290a51071e2d686610e660414309406788c210e421781bf00ce0b0c1f981c706da224c4d3433f8c5a1a1c304861d067e041426385cb039e1d224e8c50f0c0e17842fa8105098e075412987490b95224e4e986f70a3a073444989c9939219921f9c3f3134d26c616f868a8f8f0d4c2f8897d0b8e007c23147578a1e17e43ba85f487e7019c161843907e607941168957035d0fce033835308c210bc0df87c70eae0fca483c63b0fb618621f9c353087225f441385f113620fcc1b88517036d1d5e3ca88850ead1f1e0df842f0872118403387c706a6224c2e38335120e27441b5851703652746332851d039a2726344880d1377221c2ec89b58aea21fa344c62f0d1219042ab861e93630d4c4d4c42f0a11224e1a987b1107b1f0400447c786a61da2150c89300ad019e21c842f005e019c24a416183c6214a033c017002a11944eb872908721f1c4e7846513ae1dac2308439085e07940d985f106b6013438c80670542061c0af816101da1ab23e3c01501fe273c3b58975036a0d6c2f841bf837e1724294852b06461914355814d085e12520dfc02f0f8e06fc4d482e5107a229e28e81e5133917de45385f693530d4c41f82c7043a005448983fb07f21f2401188f1006920f60df802f0f8e26a441e899c9353150c4c9c54107f60fe426b8022907b11a433283530c4e20f41b680e51307260c4c4c50b0cf5260e28586390aae185a072c18b03be270c28480e50f51189e2858626907b0b941a9803706e21e963e089be837f1f1c0df866508720b0c4d286f503ca08b41b581b6837f1f1c1a9842f0a12118441e8625037e18243d28982837f1e9428781be92ab136c011483d8f6225523e3c995005e10bc21c846108ca125439489d7002a1dac28485430a820fec1fc87c7107a13821bdc64306f619324c1c9ef0c7d25d60da81af03ce01323b5c507075e209c3b54775820a1dd2496c7f30eb5202e41b880b0a690b7e4ed874505bd0f1631486830ce618ec1e285ee830314e42658180921f122c2744907831e2722452c02d0011203e407862e912702fc05b83ac827f04fc23f48878c6a1d6c3124885860e221a06bc12b01ad2206183888487e702643b5408987de0fcc04483aa87df0c1c1f783a881af11fc26f80d68b3702642cd487f8c4a184c31a82470f9921ce283810b03951f1e28387c70d5921860518892907b275c416c79500451c1e2e3870711011e5e01280088f2b11f40b584828ecf120401081308113007427180888b830ea4183837113a2170438fc01d09c50e962878600806f)) (q (ReplayFast.packedGroup 6 0x7d4342844f011e18dc331843113620d4c200873d08720dbc43783ab0752118c1c485b905e2002421085090346069414e84430d12221c31484870bae16d43e5473d931e0a8416589270e7a0da428e44018846100239ec0f712e6245c22146858596217c04442df88c6150a150c08f131e1d2c234838505420b7c37a84678a8614fc35c88ee85bf0d4c3e082df005e0afc15c84bf02a2053c3a9800885bf0d4c3e0838506de0dcc020800900b6150a150c98f0e96023c22782a105be079423342df85be1cf2233c98f0e9611a41c2851c88632034261868485431d2c2348353054200bc15f82b9097e05440a7875310790a863a58469070a0d4c1b980410f8200243df81a10a39023e4c7835303be062c4ca82cb03ea10b42338927003210e41b78389011e09040d780f50fca002417e82a0811f0d4c0c581df08ce249c1b78389087207d400c843101ea110c18d808e8863062c0ef876c885b10c421683c88edf23d426c896c8edb1f9402b818b003a0984086884a8c6f0d4c1e3838106dd185630a85570c6d18a62e786288d371b543748101048a278c34d4339831e1df2044c41f0886022407a83388ecf1e5c3d4476187161bda3aec5ad053d1d5e2a1853f04ca099c2ad45718ae21dd2173c04703ce0e241734547871e151a3aac35b06b2238c45580df00111d460ef87c10316039428487e5084a1e5a3a5c6650e73118414a408f8fc21f441e783ad0542023c05c86e88e671fa4333472f933619fa394c64d0a22197a13dc35307a209ea259c4b307aa14a22e6c2150e7e173429240f3896a03cc22146218c561cfc3104701866e0c3231ec63d0eea186a379c63b0eea1862377c4c30cc51ae600f89ca8d6b130c46045cf8ef2241a26ec01f003a13821e9c151036905060a08698833b0f4c493885f1002050423f4183860e173a0a9c6a10286090209fc27100120d6c0ce4131883e054a078c41f099e125c35a86b908fe137409f818301e204c2231c73110de02e423143a384da253a09bc3a3026d1afe31c87750c2d1aee13784b900111ae638a83f906991ad600a80170d6907d600981f48d6b1ad400c44f586b213d235ac3010f890c961e883530a5a14a4113885b064a0c6c2f8c5f110dd0f5e34983d70d531aa429646a3808a210a34fc8ad1031193e09780ec8c83027404f81b08c5f13f432784808c470664106461f87521ce41d6411f823e081a2c7c3d10e5e1ebc29486f30b1e02644be886e8b8f0d4c1b745b7800e10944b14597884a0c242e744b9884e066425c419d833606722b7c927129914be42d852e89eb10943d04467802e256a21cc04110dd0fa634086730b2e139a1e5c5b70bb50f260c584430366108421189c0873f10dc427433f808606da0fac35303e90ce6356875d001107d602481f4859710d401742b58a7214d4263833e8523064c4b3428d924e1cc2143c3f90d7108fe11486aa81130d6418482b508fa0ce404441f5924e0dd20cec08d0d6a215410483b1124e05fc053831907d106261a9892706ea227c1b740718b3201c407c417f879206720a9c30709a211f209bc855124d035e00d856f02fd03463aa820d02d204ca038c14d0415019e1ac802301160ec201ac3450c8500be01a802f0a860e7c391803501a2035c191806705960d64146823f07620f5c00288cb005e113c09b8287011e007c04485fd0dd201c209bc0d101ae0c8c03382cb06b20e7c391823f0d56232c227840f08ee14240c6829080cf00d4017854301ae0e7c06881f500ce00d41ac83d705520ec4191828d0e460014047801d0312001c00f86ab087210bc044813702a50e7e068898e853f1d3430941f5887210bc068803501ae0c8c232849513ae00141ac83b10136006414f81f5139d0a7e45c818d12e9034606b829f01ae0f4415e80d1134d0b36147818d0282171a14fc3d113290a362308467059905860a1848281f71a14320861f0c5e26842d78774816b26243434035816a035c1f583b3005e00d443580fb07a21c8c3688541098205840e3c65f037f144c2ff4161889e1194331864d0cba190c31a874b068a05f43b085a281f7263c05a803501f6035c493802f07460a7c4f081be806b02d406b83a3073e00bc22781610d560f2c1e8803505920aac0e3828d09ea1c8c2fe8509031601c633380fd00e117f63b785fd0a22180a27ac44f10aa1bbc0c987910521071e06b816107961aac01a82ab000e0b241e880b5064610e414681c7026e1c9c0c4815382a6216c163c5ff058b145432641c781ae058405a83eb089e0f2c355803505560b241468667074600bc42a81930cc6071c2ec87d882c305844ca403581ae0e8c017803482c302d406b83a107d60c8c017842f08ca05843e182c908fa03ec16382c481f7035c1d1802f057a249c01ac03501f61a8c42a416181ae0f1c4c740b5805e264c06b84610646119c16683d1124e0db41b386bb000a0e8c1cf802f089e02d414f899d01ca1eec37a8160853f17dc42a40b581ae11841918467059a0f1c1e8892706da231435d839f005e1a3c34c8881098213d409381430282100c05a829f133a03940db81cd1376199a0fdc6230c221dd431840fb8332048c10740d781ae00141ac82a9055607ec07d83a88c130e0420c41fb8a5e0ebc413850903f6226a163c007021a0b1c0fec8d5134d03ee06b80fb03fa) (ReplayFast.packedGroup 6 0x1b62020c66500821b5c4d240418cca1d6402089a480531eec1a9802907f22194025402981c600a40cd80330e021eec3ea802304ca15040068165055e0c0c0048423054e0e1417686530eb10a9e23482a6860700a43ea87bb0e02008c1328543055e15040b2803306a610843e287c7054f1b5c0e3419b8eda1ff2071c697005100ce1e3838107e221ac43684c880531eec1a985090052000c0cc803300460fe4025c53f066e0efa019c7bb005200cc1a9850903321724071818f00061c043ea826510d615040b2804b0eb214640e3843f088212f438383670ed5012e430804a8067148434f802280530d4c28487bb060600cc373802907f20f0429f83cf054d00a61a987bb0606142401986e70336172401487b1000a1c043ea8023075609941f8854102ca1d6428c81c70fee0d9c4be475986a61d6416587c9896e00ba3acc37506e622443ac46e78a42008c1fc86e686071eec1a987c907f200241818865077d1f261a987010f761f540118265001221ac2a1854102ca1f1416a87c70dae071c15e87f68f8f0d4c23487e705960e841ba836f10c2145c4b747c58faa0ae41c286f512d51c063dd82870e011f0e13181e10fad1eee1fd88628f5f1b0446347ab803a1a9438fc71f041d1e66093849d08fd1d1600a87988247048c10643cb88de0f2c29b46cd83ce1b32046c3b1011a080420485088e3702cc20d468b88ae1cfa341c68b0d0e18fc30e86830e361d142be470383361c0a3d0c88b041d1e563ae85d88f270e3c23485188ec71d8c330425b84ba096c0114791901a14da3c7c18d134d18ce28686328efb11040a7843c8e37203438d4067803a007c033477b802a004c25f4779884623a227bc50109ee05940c24621833220aa176c2ed05d60c741a846158c42139c1a286150ced18ae31e862a87570ec447e83aa8eef144c2fa43438686181a1ebc151048508fe1eb823e8e931d2429b476d84be149e29388ea8d5f0c1c35746bb8d76008a3b2c63f0d0618742618450897b005400984bc8c9f107c0c680f50c9d1d6e2d4873e8eab079c0c688b9117606c407b804300311d4e221802f087d1cf622a887a86f70dec476837c8e47008c1fd8542827f04fc35e869f87f223ca09fc69f110604fc011471f90aa04ca35dc3fb04e2150a145c4e90eca0a2a11fc529047e14aa34fc69f0336023443a413f81160b9400e83fb027e019e18480668d3f136c09686bb084a19e618484848963064c47c81ca891314e429a8245098212e2162c42511a103963b9828712021dcc33c8542809b039416285ff131e1c9c02643c987f20fec38f40e5858a039432640fb8bb215d43ba40e58962277424485ff07921a7c0c581df1296238c3aa80fb0a12039429687430ef512262ff86350cc6184c34f83c90cc2197c261848908a1067e0cf87508963277425885fe8e3f008c22dc27312e11146228845b0b521d3214cc2990a391c263308521004513fe27f877709f1148613288f087230e442904701804609944b846118fb6184237cc3b3090e14a227ec14909f910be19083508833008c0ca890910e614221c6c5130cbd033e1c680cf083100de1a980368127000c049442d885e10b2293c5270f2115f622b89a0870f10941c3413192f215f201bc03706dd03c609880f0812724cc04946cb87022112068c18d01a1149e29389528d93005c4914217831a085a0cec41f03390b3600b82cc870f140c1c346a38a4e25221c1c3830d451aee26d86ba80b7016c46746ab86a6244a079c42301e5171e1e885c683bb077437c4689831e2572342c2a9113919d60a888b0820f041c22541098212112a098c4970261196603187e48c531ee431a461f8a021c241a6460f8c1e199a2fec0f5116d178e331845705bd155e2ab86348b7303d436445118f2a225c241435983ce1e720cfc41f0ed104d62a180890a3614fc26a84d70e2a043c0cf85030a0e0d6c1ac800901ea1b2c09a80ec833f02e41e683ab07620c6418684210a12067c22044b383be146a218c0890a310f5630a8674811f0c9c04743a988a6197a047c31f0a01022604785c90112023c1e482c6811302240e343438c06122430242a7800a0d6c38083b08113023c04484b10d3e14fc2a188ef066e0a9c07d894b009a119c0ef88e2854f150c294878b068503ee1ea86ab10b6053c2954089811e0a9c163872708c20b2c22783a90112198c07d880d0eba17643c786248113127c04443c9902212cc42d43a98596077c1d4835b06b200240c580f50efa25741e480430dc90a9e15385fc8687262c30f42a7811e12c4153866306860136258872303ca201c11886ff0d56252c0a78917009a06ba153c5b9011e12c423487610c5212c421885e3089e0a9c258894a854f189431a85110cfe0a9c33885ed13221d6a288c51104921a1433984890f25144628886588d0b09243ad85db0bbe1d7c2a8873f128212242f74629811e12c433145e38316077c39186ff064e22d40a786aa8b731a7c04743438c6a197c33383430c2512c625886ab127d0ea60ef842d0ed10136014804c85bf0a7c2d787cc8543073c0ec85e2811f199404789a4834b130429f41a3803e1c7a047c98f05420b2c0d182df03460a84165808f131e1d2c49380f710021cf40f284668347263c15082cb03ea023c3a58685034607340f289c883471d2c150898f0596)))) (q (q (q (ReplayFast.packedGroup 6 0x6341064403892e0a52130c5af0e9908f627784b3133908be277822f04c209ac259823c845f2674112822f04f10ffe281847f066e120a18dc47f090a0c6c185406f8712079c023806e87f7007c010827c87f3083410380b904fd0fc619d84dd03e90f862df840687770d141dd43d387020f4c1b888170ca90f7e0ef85fd00c6062c46b40638316077c3f2801d017a043446a40258bfa062c4e187e500c600943cb88cd08120af422043d5825e188a1e9c3d912bd0f2621f843d01ee1baa190c783082a2064294832109750ba6322841105d10f1e33f867107da19aa03fc07f075d0d5e1ab84148787249c2f843bf87b614b21dec02307ea23ca1aac1890dad08fe11f86e507c208ac29642278d72150419d8542842f008413f40e188760dda052c2270a5a0294070812587a20132052c2270a5614b419380d1031a000c05287890032085c01386c8814b004c052888c81c3089c295852d064e03440c6888f028a1e1400c8125014a0384446426586aa0022068c18d044e14ac29686db0dca12d404d81c101ea03420c4c1e5031208c437a86ff077a0994396838b08d10ef6118818903ca252c19fc6e504cf10dc19f426584ca0a742a180a10f9d0996133826511220a8c0a58186877703341bf840c87570fb441b43a989861a2a1d3c49f083e20ba1d0c1050e910e1e222851b034e14aa0c2c4ff030a25921b4c41508360d5e05080d282c319d4053842508860c8c154816100310d361aa82bd06ea19d422142db82fa11541a2800b019a10342d085a30ad216343af874105b6111c39e43258702210a0c2c34d002e0612181c01307cd0bb63df89f085bf199c31a8613050e167438942d18cba0f0c33242cf901e183c30642cb8bba0a9e2d282878bd219743a7863484f7215447d820883330f6c04641238332048a017c38906ae00ba000c2cf05a20002139c3bb0cde19dc1da8656847f14ac29482290f05087605f81f587fe00a420141c98a520c8420e41ab86660cec20d41a981ea06561aa883280e701240f38389124a01ca088c1d1020a04443a64189846214aa0bbc52b0a5205961ef885a8283107c42f844301ee03d44268910827f05042db403389b600ca09ac26d0a8504960e08974806f00dc3a640cb81160eaa014c0290099031e0658345077a1cf416880c70815047e33885130c01042e139810b032a072a078c4dd01721512072c26f023d038e20f877c818f031c0bb408d90b214b2034c6870e7e18fa02dc88b039500ce1398544805f00ec1b94029805e00a447a80330a86220c480403391ea09d4019855b0a7d00ce13a86b0805300bc014823f027d00a6014838107e210c2014c02900b600cc2e489b280b700bc046806900b622cc3ee800c811b150c2a0888307f62552034c353005e1f042e4803300521ae402d83850a3202241fd853d04ee05a4034836f06e205ec4df4069924e0f3c1d087ad06a2120428282af05d219d40a7870e80b700a435c8353005e1f0416a805b083e1e8c4f8405b806600bc014835308d21464034853f00b6136c10e82770ca2118c09280b906d20e1a034c3530f8200a41fd853d04ee05a4034808d008320fc0208480811b13d421c800880d3249c1d087ad06d21204282814f07a500ce072802f0e2a0f24017871507e20fec2c180f1099e1504143858f005200cc0b481630c5e126c02081f51339010641f8433090900be0148353005e0fe414385430a7e0cdc020826d011a09ec3db82950d0e1d9433e4041805e0fe413d8029050e119c04484b3134d00de2d4887c805f00bc01b84e1120214fa01bc037071214642c7874a806f00bc01b896d0792150a01bc02f0d7600a40178033006e118428d81eb0e4609dc29e8134806f00a4017803309820ea401183fb0a860224122851b039a0b7a019c53f0a820fec13b402f806600bc2c7858309ae25c40b1874b09fd00ce1a983c70c6e0fc44de402f805200bc2a0826f04e6172401983890e3226ca019c27304de00a41a980370a1200cc1c2851d008206840f5403380521724019403784de09cc03485c90052102425b80e3070a146428e8041006e07ac0d481ab0cd2249a071c029006501a62e4802900d21ec44d340698e86012c019c6650c4a00cc33186ef0b9d00be01481710a86038c1c4802f008b215c2e3402f87120104022803b0a3a01a43f087190a320d4c017850902ca20244ce416586a60b5423482cb06de0e843f38009033226ca017c2af081212dc234802f03120ba400b8350808314641a9883b06e601043e440e382d6007426f817109820d4c07181fd02ca14240e483850096146428e84b7005e25ac0d0837283930d4c0b2801d098205c426f816b01c607f42a187bd05aa0a9c20c86e9039200244ce82bd0fee145c4b542a786a614240fe854300520d4c019818d0332071c00487e7057a0e9c1d083751152082a0b2c01d098205c426f816b01c605940fec35307a20c94296885711520dd20b2c66508120a52071c0290e06038c3d8882902c9066e2f385ea82cb17240f5851d070a00ca071c743009600a42e481fd006501061a9851905960dca019c6250cca198c31a82150b9e19241ea875d0b7a1dfc308863080531c0401483f910ca1c842a1853f01120914260851b039a178a014c029033600cc38087bb0faa008c13285210a820594020404b88ca) (ReplayFast.packedGroup 6 0x128c42f80310a0e063c01e801107ba0f4a01ec031031e0644004818d0316141c251885f093e125c01e8049057a0dd433a80a1016207940c3403d806206440c5803d021e079c1ac800f0a36079c42f804300aa027c43c806a821f127c018818d0316125c05886f5102a1b5a058c66300df184c33285570c4900c601e8031094222e4058806f083e15040b6864f028d02c626d84d908e6008c1388206809f020c138826f077900c6037803d00620e7c0f284a1007e107c28482270562043c0a385410a7e1214060812a806301bc20f8509007e217c24f8497090e146c0e681e5009e02c40a380f5006224f4108899f136a17441688524821f107c26d8473021e03840a3c2ed0021038607a80ec81631464042c3810021020e2a1854109b609e2034c3850021013e0258010807b217c2508083031a22e43aa804f03be0e7c0d8803d07bd013e02780830942217c24f8497090e021405880690cce184c127863480d3198c33384c70a6e176c3af84570d1618cc03440b180920f741c080e1051d021620f8083094222e402780b10eaa00fc24f8147010a1ec41324147810604a60c687108163063420f812f01ea18b409483f8810b09cc3e9837d05bd013e041818d094222e442f849703ca1c34320804e8107217c25080110092020c0f2822d036e10dc36b40838022217c24f84970106062c037c1df00dd020e3338487059e020c0258649135a198c2ec85db098e15d43af861503f5020e333804907ba0e041bb84350a3e073416789b50bb226b2037c39f0a35013e151806f053900fe251803f009e013420f8353010a1ec4058404f892e198c026849f009e00fc251885f090e249c04280290cce199431284c706a620c404185db0ebe143c1d288c90bf5020e1a985350b960fac39880830c26268c00440b188020022042c35306120af41e1404f894605fc027800306b60f4c026404f90be013c02680490649013e02783530099013e42f804d07060c9442f809d094605fc1f784a1092e013c4188381069d00fe251885f010a02c40268353124e051c1c1832507a600fc45483d4828f051c42f808509460d4c49383af07820c2423a86a504ae083a0a3c85f010a128c146804c8163217c04284a111720f540c686ad0e2101be0b1814680bb0f94372402f808e079c1c4800f00e6153403780b1005e017417381910586217438e81b2805f01bc0f383890a9a02c4017805c8517239c13685430a820fdc1fa84de8513011c4334267809a01142e4422b810600220fec08f0cc504960148666808b049402680450a5a0e2435387af03f9086649d8785096a22ba016c19304da04d42a0833b09ba1384490816b10a2083c115802d012105b60b6810e83e717e4305881303e5075e0eb81f3849e0e820d5c1ab06660d5a069c0d303b302cc48d416182c217940eb85e082c307640ed85f881a7246c0b080d283df0bd449c41dd811e0e04365851c811f023c2578010838307140e187bd000604320d7c35f0021023e04781c683131504060853e82cb008c0fa84d70a7d05360608540829315e443f408f88c212a4047851b0a5214ac0538149052e006418f84f6811f12a423085010a3214a42958413011e029c30f801905c205343b84161923600540508902828305f406684c307520a2c2dd85c50b6a154423881ef1281046612483ab0fe62102008c0110e51040e40c81651049004600882c6818f0e9c0b040118c9a1434008866480ab099c42f4031800e108c2dc40118022077c0c580550672031c21680630fca015c0188508818f12cc0084055802212cc00888ed00aa14cc0a0821909ca040c1bd80a50c9a113c02687d301a2060440685d90bb617742d6875f0b4a197431a8643018e1122081c18b03be08c436e81dd103a06bc23280f50cb20e4a008c01103ce040c11886d7067e14aa081c63500aa14cc05282cf043213944d685d90aea184c3ba8624802301542998141014a0864326850d0a2a1974312861302060a0c39380d1103e1f4c33083b50e7613142eb85610af616d41dc83990232123417a801082070294312805504a608640a0865d06fa14cc272864d009a26b43e9865b0bba0ed415340558282029410c84e50cce197431280d100aa184c08187170dae146c2f48635039a0334123817d051226d42c341038c2619840c483f10dde18d412281d10bc5015633380d10cc200a41ae865b014a18940a0865d043213940ef818b09661bdc2278465031207041f887e50dde0e4c32186350422216c1228055068a05f4187800909d60a942de85bb0b5a15842da810303e6046403d435d86ba100212bc0c103e90866331811b8e52263c08d82c681f3108c07c411b8952118436883868023152c12b80110b0208640f9807902350466247811908e1046e2a980110fc6006c2c0811b043207c20e0c52b0a5a1b9421b81c08283103411b82390dca1e0c29440d181a2127c40c86db0da2029c0a0440d8a5614b425a878284f30fd413c43f18a860fc42a0440b867607d2204c46109650e561dd80cd072a102a201c41f092e1fc20c3c29d0546058c0c34161883e127c36d8529014e00640a6816109290e9e25285290d820c8c1d3427987ee008a11ec55f0afd085e00f8216845f125c24d849909a611cc26884f1099e008c05c80b3045e08f4201867d132e101c2c88278880f)) (q (ReplayFast.packedGroup 6 0x1b8a003c353003a022c00f800700ce01c40c6871f01820ec4159850880e3099c038899c80cf007c1a98067061210944138927024e103c0a88868803f022c03f873107a20a3401486a510aa097400f81270356088c4d3407f803e1a941a980c1017e04dc03f8826803f1a94045801f06a6032c060820f01d6038203fc08b0412215418082e500fe0062038c08b003a0d4c3bc8071124e0a3441380c101060dd40ce82fd0612006409980a310d106763bc809f01c1020e1a982bd013e25f2038c08b06a601c415e86a5013e0f3442a407186a61de4045819d10aa14140c6807108860544041419d8052022c00f8353018209ac12e873105b60f4423081a3033a032c341842107e6269216dc01f0efa038c21080ca85af02942ff42c78c920b1a16ac13b01ad0b2633d808f0cf9075e31c81d70c050b1e4a282b9820a14d42ec85ad08950ade23084ad07910ad64508319045509d636a88d504ea015a152c485066a0c6a151c6c30e8106ae00e801f03560fe214dc27109aa0592145c193126900960ef80250e090a2615c836e84f3166c05b4277883e1d4a137c5410f86136410e426987021fb211cc9b7041908de11889370ff108c6354852880ff1ab405380a300fe0c244f4422b800e109c0db40f78b92107c3a98511027e0c0433282310a1e17fc07b80f5003208ac1464231883e1d4c288830700520b2444b84e308fd08b629d820b8bb216b406a866283e7015c0b141d9857a027a0a4c047029100ee01d8370835b11dc0c987bf032a04bc0db83ff0359031e09880c6839302e400141bf831a0bb409786a107a906de23f8483066e0c2a0d6c745035709a410340d588ae0a7a066c1e504620a6c15180b3112a0352030c27101c100e60ed800b08be03341bf83450aba153c2d2806105ba0eec01c82b6834f078c0d541a18c76191c33983bb0bdd066601e865c82e30e0437a407383ce0e240398288828f0dfc0a3416f904609ea0a4c0f301ee21241b981b1057a255a079c1b301e606da07cc2c108ca0e1417782eb065e03e2079c505069a255a076c0f30f0a08dc07640f3835203cc372804904720dd421d82bd12f503ce0a480f302d6110c0d6853082d7108c116414983520dd4079c2c30a5d03b61f287850dca03dc07681b50a0a255c15e844281db1e1407b83e50dca0db422180f30459033e2d786b2809f14cc02740858146082a041c1450415013e2fc85f503a207ca01ec03d0292198201ec0cf007a151c042851d03d2146423287ed009e020c021841f044e26ac0764149819e00f42a386130d9a17fc042851d03d21fb433181cd0a1e15f433285b3047e0522095c6610dde178a069c6ef0cc100f604280cf007a1bd439689a6807b033c042851908ca1fb4095804f010600f4021841f0d7226ac13c80d2825718d406780850a32113c3f686610cc61bbc0be812b0a1e17fc48786f70eba16f2095c1770cc903b613c8023003e0762067c1a1010a1464076854302e2033c26a84f30e36008a067c0850a32033c23440ed810a146406781a104f2135c23440cf871a17fc0768625010a1464227812b0342033c13c84d709821b3437b826f02ee0722076c0850a3a04ac0d080cf04f205ac29e83f507ee00a4076816f0d9a22cc0c68207041e22e41128961000a0d2c20e82d705d105be0d080cf04f206641c6812b09b6135c260865f0bea17e4303834308a103b61c6812b0342033c13c816b02de14f42ff80850a3a1464366818d040e088c0d3822507b203b4429417783ba0042095c08502431bd40e340cf8342021406787570a3a22242a18121069223ba067c1a10a8605c4042851d111206fc0bb828b025600f413b81eb019e0f6c008412b810a23bc26e86b90a8e04aa145c1bf00ca00420dfc0850a86197c0df86bd04e20d241b486cd0a1626620dfc0850a32113c44481a10a86130432f8625037e00f413781c98c7e072430e41bf91de06fc37b86b8839309843ba41a18cbe021428c81a108d2023c17c41a18a8202140e386f70c26071c44486630392021437a86f70a3a22240e6826f048a0a2c081866481db1044171837706de068428180ed03290a2e35985770a9215f4330426f8c6a148c0c341c98a8214fc1378278833309b414581350a82078c1fb827907ea05ac152406587b60efc0ee80850a3a0664353837700ca07220bbc0a5010a1bd437b822702ee023c13c853f0642129c27042a789161732068c48b0751031e06880c6854b064c3d0892085430a842f081d50be90a763f0802e852f0b5401084d5065e2592139c4910cbd02de13980b7000509ce45280b70009070e0ef818b03861b5405e890a84cb0e2446c425788ca1bf201ec03d010503e6160842f06a21bf4222801701f1075e26381d6845b10844df41fb8ff2226440c41c185921e040e041ab8712147a0d4c1a906c906460ca8508831f19dc1a28686830f0a0c058402d805200b20bfc533056905b604783f081e302ec078416392ae1d9a070c0870f5502460c780e08103175435240098102002201dc03b001100ae0158008804f009c0044005800a0242001c0030121015e0018056828f076c16d412b835614fa019c021003a07d4019410f91da190a04fc6a50e21025629a880b13a901ae04f809507a9016639a873f0c6101564618058808700c424f89a6807b23d413a83bc8063) (ReplayFast.packedGroup 6 0x88c3214081890e00dc1f586630916124c330865f0102107c21f843d01ee1f4c29f851109b21a1207bc0f7009902061f586610cbe01743e985430a7e09c426c80ea80bb0204026403787d6197401b87d30e72198c02e84870916124c330865f009a0224040c35301021c4202ec6630cce1f4c291804d132a131c3e983530cc6113c31a804b0c86016428785c30bfe00e402385e8806f148c3a586350cba00dc014865b076e0fac3318625089e148c0c3805d01a60a9c330403787d6150c29f813504e2130430980eb09aa13643318661091600dc32184650223114432f4037889e00da083c543053614fa07cc00706a615bc310892b093a049c2cb8081090208e448284fc81270f8c3c283d10d4e024c09140f38a060dc2077c57103a5036e0f086ed04b209e414840cd8d22174c12a407188ca0e1403840c984da116c1d180bf017612c202ec1350e2a0172055c521007a098c1374083807a023c13183f080bb23d429f805d0a850086010801d03e901ee2458196803f0fac1d687d28003007c000899480370e0437b40018002006c309405d8ede017200dc0110036268c00f8665134a077c1b1868880db1e84374401b8036007c0ef89a6803700440ca801f003610843b489a6803700440ca806d003610b42594063937e018c485407185820bac177832f055e0ab43cd401b934a006a030c46500e1000600f80610002199428786350bfe019e47089948003007c33280610c6a143c000801f05e2004403383850096229a033c0110bfe1bd436b81e508d2107c021848301ba1444079836b0885006e00f86648003198c00f8995003e199404180d30e9a16b42de806100f60034008850f000217942f785e102e203e40cd40018106034c3a685ad0b7a05e42d98579020a075435981bd0156019c31d848b121e139c0ba832b0036158c2c9800080cf271404180d30e9a16cc2bc81d50d6604140de80ab0b5a16f40bc850f0022139c274832b02ea006c2b18593000218140b880f907d10006195831101061d34287842b0b5616d4238806700020d1c20280f90c85019e06d80ee80c3020c00f80cd00c2034c033807b03721ee400681050e9a16cc2bc86b3037609341258667007a03e4331874d0b5a16f40dc87b902fa1cfc08884eb062604f419585550192063c32540c98b5a16f42d98551121e03242f740f98022119403880f880cf02d43db875b0e99018600f8995003e01ec0dc89a708c201c40088269019a1ee404180670842108c0308667049e0414399874880c30a0c0838773021213540308164821314fc0c2833112c9041e0dc87b905061894113824702ca1acc00e8577030a1524260829e80cf007c14189a708c201c400882f102660adc25580490212041c3f6829700ce1f9c4bb41098022063414780f50321041e333824f003e06e403d8665019a1ee431286b3042a15cc2ba85610bb207c4330846d1069033617880cd020e107c02184610806120c0998598820f007c4ca40cd803e265400f807b03721ee404182f10022107c021847d04ae120c26080cd0be61a1c32581050e9a002c15140cd822e0a0c0dc80110a1e17fc06e8625020e05f406640dd831a04bc0c840cd842a1e9a03dc01f00f600444d380478712079c023407b80ee2672027c137009e144c0eb407780220e2438c401f8022007c0fd80dc80bb068c13e401f80ba004400f8487128e071a028c0cf0af9007e00f807700fe0174066816d04ce023c0e380a50d721bdc331801101a6020c1c283790cba196c40d86350c861cd42df8050803f01740668011003e01ec0e341078c36098431e407780ba01dc066c08f00220f6c1c08065077e14a40ee81510f161c643ea823a80ef199c133808f01a6017404187d300ee033431385d90aea16b406e80a5020e112c33186250cce0424336863b0bde05f408c86728213040433381090c5221fa084c1df0d3623540e180bd03e5041e047894a81bb01740e340cd80220e14090407b8faa033203bc2670cce023c069805d0cbe198c4a180830fa60674313405d80ba01dc133801100f61f4c08480110cce023c10c86250bfe198c06e8235003d037604a85df0aa220e431a407b87b60e0436f840d0d4614a203bc199011e004409882190c4a01ec0848077090e01fc11387e102c2198c33080830c6a05042f4407f807a05b404780eb11de062203bc52904ce00f403d801102620864312805d04220ecc33087850272042404785ff0c6a05b432d8663048a01dc1cb89cd0ac216143f74077823a16b403b839b047a273202ec0110a560174296407b8022007c37283e50e4901de17982f7010601e403d807703de13340834051868a0e5200bc01706050006005810503aa020c378811300a601442b385650da61a54226874d00fe11b406e800084471dfc2df83ba829700fc13b40cd819a1bfc0a5878480b709b402d86fa829326fc1b84047808e05243448194833b176c3af803589ce00d432e406780220d84033407180e200420cbc34507c21cd20aec65d0bba169433185e90c6a1c2c32141378eee185a099c011087e10f407a82bd13e10426076801081d707d401181970a85020e04180cb802203061c2808b88b2190a041c44f0a3101c61c2807080ff0574084407180220b04033837302d61e6a033c0110a06065407a8440803f0044294852b07c6))) (q (q (ReplayFast.packedGroup 6 0x8940df84c10d8a00b405982710cce14dc2eb857b00660ad445082f1062a00e401f87b5073100e61c08416806712844ca4021831a1efc002862107e604a43d289e9017a00840168033024e07dc4464033880e120448f88b8805b1a7443b402188f6101c45c8319062e0dd200bc00500520d4c0038621004209fc00b8169080e22e418086aa80430d4c12d86af060e0f3c49383b1043e049c362820d0a0a060a00bc3530c42001c0148005042e21dc00b8731075e0c2400d8021070221c2010c00703e9005e1a982370cca249c2cb809f125d001600b81df000a007613389a6802f00b4002819306a6142400b851b04ce10b44d34017800a099c4ca4005800a09b40168193004200cc00b8541026a1e1411b833b003a08a40728022802f00cc010800504da014401e8193002e016c053805711aa1ba405b8039041d016e136819310a21bec04d80b7039600e60b3810c8067008400280c904da014401e802d0326024c00b80330072015c37d80f10136000a02bc0a7048500e6002826d0326235401c86e8806718b4213812f0d9d0086002826d00a2064c04680210066017431682e5025e1a7404c89810dd200ee1eb80ea806700b4002819300421efc046826d00a200f40ca819100361c443a8816f01ee0dd41c28033118a04343a2805a80430014136803d005a064c01d819100ae065401088a511160aac4b44021841e215438f87870041015e002802d032606440ca808d04da014401e86e9038a078c0b78375055604d42a080e1081500ee00280c904da064c01d81cb021603a4258809901e2000a01dc005019209b40c9803911ce078c02b84dd017e256201cc0e7007203a200dc195071200ea002c02d0036199406382370009031e00d8665043200b2002c0050059011622984570591006e02281e1005a0a543cf880500360a2c06386490202199c01a8762818f00b40c98043083e06440978110808b148c0228994812315ec1db80010731017e143837f0bd10116291802d0326017c021841f035a064402280f50805017e00d802d00be012c036c6670cb619741f683b70fc2189c2ee85a500da0684340406d8cce196c32e83ed0c4e176c3af863501a2198a02fc01b0cba199c32d83ed076e00b423081a70036064c4d281df0e0a17f41bc81950fca018c44581b1044a22e425682c306ea0c7c16585350a72130412284fb00da057c38f4045805a064c02180dd03220444048401b81f217fc00d802d931e148c027865d0c9a031c0fe808f0a46013c0698045014a013432d83b5005a199c3e985350dc2036c02f80cb038d036e2ee85a5076a036a063c0c70e510236118802c80b30dbc1328374800b00b41338193008a01643c283e5012608a40c8852b0852051410681ab000901661338523009e00b43e9808f0cce011431381190fc2034c0c980a50a520234243878b022e01640fe402d811e00b208bc385022e0dda02cc5db0ebe016408f4119889e14641c2845c822f239446c84290321024e1f28092817718b417280bb0132000a00ec0bb0039043e0ca8289021d00e601c820e8223120c23f81a3066e137a087c19506de0dc415f868c820f06540a44103844e01fa07dc00d00e103e6287804e81ef05bc1b8837306460f9c04d86b681d704bc31687450455038e17888a081b70df414340cf844e05340b240cb821e17a2064c0c90269014646e81e1026a0a2c376833b11ed013e332804f00a205da022c0450442036a028c08f0f260e3c28e81e9039a151c01e808f047e031c065404f8cca023c1c585190a3a119402886cd03d2151c331808f007a013c33340518cca01441c587610a3211940e3405187161464232803d0cce038c37a8051048a149c3128253026d0146047838b007a146428e81cd01c608cc227866700a21a0430d80cf0e550146047838b007a14740e680e30466034c333805107421862028c0e307161464232851d039a03ac028861681d70e2c37a8777071614740e6805081c700f41c5851d039a023c0f580a50206032e167812a8183070c0b140ab81561d5a051c503031600a439b81b3014603fc0a98241116a13640a182b10905017613684b8804300842a2401d803a09c438f4035802200c44d2803511c20a5201ac9a500621bd436b8385089e00fc33086630916034c000846f0b6a16ec01a403f80620fac3ab87d301820d4c14a803f0296107c02e813f0a12255c4d240c187d600c43ab804d0fa500e604c80b6806f01341a9819e80630fac01b80390182198438a87d3006218940268519070a03e2018c0c10cc200e41f587150cce00dc31a81ed01ee184c01884c101f6221a018c03907d6030433087150c2618d410a87d3006e01342ca851b0a3205cc1c484f903d600c414a40c1806e0fac01c80c10fa6041c312851901c6184c31a853f098204143ba85770a92032c22540c181c6184c01b86350052199c1278519117a17642d6804d01821caa071c03701ed00e631a80390c4a085401b89a50966184c3ed8662810300041e54039810200dc31a83eb01d601341a98519007219842b7862113d60d9c0718294807303ac0148667009a14641c2864306a6198c32e80390c2603de25989a48073146440d84c5049e14dc01c85dc81d70fac3e981a50a8614fc09a82710c2603ac26c86610cba196c33183b702221464008804b1036) (ReplayFast.packedGroup 6 0x33a00ac00508d6041400186250052196c01e81b905061f7c3ea86650bd2190c168865d011607540058015002e139426789510a821c2412283290f9a15dc2b58549022a044c09d80d702b2112a00bc65d0cc61fec048859e800b00f40dc8003000a199404780d302da01fc12286b90bc61f541aa82a0800b00f432e80290cb60edc001862503721984321808b0a1e17fc01785e901de0dfc0098004802b0314029825100f206f42ba80ac8027130c03d40058c6a148c03386628007001430980030026005c00f8019004619942868035002a1394013864d0b061f54082808b039e190c2f4837f00161d8c333886511ba1304205844b015216c42d9854f0ada15e41a081150226055416a4027803e197200ac01f0046199401a8019000a000c06980150cce082c31340238032007c0028003011e099c3b6852701a6199c3e982450459007e07c8017802e00642ff804f0a1a05c43264017802e00642ff801b811e019a00cc0130c69005e009863505ae17fc0f280170a3e001433280350006005422780d30cce1e543134017802a01a40018665006a199c06980050c26192415c40158006097c1f84013802a1934009842b0a1a005c332401580260a0c0018005002a023c3328019006a197407e86670a1e00a432d85830bfe0b440488643005e167c02f401980260a0c0018005007a03f433340158006004c21580150f6e005e05281c6802b000c06986630026001422886128027197c00a80130cce00442c184610fda0de41c4808f0cca0a0c01e80310ee600a4002861305a20a1c2d085ad02121304045874c802b00440098667007a00a432d8003000a034c00a8665006a197433180910b56035200ac2190cbd004e0018013000a184c1278665011e26b42ec85ad0cc6034c06a4013934a004c4c2800304e6011c07d864305060014309824f002a17642d680030a6611643998005053d00562868533000a000c3c885370502170439782690069004e0028613049e14cc00186610e660202004c04902d60ada003c985009d000e008823700060054003819505ca0d4c316809900ea02ec32d80090cca005c009875700360064450401b90be24ba00cc667007e1304178839d0af61faa00bc0030cca00fc00383530cb600540ca82e50c5a01d405d8009098222e42a186670a6a175c2bd803301c60e72001c015000e065417283530c5a026400180af005602ec304401385ca18b404c803a800f001c04f82371329001e00b80150f7e1094102801309060aa400388a31041001e00b87bf040a1094009848305520bfc3108007031a006c02c823707cd004e00b87bf040a063400a801311461a4c42f899c80271efc0c6801700260dd41b7809704c9004e15d82bd00261a4c00c40138012005c009807d125608dc25f4017802a002400f8016800f001c34c401f8f7e06342ff82370525006e3df818d00ca269a00cc5f70f7d005e35284790b15002600b8009040a1a9428280150972001c0968127032a001400d847d0d1e0bfc182801900461ecc1c0838900aa15041fe80c3014202741ba401b846e010c4ca4009802a12e400b8007025a049c0ca87bf03221c4423d80090412009c00f810706de0dc408788c5063a1e5c169801b0e8a237414c802d12fe0ff200dc0150972064401387bf0036005c093801f021e0b4c0ca83710f2e1954388836f118a0c74004847b000e04b403285410fbe0ff406c802d867a030c011401f802a12e43df80270036002400b8005032211ec1bc8381070a00b404785410fbe199c00f815d02fd00b600a84b9032a1c444ca4027802a12e40ca8711002e049c3c289948013005c00a84b9032211ec0ca87bf000e04b40938009004e021c00c802300720f64191831f06e60e140164039802a12e40c881950f7e009c00b8127001200640968087004611ec00380f306ea0e041c2831d005b0b4c19e854107f9001e0968127000e15bc4938023066a0f044dc82050589005e00a84b9002e00b428286790d4900b63df89b7041d005e00a84b9002e00b43df8027041d00b60168017002a12e40ca8505031a1a9424282a906de0e2446c8823010900b600b8015114600e400c802d02a21a4c3c78206805b12e40ab847f11721a9c10f8505084a009c13d4017805a005c01cc3270632120200bc015005a228c00b402d802a12e40ca837106ea0e140ec8040802f005425c81950032005c2c589150f3205ec1ba837307020f9a00bc01500320b34282841f0ab2267200ac237002e080c00a819504021efc01381910e22001405c8039005a015c00489b700a2085c01e83e705f6247c240405781e60dd41c2804080a300e40028017040608043df8015032a26dc0138009017200b40c8871103f20144240891f0032053c0da899c80a30c2c342831906e900e600b8201002a065438887df1329005600b82010f7e080c310842706a6072400a81b700ae1f7c01c822f00a100e6310805704be0d4c33380170392080412d809b00d6196c21387bf040601d436382a505e20cb401c87d3073a15ec2eb848880af005c101862106a608043df8427039200540db80b9000a00b418d82a5042e1c5411b805180861dea015c12f0cea0ad2010c3b7050d005e11b89a7031a1efc00b821b03fe0f5401587a4802f005c32d80a50cca091400280210a06065406e83d51172)) (q (ReplayFast.packedGroup 5 0x269c3ef808f0cb600341f686270bb61d7c2eb857b0dba113c06980090002198c1cc86f90e69003600f865c801300443218385000e1bd402581c6800f18d400385ff0012143c33282670cb6198c0018625001a199c01683ed0fe900360048003001a198c037800d0c26000c31280090cc6004400a87f904221f6c31a400d80221f8400680070bfe18d401580710719002608d858300120e24003802d004e18d2004c08f0cca001c3f6892e800f00240f3800f011e0e4433280071309003e004800f03ce00ca007c011000f0024003800f00e5002601780170c2600240028010802f008c014840913290026017808b002e008c33280290cce001c0108003006a06042ec85ad0bbe15441e2873909960064026844b0a16040432f86d511aa070c004802511160fec486821d123203fc18683ac8053001c01180290006199400b802f002200840ef818b00da12cc0e08088805300a432d86630046199401683b7005e18d432181470bd1008e00b8031002a00c4133865b005a199c1f68022806300c40c581df005e023c2598469085a06a42844031805e001c1c986f6805f01840178011070a1bda017c0110b060004309801701a600c4017874d08ae02d2018c017000618942d585b30b6a15e4379862b0d6a1afa017c523011e034c022874c802f004400b83850dee005c0fd80030b0602c2010c007006a008a00bc1fb00ee000c0108037002e077c2048751006200bc06f80a2806f1994014865b006e1bdc01cc0050c2500de01683b70c6a190c40d81470cc500863338665000e00d40018077005a008c01c80370dee025432d8379004100e63328007006a199c001862500ee00b401180370cb600641d5863480331994016865b0cce000c3128007006a00e401083790a3e11842858018804317742d280208047199c0018629004500e63338003000e07340ef80350047008c3a3878c80671e744a5403183161ea403187e4805f1b5413a80c0805b001c32e402b800e1974013c0030c4a17fc32185e90116084c0138663134e05f40a385a7076616242768528804f023c14940198c7219c42f683c7135d001e003804f003209a414a4023800621fa00cc019003f26940274019800618940278635042a00f433382490032011c33185e902fa076c14284c71259006614a804e802b000c0814005807a06e4002801500321f5401a85e90cca0754047816d048a04aa00cc015000a00f40dc80030c4a18d401a824703a21994047812a802b00141f5803d000618943ab87150cc618d401a87db00321992002c1b9000618940028015002e18d433187db00de006610887f8802f00f40018715099e) (ReplayFast.packedGroup 3 0x1a001c000801102e2002416c801708d200643328035001a002416c801708d200640038001002205c40028665001e002c22c80030c4a198c32e84c7068a0dfc00a4005801a002416c801708d200643328459000e000400881710cce049437a800506f2184c01a86630cba0b4405580130cc1006600880ed0001005e00386d70001005629a80cd0bb2176c2ee858d0ebe16941a0817902b5003e008800905b2000414e85e8801b001c00d8001803a06bc326800905b2001c0008667134e1f7c04180388003269c00086130cb600341f6800905b2023c1634001800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1833887 : (runProg 6 (evenMask 217) (s1833887,get4 s1833887 0) p1833887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h60 h64 h84 h107 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1833887 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1466,(R Z2431 u107 107),Z4055⟩,⟨Z612,Z1586,(R Z2750 u125 125),Z4158⟩,⟨Z898,Z1886,(R Z2911 u128 128),Z898⟩,⟨Z1198,(R u124 Z2261 124),Z3603,Z1198⟩⟩,⟨⟨(R u71 Z313 71),Z1511,(R u121 Z2522 121),Z4077⟩,⟨(R u70 Z674 70),(R Z1638 u128 128),Z2785,(R u70 Z674 70)⟩,⟨Z1034,(R u70 Z1947 70),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1034⟩,⟨Z1298,Z2304,Z3760,Z1298⟩⟩,⟨⟨Z457,Z1531,(R Z2591 u122 122),Z4101⟩,⟨(R u71 Z732 71),Z1733,Z2806,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),Z2016,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z1089 70)⟩,⟨Z1354,Z2342,Z3830,Z1354⟩⟩,⟨⟨Z553,Z1566,(R u124 Z2684 124),(R (R Z4127 u43 43) u107 107)⟩,⟨(R u65 Z824 65),Z1836,(R Z2855 u115 115),(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2145,Z3479,(R u71 Z1142 71)⟩,⟨(R u124 Z1408 124),Z2371,Z4016,(R u124 Z1408 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1477 u125 125),(R Z2458 u64 64),Z4061⟩,⟨Z619,(R Z1612 u64 64),Z2754,Z4164⟩,⟨(R u51 Z916 51),Z1895,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u51 Z916 51)⟩,⟨(R (R Z1214 u72 72) u84 84),(R u124 Z2265 124),Z3617,(R (R Z1214 u72 72) u84 84)⟩⟩,⟨⟨(R u65 Z402 65),Z1516,(R Z2537 u115 115),Z4085⟩,⟨Z686,(R u65 Z1673 65),Z2790,Z686⟩,⟨Z1041,Z1958,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1041⟩,⟨Z1307,(R Z2323 u125 125),Z3784,Z1307⟩⟩,⟨⟨Z466,Z1538,(R (R u51 (R Z2615 u49 49) 51) u59 59),Z4109⟩,⟨Z751,(R Z1743 u66 66),Z2815,Z751⟩,⟨(R u70 Z1097 70),Z2042,Z3319,(R u70 Z1097 70)⟩,⟨(R Z1373 u123 123),Z2357,Z3866,(R Z1373 u123 123)⟩⟩,⟨⟨Z567,Z1571,(R (R Z2696 u84 84) u115 115),Z4132⟩,⟨(R u65 Z832 65),Z1847,(R Z2881 u64 64),(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),Z2156,Z3510,(R u71 Z1150 71)⟩,⟨(R u124 Z1420 124),Z2381,(R (R Z4022 u43 43) u107 107),(R u124 Z1420 124)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1481,Z2463,Z4065⟩,⟨(R Z628 u69 69),Z1618,Z2758,(R Z628 u69 69)⟩,⟨(R u20 Z973 20),(R u6 Z1909 6),(R u58 (R u57 Z2954 57) 58),(R u20 Z973 20)⟩,⟨(R u121 Z1252 121),(R u124 Z2269 124),Z3658,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z409 65),Z1520,Z2571,Z4090⟩,⟨(R u71 Z717 71),(R u65 Z1684 65),Z2794,(R u71 Z717 71)⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),(R (R Z3210 u122 122) u128 128),(R Z1051 u69 69)⟩,⟨(R Z1318 u122 122),(R Z2328 u125 125),Z3791,(R Z1318 u122 122)⟩⟩,⟨⟨Z477,Z1546,(R u51 Z2648 51),Z4115⟩,⟨Z784,(R u51 Z1752 51),Z2835,Z784⟩,⟨(R u70 Z1103 70),(R Z2061 u72 72),Z3339,(R u70 Z1103 70)⟩,⟨(R u20 Z1380 20),Z2361,Z3876,(R u20 Z1380 20)⟩⟩,⟨⟨Z578,Z1576,(R (R Z2722 u49 49) u61 61),Z4140⟩,⟨Z876,Z1852,Z2889,Z876⟩,⟨(R u71 Z1156 71),(R Z2166 u122 122),Z3572,(R u71 Z1156 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2411,Z4028,(R (R Z1450 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1507,(R Z2484 u128 128),Z4072⟩,⟨(R u70 Z667 70),Z1625,Z2781,(R u70 Z667 70)⟩,⟨Z1013,(R u70 Z1940 70),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1013⟩,⟨(R u121 Z1260 121),(R (R Z2297 u41 41) u61 61),Z3739,(R u121 Z1260 121)⟩⟩,⟨⟨Z421,Z1526,Z2583,Z4095⟩,⟨(R u71 Z726 71),Z1721,Z2801,(R u71 Z726 71)⟩,⟨Z1057,(R u71 Z2003 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z1057⟩,⟨Z1322,Z2333,Z3826,Z1322⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1561,(R u51 (R u20 Z2657 20) 51),Z4122⟩,⟨(R Z791 u72 72),Z1799,Z2846,(R Z791 u72 72)⟩,⟨(R u7 Z1120 7),(R u121 Z2107 121),Z3382,(R u7 Z1120 7)⟩,⟨(R u20 Z1389 20),Z2366,Z3883,(R u20 Z1389 20)⟩⟩,⟨⟨Z596,Z1582,Z2739,Z4148⟩,⟨(R (R Z892 u66 66) u84 84),Z1880,(R Z2907 u128 128),(R (R Z892 u66 66) u84 84)⟩,⟨(R u20 Z1176 20),Z2223,Z3579,(R u20 Z1176 20)⟩,⟨Z1457,Z2422,Z4050,Z1457⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1468,(R Z2433 u107 107),Z4056⟩,⟨Z613,Z1587,(R Z2751 u125 125),Z4160⟩,⟨(R u51 (R u20 Z902 20) 51),Z1889,(R u121 Z2942 121),(R u51 (R u20 Z902 20) 51)⟩,⟨Z1204,Z2262,Z3614,Z1204⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1512,(R u121 Z2523 121),Z4078⟩,⟨(R u70 Z676 70),(R Z1639 u128 128),Z2786,(R u70 Z676 70)⟩,⟨Z1035,(R u70 Z1949 70),Z3158,Z1035⟩,⟨Z1301,Z2306,Z3761,Z1301⟩⟩,⟨⟨Z459,Z1533,(R Z2592 u122 122),(R (R Z4103 u43 43) u107 107)⟩,⟨Z735,Z1736,(R u51 Z2807 51),Z735⟩,⟨(R u70 Z1091 70),Z2022,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z1091 70)⟩,⟨(R Z1370 u123 123),Z2343,Z3831,(R Z1370 u123 123)⟩⟩,⟨⟨Z557,Z1567,Z2685,(R (R Z4128 u43 43) u107 107)⟩,⟨(R u65 Z826 65),Z1837,(R Z2857 u115 115),(R u65 Z826 65)⟩,⟨(R u71 Z1144 71),Z2147,Z3488,(R u71 Z1144 71)⟩,⟨(R u124 Z1411 124),Z2372,Z4017,(R u124 Z1411 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z1478 u125 125),(R Z2460 u64 64),Z4062⟩,⟨Z622,(R Z1613 u64 64),Z2755,Z4167⟩,⟨Z935,(R Z1900 u69 69),(R u58 (R u57 Z2951 57) 58),Z935⟩,⟨(R u121 Z1246 121),(R u124 Z2266 124),Z3619,(R u121 Z1246 121)⟩⟩,⟨⟨(R u65 Z403 65),Z1517,Z2541,Z4086⟩,⟨(R u7 Z703 7),(R u65 Z1676 65),Z2791,(R u7 Z703 7)⟩,⟨Z1043,(R u7 Z1962 7),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1043⟩,⟨Z1309,(R Z2325 u125 125),Z3786,Z1309⟩⟩,⟨⟨(R Z468 u66 66),Z1539,(R (R u51 (R Z2616 u49 49) 51) u59 59),Z4111⟩,⟨Z755,(R Z1744 u66 66),(R u51 Z2817 51),Z755⟩,⟨(R u70 Z1099 70),Z2048,Z3320,(R u70 Z1099 70)⟩,⟨(R Z1374 u123 123),Z2358,Z3868,(R Z1374 u123 123)⟩⟩,⟨⟨Z574,Z1572,Z2700,Z4133⟩,⟨(R u65 Z837 65),Z1849,(R Z2884 u64 64),(R u65 Z837 65)⟩,⟨(R u71 Z1152 71),Z2158,Z3512,(R u71 Z1152 71)⟩,⟨(R Z1422 u84 84),Z2382,Z4024,(R Z1422 u84 84)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1482,Z2472,(R (R Z4067 u43 43) u107 107)⟩,⟨(R Z631 u69 69),Z1619,Z2764,(R Z631 u69 69)⟩,⟨(R u20 Z975 20),(R u6 Z1915 6),(R u58 (R u57 Z2955 57) 58),(R u20 Z975 20)⟩,⟨(R u121 Z1255 121),(R Z2271 u107 107),Z3689,(R u121 Z1255 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1522,Z2573,Z4091⟩,⟨(R u71 Z720 71),(R u65 Z1685 65),Z2796,(R u71 Z720 71)⟩,⟨(R Z1053 u69 69),(R u71 Z1994 71),Z3211,(R Z1053 u69 69)⟩,⟨(R Z1319 u122 122),Z2329,Z3792,(R Z1319 u122 122)⟩⟩,⟨⟨Z480,Z1547,(R u51 (R u20 Z2651 20) 51),Z4116⟩,⟨(R Z786 u72 72),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2836,(R Z786 u72 72)⟩,⟨Z1105,(R u121 Z2096 121),Z3372,Z1105⟩,⟨Z1381,Z2362,Z3880,Z1381⟩⟩,⟨⟨Z579,Z1578,Z2730,Z4142⟩,⟨Z878,Z1860,Z2891,Z878⟩,⟨Z1163,(R Z2167 u122 122),Z3574,Z1163⟩,⟨(R (R Z1451 u25 25) u61 61),Z2412,Z4030,(R (R Z1451 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1508,(R Z2486 u128 128),Z4073⟩,⟨(R u70 Z668 70),(R Z1635 u128 128),Z2782,(R u70 Z668 70)⟩,⟨Z1019,(R u70 Z1941 70),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1019⟩,⟨(R u121 Z1261 121),(R (R Z2299 u41 41) u61 61),Z3756,(R u121 Z1261 121)⟩⟩,⟨⟨Z451,Z1528,Z2586,Z4097⟩,⟨(R u71 Z727 71),Z1724,Z2802,(R u71 Z727 71)⟩,⟨(R u6 Z1069 6),(R u71 Z2004 71),(R (R Z3237 u59 59) u61 61),(R u6 Z1069 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2335,Z3827,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1562,(R u20 Z2660 20),(R (R Z4123 u43 43) u107 107)⟩,⟨(R u1 Z798 1),Z1824,Z2847,(R u1 Z798 1)⟩,⟨(R u7 Z1129 7),(R u121 Z2109 121),Z3384,(R u7 Z1129 7)⟩,⟨(R u20 Z1392 20),Z2367,Z3884,(R u20 Z1392 20)⟩⟩,⟨⟨Z599,Z1583,Z2745,Z4149⟩,⟨(R (R Z894 u66 66) u84 84),Z1881,Z2908,(R (R Z894 u66 66) u84 84)⟩,⟨Z1178,Z2234,Z3591,Z1178⟩,⟨Z1460,Z2424,Z4051,Z1460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1471,Z2435,Z4058⟩,⟨Z616,(R Z1609 u64 64),(R Z2752 u125 125),Z4161⟩,⟨(R u51 (R u20 Z907 20) 51),Z1890,(R u121 Z2943 121),(R u51 (R u20 Z907 20) 51)⟩,⟨(R (R Z1210 u72 72) u84 84),(R u124 Z2263 124),Z3615,(R (R Z1210 u72 72) u84 84)⟩⟩,⟨⟨(R u65 Z396 65),Z1513,(R u121 Z2531 121),(R (R Z4080 u43 43) u107 107)⟩,⟨(R u70 Z677 70),Z1640,Z2787,(R u70 Z677 70)⟩,⟨Z1037,(R u70 Z1950 70),(R (R Z3182 u61 61) u64 64),Z1037⟩,⟨Z1303,Z2311,Z3762,Z1303⟩⟩,⟨⟨Z460,Z1534,(R Z2593 u122 122),Z4106⟩,⟨Z746,(R Z1741 u66 66),Z2808,Z746⟩,⟨(R u70 Z1093 70),Z2028,(R (R Z3263 u123 123) u125 125),(R u70 Z1093 70)⟩,⟨(R Z1371 u123 123),Z2345,Z3832,(R Z1371 u123 123)⟩⟩,⟨⟨Z565,Z1569,(R u124 Z2687 124),(R (R Z4130 u43 43) u107 107)⟩,⟨(R u65 Z828 65),Z1839,Z2859,(R u65 Z828 65)⟩,⟨(R u71 Z1146 71),Z2150,Z3508,(R u71 Z1146 71)⟩,⟨(R u124 Z1414 124),Z2374,Z4019,(R u124 Z1414 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z1479 u125 125),(R Z2461 u64 64),Z4063⟩,⟨Z625,Z1614,Z2756,Z625⟩,⟨(R (R (R Z947 u67 67) u84 84) u115 115),(R Z1901 u69 69),(R u58 (R u57 Z2952 57) 58),(R (R (R Z947 u67 67) u84 84) u115 115)⟩,⟨(R u121 Z1249 121),Z2267,Z3620,(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1518,Z2568,Z4088⟩,⟨Z709,(R u65 Z1681 65),Z2792,Z709⟩,⟨Z1045,(R u71 Z1988 71),(R (R (R Z3207 u122 122) u125 125) u128 128),Z1045⟩,⟨Z1312,(R Z2326 u125 125),Z3787,Z1312⟩⟩,⟨⟨(R Z469 u66 66),Z1540,(R (R u51 (R Z2618 u49 49) 51) u59 59),(R (R Z4113 u43 43) u107 107)⟩,⟨Z758,(R Z1745 u66 66),(R u51 Z2819 51),Z758⟩,⟨(R u70 Z1100 70),(R Z2059 u72 72),Z3335,(R u70 Z1100 70)⟩,⟨Z1375,Z2359,Z3874,Z1375⟩⟩,⟨⟨Z575,Z1573,Z2716,Z4135⟩,⟨Z840,Z1850,(R Z2885 u64 64),Z840⟩,⟨(R u71 Z1153 71),Z2161,Z3515,(R u71 Z1153 71)⟩,⟨Z1428,Z2385,Z4025,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1485,(R Z2482 u128 128),Z4069⟩,⟨(R u70 Z661 70),Z1621,Z2768,(R u70 Z661 70)⟩,⟨(R u20 Z976 20),(R u70 Z1935 70),(R u58 (R u57 Z2956 57) 58),(R u20 Z976 20)⟩,⟨(R u121 Z1257 121),Z2278,Z3735,(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z412 65),Z1523,Z2579,(R (R Z4092 u43 43) u107 107)⟩,⟨(R u71 Z721 71),Z1687,Z2797,(R u71 Z721 71)⟩,⟨(R Z1054 u69 69),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z1054 u69 69)⟩,⟨(R Z1320 u122 122),Z2330,Z3803,(R Z1320 u122 122)⟩⟩,⟨⟨Z503,Z1549,(R u51 Z2653 51),Z4118⟩,⟨(R Z787 u72 72),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2840,(R Z787 u72 72)⟩,⟨(R u7 Z1116 7),(R u121 Z2098 121),Z3373,(R u7 Z1116 7)⟩,⟨(R u20 Z1383 20),Z2363,Z3881,(R u20 Z1383 20)⟩⟩,⟨⟨Z580,Z1579,Z2736,Z4143⟩,⟨Z880,Z1866,Z2892,Z880⟩,⟨(R u20 Z1170 20),(R Z2168 u122 122),Z3575,(R u20 Z1170 20)⟩,⟨Z1455,Z2416,Z4048,Z1455⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1509,(R Z2487 u128 128),Z4075⟩,⟨(R u70 Z670 70),(R Z1636 u128 128),Z2783,(R u70 Z670 70)⟩,⟨Z1022,(R u70 Z1944 70),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1022⟩,⟨Z1263,(R (R Z2302 u41 41) u61 61),Z3758,Z1263⟩⟩,⟨⟨Z453,Z1529,(R Z2588 u122 122),Z4098⟩,⟨(R u71 Z729 71),Z1727,Z2803,(R u71 Z729 71)⟩,⟨(R u6 Z1076 6),Z2005,Z3257,(R u6 Z1076 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2340,Z3828,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1563,(R u20 Z2663 20),(R (R Z4124 u43 43) u107 107)⟩,⟨(R (R Z814 u25 25) u49 49),Z1825,(R Z2853 u115 115),(R (R Z814 u25 25) u49 49)⟩,⟨(R u7 Z1130 7),(R Z2112 u107 107),Z3437,(R u7 Z1130 7)⟩,⟨Z1402,Z2368,Z3885,Z1402⟩⟩,⟨⟨Z609,Z1584,(R Z2747 u125 125),Z4151⟩,⟨(R (R Z895 u66 66) u84 84),Z1883,(R Z2909 u128 128),(R (R Z895 u66 66) u84 84)⟩,⟨(R u20 Z1181 20),Z2236,Z3593,(R u20 Z1181 20)⟩,⟨Z1462,(R Z2429 u107 107),Z4052,Z1462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1476 u125 125),(R Z2456 u64 64),Z4059⟩,⟨Z618,(R Z1610 u64 64),Z2753,Z4163⟩,⟨(R u51 Z911 51),Z1892,(R u121 Z2944 121),(R u51 Z911 51)⟩,⟨(R (R Z1212 u72 72) u84 84),Z2264,Z3616,(R (R Z1212 u72 72) u84 84)⟩⟩,⟨⟨(R u65 Z399 65),Z1514,(R u121 Z2532 121),Z4083⟩,⟨(R u70 Z679 70),(R u65 Z1670 65),Z2788,(R u70 Z679 70)⟩,⟨Z1039,(R u70 Z1951 70),Z3204,Z1039⟩,⟨Z1306,Z2317,Z3763,Z1306⟩⟩,⟨⟨Z463,Z1535,(R u51 Z2613 51),Z4108⟩,⟨Z749,(R Z1742 u66 66),(R u51 Z2811 51),Z749⟩,⟨(R u70 Z1095 70),(R Z2033 u8 8),Z3317,(R u70 Z1095 70)⟩,⟨(R Z1372 u123 123),Z2356,Z3861,(R Z1372 u123 123)⟩⟩,⟨⟨Z566,Z1570,(R u124 Z2690 124),(R (R Z4131 u43 43) u107 107)⟩,⟨(R u65 Z830 65),Z1841,(R Z2880 u64 64),(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),Z2154,Z3509,(R u71 Z1148 71)⟩,⟨(R u124 Z1417 124),Z2379,Z4020,(R u124 Z1417 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R Z1480 u125 125),Z2462,Z4064⟩,⟨(R Z627 u69 69),Z1616,Z2757,(R Z627 u69 69)⟩,⟨(R (R (R Z949 u67 67) u84 84) u115 115),Z1905,(R u58 (R u57 Z2953 57) 58),(R (R (R Z949 u67 67) u84 84) u115 115)⟩,⟨(R u121 Z1251 121),(R u124 Z2268 124),Z3654,(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1519,Z2570,Z4089⟩,⟨(R u71 Z714 71),(R u65 Z1682 65),Z2793,(R u71 Z714 71)⟩,⟨Z1048,(R u71 Z1991 71),(R (R Z3209 u122 122) u125 125),Z1048⟩,⟨(R Z1317 u122 122),(R Z2327 u125 125),Z3789,(R Z1317 u122 122)⟩⟩,⟨⟨(R Z471 u66 66),Z1541,Z2647,Z4114⟩,⟨Z772,(R u51 Z1749 51),Z2834,Z772⟩,⟨(R u70 Z1102 70),(R Z2060 u72 72),Z3337,(R u70 Z1102 70)⟩,⟨(R u20 Z1377 20),Z2360,Z3875,(R u20 Z1377 20)⟩⟩,⟨⟨Z577,Z1575,(R (R Z2721 u49 49) u61 61),Z4138⟩,⟨(R Z870 u2 2),Z1851,Z2886,(R Z870 u2 2)⟩,⟨(R u71 Z1155 71),(R Z2164 u122 122),Z3545,(R u71 Z1155 71)⟩,⟨Z1430,Z2410,Z4027,Z1430⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1497,Z2483,Z4070⟩,⟨(R u70 Z664 70),Z1624,Z2780,(R u70 Z664 70)⟩,⟨Z1004,(R u70 Z1938 70),(R u124 Z3098 124),Z1004⟩,⟨(R u121 Z1258 121),Z2291,Z3737,(R u121 Z1258 121)⟩⟩,⟨⟨Z417,Z1525,Z2580,Z4094⟩,⟨(R u71 Z723 71),Z1693,Z2800,(R u71 Z723 71)⟩,⟨(R Z1056 u69 69),(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1056 u69 69)⟩,⟨(R Z1321 u122 122),Z2332,Z3806,(R Z1321 u122 122)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1550,(R u51 (R u20 Z2654 20) 51),Z4121⟩,⟨(R Z789 u72 72),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2841,(R Z789 u72 72)⟩,⟨(R u7 Z1118 7),(R u121 Z2100 121),Z3378,(R u7 Z1118 7)⟩,⟨(R u20 Z1386 20),Z2365,Z3882,(R u20 Z1386 20)⟩⟩,⟨⟨Z590,Z1581,Z2738,Z4145⟩,⟨Z889,Z1869,(R Z2906 u128 128),Z889⟩,⟨Z1172,(R Z2169 u122 122),Z3577,Z1172⟩,⟨Z1456,Z2418,Z4049,Z1456⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1510,(R u121 Z2519 121),Z4076⟩,⟨(R u70 Z673 70),(R Z1637 u128 128),Z2784,(R u70 Z673 70)⟩,⟨Z1032,(R u70 Z1946 70),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1032⟩,⟨Z1297,Z2303,Z3759,Z1297⟩⟩,⟨⟨Z454,Z1530,(R Z2589 u122 122),Z4100⟩,⟨(R u71 Z730 71),Z1730,Z2805,(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),Z2011,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z1086 70)⟩,⟨Z1349,Z2341,Z3829,Z1349⟩⟩,⟨⟨Z527,Z1564,(R u20 Z2666 20),(R (R Z4125 u43 43) u107 107)⟩,⟨(R u65 Z821 65),Z1828,(R Z2854 u115 115),(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),Z2117,Z3463,(R u71 Z1139 71)⟩,⟨(R u124 Z1405 124),Z2369,Z3886,(R u124 Z1405 124)⟩⟩,⟨⟨Z610,Z1585,(R Z2748 u125 125),Z4152⟩,⟨(R (R Z897 u66 66) u84 84),Z1884,(R Z2910 u128 128),(R (R Z897 u66 66) u84 84)⟩,⟨(R Z1187 u8 8),Z2241,Z3595,(R Z1187 u8 8)⟩,⟨Z1465,(R Z2430 u107 107),(R (R Z4053 u43 43) u107 107),Z1465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1833887 ok1833887)
