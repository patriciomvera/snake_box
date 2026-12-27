import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1085498367919390896) (lf 286739) (lf 286739)) (node (lf 30239724199971) (lf 3473791) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705567) (lf 136903761928345)) (node (node (lf 1695879) (lf 8389402689) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 16644104312) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 84628054252200188107210772) (lf 3162411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 109963377180726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 138553901154406) (lf 136901614297241) (lf 136901614297241)) (lf 6107619411) (lf 8389533805))) (node (node (node (lf 565253) (lf 16712016089) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 12885426181) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1581121) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 13422960712) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 106389051217826615441096736)) (node (node (lf 7969822190145161576584) (lf 3424567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337452068) (lf 128655343566906) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 94905178115550791936065562) (lf 1531274456747098132) (lf 1135037413930401964))) (node (node (node (lf 79791760533807327459983364) (lf 8389615725) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 16644087928) (lf 128104447402149) (lf 128104447402149)) (lf 869299194305052832) (lf 8389402717)) (node (node (lf 204821) (lf 3244303) (lf 204821) (lf 204821)) (node (lf 4228243495) (lf 16912621692) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 1013430876934635680)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 7084274890716363292816) (lf 3178861) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4094124077) (lf 122060287959190) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 14093884496544365527102) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 12886007872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 53332690034775)) (node (node (lf 100615582834835) (lf 3244315) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 10201579544) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 7046996005)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136281) (lf 123159932829786) (lf 66524279136281) (lf 66524279136281)) (lf 123709085573321) (lf 109412288167125515646877738)) (node (node (lf 2751766563) (lf 3424633) (lf 2751766563) (lf 2751766563)) (lf 864795044787617948) (lf 8120967257) (lf 7584210993)))) (node (node (node (node (lf 1597573) (lf 1007699) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1089543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 1117015867454455960)) (node (node (lf 927837191354318982) (lf 7584096321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 1106046) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 417811) (lf 126456051843126) (lf 417811) (lf 417811)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 138554169589866) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 8389500973))) (node (node (node (lf 1613957) (lf 136904768684216) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 14362386518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 122060556427418)) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 8486466157489772093574) (lf 123710025179345)) (node (node (lf 32437539397651) (lf 3178809) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387141674337337364) (lf 12483280954) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 15906480325) (lf 8121032777)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 7379382255801213173892) (lf 14020088513050138345532) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 1089662) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 105181121531399715726917660)) (node (node (lf 85772108734596) (lf 3490067) (lf 85772108734596) (lf 85772108734596)) (node (lf 11879702695) (lf 100065759117336) (lf 11879702695) (lf 11879702695)) (lf 119310502125705) (lf 811043)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552431766) (lf 131954818023496) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 1117024664621465800)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 4362575901) (lf 1777753) (lf 132507192058063))) (node (node (node (lf 918828892453732484) (lf 8523849793) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 53332690001951)) (node (node (lf 118209782161559) (lf 3211553) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 109962437656616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12175256455500821782594) (lf 1603338648525766692)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 3825541145) (lf 136354072559706) (lf 3825541145) (lf 3825541145)) (lf 132505178579145) (lf 130307900137643)) (node (node (lf 3020234789) (lf 3539321) (lf 3020234789) (lf 3020234789)) (lf 35738356244535) (lf 8120901657) (lf 132507192107217)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 1187973) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372703) (lf 52232909905947)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 11275477032) (lf 4094009387) (lf 4094009387)) (lf 113812943986883) (lf 1008928926440472734)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 7315529805) (lf 1908841)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120665752) (lf 16107159664) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 6241804357) (lf 132507057873069))) (node (node (node (lf 581639) (lf 8389615675) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 15033475168) (lf 57727112241189) (lf 57727112241189)) (lf 106115691389089) (lf 6510321755)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877828) (lf 123709890961569)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 123158187999296) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 62129453998121)) (node (node (lf 123705863954589) (lf 3506535) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 69826572574799))) (node (node (node (lf 630801) (lf 139104127525053) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 10201653272) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 30238650343447) (lf 3227927) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 3825655849) (lf 119861129461846) (lf 3825655849) (lf 3825655849)) (lf 16040845519) (lf 1117024664621220008)) (node (node (lf 2886000675) (lf 3391859) (lf 2886000675) (lf 2886000675)) (lf 95509714830349899919622172) (lf 5973401625) (lf 1080995317913796814))) (node (node (node (lf 385055) (lf 8523751521) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 15033491552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 3522851) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 126455112319016) (lf 106114751783081) (lf 106114751783081)) (lf 129206509478091) (lf 61029942616135)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 128657893703776) (lf 66524816023593) (lf 66524816023593)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 92370051022980) (lf 3391869) (lf 92370051022980) (lf 92370051022980)) (lf 35738356211743) (lf 136904298930391) (lf 132507191877809)))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 11275378728) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299327646) (lf 104576584816600607743361050)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 12483436602) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 6510338137)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094058533) (lf 117660227125306) (lf 4094058533) (lf 4094058533)) (lf 14027432139) (lf 7047274537)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 34638576050203) (lf 6241853461) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 8255266907) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 15704563818) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 6241869853)) (node (node (lf 1946329107) (lf 3293453) (lf 1946329107) (lf 1946329107)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 3244349) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 136352327729216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731143) (lf 132506789404841)) (node (node (lf 106113677893785) (lf 3441003) (lf 106113677893785) (lf 106113677893785)) (lf 4362575931) (lf 122610110881943) (lf 61030076833839))) (node (node (node (lf 1286289) (lf 8523735103) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 12214919222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 1008927827197264028)) (node (node (lf 47832446984211) (lf 3490073) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 7315677221)) (node (node (lf 6241361947) (lf 3457353) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558553) (lf 131955757547606) (lf 35737953558553) (lf 35737953558553)) (lf 62127843418185) (lf 59930564976683)) (node (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 66526426882121) (lf 1076488969238724782))) (node (node (node (lf 1433745) (lf 8389599329) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 112163609419908) (lf 69825364418639)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 138549740404776) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3539285) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 15033417824) (lf 106115288719513) (lf 106115288719513)) (lf 712787) (lf 7584194667)) (node (node (lf 30239321546787) (lf 3359103) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 136903762043033) (lf 132506789224625))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1085498367650955440) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3539327) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672815) (lf 1008925627905540248)) (node (node (lf 1433759) (lf 8121098337) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 84628054252196339615170568) (lf 3195179) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 450611) (lf 117659958689846) (lf 450611) (lf 450611)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 15436071014) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 7584194637))) (node (node (node (lf 1122437) (lf 16712016057) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 12885991488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260913) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 7969822190145161560200) (lf 3473719) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337452052) (lf 131953878499386) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 14832771277) (lf 8121098345)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124557991190806554) (lf 1531272257321074708) (lf 1135039063399170220))) (node (node (node (lf 79791760605864921497911300) (lf 8389501021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 16912449541) (lf 101716705222823) (lf 101716705222823)) (lf 869299194036617376) (lf 6510321693)) (node (node (lf 237589) (lf 3260687) (lf 237589) (lf 237589)) (node (lf 7449468967) (lf 1032209) (lf 7449468967) (lf 7449468967)) (lf 128107132035271) (lf 843875)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954168998) (lf 123158724870216) (lf 104465954168998) (lf 104465954168998)) (lf 14966989007) (lf 136905372803241)) (node (node (lf 8264866511433774596240) (lf 3309933) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4094124061) (lf 118761685827734) (lf 132507192090855))) (node (node (node (lf 1417373) (lf 8523849849) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 13422362631) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 69825498701915)) (node (node (lf 118207768879251) (lf 3277083) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 100066832859176) (lf 62126769446953) (lf 62126769446953)) (lf 58829979623499) (lf 7315431461)) (node (node (lf 6241624093) (lf 3293515) (lf 6241624093) (lf 6241624093)) (node (lf 4362543145) (lf 126458467762266) (lf 4362543145) (lf 4362543145)) (lf 132505178595529) (lf 109412288176132714901618730)) (node (node (lf 2751766563) (lf 3449251) (lf 2751766563) (lf 2751766563)) (lf 1135011022429847708) (lf 6510288921) (lf 7584194641)))) (node (node (node (node (lf 1204359) (lf 1007667) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1106053) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 1794139)) (node (node (lf 1187857) (lf 14167657960940944228416) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 10200743953) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (node (lf 864792845495894168) (lf 15704506474) (lf 864792845495894168) (lf 864792845495894168)) (lf 6241853523) (lf 110016824881924623630434348))) (node (node (node (lf 73735) (lf 8523849851) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 82814444134824463330082835) (lf 3178761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 15033171985) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 8121032745)) (node (node (lf 53330676293657) (lf 3408231) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 47834326425623) (lf 69826572574823))) (node (node (node (lf 7379454313395251101828) (lf 16980484317) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 1187847) (lf 128104447402121) (lf 128104447402121)) (lf 5033730115) (lf 123709890977997)) (node (node (lf 1237015) (lf 3522835) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 102264782405656) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465886920854) (lf 136352864600136) (lf 104465886920854) (lf 104465886920854)) (lf 16040714443) (lf 1117024664621465768)) (node (node (lf 2885984291) (lf 3457393) (lf 2885984291) (lf 2885984291)) (lf 8389140541) (lf 6510288983) (lf 132507192058031))) (node (node (node (lf 253969) (lf 8523817073) (lf 253969) (lf 253969)) (node (lf 58827026554915) (lf 14630469639) (lf 58827026554915) (lf 58827026554915)) (lf 5167980613) (lf 69825498701903)) (node (node (lf 100615985488019) (lf 3359011) (lf 100615985488019) (lf 100615985488019)) (node (lf 97318524526761) (lf 117659019165736) (lf 97318524526761) (lf 97318524526761)) (lf 12175328513094859710530) (lf 1603340847549022244)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 138553095848026) (lf 8120639529) (lf 8120639529)) (lf 132506252353741) (lf 131407411765419)) (node (node (lf 335909) (lf 3187075) (lf 335909) (lf 335909)) (lf 35738356244511) (lf 66526963769417) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 1666398938913718322) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 10200743941) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 50033349713947)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 12214255633) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 1004422578034032798)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840787) (lf 12214845494) (lf 3959840787) (lf 3959840787)) (lf 6241755205) (lf 7584161895)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 6241804309) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 8523833451) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 15435874309) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 99135164195684672269221896) (lf 123709890896033)) (node (node (lf 10404368998033204142098) (lf 3473723) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 126456722931776) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 66527500509225)) (node (node (lf 106113677910169) (lf 3539303) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 12617996333166656798742) (lf 69826572574767))) (node (node (node (lf 630789) (lf 139104060407996) (lf 630789) (lf 630789)) (node (lf 101716705222793) (lf 11274616839) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 47830836387863) (lf 3277079) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 128107132035209) (lf 7181459491)) (node (node (lf 2214830107) (lf 3342663) (lf 2214830107) (lf 2214830107)) (node (lf 3825655833) (lf 123159664394326) (lf 3825655833) (lf 3825655833)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 3422871587) (lf 3424627) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 53332287348809) (lf 1080995317913796782))) (node (node (node (lf 647199) (lf 8523751489) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 15435874311) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 918844288368394372) (lf 52232909938719)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 128654135607336) (lf 132503030849705) (lf 132503030849705)) (lf 120410282221763) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3424597) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906966672) (lf 129758144315562)) (node (node (lf 94569074278532) (lf 3416479) (lf 94569074278532) (lf 94569074278532)) (lf 69823350956087) (lf 123709622509721) (lf 132507057856721)))) (node (node (node (node (lf 73733) (lf 8121032761) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 12214902838) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 104576584825607806998102042)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 12885426193) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 6510338129)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094058517) (lf 119859250413626) (lf 4094058517) (lf 4094058517)) (lf 13758980293) (lf 62129454243913)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 5973254165) (lf 1135039063399416012))) (node (node (node (lf 1122313) (lf 8255266875) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 16107044869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 172051) (lf 3326221) (lf 172051) (lf 172051)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 99135754527527676485861384) (lf 1013431976714764448)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 138551351017536) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 136904835915977)) (node (node (lf 123705863938201) (lf 3457387) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 119311441649815) (lf 69826438324303))) (node (node (node (lf 1417361) (lf 8523604031) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 12482723847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 1135028616763637916)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262138234951729288) (lf 6644342821)) (node (node (lf 4093911069) (lf 3490121) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023607) (lf 136353804124246) (lf 66524816023607) (lf 66524816023607)) (lf 101553901350691461298487312) (lf 61030076604459)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 48934106505241) (lf 1974385))) (node (node (node (lf 1695889) (lf 8389599297) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 69825364418591)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 11275321384) (lf 132504104607917) (lf 132504104607917)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 128658296356966) (lf 136902151184567) (lf 136902151184567)) (lf 745555) (lf 8389501035)) (node (node (lf 56627600613411) (lf 3383707) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 136904298930377) (lf 1085498367919587536))))) (node (node (node (node (node (lf 1204357) (lf 1085497268139327664) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 3178881) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 1117015867454570648)) (node (node (lf 1695903) (lf 8121098305) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 84628054252200188107194376) (lf 3244331) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 483379) (lf 119858981978166) (lf 483379) (lf 483379)) (lf 1679437) (lf 130857454854342)) (node (node (lf 4228112411) (lf 3539287) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 131957099724906) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 7584194605))) (node (node (node (lf 1220741) (lf 16711884985) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 13422862408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4362592313) (lf 122060556427466)) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 1269787) (lf 3506487) (lf 1269787) (lf 1269787)) (node (lf 1387139474911428628) (lf 136351925076026) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 15906513101) (lf 7584161865)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 1531274456344330260) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 8389500989) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 16912523388) (lf 97318121824393) (lf 97318121824393)) (lf 869298094524989600) (lf 8389369933)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 1187966) (lf 7449600047) (lf 7449600047)) (lf 114912455614601) (lf 876643)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954168982) (lf 126457259802696) (lf 104465954168982) (lf 104465954168982)) (lf 16040730831) (lf 132506789159081)) (node (node (lf 8265006124671624773776) (lf 3342701) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8389107771) (lf 999917878962077846) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 8523849841) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 13422878792) (lf 1400875) (lf 1400875)) (lf 5167947843) (lf 53332690001999)) (node (node (lf 100615985504407) (lf 3326235) (lf 100615985504407) (lf 100615985504407)) (node (lf 91880723694654925561987088) (lf 102265856147496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979639883) (lf 1603340847951921220)) (node (node (lf 85837127663781805736280084) (lf 3342667) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543129) (lf 128657491050586) (lf 4362543129) (lf 4362543129)) (lf 132506252353743) (lf 131407546245323)) (node (node (lf 303139) (lf 3473785) (lf 303139) (lf 303139)) (lf 1135012671898615964) (lf 8120901705) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 1187845) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 101715094462601) (lf 3211569) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 131953610063926) (lf 3691405347) (lf 3691405347)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120780440) (lf 136355548954736) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 5973368901) (lf 139104396091627))) (node (node (node (lf 188423) (lf 8389615723) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 14630821978) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 15033573472) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (lf 8707854109071898132676) (lf 7047028777)) (node (node (lf 87046200935750735069642768) (lf 3424615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637226) (lf 12617996333166656897094) (lf 62129856897103))) (node (node (node (lf 237585) (lf 16980484285) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 1187975) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 139103322218715)) (node (node (lf 30238247673875) (lf 3162391) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 105563317338136) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 981886983818403986) (lf 3490115) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 1080992019110232232)) (node (node (lf 3422855203) (lf 3482023) (lf 3422855203) (lf 3422855203)) (lf 8389107757) (lf 5973401673) (lf 131407411994831))) (node (node (node (lf 385041) (lf 8523817057) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 598085) (lf 69825498701855)) (node (node (lf 118208171532435) (lf 3424547) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 119858042454056) (lf 106114751783085) (lf 106114751783085)) (lf 12175328519692063703115) (lf 1603340847951675428)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 8120639513) (lf 14630764634) (lf 8120639513) (lf 8120639513)) (lf 132506252353737) (lf 130857723322570)) (node (node (lf 368677) (lf 3219847) (lf 368677) (lf 368677)) (lf 69823350956091) (lf 66526426767385) (lf 132507192074449)))) (node (node (node (node (lf 1597603) (lf 2072825) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 10201636888) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 104576584825608357357961290)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 12215001142) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 1843297)) (node (node (lf 119307817394313) (lf 3424565) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825623077) (lf 105565599039546) (lf 3825623077) (lf 3825623077)) (lf 7315497029) (lf 8121032807)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399019) (lf 16644030584) (lf 34638710399019) (lf 34638710399019)) (lf 5570600981) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 8523833435) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 15436128358) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 6241869901)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754491495030974873608) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 128655746220096) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 123705863954585) (lf 3359083) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 12617996332616565440534) (lf 69826438324327))) (node (node (node (lf 630829) (lf 8523833455) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 11275395112) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3375385) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769540) (lf 7047241765)) (node (node (lf 1946378261) (lf 3375433) (lf 1946378261) (lf 1946378261)) (node (lf 8120639543) (lf 126458199326806) (lf 8120639543) (lf 8120639543)) (lf 1712209) (lf 61030211084363)) (node (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 66526963769431) (lf 1080995317913600174))) (node (node (node (lf 9961593105864873607174) (lf 8523620417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 109964384813188) (lf 69825364451407)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 131952670539816) (lf 132504104607919) (lf 132504104607919)) (lf 129206375243971) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (node (lf 94300641436780481776779288) (lf 136354475212896) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8855446076609906933904) (lf 130857655943338)) (node (node (lf 94569275629700) (lf 3441021) (lf 94569275629700) (lf 94569275629700)) (lf 69823350956079) (lf 136903762043081) (lf 132507057856689)))) (node (node (node (node (lf 172037) (lf 8120901689) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 12482723845) (lf 127005875298467) (lf 127005875298467)) (lf 864796144030826654) (lf 122610379350219)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 12886089792) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 6510321745)) (node (node (lf 7969822190145161576596) (lf 3359031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3422855189) (lf 123157785346106) (lf 3422855189) (lf 3422855189)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 6241689621) (lf 1135039063399415980))) (node (node (node (lf 40134926082057) (lf 8255135803) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 16107217008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305118384) (lf 68725718605853)) (node (node (lf 1946361877) (lf 3162383) (lf 1946361877) (lf 1946361877)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 1013431976714698912)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 12885934144) (lf 105015777091735) (lf 105015777091735)) (lf 100949364644900102929465414) (lf 136904835915945)) (node (node (lf 123708011454621) (lf 3506539) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 122609976533143) (lf 69826438324271))) (node (node (node (lf 1679505) (lf 69827243663423) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 12483354682) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 1135030266232406172)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 7315726405)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 31339772715033) (lf 138552827412566) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573325) (lf 109412288176133265261609034)) (node (node (lf 93469629776035) (lf 3375481) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 66526426882073) (lf 7584211053))) (node (node (node (lf 1302663) (lf 8389533793) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 105784551419033653416149022)) (node (node (lf 84626873552489231146975240) (lf 3457321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607913) (lf 102266795671606) (lf 132504104607913) (lf 132504104607913)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 131956831289446) (lf 101717107875993) (lf 101717107875993)) (lf 680003) (lf 7315742797)) (node (node (lf 56628003282983) (lf 3408255) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705591) (lf 123709622395033) (lf 1085498367919587504))))) (node (node (node (node (node (lf 1335429) (lf 1007715) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 3211649) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251527134608856825886) (lf 1117012018962432152)) (node (node (lf 1695919) (lf 8120967233) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 1032199) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834057990211) (lf 123710025162959)) (node (node (lf 101715094462613) (lf 3260715) (lf 101715094462613) (lf 101715094462613)) (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 8389501005))) (node (node (node (lf 1351813) (lf 136904835801273) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 14362001413) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96716463925156082222497824) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 123710025212065)) (node (node (lf 32437673631771) (lf 3522871) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141673934684180) (lf 138550948364346) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 14832738501) (lf 7584161833)) (node (node (lf 35736342749209) (lf 3539301) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 1531274456746983444) (lf 62129856929895))) (node (node (node (lf 6198790635083801870468) (lf 8389369917) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 1032197) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 8389369885)) (node (node (lf 85771907383428) (lf 3326223) (lf 85771907383428) (lf 85771907383428)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (lf 128107668906183) (lf 811075)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167352037526) (lf 128656283091016) (lf 101167352037526) (lf 101167352037526)) (lf 13893198023) (lf 136904835670185)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 4362575917) (lf 122060220711062) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 8523849825) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 14362001415) (lf 58827026571307) (lf 58827026571307)) (lf 565315) (lf 69825498701911)) (node (node (lf 118208171548823) (lf 3440925) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 105564391079976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979607107) (lf 1603340847951921188)) (node (node (lf 10805813403) (lf 3408207) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 131956025983066) (lf 8120705081) (lf 8120705081)) (lf 123709085556937) (lf 131407546245291)) (node (node (lf 3020234789) (lf 3506553) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 5973286937) (lf 132507192107241)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 1089553) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 52232909905995)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 11274616849) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 1008928926708908190)) (node (node (lf 101715094446217) (lf 3244337) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405331) (lf 136351656640566) (lf 3691405331) (lf 3691405331)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (node (lf 1116994424628641944) (lf 138554572243056) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 5973368853) (lf 132507057873101))) (node (node (node (lf 319495) (lf 8389615707) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15033171973) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389105) (lf 1810525)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 48933166964745) (lf 123709890961617)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680279) (lf 119859653066816) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 66528037642281)) (node (node (lf 87046201075363972919820304) (lf 3457383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466222637210) (lf 12617996333166656897046) (lf 62129856897071))) (node (node (node (lf 368657) (lf 16980353213) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 10200743943) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 123709890977949)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 109961363914776) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 981886983952621714) (lf 3211591) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543159) (lf 13422805064) (lf 4362543159) (lf 4362543159)) (lf 16040714439) (lf 1117020816129196200)) (node (node (lf 6644080675) (lf 3359091) (lf 6644080675) (lf 6644080675)) (lf 8389107741) (lf 8120901719) (lf 131407411994799))) (node (node (node (lf 647185) (lf 8523817025) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 15033171975) (lf 58827831861283) (lf 58827831861283)) (lf 630853) (lf 52232909938767)) (node (node (lf 118209782145171) (lf 3457315) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849709) (lf 123156577386536) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 1892455)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 126458870415456) (lf 35737953443865) (lf 35737953443865)) (lf 8265082710607389065360) (lf 130857723322538)) (node (node (lf 95119098552483) (lf 3375485) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 123709622509769) (lf 132507192074417)))) (node (node (node (node (lf 873787397950718084) (lf 2064632) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 11274616837) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327662) (lf 104576584825608357357961242)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 12482723857) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 6510338141)) (node (node (lf 119309428072601) (lf 3473717) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825623061) (lf 109963645616186) (lf 3825623061) (lf 3825623061)) (lf 7315628109) (lf 7047274569)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115755) (lf 16912466044) (lf 34638576115755) (lf 34638576115755)) (lf 6241853509) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 8523833403) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 15704342533) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171361) (lf 8389369947)) (node (node (lf 1677893651) (lf 3260685) (lf 1677893651) (lf 1677893651)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 99135754527523827993837576) (lf 1013431976714764496)) (node (node (lf 120407194837147) (lf 3178813) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 131954281152576) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 132506789404873)) (node (node (lf 123708011454623) (lf 3391851) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 122610110881991) (lf 61030076833871))) (node (node (node (lf 9887797121271134814212) (lf 8523735135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 12214255623) (lf 128104984289417) (lf 128104984289417)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 47830836371475) (lf 3408153) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 7969930299079227113608) (lf 7315677253)) (node (node (lf 4093878299) (lf 3408201) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558569) (lf 128657222615126) (lf 35737953558569) (lf 35737953558569)) (lf 53331750395977) (lf 61030211084331)) (node (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 53332287348761) (lf 1080995317645164718))) (node (node (node (lf 1302673) (lf 8389599345) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 112163408068740) (lf 69825364451359)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3490133) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719529) (lf 138553498501216) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609772716176) (lf 1941613)) (node (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 119311441666201) (lf 132507057660081)))) (node (node (node (node (lf 303109) (lf 1693419987324829752) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 12483338298) (lf 127005875364007) (lf 127005875364007)) (lf 860289795624386718) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3408183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825508373) (lf 126456320278586) (lf 3825508373) (lf 3825508373)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 1531274456747098180) (lf 1080994218401956012))) (node (node (node (lf 79790579942186610048679940) (lf 2072701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 16643981317) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118368) (lf 6510321741)) (node (node (lf 1946361877) (lf 3211535) (lf 1946361877) (lf 1946361877)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 110514274869385) (lf 1013431976446263456)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 123708011454617) (lf 3539307) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 122060287959238) (lf 69826438291535))) (node (node (node (lf 1286277) (lf 69826438225983) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 12885426183) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 1826911)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 138548666662936) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443753096) (lf 7315726373)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136297) (lf 14362329174) (lf 66524279136297) (lf 66524279136297)) (lf 132505178595533) (lf 109412288176133265261609002)) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 6510288969) (lf 62129856946257))) (node (node (node (lf 1433735) (lf 8389533761) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 16643981319) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 105785658228184424664121374)) (node (node (lf 84628054144109948558278664) (lf 3522857) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7084346957107568115856) (lf 105565330604086) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 136354877866086) (lf 136901614297257) (lf 136901614297257)) (lf 679955) (lf 7315742765)) (node (node (lf 56628540153895) (lf 3441023) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 136904298930329) (lf 8892402629997261095088))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b42d1847b08c213625e3c88f178d34ce24285ac9a5f34bc4f34d2b9a562b02698c805157134be62e85a09a5b2af4695c863158934a606083229a4f11b4692c6e518ae167a691c26904de185c30a812b025e139c2718bc09a433134373495d93d6257268fc45b0a3611da68ec6c30d8a2dfc3e18b869a370c94193834d18d534661bb8d17842e098262fc3df18bd34563e5821b0e0d344e1bb83429a2306f432b86ba99c3128c6704d0f8a5601a432b87a09a1b128468687050b8e1f2c3e480f10111343600a84a10e0a1c2c3e582209a1734245a185f1167d34262fa85fb16a5341e29384769a0b1f2c4014d03812e026c5528aad0be21afa680c05b00ba026c3d0880499ff1cb45a74cfd957221c45624cfb86d200f40824cf999ee2d143968af099ef1c5c38c8ae899eb18b431285c70162194c0a34cf38b8213042e34cf1832206742204bdd8ca62f724dac54b0a7e200a307c84913de22a44da89cf0eba183c4094cef870606fc0904ced8bfa1afa675c4990e0931b60df8c6c99d31ce44024ce785fa10f2672c805059a1fea4acc9cd12b1338e34384970b8933863e4870499bf07dc3874cdd88f61c3a66dcc4f13bd336662785a699af26743d588a913f2218266ac1f7068d334e388873b198d33464fd899c999f278c4bf4ccd97ca16b2665c9fb12f5332660f899c998f3104519493f9186271c49f4cc5890a1bca463c995113b01d444e88c699870f141cf4cc1935227ec4aa4cbf8b02198430b4cbd92360ca265dc47b0b8d32e60a283b491ff229c47f4cb79896267265ac99d0dd132ce24d85c29883008400f8c4099631e5c4024c8d8f2e32325d3cba712e532be3d58cad8d861bca655c6c30ded32a636187ab0e261bd2653c4090689329610b87069947324447d4ca189361c1264fc2d501112f865f089f8993b24dc1e84c9b93e6244a64cc5ef0b81325e38e881e992b1a042e04c938ada1d1417e8802992327cc4cf4c8f9022168a646c79900d1322e5de88f89913279c46cc99b11b1321e3da86fa93c322844f048dd93d62372642c62f0c51237e4f688de99071e043898c1a9903008400e8c7f8af2168a47ec9170472228e45188fc98fb204c48889fb139d31ee34584fd0c5931e61eb83ae98ef0ddc1a24c7585fa110a4f8c9f313e131ce10b834698e32ef44884c6f913e26aa636c2fd088931ae1db844498d30dfc1a34c6789fe18b2632c3251237229c48d4c63870a0bf41304c61893617bc2e14c5f87ba01a262ec8a512ed316e23d85c298b3168c62bc9a3139a25d262ac32518a725dc628c99b1231313e4f98970989b2fc448b4c4b93f627e2624c9df113e25c42d14c47983e2772622cc03103d310e24186f298831b0c3744c3f92b227344f24c3d923230ee45289770b4523d64ed88f498730e74496c8a91259256e452895a8a77122c2d6853b0de530de4308c3592fe30ce4f189fe9863126c3854c2f918225464ed8950985b1b2c4094c2b8b0219bc24585ac985311ec3854c2792b2228c4f2881e984b207c600cc011225241e4e3890698470c141e2832098430c0c1a881ff064a1bdc4888c1f93f626a260ec46d0dd1306e36186e6983320e42bd88129817153c6054c17850a1dd260ac6c50ef21d7a609c2110e7a1c2a608c7c30ee9303e362877b0eb930364fd89b498170b640444c098d8a1d8a603c51f054e01a25e6cbcd16e220cc5bc4c058a3e18aa601c99f180327cc4ef4bff81b603645e84bfd81822b525fdc3310dea2fe649189af939a26ba5e8c203040a2eae5d58002979b2f345bc4bcf826a0eba5e6cbd516ee2f345e78283050a09f45568a71146220d45e88b6109fe13f427b8017011201a40a2865317ef0ebc0d0862897eb05143144bf3881a0eba5f8c8a313452fbe0f58aee97db03541994beb83fe0cc25f4cad50c022d0a5f3c5af0b422f965f0897a979b2f3c141827d155a29c45188bcd16f220ac41a8b7716c2050c09e8089176e01a43b686510aa218925efc5c90b7e2e625e6cbcf04fa2f345568a310c562de44158b7717be194c0344be3913e244c1914be1915225ba5dfc00303da2efa5efc6510c552f763288068979f2f3c5bc4bdb87b62eda5e7cbcf155a28c44158b7717b60ecc5e8c82b16ee0f6c5e84bdb8ee62edc1ed83b2979f2ab45188bcf02d62de44158bd116ee2edc3b94bd38ede1dd4159851f00d12f3e5e78bd297b317dc2e14bd590562de25e9ca3114e22ab41d6819917a61dbc3ba851f17aa005c5e6813d09fa01a404482b117af0b540ee4bd589fe2f325e9c199155a29c451882d90112152c5bc8773105620d45bb8b61027a2eda5e8caad146220ac41a8b7716c20f6427b8068979f05145e6cb61117f20d45bc48b3917e224e02b889311652f2e3d386f49793223c05d8bc7911a000a5e2c4ff0ee52f0e0618bc180062efe02b888d13d622c25dec9fb12392eee39186e692d322f44f58968977322a424289a90de52ede3ca879300d12ed624d85be976711b45a14bb190ca21ac5bb881516e92ebe2488bad89f2117a5d5c075112227b445f4ba9917e01d25d3c8a113e92e964e789fb13b92e8e22d876c974311ec37b4b9f81d2170a2f5c36715fd17562ea8b530bd62cfa2eac5d50bb22d0a5cecb9d16fe1c4c5c64b9d8e2a1c8c5be4b9997322e6e2f085cf16a52e665ad85cb16e9) (q (ReplayFast.packedGroup 6 0x21ac437886315722a745608d650bfa2a344288711113e207a428c09b0132025c4028da310a21e9422083e710c203044504d65903216a42e4862f1542181c6b289df13e625c46be4d8d958a36e42e4809b0132025c317834d12f60db454685fd154221ac4378ab9153a1114428880506d62a4439c8d8c9b73016402e86589b6f1e944004db590da2af24ccc99b133136ce00981451ad936c61bd84429b5f076c1444d5b8d86356a6d6c91b064136ae3eb876c9b531e9c6d2c6cb0de5363e18183209a6b11ec69a4cd183d6306a48eccd112391a8e6c786a31b4a2ab26d3c1eb0dd13696562886d18dd368e04d8099100536863bb86e49b3f167c60f896e985f30bc03a4d9d81820c926cbc1ff0de91a8e6c786a318df205455e4ab5860627e60ff88130dea31bc4e849ad93fe24864f18920915327fc452c9e313591cce0f58321189a3072351cac50e661a0455488350af61a8c6c7865f0c5e21bc54e89f9152a0c0c45289dd1152261c4e78615102613843618ab11b2e1b1455a4d979b1e365c6c8c78d1b21365e3b6886b0f862ae26c8c86b157122963178d8f158a1ccc3408aa90af620d432f86a310de2a744fc8a9506aa0c0c4528a8d1aca17945508d9110d62ae46cb87370e8a2ac454886c303d6366e40989cf11523666488899d064a166c3744d978136026404a807b00f213744028803093636563c687d89b23026c04a871109ba126c2de8ab119de1c7c5484d658136026404b881f0e2221ac55c880510a211141c18d64914b17a40608d2f0b421b564b78977115222944e7891910261b5419249f98c5e026c04c80971b22365454685e9018234bc2d0871112de22a44fc886b1572201440188510f4a11041f388609b2b025c04a8d9381d20de40904d2f8bd20304697881e9b23025c04a834d06da2a3407481209b1f1ccc02e80590cba1a0432d473380f601dc56286910d261a8c32687331582218c55e4d8d97ce2ac26c5c983133624926a3c97d13e627425f3c579090a11b42d68be50b3d227e2e789df113e25c46a1497b90c62b02399caa5012a1ccc04b8be702422a342e885790cbe18bc04c805b00b2205456080c11aea2b144b788a912f6360454a8869153a111465383e297cf1ccc552865f0c5e025c04a805914220d346a38a8d02360e041c48387016a031c54a8a91153a004c1818d8b0136025402e8a1117ce11dc48c84df114a2a844bb85cd1ae9362e552809b012a01ec526805d142211dc0f58325123222944bb8d750b9a2a8439d84ab09ad36266668d749a8f0d342bc85d1018235d44b78977115222944bd89191b022a541bd837f153a2a445f3c81515820f2c0f58328911f11ec26b473381962a942bc865f0c5e026c04b809517ce2af42e785af1b1225ec05a80c111522a344b789dd0246167c1a68461103e1c4426f8aa10e662a441c1888e97cf18bc32f80cb154a15e46a38a8d0ba203045f34d47812e025402c8a111a8e03841c080c70245351e0658aa50af2026c04b809500ee293402e8a11152a03dc1818013015a048c1a68387153a351c49288a5130616bc2da85cd08f62a8423b84d69b1315e45f34d878b5e361666589dc9b071ccc40f4d8181aa16ba6bfc96f01aa22a44bd85ae92ff25fc1914d7d88da167a6bdc3b7064135e64328ab89aef15e42cf4d358f4a1bca4bfcccb122122862bc809b012a27e44ff88a9114225bc4bf8d349aeb15e42d048b180ae13a44ae88b09ae7300c3734d718e2a2e964098ba5103d35be10e870a9adb140c316494990da2ab2453c8a7129135ae3da86f2974f15e432085a1174e21226b4c8651589359e18583329acb1cac5484d638f6a1bd26b0c46b0dc9357e3bd88489abb0fa41994d5b83fe1bda6acc6431aaf15f42bf8bc09aab1b143be846f0dc9354e48e89fb11a9351e6a383329a9f219c5624d4b90760c2c4094d498d8a1de439186e4912327b44484d4787e62b12459c8b300e934fe67e8aac9a630c0c1994d018ec61d7c28584e898ff02f4191499f818231fa489c367060a0ee4190488d9a02205455e888d111f2a744378ac4911b340440a8abd0b922ad45258a0d01360264045807b00f234fc1db884d07ae2a6441d83051a622b14446836b152221ac55c880510021ce43ec488d8d8a207c4ee89df1152227c4e78913133e204c19183210afe15f42ca80c303ca07b400186e5111a1df44478d459162015a698c09b01321c443918d309a7f2ad46808815157a172404c80971a7e0f9c6a28445069a351c45489f91a96277c44f899f156a1b1440a8abd0136026404b807b00f22b14435886d15722ab46a48d4f15621f643da880110c2212c6a8c65f0d79353e38887370e722a845488d4d83d630726a4c09b0132025c6a44d4b87ce205455e809b0132025c562886b10da207c55c8aad0e223526402880310961e9435e865f10c1351e1a685c9122225bc4ee8ac510da207c55687290e562a8454885ef0bfa0ddc5528a8d152a15e40608303064a1b842d14d4590662b1269fc099012e1102680cd01155a2b0404d809900ba016c3d08d3f157a2084402887d1571350e2bc8d418182168269fcac11a0221e45564d3d8e5234ee23686e49a730c245e34d019582172455a80991a562af441085f10bf617fc6808aa515422a3455c86c50ef611b42bc8725018234de62c86e49a6b) (ReplayFast.packedGroup 6 0x276c44a48d193b62342457c9db115d257e4f6895e920727b4481490193d62402466c9eb119923ae4f188ea9193278c464496793e636524a6c9f3131124be4f9892e91cf27ec47348bb93f622ea4a5c9fb130d23164a588c48157252c0554935929624d246dc94b11b5115e4cd8456916f266c45b48f193362632477c99b130507564e681d49027276440948ed93ae204a475c9d31025239e4e7881291972754409453d92ce14f222bc94d08ad075647781d4919323b40ea48c591e2075245dc8eb03a9059647381648157232c05548b7919202aa03ac8c500e9015e45d8056916b22d402b489b916e015a001c89b0005226644c8002912f225c0014895912a000a307c82d0c1d348e41d8d2298331b1460c44078f56101a399c72d0e6529363618a4c9a4f1c5c6934d0d801e34325e8c02f17a1371e38d8dc69a5f0db46974dc9801e3722643c6cb190d377601c8ddc9ba30de46e84cd18e32334206fc02d01bd0ba604882e885cf024417341af811e06ba0d6c08f03590b9604882e481bb00b406e4209805e0822103c02f040d082e017820a891b00c4246448f8062123a020c01b008100fe00d803e8ab7024c2ad40438036010a607c82d181d076615181d89b9f026c6e74d078052341a2bac09b0ae912ae01c84aa894b00e425244a9807212a2253c039094d11d60148474809700cc0254577813615da2b7c09b0add15ce04d85728ae3026c2b840c7804a031a180c09906010bfe04c82fe976321c45d841c1812e0702023c033008d012601980488387025c0e14c0b8072302a079c03501e503d601a80f4844f00dc1134221806e088207bc03501ed032601280c883eb009c0fa41c5812e0712112c037044908a601b8228844700dc1114477805211da239c02908e511e6014847883e7009c0f941f1804e07c26fbc0971bed38160128e0497f3146c5fc4d1f8052347a71fc1790cba30ce03383e4985b30b461988609c7b01140904e3b89fa189271cc4a30e1d38de35e86b7037e181a4e8c9f313a230b271ac1b9088938ce2a88543100538c63fe8545100938be27e87cd0ed938b602284dc9c5713f42a94e2986a62fb24ddc9cd1375389e24d85ef09a930a60fb8c289c4b1da4315491593c624524dbc9f3136d388e0b3843e9c43063c1d74e1f83360eba70ec56b0d79386e3c7879100d1386613e83ac917b22f403a4e17854e0a226d2c4851b490b1616282c30661385605e83cf0645384e2a3876c9173015c4c988b89c2319c42c085ac9c1f203437246b58d6a2012706c7fd0a4a200a705c195088538260de8440912322440014e0785060eb2702c0af02d2031a0ecc1d903e5380e0ed83ac9c031e946ffc47b0e0937f66388334927f011426f47ad84061b3c37a44078f5a1ebc03a893f080d25a64b480749bf70a141d64df98926170a6fbc18f02ce070a6fac1b70286068a6f9c167075d37ae6f586f29be31d1c2fa88289bdf1d1c4144ded8f1a205a6f5c80d0b6137a62b688029bcf0bf41eb843c8f3b0ed41d6816b17a51e6e3cd80670f39379610b83429bc70c2c1fe839e9bc308741a5441980ca018c3cf44178832020c20b4ddf81aa176c2d84ddd882a302a6edc2d30511376660083209baf195432b80689bab019403383e09ba7172c6bb4dd1882203941a24dcf8a4a15ba693c6c31a4d37361ab830b07d20cc2692c57b0bbe34926cac9d110252fee3658bfa9af307fc02d86f2993f00dc64f4d698bbe15ec6be4d4f860a0c0c57e4c1988da30643728bf113a933f60f58cfd19a1352e0ce85c69a8f1b0c3628b7a9a7f352c6a38d809a07328c11c48bd93d622f267ecc4d06412fe622d8502949b1bcc66486e49353204c6a385ac918701d406e88c3138e234a4d1c305064125262cf8c570dd1016e5fc833080b30164428864d155a33f442880591292193455685cb00b62ac43178ac51b2a199c3a08be7154125c64fa884880bb1c4c37240599582252402d86a30136025c02c805d0c5e197435f85c90bfe17ec5468aa1156215e4242809b01321b0c23687170b3e25bc4b8897513f627cc4e689a912ae268c37984b71b8e1e9401e8ab915221d0c401405b80b2017402d88150cb9016e351809b012e016c55085fb0d7d016e4a48d0310a22b143268ac11a7e16a404d809900b6293403d805d095a353c3e18d7892e7278c4b94d4f8e0a129427f876d10061e8a69fc735157234fc6b48ac09a7f1cd4428864d1a7d340e44688150d46026c04b805900ba1afc32e49a193c626824a4c949157a20544a48abd0d462b046a78d0292f71b0c38c8da692932b144a4897a9b971b2c3da8d9692932b14428864d1291249e4a589269adb004c0588d6c9b93004c25080f30b8d371e36187811a75371623685a69b870e0c21d48518d46026c04b805900ba214435f86589b8312146dcc5ad0de6368e4d789809b2b026c04c807900f6368c6ca8804986730cc4e94c518136025c35f49cb939a272a428caa90d4618bc6dc869510a22a9468185ef0be62af45508a8d0af60db46e0497792ee31441914dc18b921ca4236859f1b7f25c44f98dbd93be207a428c05900ba214455e88150cb536ee3bc8bfe9b1b362c1994d65977a25ba428caa910a219c45624bff8d8a1b9a460c33317fe0cc2450c8c100e9227e24285b090a336e45548581158a20d46c685c90c5e))) (q (q (ReplayFast.packedGroup 6 0x6fc35d4f8586ca34a27c1c53f0ae13e062f38f009eff12f422c8472918f1c9c6dd467d918e19f27bec3b713453dee36287329ef311742a384a49eef1aec36085430ae136ee0f58dba9eeb0da46ce4f738d121a1c75f4f7197e2232a7b7c7771d753db6015802f1ed707ac11c4c5183d63b7a351cc51012e026c35186c09b2706fc2f98d929ed334443268f630c5206dc0a380b1192922de2bd8305017604bc45b4f67806200b42d84f65847a08e415c82e89ec719347b0c6810d753c3618283c31e193d7e1828e8f1d8a0c945e48d449ebb11bc3c18eba9eb71de43724f598c6a167a7abc36b06c62ce27aac0c10b453d4e2f78bb49ea31bcc40685ac9e9f03742d74f4d8d9e07ec37a4f4b88b6146c2394f49915e22d27a3c09f01bd3d163618b829e870da46944f418b0616b279fc5790b59114e229848e9e7b17d45da4f3b86d231fc74788929e6f151c2814f339e661892319c6331e6d3ce63628b869e6f04ac30b4cdd83ee337279ac03d096d3cce0cd862a9e63087c3874f2f84320d0a796c3c306453cae0f0832498ff0c141e18c7e9e5317242f08b991d2e2b72793c40107fe2ea2792c1950d2127ee3c489fa9d0f0c2c7434f238a3215ba790c3791d21028e0c180a302653c7e36187190dd13c7648a89309e3700344c34f19801a273278bc09f0b0a16ba78ac2fb10093c4e3da8b7e9e2303a408f4f0f8b0a028c2d74c3998722442786c0c3064d3c2e2fc8e969e1315fc05d85a09e0f26bc4654f058d861cca781c7890f0e2f02780c46d096d3bfe39b8ca09dfb257c5d44efb8d921b1c4484ef98cce3b2277bc7b516e13bd62be857f11211a7e48c88d918ba245c4ac8bf10182178c01e846d1dba33ec34f84ba9de7076c1434ef1870e17e44148dd101d217042e18345068e1a2c380840f001a088a777c04104713bb62bc8b5e9dd72cf41f48b129dd3239c4ce86e69dcf03a46594ee5863e3072659c5f719653b8e10e84a31d7d3b8623685a29dbf0234048823c9dbb11b4396859f101a307215dc2bb058608d276dc44f12cd3b6642986291daf0edc092839e9cd70ccc1628e6b01bd3b5623686ec9da71b145ab4ed183060cca767c5f509bd3b362be86d111d53b2e13d876e9d9315e42d74ec78af223aa762c30507863b0e06183229d8306542204ebf801e002c01b4ebd807a12ea75dc1eb0dd93ae62a48bf89d6f1f0c3824eb5926a280a759c6430c7e224a758c36b1d1f0c147474eaf864a165640685950dd13ab66388a2c9d5731341924c55818231546a04ea98afa15fc5e34ea78e5a3072752c0e9023935062f18d409d4703045634ea18b12225274fc78b1d3b015c4e24e9b955e29cc4594e998a9a37443474e9781d2170274ac58712cd3a4e0fe81fb17553a4607483449d1f0f040f383209d1b16242c3812d17553a2e2e585cd16853a2631885a09d0f0ff41994e858a9e1292741c5410add3a0620083ff116539fe0978bc09cfb145c6a24e73929a185c739861495532aa4007800b001a250273dc96109d539e649383309cef0c144b34e7592963034691875e9ce716b42d78e6f0306259c09883071ce322544704e6f8d861b247344e6d906e20f45b64e6b91a22282734c0310a66123c00189529ccf18fc237859e9ccb1b0c4b34e6392e6262a730c5810b5d397e1b3836b15cd39761b5835515c528b61dc8a2c9cb720dc41a8b1a9cb3396472d8b610ce22d4a72dc6630cce2d4272ccb7916be19845b64e5786160cc272ac2770ee1394e2a1854d09b93946142879c9c9f393c57183731591393e1b0835f158d39363bd8b0a9c971cac57d4e49832a070a723c2d305ae0772722c21b0e1d390e1428e1b0edd390670d876c9b2b021c2a4877514160a1a6b1c7370e09356e01c80350b8533f62a684aa995f1b2c6b14c7987da0ff457f4a85950a2f9e3bd8b8a974f1e9c3ae4a898336051a542ca7d17152a066a3877b0dc929f636286e494f31e043bd8b8494eb2bec5c18d5b162529c6041869094db020403e869094d320c44158b28812b067c07a404b812a012a0eac1d512452996077834494c30c041568a5d85421dba52cc065028d295601c80370e1d16ae2d5833494a31db450587a2948b07ac6114a2d860a0d8c0f58320942313fc22f4a0b8eda0a9c3ba49fb83d2306a4f9c71919f927b62e58ba693d717345f349e38e2632ba00bca3d002d276651489d893af288c4eb49d5943627524e9ca4513a5273e51889ce939b29044e649c79492271a4cdca391335264e5128992931b28544c64989946a26224c3ca19130d260e50f8982928328b44a049db881231e2044ca11011100ce011803283b3009c0ec404b8046012a023c023008d0126011804880830234020403f811a00fa021c08d008501060158040807f00ac01f40438056010a044ca0b0111003e0078088801b0034044400b8016022200bca7d002d2766534801693af298400b49d594b2005a4e9ca85002d273e5388016939b2a0400b49c79512005a4cdca79002d264e5328016931b294400b498994ea005a4c3ca55002d260e52e8016928329b400b407f80fe005a03ec07d002d00e601c8016806f00dc00b40338066005a040c081002d00d601a801680af250402b40039282000a472c94111c901d64c980749133264c44c49639326258a44dc9c71135225e4e38896912b) (ReplayFast.packedGroup 6 0x28540df9030889f07ac50480191922326c75d86e7064a113c3648bc8a053057c2108a0f1412006414f83d1127a22e428a86e90d921b1c5e45027814204c202fca4910c6017a7fac40501a20cca0adc029004615b42f784de80bf08ac50d8355060639f45248009000e00144e983d71fea26344358a3d00be056c326902682b703042f48a0f141200240038019000a214c3bb878d147220cc36286d50af22764814881f13be279c6488c9b11b234f45ff86e71aaa0c8c0f28ef51d5222b40ad8d44a05300a40118009000e001438887290e2a40a44c9405f818217a40048007000a250441a857b00be214c3c68a390d8a1b56476881312ce317448d89df0b460c94370881e80bf00140048007128215ec06085e900be01843178659209a1b54697506b824a0eba0adc04302b60412834c0c10bd2283c00c8d2f0b46058c289904987a2226c49d4ff594920e0c8138e7d07ae00940118005037e3ea421f81190be6103407b4e7d9436292401280230012001c0028a1f06160ff47fa89cd1cfa0d5450a886d146206fc8248a1907063ea408c85c90bfa032c51283330e52413e49389e9103d41260028007001239f450a8a49139a0d544368a31037e20dc1fe830b141e282400c872b03d6413c818881f13be27746488c4f19362ef419283330662165406581f912ce41243638a251ebe11b476e90558a2e1bb2818c029004a008c0048007000a17242e785e5023627644c9856d2062135a73ec009000e00144e68e7d1491413e0048007000a413c4e6503f90d6005a73ec361000e001400483fd061600a401185e9018221b4518886b147a39f4198891f124e313c64d89e9064a207c38887290e2a1b844c98a350b4615b426c849b207d39f6011802703ee39f41928c9b13be207c388872b20a939f60fb8a0f1412008c00480070032001401381c903da07ac50c82fd04ba1c443a28739103e28944c489df08da1b0c6488c4f1936168c2d386e51d8a3aa473e506790da29227fac005000e00247fa9065902a274a831c6c3135141861c38fa89fff11b47ef4ff5943e286c7fa8a490012001c0028fff20bf218c4e64fffa0be0f1452483fd0616002400380051ffe17c42ff8a29131a03540608fd09fff417c52483fd0616002400380051ffe404c0048007000a0e144c38387131a417c1858823148a24445de83330662032c06a81f703fe276451a85c119c21c1c34487cb01113ffe1e288291ffe29240048007000a404a7d4c02500463ea282fc02500460d341a98355142a290482ec5ff1f51416e4338a3092e323ac4b8444b889613a282cc92706693ee62bd8fb8a0af036c2d750538286414c316505594320bf412e50538ed60ed26ddc7271b753ee60608fb8a0a3239c4ee504fa076005a826c009000e0014317864d1282412e2bd85a0a093009401181bf0bfa046a823c5cf1ae941160b1815f1ae9410e0f28ef4a0830e0c724503f8af228a27c1c1bf0d761af42fe8f82a07b084c2078348a07721ac524503983da0f1c190503785061dba81ac3f3066140ce2ce8324a04b1cac81250318b7a1afa817c7c31dfd40b662789670dae167a815c3250dc6169a814ca351dfe126c3f484d8a04f21b4518502586d607ac36286e7133a269c5f888e712362794192858f103d408e0df8442a033008c0139018a04315b426f501f90de292280ec1a103360ec280dcf1113b1406617e82629b6f1c1438587cb044108ee36181ff1cae247c4918c91114625644d786e5047612ec37a877705ba15546db50178d8e1b245e3469f83d61a7c1924c3d88da3074192880d187940560048007000a1cd43a1898912f6261a788c02500463c42809c865002d40463c4900f8d8e1b245e0500d834a1af2801d00313a5402e47688ef1bbd40262428da892ff15e42e880c112fe3602803c78d0ed9401623681eb1291400e4328a48a0031bdc0698e929fff002400380050e6a1d0c3a08989130e3c145124ffd9e1207b40f28ffb81863fe6237846717813fd67fa8a309fef274c7fac86714913fce2e585791b022f946a04ff181ca04625ffc1ed17fd3fbe03280630f413fb62d88da30ded3fae66084b89fd31d0426f4fe78912122c5d54fe5924e204a7f1c57b0c6235027f0c5790ba23d526b2c3351aca168a7efc5790ba203047eec9770b453f6e2b684dc9fb311642554fd78ada1b027eac91f105e259a7e9c5d11a853f461998be397c6247a7e7c3af054a0ed2203c3030e261b0c66889f303fe26741e58c1f177a1bd419a83310312101a7e6c2bd03a209c26ddc6c51ee236ea7e5c6e71f93203c1904fc7832a07027e2c46d0af63f0e7b886e49f832f3458e4fbf955a003400589ce9f7b18a431681790a3a01a25dfc1e5177d3eee364830712cd3ece01888931f653ee61e286371f6f0c8c62985a09f6b065c0794fb38a6e06345d44fb186660b0419a4faf842e0dfc12f40b7816e0c241914bcb8d962f2a7d6c65f0d6d3eae006800f00693ea60df81229f4f05e41f14fa58f861c1a7d1cc4d1e3d3e862b586c09f3f06fc1bc81229f3b0bec2204f9b8af6185a7ccc2fb10013da63408f689f2f30041914f958b9e3b227c9c1cb051e09ca644cc8902013e4616482ab06013e3e0518ec89e9f06fc75245998af202ec2cc8f4e9f1b191c3228e809d4b0de47524f8b8b463e2662e88ec9f0f)) (q (ReplayFast.packedGroup 6 0x28940048007000a28a44e6872902b611b42bc8a1500be00941a6881f13be313c2d1901f13ae0de484740258012001c0028a29139a37140048007000a28a44e690670e52056c2368579142a2924012898d06da0304013cc49103d00960038005001228c451489cd207628f43948a15004a008c0df81190196009c4c3836b188a263a013c05f0046009c17e82590682110a4c7c009000e001451489cd0e52056c2368579143e20fc50a8a09003207ac1b58ebb08c63074862881f100e203c36480bb0186277c4ee8897205a332c4c78517213e1922514c815143d288e06090c4943f001c002800913a6287c8418a22943f0014003800913a6056c50a805f1492218c4328867148228f4518837b206240a44c3898d0af20da406090c5132628662fd8bc882b70024003800513b2056c5188ff7000a002400389d902b628c440a907c82b70024003800502b6005c81d90031481056e50a805f004600240038005004e28a44eb8d93131a056c50c837705fa39f480c90a904b227343888739144a084c4c486c31f5202243438c8907ce102450f8a49106e218c4e9836d103e0c1406089df12ce3244627892f0af634f482689410eee3b62644c0070012001451489d700be056c50c837705fa110c0d283450196008c73e89cd20321c446c9898d142a0db440f80c119113ea602f841101e20d120adc009000a001c514815b139a29240048005000e008c02f89d71b2626341b9872b142a218c40f89df1922313c64d81eb01820c94194880f10220c14373829f20d1056e0048005000e008c02f8a2913ae364c4c68a150be2056c1bd882906d24052514c009000e001451490849e231d0c4144a29a0f2292250ac05f0012001c00285c9219e285451489cd1f52276478883791b893ea60048007000a28a42e789cc9453433c50a85c900be002400380050702428c41488151452274c2e5901b1462264c7d4874120da288a867c009000e00142e885e70bd2178c4ec8993148228c40ad801720072054801501b8b92017c0048007000a179c2e6901b142940de3e79036a19b201c37350cb832e03d2864c7e90d79431e39c8ca4a18b1cb42368c591879430e1e381ed0651430624290bf8b0219842d650bd8d1a170285dc4a70b8d0b7e16f81e9046942d60148023216942e638c848508da3cd285bc56d1fd142d626b84db0ada1d2a859c3b921630c144f950af81e20d2a05ec3cf017a0ca2854c745203140c60048007000a40c283ac22305ae41d284fc58121514056003800500122894814898d08da030480a89a5134e317448d85a70b4618bc408857b0af20c944a089d903d61a042f88a190b7e1adc84f8541094d40560048005000e40a44c680c108da1c4480a8017187a286484f89891b8e419261ec1eb187a203c60e446388c61b1c37450ad941200641848307178d42ae0fb825ea15319c42d741ab83560402853c8ab007d42962c086610b5d428e02f85f91e2142862428feca13f017c01180271f5f1cf47d7509d8af216c284dc6250aa21db284cc37901d2329a84bc0e90be6325284ac2d50445424e1bc81bf08754246111834aa11f03044c641d383a60724190430f861e15fc4b3490f91ea243a846c5310ab5422e2368d3d101a168a6a8c1a51aa1422631786b6a10f20b44e8508593a6420e4348a48a10317446c0507f8af618dc2d0507da0ce273283dc283076939e640981ff1cf141e64379077902a290283ac2cf0edd41ce2f985c0a0e323d4104506f85061dd2830c2d90839017e5248009000e001402f8a2320c221a44e95061902a41821f8c303069e0fc406d83329d870f2476144818cf212042d6506180be0024003800520c141b643f8016a0c337144e6505b9f2e207a810c3e5075d371680f8a229a870b4c1da4977818217444bb8d4282b71d040ad4a1b8bce371202fc009000e001402f8a41143641926bfc57b0ba2350c3388d7e8d3f030434f4a1b80be29045248a1b0b92408451485cb0ba2416a810c009000a001c8308993204226342f18a3120da056c809506d8012001c0028741202541862e485df0bce416e518906114293c0e2f885c0946b040c6a983349437001c002800900be29045248a1b060628d44d3891b1e06261c1a881eb064a030450a902920b53c0e0048007000a0e148184a35800e0014004805f1482292450d8a35142a0e1c8108a251e062864818ce7d202540a62ff90609e0711b41818a0f141200641a881eb0e5a307461e8ebb0d921b1c06180bb1e0540861c38009000e0014300901317931d044144a359436001c002800900be29041818a4906a603045e48a352052261c61e89930e7600a4011886710ca28c451e85fb204130f60f5872d187940a60048007000a0e1439e901920252f264328a3d179228641c28e7d8e8640625e4c6c301820d4c18181eb03fe1c641928917122226bc5de86f510b20cc249bc2210e0d0186110870e80bf39f450d8a4900be0182227c7bb117901860048007000a261c1aa8303072610840048007000a1cac0f5886313a60f5c227893710da21ac5188a3d1792207c4ef89e51922326c45183250642057c1e88297053e08d46688bff03ee28d44cd800900c21e343e188530eda193428085470e1d113e1aa830303d61cac436886b146228f45e4881f13be324464d844f064a40a41904bc98bd2) (ReplayFast.packedGroup 6 0x39ba6cac5511b2935ae3658d6a93f71c644fd50098e3640227d4c6c51f513b8e3e58ee29bc720dc6f1503d86ee40f2779c2cf1de522362a3888c9f6b02c47da50e580b20034005800f1311438e02c800d0016003c4eb4ceb99d64382865c0b12195438602c800b001e003452a50df833e0d2a86ecb11102a2c3a86dcaf7042e2dfa64fc059193d317e0068c5ea1b32e5c5468b5ca1af236c4bc50d58c823152869c9df1936268a868c3fd1cad42e63208dd2a0d30f2c6c7c34f1b1d3d46333848509623d444aa48fd807a23f46ce50598026051a7ecc0c106a60c8a7e5c3e7066535461f98d508b5716ac6c04ac5a0b226ca02cc05915893be61a881eb1d7631344d14e29850a1dba696cc4f192234b2707c20f068536d600880c69acf0fa46b34d919922326c7e54d3b8af23fb2696ce0f0b3d2af61818334955b0054252405980b22ab455e8db499170cd4645823895830c0c7144abd957a20545604abd80b2219c5564ab981ea3ff2558cfe91fb21372550cc9b06512a7636186f4952307d40ee4a8d8b963be2525c7851a892836131826103ae07ca446c45d094d1a8e181832281370b0c5d440778b0219c4699405980ee2b0402c8ac510c61a8c2ff8abc813306242d740978c8a11a42cf408b816a046202cc077158234b43518a9d0af22a342e880771582026c04c809700b217ec35e8aa10cbe2b144328ab9011620143bb888d156234cc4be8c910d861c5c69d488d8132026c40187c31119022e3888a9d151a1744525808b141a17ec3a1873515422a4455890b9090a3ef44aa499586b203041e5830317c62a6233fc89d132a19fa695c0c1065131be069867b0b5d2a961bb8de4953b2a9454e906915792a7603b8d2a95330fcc5f6485189fe189203dc2870ee901de5628815157a01dc3518d91111901e61b48fde80ef31bc4288853158a21bc54e83d715320c1441b8099013621ac55c88050e2220043d2809b012e214435e865f0d46172444687c315621b0c03b8681154a15e44b3908f13be2a8440f85fd06da2a3203bc09b012e214435e86a300f201dc03d8aa90d2617cc2f78a8d15420db47b950cf8e1e1c14124875090a3193442850b582c60c8a856c34b04920d12854c1450765428e3bd86e6a12b0444064508f8bb23702845c5791b813ea63928fa8a10b05143155083999634ca83ec35113e541e6648897ca0ef0c141b489f2a0d317c43515067980634f2831c30b209b259c48f8beca077380c110503188f63ada795c3071e5540a60918121015a03da80fc6e9101e0c9280dc4dd1fb2137a80cc2fd0ff940561ef8a249a431cb40f58d211459400e3bc875c8b5720442d5500193ba2ef4405833501b203541988189100e27944d788a30dea12141628fe7117a078c4558eee9afb20242f28d7c9ffb0d1c84a83449fef0a143b94bd78eca0ac45eb879c9f7b307c6658f510b5a16cc3df880d0b0616148004f51983e332c7a84fab85b2107c04287d49f531de469d4ea18a5605e40344a958b0e3a82386c16702911ae62b68737152a126c2f78e271f563ea423b8d1f0a521c347de8e510d121ae40c885c49f7b1f2434385528e1b1f2c38682c90ffd3eae54a8737093617bc2b68e271a0e3ea600a87050b7e1c2c3e58d0e9ee715ec2f28ba49e83268448a8fc90dd13b8e39c8ebf842a1c1a73ec7871ac139d641c8e749ca32a54006800b001e2752721c2fd1009390670d8b3b10de2e5a70dc86310f62cf26ebc5e52115337e3d28cde9b8b2a34006800f001626326adc30320c53546181834f066111262248f40800b00147de4d0f800a3dca646c0051f5532260028ee298bf001475f4c07800a390a5eec0051ca101fe002807e94db00145364bdb800a390203ec00500f900d60028034810300140404037800a00da5e9c0051ab500e6002803894ab001452a4bbf800a375a3cec0050f392ede0028e1a949300146874a41800a323251ec00518bd28e60028bdc946300146034069800a01a2514c00517a528960028bb6943f00145ed4a158f4a1d72203c351080d283e7fe8d74941305ac0a3453782de1102276c1730385115e2378467177d0aee3e1870882b714ec24484ed08ad04062b6873709b102262d885370b5d017e0fe82bb0de900a62d78d51020100962bc85a303d6006423383250652203c18490450dce225414f88b480470ddc2048de48013002400b401983ca0c1c192400990d6271a003c3770691001600280070012017c0128a491452273481d886f147a275c00c83772151006600380050012287c5248a29139a00944368a31207628f42b6802313121c54361815b0b5228544c3836b103e27944ee89af1996006485a847b19fa1bcc35b88570c9a16b42bd89408033001c0028009149228a44e6802313121c5450a836b103e277c6488cd103d63c7c28a8c9b189e21b4518802502b6283c00c85fd131a03042338325065242b4822829f1a89008e50f907700be056c5248025143e285401480230012001c002903b10de21b451e89d7146215b439b84d909be12642fe898d0af20db40608a090f961f0c381808914721044362883306961b540cb830513b6260a504c007000a002450f8a4910de275c4368a31004a008c014903b147a15b426f85fd131a0db450a8de90ff60bf43bb878d130e28e439581eb0d8a263e6b9881e804b)))) (q (q (ReplayFast.packedGroup 6 0xd22906c4a10071482e2f485e5159d48262518ddd0826105487051fba3ee47ea903d0b30e1548160788411069547ce2518411081e47ca901c37718e5480620483aea3fb085c1bb873923f947fe51e8852a3fb43ac552487790ee2e428fdc1a10aa20b648fcc00b001e271a8fbc55103420b6400651f5a20a0d1a8f9c00d23d547c63e787cd220947be3e487cb2209221659e8885172147b640187fb055a0bfa8f5c4a10946002c01c51e982e207028f3c00f001600344ec51e5843e32242e351e39156010a8f0c52b00d1423625b908d0975477e383821f19d5477639f8708a3b7150425251798d0a45e28ecc7c705e61ffa8ebc383037e04728eacff301aa36744bf86410c8618fc0d581ed2091474e38a8355103d47462bc89a8a39f0b2418051cd870a10f421f82f702e601a2227c7bd089d472e1bc8ca6a3931ce472151c78f6a1b2c84751c58c52189409e84f700d1470e1c0837f008d38661ec8e189f8f1b047e386b6a38328b43618c7c9d0b1c1c742870aa37f011c26b4281850200328dec3d507a601a28ddc3db07b201a28dcc4e311650d5e2048342861b0d5c18681f9206946de3e287c7001546d638a872b15e140565ba863116d1016602c901497af01645eb4ea180b23a82002c0590009343e02c8d0e991b01646464ef180b23bc2644c0591911301e02c8c0697bb01645ee4bdb80b22f6a006c0590019002e02c800a801f01640074ddd80b237725dfc059177d1e7602c879c976f01645db4d0d80b23432524c0591491290602c8a40947b016451e4a3980b228e2518c0591461011e02c8046809301640244c0b80b2302a034c05900d128a602c8a28944b01645124a1f80b2287a8d9c815171e2b7c5a68b3b15f2180478851b18afa15fc5e851af8e2a07b460d829f064146b639b87c909321c228d5c05917fe002c007800d00721c228d4c6c30e2a1b9244fc5d9113d469e45a81271141428e36290a2a34b0abc0f951a386fa3a4278cc059001e3c628d0cc1f177a45fc4078334a33f2c1c0ff8b6ea33b1aec35f85230ae1466e02c873b09b213543008046a3330164512876ea32f16fc2e385f701e5465602c8069147213cc3124f1b80b2003c78d50eb80b20d1c38590eb0e0d387e0b691089a07340c43b887916e5340e5ba887d171932760d08e1e8847340c78f405f86a207fc38c86c303d61ba44ce89a7183e2ef447f891b153a1bdc198833500be08d419083250a72062414b842302be22f464e519385ae08828c8cb9710e22dda8c7c873167546368c68b97105e2db28c6c82b106a2daa8c5cb8f10562e428c4cb69106a2e528c3c7730eda0b4c143518580b20034005800f1305460e59a886f170d39067208b92a3032c544378b24a2ff07fc39086f69e230e147884da3890a176c8048da30b6545f62a3845d0a0145ee00a84fb051145e602c84f700d2193c09b862881731cf438340ab9126224405c8129015545de39f8c30a2eb03bc1a55109832e44228b9c6c31a7945c62f2872908da12c28b7c13d0765439e3a290e6a2db1634374516b85fa38ca235c55908d612c28b4c1bf0d7d459e4808d44a04f186430a8187204d45963a288049b0f0d0c1a5834d0196361c40f51638d8a2e928b0c6a70881457e17d8444a2bb068435e515b80b2212c7cc8bbea2b301643fe87fb05f615ac5df8a3d10a503b6076807ca2af067405951558eee15543fd4ab19562454e02c8253008d3c8e29f8f22a2a30ff41858d8ca29f0ff41858338a29b208435b514b8ae21ada8a4c37b228f067c0d08344a28b0a8417f51439046110a8a0c0590d5a06f45db8800a27f084c689513d8bea223289dc5f10b7d44662369118a273087c383513787fa44d64b3913393fa2182898c54d193d44be24287b5149944b602c84ff09ee04f40a2806917ae01fa895c823087944a61bd8342a24f086c0ee512188da17342bc86c31a6644844be512589fa13fc252512388da17342bc86c3090a1c5c890897d135634cc42b86f2a243324462786e51086167a88fc0590e8215b42fd8bc90d6e0e1c1c28047223b3fa426e84591a0d446e236848522331c5c526443188621afa88bc5790b9a349a88ac7410bf61352889c51d0a0535761a78d5ca22307ac572510f948a2b8a886c62d0c4a05b40a3510b80c61972884c0b1028d441e38b87131691441602c800b1919440e361805ca203190431b8b60897f12fc262852ca1ff15f40f28bc28ae715cc316862502da148c32e45738a7e14642b950fd9a3e18b4312816d0a4e197287dc0e70b8136a67838da8a1f3084c1a141ab81820d940d550f780b20a0c3ce48c18af2172c4d488130916122449388c0a1eb0e1c21f50f3892e16fa878c3030af2035406085d106a62fb448f8925189e236447785a10c5e00a25f1cbe317d943be02c800d001e002c4e950ed89b613742908476a1d7067460550e9808a098a873c04504c142ce16b8bfe98bf03c42e04bff80b2317a203c781080d1a7e1b4869e95330d6454c497f860625fa540c75315011f4e3bf8bfe8fa31f4404387d29ce7160473945998182166261ec72d18791a7e396869e88af007c22b4fe780623f9a794c5e31e513a4e0178e92a11f1c748474fb9860a3ee24bfc35312fd3a6e5198e9aa0071b148014f5d86c642ca737c7271eb918ce41e86329cd31144734445588aa) (q (ReplayFast.packedGroup 6 0x347c95592d308c21c443a087430e6a11d423c804b001e019c31586250d161a0c2a8865f10020bfc219840925124934702927902324ba48d052c59a3e4aac956928d23f2002c87788631e314ab668f8624a0bf274c82f89c6a5474a5468f82d905aa102c16584130c5618941d38853254517ae2f58b0f069e2ce22f5c3550bd54a8e96992cf08c21c4495192ad1c821cec3a392c6a55b1d0439b874525594a8e388880125ce1c3c962900997162e4496b8b5f17062d3c4ce8c1f20114a5668f92ab25a64a8c978841b252a4b5452c84cd25d618942a892f3102a2ec697a8bb1171a4bde4368b72a5eb2e445bc888317294bce400842b10a54bc668f92ab252a4b5452c862525df1a0c946874123212966007800b14b211da937cb9724de2e42976c305090a4742974c86716862dbc8908b52a5bf4a34007800b23f2417c87752a3a5a64b3c68f8d0301060b6416a82cb0c564b5426792a325be200440a92e8a5d7214c21686c0a5d31c3c3a58853234a10a412c52df8106347c315905925454b6e96d883710662c8296dcb2910762e2a6a4cb8b172235245ca505990a637540b5905908ed4a8e0418d1f0c564b5431284610e224b6c95792df081e498439d8747259246443408169164e2e245c78b1115f22d7418585791b7505a643292a2815f02bc0b452e78d02464296fcd1f0c56020c96a84610e22390439d92de9987330c972c93510254b8e5a78b8325c344845af52df8e8e4b149644f5b97123d6c5c75261a4c221de43b8b9525bb21945c652db85b20b2c9698800a5b317945a352d7950a2e5a96ac47508f2004c52c52d38996148423c52d18a422002967c4bd08b211d28c7d2b1231e2e5a958d2c325614b365898afb17062cf45f3830306a20f2c4f94da3969a2e245c08b5d171e2b7c6d18b1090ef218c43b4da381aa368a965c5b709494b26959840f25754b0653c92c0a57f0b2c16c8800a52f09fc0ee4d03a52e340c00a84771a3e11d403386250342003464f827f257e1d1c54852c7a5764b16961918fa31e2e3a961c86524d94b065c48779171d4afe0d0800d0816390495ec62b074e214a95dcafb172e2e0c5c58b9116262a140ff899d183e2f2a945cb9717ce34da416c82d25154ae65348837164d4ade16c92b585a21dba94bc01508ee347c0329296a5672e5c958cb3d10fe2e42957ca6925174a2c5cb52ad90021d2a94bd297255706840cc8626a52f004494b52a996524a9e4328b2282d305a40a345d58baa2d2c5ad85d316e94a961828cc2a5472e145918b8f15ea2c343bd92a1878a3be20b7c11f024205bc063529f8d961bd294ec57916b1467e8cf8aeea32349c48c8529b8af22c6294cc4cd097a16fa681cd03010a347c008801508ee019494bc1470c554a5668f862aa3432d3c57d8b8b172e2d7c5c18b1315c2121454081ff01aa0d748d0899ca5272684948cd47251f1ba454081eb15e54a363419284a51720ac4198b88a51310bc400528790c64a1a789cf13170d4a0e3a084749c8348ac7204d039a06005423b8d1f08ea019c29087370e8a021c3158625075615449418a90a50b4a14940d28117264a1e4368b76a50b2de45ca8879172d4a0e113840924f949ee93d928190c6219c5ba527f95022e1a93ec2ff100149ee5bc8879172949e65418abf17022be4588805f8606017a93bd277171d49ce5cb8b5d0cce2dda203cac3150e2bec5c18407162549965be84851691340e681801508ee347c23a80670a4212f439d874724ca1a0c31583ab03ea021c9395271a4e22e4493bc86716e549d65bc85cb16bd49ce0ee8227081220549399191a3222e3a939d26d24e32ec4937c87d16f149b65c8926b90d22cda933d26716bd20b6415882d171549a64bf8adea4cf42e45bc52659fee1f442a9526396b6199c5ba4cb7996e1b92681cd1f0c4a18ac34183a710a6340a930cb8f172e21ac5c9525f96b62d646a48b56a4b7496c92ec5cb0ba22b5292dcb530bc62b4292cc3030661340e6818b8f1726220c5bb5257869a0d541a38e50a4ab149c22f525380d213dc5ed5251833a065c1da524f85aa1072926c197016203da925c7790d8a3f0a924cb810c6e2d8a923c4850af212c44ad88eca48b019403383e2a48707ac1b18238a48317842e78b790d022d7a1fdc3f907f62ea264bc36d192d48fe344868723f300348fc523d8a42149c3604da98d9636a291dc2f1246f103c221522f85fa1ce4130457790a6019c40a8b95169e11b43948b790bbe0a343178a87148e2b0c2aa856f0aee15142a185410a7e1db45c5923712ae277c258923b103e48bc5c1523b8e52207c8e9848506da2c4c5af8ae1247303a42e352378d8a48ce2368c91189e355487fcc1d1e12169c87f859ea45f214c1a68815172a48cc57d922f246b0d9c59e5233902a48c61b58b94a45f148c17e8739088a38c4359856ea00328e41ee86530c9a276c2048143087a11041bc81c2985f07fc4f289af153a14e44ee8bbd1016400419a8331058a12340c48c2e8b5725f448f85aaa45b1f143e39104a457386c59c8869172948a66bb859f0af62d42676c56d19d9489e02285fd0245489618988e6a4470b3c3ba4e7f825639fa8eec49b23b9488616a8220a43f313c2cf521d81c20e4290dc1eb0dcd4866074921786f20d2290ac04904b1484e8f5870ea42316f41a5520f81ca) (ReplayFast.packedGroup 6 0x14e699d881e897b324464d892f2616268c6f181eb15c511ce68392ad08ea133423b8d1f0c5601945448737013a351c3a284bd0cbe4b6c0e284610e2211cc0f185391732293451f8a7f15762c9457b8b75161e2dfc5ad8d4f06a20ff44604a4d9cba207c4ef8c9110da369c5774539a212170a0f1cac3148e2a1c5948b9517062bec5899241061607fc1af881f13be27944ee8c9112ce26bc5de86e90afa29d454e833103c6224429c83fa88e7341c68f862b08ee01945448011033644242e18691010e4242057c19b015d08be38891a1250a11cc26684cb0e6e1d146a386811a0e197c96d84611772390436081a5037e08bc51f8a7f15762c945c38af717262dfc5ad927f0ef61ed44ce8a4d1896307c6068489091621847a6875f1e4e0e5c44885851f8508be6a38863164e290c5418abf17022e2457c8b5d15be1ed41b985dd103e277c4f289dd13ce32444d78c4b19963ef446c86e9153a2184244848b045e10047498f1702092ee65ca8b5f25ae2bec5f889e51c821b040df8ae106e6177440f4473a3424a1434086830d0a341c32f92db038a1184388847300ca14849b093670e72351c9b48e4105fa20043d2936b10c649fc5a58b7f16b62ee44ce536b969a2e045ae9355198a22a64548860a6d34bcc8fc87a505e620029b3c6830d0a1d3c7209365001a4b7a9b2c7cb26c70bd440053618d062fe434293610e9e18ac8848cd7207a39029b0c62b2212335c9afc21f06954d760058c8d17fe0d2a9adcb750bc62b729abc3fd161d4d5659383fd162146868d092851a0e4d42727cb2717262c445ae8adf06160ff4727904f17d94d4626684cb0d6d4c2e59091110d8a1ba28d0cf4b08e6149c3124d03964e0fb459d4cd78016051a55ccab90f561ea45bd4ab996fa1ed45c241c599ae4d4455c91a108b2116c0e28d030a4e11e496987410e761f449858063102a19748c7840b001e4cb63418552a61728e4034864f23214a363a084729b2b0b4416582b49573116c3b992b717460eac31681a11b29071668181c5157219345d84ab9a4c207169a8845b19ae340c9468a39038a133e13e8772838b4a3466b8d0314720f64329864d0a4e11e43a28737099e1334969935108b2116c00a91a1038a102c7cc800f0aa207c431683ab2659071695f9355083a00540098415038a031c985839115714a36681852708f21cdc66b935108b611649698745099a18bc2308711251a43f4316864f02860eac1d38069178a351c2df932d03be3904204916926ae2e545c38af716fe2c3c3748cc91b954d5e727935910c64d5c5ae535996be4d5e99d9338a65b0ad495f87ef0aa6003a946d35125a60684946932d001d46860d091a0a6ab4d5420e819d034217129aac4150b7e1a2c962c00d25894d4e5ae8b1115822b7a9a8cd071a054d3e95b827d0ede1dcc27e87d6a69b0674882532f802613fc997488991124d345b9887316614d364388875166d22265bc8b9111122cf29a5cafb1e862b829a4c86f10d62cda9a3c64f00d14d162bc8b5ca6872d6c5a585cd26832c945c38b5b16fe15e46bb86cb060a3e2299fc86316be2bec1b593389f2f218c5948b8315c22d3c060836d1f2e325a957c085255d4cf606a8acaa67717a42e78ad0a67336fc6bb533196b62c3c8788adc9b2b15440074cd799ae340c998861d2652068468380151b2a003a99bc19d033202cc03e53358a4e11e2999d2c925df2ddc43a8b3aa59321a44338b30a55f021c20f51a1810a06645fc862c99af340c68f92d31a0e004c8d08cd70c5a20540d0864d14724abc007841b0aa23e645d852af8c9a0b64165880117613d6e2bc894899af340c29384791a0e4b4c23093310342335c977800e99af197c95783e70e224cb43a087470e764b246a39333171e3d6c66b8b80a667351c96092af256249c4432840f0d022c8c94e8b0d06163f0a998cd031a3e341c009932f8c5a46860b68199028d101e2038b909a07340c8d08d1f0ee60eac315532b8e821cec3eb4e3b9c76002a681d1a11a064caa7cbc3051f2d4cb616582d91002498296ecb9525ba2e4a995cd1f25564ca49958d950c494cae68f8a590c554ca616c876ca5ff2fd497f8624a64f271c4ec899b13264c744c453259f3201a2987cb4715e62dec5ab930f15b14c8e5c48b111702372c57c4d7986a235e2990c5c70b7e17e47da531f90c62e245ae8b81169a4c762bc91c6a6371f548705319a212189a98bcf891aed4c565928305073d4c4e5a785cd16bd4c465c58b4f17222d7c5c184850af21b2c3d38db8a61f121479a530d860a0ee41cf530b82360cf409153098be24642983c867139d4c163da8860a60747e4877930190d2438a97fcbf908b6020297ec86b16454bee5c38b9316962d6c5bf912f8ef644ba4d6cb8916222d745c08adf0f6a2b044d68860a5f30d5458952f3972e2d7c5a78be717064bae2428a4ca58b1a2c007800b17a54af63628b20a54702c407a527f90c649fa94acb890f6a2e028d0cd1f252a4af48d052898af236e28d0d2a3252a347c9558d03258a4684956928925d64bca030c73d00c14bce1c984610e2211d439d87472576464493c868310ca4bc60058016a5134b149568d1f25564a24975c00f25cf1a0c8c852c78bbe2d4a944cd1f08ea1cec3a3862b028a208c01a8ffca49b274c80989c6a3434a5495192c50726))) (q (q (ReplayFast.packedGroup 6 0x2004164870e9e972d3c5c18b5f1dda423a2c1cf4b168d1486004845b02d218ac09e8f33002a071493092851c824b7c17a858326ca148435691bd0881160e9428681002a4b7c9308e4105ea197c230871125a620043d2858308e24bcc98f92fa8b07498496f8e4105ea160c0e291bd07594a0e1e58732a4fb035455e51c787a644be13a9384a1372c3c1f98b38a10b17945a14f4b96f62d5c96c8eb98af234ca120c27504820ad2548c1eb15ed262600782ff27a9160e13a82d325a201a20b4cf3321364ddc0074009801220540b486250a364a348c893511e9505a60b48009102a160c75c8f33210a0e4c0e284610e2220b44c493bf1522463c8c887d10d061a04006827f075a46f49608d4720be1d34266923d08720b6c10c92792576219494e8b0d06063f0a82fc2f127153196989931095234a0c00449d9a4f22764664929093b3219c5b8919f195e2dba4c4c7111336274c4e3886510ce005c4e787410e6a1a044c98989225e27622c1c0092506160a536c9a706060d44632458597a629b22c1c1c502d2160c68f8584801307140b480091522347c1274a919bf6214c5488bf520bd2a466fd8a91210a3ccc9d74a918c460eba2c2d0852499160e7fb86232765093e31583a90ee500260b492ff049e4f4c75c8f330012214c1ec83d708ea4b4c3a281f5275a021c2a8927c801305a49e98eb90c5604f4799865f049e002497f81c7038a118438892851c821a0c340800d04fe0bd41d683d300d2148440087a521662a44115874525e64bec4318a4315062e045ae8b4d1712471c2ec8da5090a16142c189b1135e22444ad89e5115a12dc64b803ea7a7189428d8476a717083416d44cb95e21ed4579424f82d24bfc00481c50e961d243e884cb24c2214c1ec83d727a6222468f938b0d0618ac00683a9041a0b6c12781dc84a3083c1a1825103b94bfe0b492ff1d72421479989cd00fe271c96f886f10a60f5c4eb53d58a86154440053d38c4a18a428d813d00d14f460a183b48013002439b8474a79f15342a8870e801305a40e2847708ea347c96780670e7e4214799862503ea00249e686830aa249843878e0307ae22229e6d297043600329e5c27903b94f264bf89d4a78f2b0c5438afb00be2c4a9e2cb85278721945c553c196fa21945c153bf8e7611d2120c24105b54ef60f58af8a7771cdc93053b9860636ea9dbc07f010201f498d53b5971e1ea45cb53b3850a0ed29d8c77b1669002600489cca75f01fc96f53ad801a4a5c72382c910014e360068219252f4a5c00641e38eda4ddc3eb416983c620540b45299a71a03d2538c08714e126b610f834282d3078c23a87412322078c23a873b0e8e1d04266847700ca347c9698d07038a118438893b125324d4436081bf275e4eb46d592b90cbe05a49aa89aca75f0dec9d753b183c611d43a0918ea75f0d14884862aa75b2ca45cb8b8317222c4c361878114d20c2c9d28eed1f85368e4328da29b574ddc84d8daaa7570f147a15319a6321702950c78125414ea65788a2d16653e8e0f58fa314594e9e2bc85cb12914b1e74592c7167d416682c8b5c9ea3313c6bb45d596ea2d2c2ea8f5116b537360ff8dcca6bb0f149ae53a58d0218929d1c0d51d0d4e8640f89e5135e4c8e4319322a73f2c945c38af716fe2c3c5ad830b1b961b2c9cec5791e0d4e6e3fc8442a64f00340059326a7332ffc8828348a1072e0c5a7931316be3bb42d1908312dd4a663409298a72f06f48848628a72b02c401a4eeb9dd62ca29c9cb270c822c729c6c19f27194e469318b94a71f219c58e538d832e189a9c5c6850c4e063c35e538985ee110284dc4fd21354e1e13b938585da0ad29c1c28103b9001e01a8037000d4e0627e86830c494dfe5b78cc516854df6024838d04b14dee5aa8d8115ad4d865a9899f15a94cee99d8b5b0ba22b72139c3a1073e0afc13951a1906246829aec3cb16294ab612b81189c4705ac711525f960234cc58450e1861626a229bc1750a6d41663208b52977310f422083831bed29661858b0e8a7343847228a5483c7341c0f18d1f1e6512f606c8fe683c7078c68384771a3e0194033862b028e00448c340ad815a00d20f1d3611a0e20fc0f181c508c21c44956937b0d061a0496d8bf90c5611d496984bd099a1d2c6a3935d1a9e1b0482c81bf14b2277c5dc93750a71296664889670af2497a25ec125107e1184388847708ea4b4c52c8065099a1cfc884935f10a61b0482c83b7037e12f45dccb2521ba2ee45ca44bd9cba4cec40f89df192212f46a4537b83c62ec29bcc0c100494dde3b682d30ee54dd61aa836d1591404e00590ef001a404c8fc5373961a0d54191537196ba267c56f536f828201f29aed35d04260d0c1a5837d25454db64328b0ca6d70bc421e536985e2110a9b3c5791f854d8693081e39a0e078c23b8d1f00ca18943158f330eda46dc544530b962a0fcc57e521d836e3f5a75aceb5073946861e283a09f7b0a043b74ecb84f61dca526c137028229340344da786960d0c90e8034815f1894057862a949b3b2c03e447396ba2e046998b4c845f0d141a18035043244120f1d2db038a1184388822f1a0e4ab423a84cd09961cdc3a28d4708ee347c032862b15124424092819b013a11cc34086c110a641640df83b7086e0d140f18a4d164a2c3c5dcc3fd2661293672e84bd13be) (ReplayFast.packedGroup 6 0x3c629ddc005075d134635e84d10d752ebe5d780809e33002c78c538990a2274a9acc579113d4d1e1a589d4a67f4adc70352d58c964d1a969c5f322d1485e95b90f78f8e43da85dc00f220a42ea8a1c4fd0f8a1db2885c409242d421620592d49b8317346e0490b917a242c1744f878f6a36e20f0c1e1060e07ec45d4f7f89f2003a7adc067221537262f0908497472bbc5b88dcb160d27661a8830303fe23f2290c5f31f0d133615783e488b718b40a2827904ea00e424e82ea84832dfc6b58b868013051c12080090a4e450a175c00f028618b2120c1470012149c120864d08f21cdc5d842418012149c0a393bb08f107162df85f31b91051e7ad81470012149c9ac93e8828f347c004852708ee116c7ad862d0c9a194c51c8013038a09040a3818f05d61d2c95d8a3d27110bae68f80090a4e11dc22d8f5b0c5a004c3298241028e063c04180850c9a28e40e282eb17462f143f782a50a410bae96987d91f324aea120cd1f0012149c23b845b1eb618b451c92d31efe07141ec84cf028613343a587d10aa6003c1758240899b0024293845b1eb628e41ec83930c9a20fc23c84cd1efe18bc0e284610e221d142df83ad17320a8495d9001087a0d344ec933f278e2e0a4ecca7f15762dfc4ec8af6a67f21b499c8b52a63f2dfc4bd8af69eb73d6c004852708f211dc00984cd25a6347c22d90fd0c5a193c99f4f5b8012149c23c8f5b0e8e4d6423b92d31a3e3dfc22d90fd0c5a193c0a18069099e1f442a9800f263e463a7adc0090a4e11dc22d90fd0c9e347c316801308f213349698f5b267f051c0c786be9eb749849f880090a4e347c22d90fd0c9e01a42678479099a4b4c31781c508c21c443a28e41237a45a417d933b087a0d346a3933f15ee2d6c0f58f5aa67f4cfc9f253f18012149c22d8479099a3dfc2df53ef98f23baa9f6c64f0d623e767ce8068a7d72bac5aa8b57160607fc94f53e98c9a4f4a9f3c6b308814f9699c8b5ca7c72e2c4348b34a7c31b0c66253df807200d42e253dd85f62f141528bb8a7b746f413e8dfb27b307c49ebc2fb237a0ad28a1c73b08f1116e004852708b64d640e293d30c9a193c353918f00d211dc9d782ed22854f4e40a9190a6b31d0423c52f7a37a0ec2820c1eb1e813c9658b8ae9168a2c046e68b2a88b7002440b864d08b62ec2724c2d3059e1c3a632ca3d0882410421e4a8990d64bda22dc009102e19343298a3908b6116429381c515124efc17792bb18ca133423c4c65947a110421e8e490212170a544c009102e193451c8527038a4aec51e82fb08824f5479249d980be2c3a413d3591729148622092ba88b7341c004432f84f20ed2004c00908b6148440a862518ca0cbc0048521038a464422d801325a6463c3158a8913b2059c41386c0a77f1a2c346800ea75f1a0c342800e98cb0cbc6329190a7172d3457c8b770d3e2b7a98fc01503e21d34238912ea51719045834da38c822dc2632c00908b618ac09e8f33065e197c0b485210026071438886830d02003c8c7928b0e8e1cf41c282f118ca110c21e81bf076e025481e8da325e54a2e8c792d3002a118438881f1225e11c498f8b8b1dda4c4c362928b1042030436081bf15c14c7e8c792d30cbe2064009882110461b0497181bf076e025465392f310ca2d7493490dca5e72d64586897f15b54ba653e8ebb15e54b8e1d682c708794b7e5a38af316ae2b642bc930f144544be8de912f00d10cbe19785210e82002422d801308f20194544862aa5ab0bd422049d99c462a22197c521102a0cbc4ec9293a66644ae5cb8b792253220459e49d98a42002422d81691e6620b419787350e82197c0e284610e2227645c58b97169e2de45c18a850ef619048908bf116be27dc3458849001e0edc17a912a93b314843a18009002a1d04969845b1e6605a41c9832f0e6a0714230871122521a2c00782f510462004859834313b144a61c9865f0d22021c11192e9225249e2197c521102a002422d86850a421d0419792d50c550cbe004845b0d0a1a0c00793770d02071429087350e861d0432f801308c21c4498f832f251e4b8c5cb528f9a8e162c5c48b4d17024b7c5ae458b90d22cb4599912116550cbe3568393105a197c17a81bf100202543d290b325e60d2c6a39279252627fc430858b251e26744d28c1f1996256c1979385a61e2cfc2f38ad0a61f17342e88ace865f4c3c9c28811065d162e6a3938b251e26744d288e718ba15e42c5858f167e286c568538b9a8e4a3c4ce89a5183e239c4ad930f0af24e165758b551b962c0a9a4c351060627ca98fd2d310421b0298ec869165a2ccc988d12316550cbe764832f24bd1486004845b0a4218924c4c863103e2c9c9de90d28a43002422d80130a4226243158f331412214a97fd31f170e2dfc5a58b5b0d964b7e3da928893134984290800908b6004c0e2862b1e662a245048167250a262472052d18af22d6a4c4c68308820bd400745218012116422d862b1e6604f40b4852125a6214c1ec83d700d211c44c48f4b910a2e545c68873167122169a4888493133d2c39c89889e974aec3888d471e961d3a95dd28d172a2ce443a8b74a51b4a34437886d16614a365bc888716793d2e32f86830d02003c17988010f4a3d2c5bf8b4b16b64a2624285cd25113d2e7a5908fa30621bc5958b2d263a2cca4c4c9890f96)) (q (ReplayFast.packedGroup 6 0x102c997c00f1f7d395691c861d0cbe18bc4318711250a39045c086810c9e1a0c342864b25aa1a9c17d8b5d21de173c4f58b4d0e8a494472a9323081e110422183b7069a262272acbb70f8e3952928d1bd0816110291cc62f10da1c4492893a10e9e524c3288a390c9a0a3417c92bb1b922dbc5a18a2f155629bc51e86c308da336456a8383087a11140c9932f16e21ed491989ab13be331437991d316a611ec91c8b06a65f194451e8a3905f21e64326948904f64cbc8db89cea9274e843a792510c5e218c38892851c82290c5418abf17022d3495c92d50bca1b0c236828d29262e2494a8cd915be48cc4d589df198a474c5ae90971621524e5a685e505fa4b543278b27170218bc5db830519b22b7ca3282a527ea2d742bc9316a7eb17cc8b493db8fda1dba9d0d25110da1c443a293a10ca228e4326879925762bbc5b78fc1290a002417d8a3d0d8607ac1b58eaf1356277c40f85c9173217a49ed85c115aa03a45d14eaf9922326c7578966a7b717245cc85e90b824fd456a80e319e251b401a53a18c5e218c38892851c822e0436193db1712223c2f785fd16ba4e8456f53db8c9615b431788630e2250f43e287c721de06dc67686bf15be17bc5ae93a18af234ba928c62f10da218c38892511a8e4e843a793db1472193414682f9257637245b88b6f168628bc5558a6f20022c1c9f6d1d32466277a9edc74f0c5e4a147208b81169a192c17e85e5237a11b4a328adf19b3325c0608cd913bd4e86431886d24a2351c1c987110e8a4e8451c864d25762bbc5b78fc1155629bc17d900106d62e8c58389ab135e017c18189e512ce163440f53a18e8a218c43692511a8e1c4457c92851c822e2432591bd111e17242fe93ed15be10241b993a0911f15b45c0874515f21c448b4804715be0dcc2f4881f13be279464889af1b42223c6b55251a4a21d3c9ed8651147219343c691bb05f209f4a2d827b2152273a9edd2851c8250d432792d505fa46f45db827d04f6516c85489d2a4a31d149288651147219343c691bb04fa4aeca2d93db2152273c1d9819928d949469428e410ada50d432792d5264a09f43e287c721de050c20681b724a2068aa48d26313d62d6a87fc651237628e417c864d07ce43fc84d8bb9277543fe8d18fcf075a1824310845b0b7d356618281e521fe35644b3548b9f9a3402a34c8ad28d15206a4594309afb35f469e8c1d0c865202a47c78d286a52368dd8852a0872d0ca42846d208551fe1f383ed07fa2ce4a3f8b0ea913193451c86510f1a5222821cc9112ce410c374548b85f21e34a2d83d928e552267cc91430add521e1828b18a90b0c1458e548384ee4662a40c29d1d3d51fe51e837719cd12e6049808d1546121425c547d881251068de9440a8f7084c5ff54799cfa203404b5477863a168aa1ac56b286943fe2368c91189e43faa3ac5a70b3e030c6ab547384fa42a413d89cc92d722b44b5803f211951c696a946f8d7a059c314546da28600343e38fbc9a6b13fc22f8d3517b551ae13b876e84f707bc13d82b4a8d300fc25d5467836e1acc8db8800a8cb0e0ca31c1bf0889518627f8a0aa2e72e048b98b4ca8bf05c435e545d89ee3fda8abd3e522ae002aa2dc4ff2286485c1755459827a18b2a2bc13d0c5141de1e29076a8ab19342b686bd10a61adc0b885fd0c52050c0e05421828a4f9463d83b50d1a0a0c0054e2b8ada1a042f794211c561afc3e381b71e312f0e1848bc2a8a73fdc6fd84f723795146a2593daa89f1efc24586f2a89b4ca40cc8f18a897102c2068f189c571f142b184971c55512620a84131e314fd627f93f4a88f300c6d05445808208f278dc00b1e354c965db9324a8874ae44158b3b21de46f43e382f5081645042205441875e0eb409e94389f8320dc7e054358f1e0024a1a41fd83fa1f0454e543f8a2e1b92a1ec56d28761e447cc543b80d206f49e5543984fa01a2a1bc7770dcd50d63c784f70c9614b2a19c031005e1bdaa18ca39238950be3c6864d0ada214c26886b702e217f43148625031e13dc51e81c0a85b13dc2964da18e2211846d08146a85711bc3c386e49e5714d42254d39837e33b24e1c3d710a527061b5878b1382270c45c80c31e5634e419254298bfa509e0c78167038150962b685ef0d6d508e1818966a84315b42f786811f324b5435b541f83d6428aa0ec3091fcd506e0778493007150665be8caf17094fce2e493f30d761adc0de94178ad601a2a0ac5e5162d504e58f87b5164150463428628a81f13843ae540d81c200d2263c5c7098e17024b6d16915c104ee942886325aa1a044e9813b0c51143644e896d0a19502e588935517d5156e1e283050739143625b84b90a1a156aa04c1f706854c8e57c8b2717024c8c588935513660d7c0ff89271cad016e6a78b7f170e2bdc5878b2506a2372c0ff83fd00b5501e8de9200a5330d2c1a1837925310a9e1e982a70759501696a9284a137426c5ca5403a7fe2d32a00cc471b494ffe3208b42a7fb1054209800ca7f70ed416d814300194fe695b81a11e314fde27f845f0eda153c0f147d79fee0a140ee84fd0ede0b5c3eb53f58926117a9f9d2d51b914fc63148625027a13cc03453e9869a0d0a9f2c14517ea3f3c1d7862d25aa05e428e865ca7773f3c9dd53cba5aa13429e3c3d31c064f2a5d7c06700c63f3c8978145175e) (ReplayFast.packedGroup 6 0x93c9bb83df19ad26261f0813b0cbe2e8c38886810d061a144c489d71786393c1db83d7147a0f7c426856b001214b4279908f18b61d3c99382fd257e20048598d131a9e33f40df843700924dd412c81df1bb2207a67ec2fd1f42110c1c1860698b71a042b580090a5a13cc67e86230d0a1a0c32f874503ea1aac62d4c25984a268a62dcfa10bfa1d14847856b001214b427983b718b60edc17a842b086a002c0068dc523ce4e649e44c5b8ad6002429684f30e22200462d87d91c8e425403f46ab8d5606fc8df50959f42110c1a69095103e02cc4ef89dd0196326c6658ec915d62c640f589a2a11f172499d81bf1f41393e5d183e113122f0c09d86810e22214c3fa87f3148206f43608445088217241a6881f13ba312c727908f0e9e5194303508f8e8a17f41c74e4f87ce1a14341865f0812103c96d93af21ca002c00688610f6a266a5e1d4350f1a47fa4c4c13b0d0a1a0c34083e10cbe2e8c43787111666297c54d8a21165a438c36185cf0af226248c1908f10661ed43a28db91cbe2b9c244881f13be32446278c9b12ce3eec6aa8bc293131b0c43787110f1a523c3e38853256e1dbc8c082a51de620dc1828d8712ce2bfc4ef91d287c304ec32f88630e224a147208b810d021a0c34286c316ba43bc2e7857905ea0f844168b89252a4bfc6dc87450ada11ec2448af92472393c1db932306d62622991c5790b9e2afc5418a43237a14141b5881f13be32446278c9b12ce3eec5e1c7d31786009291cc863081e102c9914e4f8e22110421e86ab037e0d34023881f288e135a1f0ce4102764a1434188630d0a43bc17a868116ba15e42e78b810d86197c5d1886f286a510c3e3914124a22c9c1f08b4d090a0c144d443e185ea494443187110e8a3f5c57c85fd15be393c1b9840f08820edc4c4413b974621b4388813b07c24aec5b78fc10d8618a431284e11c762dc43da9239168622349c4877710a60f5c1ef94852212171c5a9939d26fd4e2669e93878eba30344ce52398c4a38ec5b886290e221d1457781eb06d645cc42983d707be52148848eaf098e277c5cc881ea2e71ddc5209025027a521271dc78d09ee47fa1f0c13b17460f84314862513ae3efc6a38e3b22e6223442983d7147a0f7c884856b0b8e38da71dc9d71f7e18a438887450ada1344a1d86b7037e06dc3cb85c90bde214c95183d7087210dc21692db10020d143d28d4f1cba207c4ef89e512ce26bc2bc93ea93af1e641ee885287c304ec5d1886f16661b0c71d8fbf230620cc91c874f13ae45cc42983e102d600128b9c7f328e229024ebcb2b0bca1b0c3888bf528ae45cc52091950ad618a4312885313ae050c1d483a709de09449d68aff0bd6077c18191d326f33abc4ef523994422a6c52f87110e8a15b472f8ae70d6e17242f785fd103e2cb456689df018232446278c9b1aaa00927dfd4350f1a01a47df88529c772ccc38880630f32214c1ec86290c4a46048848837060a223c8c187b515422cac44685c7165a15e47838da4954315b426886b7031e17f40e0488f8f32214c1ec80630c5244241528851285e450c3b784a70fda1f1c2e386bd0d6e335c0da860682772e8c43192851c822e0455092b9164e38ec09d8b89111e1d145a693f32472491423686c3157e2a0c521871100d206f435e83051aae15549238adf0a422d7291cc74527e62d3417e8b89164e2e0455f8a8314861c44a328adf1aaf355c64b8c030fa5316e2b580090a5a200495f84ef0fb104ee71d88631c824a145d1943510a2316c034874f037a51c435d87f30fda04ec7dfc16b0c5104ee72082fd250a5194303876d027645e4a364e3b90c62a8459392b917021b0c55f8a83148639049428ba30e220a3471d8b89111e1d145a685e508da0c146ab8adf0a422d7472ace370aaa491a6abc6c3060a030464b836d0daa277c6488c9b1aaa3b1400c8d56911f218c5508b2725722e043618abf148639049428ba30e221d3c57c84d1111e06fc2e485ef15be2d741b98579103e277c4f289dd12ce26bc6658311062607f46b58c6f1fcd38ee0338b2717021c443c88c5b0e9e2d342f283051c760a9472a81b727b61af272ac8510f2251b44e991b70edd38ee3c882fb0d86519472a8adf192e0db431489df02823abc71d81df270d316e268943d036e1f143e390ee9543218c5c08e41250a2e8c5fa8c5b0e8a0bf45a685e51f7e45cc2b58e370d7a4e940db93f10a3e13bc4e9880121de09fc16c90b3075a14841db843700922b7c12c80c1192e0db40ef8aa113bd45cea2b80689f7f3904431928518b61d145a685e505fa2e8c5fa8b810d861c441e994651caa20b45c492951f7e1ddc3f991731c6e26749d28c0d281d3efe5fa82fd07a639545c48adf00ce11b43618c9713be324462789b7183a4dc40ef93a527ae138413287629cab018c5db827b2711316e4318e41250a2e8c388874f15f215b426886b7037e06f40db85c90bde2b7c5ae8373103e277c72a943518b650ea72acc9b189e324455f8a8314862e246aa937898b7019c5db827d28da4f625d1c86d0e2248e430e861f1caa194451c86530c9a1e6495d8b6f00120bec51e93d5274252145d1874518ca15bc0d092bf265d2e8e3618fc115de07ac1b58eaf1356277c40f85c9173217a43468ad51f7e2dc45d18d6b01d2316a7dfd3771a6a3efa9d0c3af193a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1441b82a7107e1d4c8a18d351aea1d3c5a594910b8e2234253862d289a4f726bacb750d862aec51f87db0e221d1457b81eb098e2d6c5cc93a70af211bc46588e717e225bc6688d750f16030c74e4d3585f633c49169483220900fe0a3803f0d37214ca2b8a40807f04ec5bf81470d8633f469a8b870f6a20cc1538b75157629fc51f87110c5e28e414682fb20022c3c7158af70e8a2d2c23685df292248cc87f8957135627f41208caf10c211ec24182050cda1a6c2df88a10976182445780f9007d38ae18188330d8607ac1a88dcb1bb33abc4d54d358f1a093c8a1943129021944a2842a78c9a214c3f982a7148133f695d8b390c9a214c3f9878d1482460c41987b5054e197c34086830d0a2d6c78c857911622c941f68bc3860a44d2458d16f027a0cde16883ae854f1934a37414782762dfc38892851c822e4c0a382a70cbe1a045ad833722422d2a19bc6850d063c64340865f076e20ac5bf87110e8a15b457b8337170e1dec4588b2519fa06fc56e87b50ef62d6c41586c3157629fc51f933b0af22f0c6dc89b913ea27fc245875f109221841348f8c99fb2dfc34186851e3215b43a28af7066e2e1c4588b2505ea1a041db8711273e103c221834d216132f62bc8ba3860a239a458c7b505ea1b0c38883d3237a512c96a8cd1133a307c6068caf0eba1d7c0fb84e104ca0b6c3f380090a590cde3a28af70ada1a143418f1905ea0edca1a87c704f646f49928801164a193c3bb83051fae27cc2fe836915b90a9e0a383b702762e4c720928516fe2aec51f87110c160a9c5a58337170e22c45bf8b870f6a1dec5a5882b0d860f4c8de92d50ad638dc23693a524fe2786270938691632c943da877b10561b0c236911924fe120c23f899d17e230344fb875d0ebe212413486470c8a22c219bce4102764a140a39435066e06f40db8bb700d251b41528bc5139a46dc514433782762dfc9428e41028e0a9c5a58b9322462d6ca1a91bd066e4e94314888d0d5705ac5d1433782762dfc9428e41028e0a9c5a58b9322462d6ca1a91bd164a0c143a9874f05fa0edc41586c314fe28fc388862f0c9e4b545db828d054a0abc9fa804915ba030450d896f12ea25e449688e717e2246c2bf857d183a0c8c0f2834d06a622642218259161e24242088c9f04e6049463d42a7876e2e4c4158b7f0d862aec51f87110e8a2bdc1538b870ef61ed419b8b2513c22d6c35581bf15ba4cec5e189b913ea303c42484e10c5e18925e1c5790d86268466788a511d629f429d8c6f195e0c4c2338e928d571d1457b83b709a233b43178add06d20c144bb4337876e0f4c9e581bf03d6334456e89a701820da465e42a7a86a46f4a1e8b250fce1f143e383051c563c645ad81b70af2134467688e70c5e2b744b78fd28547103c21e427b85ea1f1c8a0414782762e4c4158e41250a2dfc388827b170e1dec3da82a30cbe1a04341868525fe3c643a2856d05ea2bdc0a38b25273e103c5e1843c828f1a045ad85790d06197c5bf86c30e22512c22081bf037a4cec6dc847b0d56051c29482a700d10a8e09d8b7f04f62e1c3da8b931c824a1438882a30e9e2d2c17e946508da2b7493f92fb0bce26744d28c0d18ba303c27093a50c5e03042d342a382762e4c13d8b870ef639049428b7f0e8a2bdc1518b2519fa0cdc2684cfd8e8a2bdc5c3877b16fe4b5417d8cfd066f06fc19b4cfd888a2f0e1a683c5216127865928af70ada2e4c5c3877b16fe17bc8b48337a0ee2b72151c74515ee15b45bf8b870f6a2e4c3bd882b0d862aec51f87110546134435b81bf0b9217bc56e8b5b0af233444ce8c1f1996239c12081fd1e9a31bca0e42a38e8a2bdc5c98b870ef62dfc38892d505f627845ad8bc3037e06dc56e833705452ebe62b8cd085470eb41538279054600245d7433787ce1024587835d066d2f0e222844119da0d341f3840915ba2c3c19bcdcb03fe03544d98927066d27863a28af716fe1c442f78cd1133a307c120847b0b7d262613a83ac84f704ec5c9882b1c824a145bf86c30e2250d413d865f0d021a0c3428b5b1e3244842bc82f50f8e2d2c8a08745088a11049288af7069a0f9c2078b25161e0c2c73c43e1923e0cc213dd285286a04ec5c9882b1c822dfc36183e10e9e2d2c23c82fd28ca11b48918add16b6179c4c48b2504f64e94314888d024a03044f081bd174744242e349e1860a0f142228441069a0f9c1918f1d254909ee17e8989164a519456e87110c5e193c96a8bb704f60f1406083050b4e25bc4bc8c1f123634d419189cd069a519c2224989931221448e2879128e5262632792d5176e516ca3943e1a86a50f43f387ef0f8a1f1c7158f1916b606dc2bc8445088233b41a683e72896104456e8b2520c62c3a09dc86d0e222e8c09d865f07c2262495d8b6f1f8228bc5558a6f0d86093c5b887b517860edc1eb884d290a2c7462d8aef0e8a0bf46e48b4327aa355c56a838313c20f9c1fe8443160e0654748869093c32d0c2368fc10d86521462d8b1d14de28bc43089ff13fa268445289e1125e410c3748a9d23a60e7447981e5057a081a62dc1eb06d60c8475789171222277c5f888e722da207a5e1c24f16e23f0442987770fea2f0c5778745168634f49c4899d09c2312c315886107ce2ee25e1c777204a45cca42830324022c1a127c78d228638ec429862b1e66) (q (ReplayFast.packedGroup 6 0x214c22281b9148109465948305169e0bf45bc85e10c5e28e4427884b19b215dc5708f990706339c22292bf036647e460587c50a964b6c67a85d482771c441eb813b17161a6c3618a87148e2b0c3178a3920020a349f68b1283c300fc5ca805b028e027c5bc85e1107e2e0c3618a87148e2b0c3ed87110e9e2bec256815b83d60dac40f89df13ba324464d8cd10dd21ddc2378467017e056c5948e8f1ebe270413781e082b70f5c2048853075a28e41509000817f2bec0f58b830d86277c64886e908ce27944d78a87148e2b0c5898a75060630bc757409f807e016c0a38b830d862e545438a4715861c4432682a7111e0edc1eb8a3d25b62e2c594856b060a1af41288c5b037e2bec57087451aae2d3a02dd28512da00fc02d8b29172e29a40a38b830d862e54388860b013e1d145a785e508da0c1405f85211caa2d7a05fcb29078a2d3c2f28f96813f2e0c3618b95150e291c56187110e9e2bec268856d037e1adc1288ae10bde0dcc5af8eed103e277c4f289dd13ce32446278967135e332ca1589fb0622056c413904708ce02fc04f8d4482b71b0c4b3831106263244a1586471a8a257434e8bc71502056a4b6c03f00b62ca45cb8a69028e2e0c3618b950e2218bc1e2830518b62bec3a28b4f0bca11b466c8ae10baa4a1417e8b830e224b54a3282a50566425c9fa8b1325ae300c8e945d596be3bb498b409f9d5248945e3405b807e2e5c0a3809f00b62f9c9428b830d862e5438885d50e8a0bf45a785e51a7a2fc44f2881f192e0d3497c8ae10812408a04fd285007e2e5c0a38b95170618bc32592d5237a0bec04f8be70baa1d14a328b4f15c2482c2368cd88bab2e545c187110e9e2bec2b68cd106d60944622405b97ea016c42891bd138e1e3ca2e409f87a61e4413e945b013e0eca128c5c90bd225b20a3c03f17061b0c5ca87111c82051c1288b290baa4aec91a83050c521894447816b22122a8444692db169e171c2f28eed17491a76233859112ce0c4c1888bc68bab193495d4251828e0edc720803f167a2e5438883d923760f6c51c91950f2e48d45fa8009138e4aec2b59455000a1adc296874f07520e9c0a185c909de09449d6881f1626077c4ef8c9b1b1d051e72082a7257504ee3c6805b28b628e404f827d0765027e31081451d96271a02dcbf510a2271c1428dfb0766066409e8bb728d900fe09d8b7f028e00fc04f85d5147a213c426800900b615242a1852c80b704ec5bf86c3028e20fc04f803f0baa28f442783d7164a0c141278b870f6a1a745ba88370a0a197c55d8a7f147e1c4402d874f1696273443083e707fa2c3c1bb8d13228e51ea4e6c5df08da27fc4fe89a10fa63564374405b82762dfc3618147107e027c01f85d5147a213c1eb8b25060a093c5c387b50d3a213400483dd0e221d142b481f500b614b427989cd14e21a443ec9147086a20024e6c68d1e320bd495f88012166391c8ba807e8d3b20dc210865f157629fc3ed86950d021a0c342888b16b6423c78c8a050af2474415b8967091627f445e840110c1175632f83b70d861c4495d8b390d021a0c3428b5b1e320cf4592883707da0c1426391830f6a21844ff8915114a28b46d28af70e8a2d2a263c78d0f8e1dbc132857925ca0e7219ec64d237621342b58009257e14b431183b505a60b1c400409f807e0edc0a3813b16fe1c4419e83d7147a0f741ef884f109a2c940028625049e20dc88484ef0a322e1c3da89cd16ea027c5a5888d08da171c9a1869d0ba9027e3da8305106e1b0c55d8a3f0e221d142638af724c62d6c5cc81eb0af247444b388e7091612244be89ab13fa24442d78caf10c20c9c04f8d74939b1c4435e81bf036e10dc216843914123c641a288010022016c16b91a50e8a485219ec03f028e04ec5bf92bb1672193419e8b25106e0fb4632888f23061ed44e64c658fe6517c52049cd964a0c143268b7f0e2218a43128ed902d62a84884888d12622d2c2e388a51b4a2d6a447c88f1f7d0cf63268b39076e2dfc361871107b246ec1ed8bf5109a4654002862528aa27341d483a7028613bc3a78b4b001a083412881dd08da2c3c0ef86e9189a363a01fc14702762dfc361871119fa00fc32f8c6510a6093c3bb879714822e1c41987b5067a2c9471d8af70e8a51fc5a5886108da32da71dc30516fe2e1c3da88330d862aec51f8cd1133a312c60f8c0d11ce21841208caf0eba15fc2be84010a663a4a69ac65f0d0206f45ad84410af20f9c89a433d827a18ac2a4833c98cb1c443288a390ca6193430e861f10960bec9ea833d1a6a393c78c8e3b00b61d14632856f257d393e0d08ec09c773c642078441087a0de42764d35a6ee4fe47608f18867b512c1d7403f828e04ec5bf86c319fa2aec53f8711007e2c9441b8305067a214c12786250eee29045c384e102a21ed43ae89b9134223ac53e86e70afe115a19ec03f0276051c5bf86c319fa0a9c5ba8abb14fe28fc388862f14720a3417d8d35170e0cf43a78b4b0bbe524491989ab048211ec2df85c70c12042c1c18444867b2dfc5c387b50c5e2c94182883716ea1b0c55d8a3f0e221d1457b805b1e520cf49318b5b268247442bc84670916259c47389ab13fa25bc65788611e1235d62008e92867b131c67880e909da111419e84409a6b051c51c828d02762dfc3618cfd1096194c317803f164a) (ReplayFast.packedGroup 6 0x2ba42bb8acf1222450e18293aaa1071b0c891914284771b0c3a187410e2245b48419123047545fe847916ca2eb2444516500b8616402a8b9c8ef11d908ee5758b0315a211b42f3823aa2db1d043a1804b070e06fc2ff81210d7e40a40ce939aa2872bac5688305078a45061b48732a1ff0c140f5909591ce267460e508f86f61d043a1804b037e17fc09081230d76038432780c6a1072b3c5748b3f160203542bc830b03fe3f948a7507d83ae00da83bc03f0e861d04361886715de2d0c58e912316a63bf4a4285f9078a1ccc1b48ad4a0c715e45754efd9dfa170282dc37b2525410e5b78b832047219c5c0423b807a0ff41ae823a950b2d3c4338b428bab11b4542902316ae2dc42ea866713d5408e3bd87b525d6219c5a94a85a4ce315c542500197062e047e8c86916653efe18283b90e653b1e6278ec71aed3e5e596886916bd3e364348b2a9ec711b49484f5f802603ca794d4091fd93b1e76385a29e3b17c464a8efd8b7e223470f4ed996be1ed45ab4ecb968e1ed45a74dbf8b9e36fc8234ec782c20cf2760cf0722fd387e3128e1f0c593a7606a835d066939e61828da88833030c20c4e7781b202ec7e84e5592620e7a71dcec716b535b65be929d1ada2e12712cd9d159936962a585029b0f1b0c5994d7d8a2650fa6bac54f0a96117c0404d6d8d96220a6acc0b11ada18b428e86289aaf13845d3c6cb174d33f627e8a0a99eb1b0c4734cef89fa294266bc193033a04823a5d29d0e962c3265ec2f7087532de5938b5d162215e418588e698cb3f4c5ae4a8195022dfa0b3c18f02ce335a62dc51d0c59156e418855a988b187c7e74aaf86160f1483e4a89976e450a540cdcd161d220e41d8ba28e970c2c4b3474986d6291225ccaaf09722a7a2eacda3171115de65e8b3e89a32c7c58c8b17253634ca0b4c1bd0d7905761c18442827713fc0b440b781c600d201fc7110c1600fc3a58749045612b42bb883f04822b0c5238a8717062e545c886c325ea221444184d115c204ec1b68b5f0bba207c4ef89e71922313c64d88d90182267c7e9801908de119c2ea8b8b0fa60cf40b1815d016e04145e391e294630edc1eb83230c930c1459445d5907e1c4430585d50eee2894373815103da0cf2225c7831a8a00641928ea90dc6168a20cc0bb08ad06b60bf81ac848315dc01f87490e962a245bf8b8d0d8621cc43887ab16722dd432482410832134409d8b5b0d861eac3248b870ef220cc56e8abb14fe1c4430580c1267615e469b846f14622c94182869b11d636a44be89ab1372122c6378ca92006305422582bd1df928c6268813b16b615e499d864d15ba0f5c54083ad075e09945188143182a189495189b90cbe42b46678d81161d2a061f3944b081215849984241807e1d2c3a4857715122dfc3618b8d0f5621cc59c887116ea19343248b8710661c440048853147a0f5c2b38b250a5a0c1427090031372229447582410af211ec5408b5a8c9319342ea884d0f2628943ca8649270250ec5928685106e0c1478c82f11a692a26388886b110a2a245be84d10c9a1b0c56d8c4518b61ddc5c2883315720db45be86c314f62adc30585e9103e277c4f289dd192226dc4d78ccb235235543af875d283235ac23382bd09c214cc27493a512ca2d6494e8c6f1139316e326836d0e22214c1db83d7164603042f4830520b531161b685d50f261e54324943b164603042f48681106e0c1494e86d48bab193400485d523fd04ee32685ef027530be36185a112de25d44738bf10612287e3618c2e8c9328943298a1f0c9130be60d84570dc904ee340813a95430edc4294a818d0202fa504c63f0b4d27364088d9c93230db4565496d84fa42a24aeca39111f0bdc21e48278196048234ec14501011a6e41b8e7689a30e0c022864d037e17f467784d11ec61a0c342902924764412324c13d1c4a45ba2eac567285915de01f92608a4321945b9433d80ae264432441e186aa34c20a3c28503b904ee35b84c30b7d02fe2f785be813f192c2b386b680b72d644328b5c807f1c4401f8b83172a1b0c02d865f027602fc3a28b4f028e0bf492081e10d021a2c34691f904a22ca404f89df103e325c1a692f915c2103c748409f96f22d3c41f8a87148e2b0c3ed8c911a7a1ddc19e85051aaa15bc04f8b8a867b324460e81ed189e356441d8d7c84a30f5c2058bb9075d07865a7846d17061b0c5af90831d7225f44778c9113ce30740adc31f103d051e01f80bf0e8a2d3c02d8b83172a1c4495d92410cbe1a0491a8b5f103e361475c40bf827620fc02d803f17061b0c5ca8a87148e2b0c3ed87110e9e2bec25680bf2482056a05fc03f172a016c09d874f257612b457d865f17061c4434086830d0a15b45af91f906d6490440f89df1922051c6688b3d0eee0bd440092bf1dda42cc6c380be828f1a0c34291f90c9a324464d8cd1145a1ddc594833d10a504ee942803f02761d145a78b9700b6197c5c187110d024b8209dd2851c8200fc3a78b9700b62e5434186850ada47e409d8afb17061c44920836b188a334209dc2f50eee2f9c04fc7c71001016e01f8b830d862e545438a4715861c440a3805b013e2de42f081e10e8a0bf45a7846d02762ca418282510c4a18a4127888d25b62e2c6ab8ae107060a9c51e83df109a146488488010b8e1e945af8eed0baa121434b8db8854f))) (q (q (ReplayFast.packedGroup 6 0x491c1b28b2d21fa2caa923c6c3159e2b4487ec5791e0f3c1c8aa4fff860a0f1487e8b2d159a3ffc59550fd8d860c1441890fd01820c8c48888e710d23bb287ec86915c142ae0ef90aaa0b30d3c1a98acc9b9b0c2c7f28dcc8a4314845bc4be997d246422b9c601008a43f42b984de97d32fa49494a998616259c48f8a9897d34d045f4834d070a0dec1c3904320b22ddc58e8b7915de2c1c8cf8a4524670ff46388e56a0b3353c82c92330b823ed431452338bea4e1a82cd3270c824caa5f4d341084208bc41485c9246641645bb8a2f14de2aac58e8b6f16f22f545a99485078a1b0c2bc869b11ce235c4be89ab12de24445f486470c8a4554a01860115aa4d840608c6f1e860c9c57781df03da115c17e82631126033c01d88e9035e03fa8aac5790d86232c5f8846d0e2e4f8492386e50f4a45525f4cfd322462fa282cd341246641648215233845e20a42fa86290c4a4bac44685c701e2442403280631c46103c88284fd0a9614fc3d087fa91830d4c4605059845e20a42e493410c5248cc9c99059060a4e9c3008df70c822a0c55f8b9715be1b0c32185792572030434d88e712fa25bc48890d9133e033c22b8d9d1a360da417e8af8a74f4164a0184850c822e5c93986c325724742919c829274e4f245938b9716ba4a8c1829232a79329a44338b2916be3bb457083050d863e247e953a78b9218049d38a6910ce2ca47768b4f060a4e929a0d34125254eae5958acd0182286a9d3cb5d24e627ac5a653418c5e08bc9d3834d070a0dec1c3882520864d042df847b27562bbc56a9241160d4eae6a793ab2572219c57c93bd28161b0c38c93ad9d5e247a9d5cafb15c22c4c920c6c30e3249029a0cd4f26562ddc9a08b1ca74f20a49ce82fd20864e9c2d485f50bf24e3c182938b078a4eac6858aef15aa1b0c8a053ab860a4e2c9c3886715f60da457053a78c5e4e9c9c7cb29271e2c9a9d3c305274e2ddc5bc8bd516a62bbc1e286c30af2448c4098b43123618047a18ad4a74f0c142e493a7172e3bb457d8a69078a1b0c40987191236498c300934aa74f4ae44338b5d24e61b0c2bc89eb11da2d3462e860125454e96361846d25f54e865bc8aef16e22c1c9cfc7191c554e769cd939d0cb94e6e295939aa73b05e40b98444a737148c4025389878a1cca9c3d38b26864dfe4338b28a687219c1e28afb1e0a2d3a9a0cb5315aa0f144bb532b9a9e4c9c995929b222231545655327972e2d749aa9326a657219c1e28b1315f60d4491253279a9e290c5418abf172e2c4457c92730d864ae41a888c0a64b381408c4473a4e611ca972d2e516f908be01f8815045d4c8e0778ffc92bb28e4329865106fe28f417b895d088a10440e152fb9f12167a931cb4f15f63bb4802423b88da2522117c22f170208ec9e050ff8176403a847c35106d22b2277ecf07198908be11d803f0e22182c117874710423bf48c886951d8e29a49548d79860a4bec87f4c8d80b621945a49265223108be11d803f0e221d348c7908f0bf608bc6a78c8d227611ec26186bf037e35b490a8af9172e2c449aa92d70d8635e290ad2a910ca2bec91c8b129adb1b0c9314c8d845e353c847803f0476463c3a685fb013e50ec14687111b4229a4954931717224a7457a8b0d0d860d440ff83fd0d360f82117c03f04761d3484785fb231e0dec6b680bf21e6325424980ef01e23234207822e9adb00fc11d874d231e423c90a862f0bf6027ca1d828d0e2235b46d0521586f617ec04f943b00c6453435d86290ac2059c884840f068936865938a4315062afc5c78af9172e2d749de92d7060a1b0c2bc92b90d36204c47389ab13fa246c4ce81fd289e3c347378e811a8a218433d88bc9adb00fc11d918f06f6423c53492a9078a0c1498b929d0d86232c6b68bf11b4248526b6d2c11ada27bc4245317860a1b0c432878115f63bb4988cf7119a148563a685fb013e50ec94e8af50d86204c475891b13ea3d0c4248adb0eee06fc9fb86bf0ac2485297fca6925f71b0c4328781169e3bb4978c46d1f854bae3148625111a4c82972cb59222e2d22970c2d504514b5e5c787ab172d3b1e5218abf171e2d345cb8b5d0f563b1a951cc6515bd49fe29587a2a4c72bd45868adb248307ac0608c20a4731e0455752338d864ae42bc8f88a44b2d7c4bb8ae0a42b485417692b7088548563a6932b14c2404c3b781b7054a11128f1cab90f4e2e2a8dfc00d25e13fae7f586f2a36f14642b8519588da2d3a763c57908da17349f092eb13561e143c18ec6a0132d3c23690088e972c8c5ac929d1692499456d8b0d1062377c3a5897ca1ff2d645c891231691425627b864b0c49423e8c8823b84762e0401f8741211e3c7483b508f963e0f14182803f0e822d142368b830e862bc45aa907700f22b5c8bf8fd0a0ef2dbc2bbc867170508ee01f823b0d862e5c5348b290e822d3c3a18afb0e2215dc78e8eed21fd15de01f823b0e822d3c23686c3172e2ca43a18afb0e222de43208305078a07ac34f8733274e2b841a88b5f1e162c4a11dc03f04761b0c3a08b4d164e4ae43a1871120ee3c745ae85790aed41de01f8741169a2c9c95c87430e2215dc182857927162d742fc8efc8aef4ef41829094847700fc95c874120ee3c74434823b26222cb211dc03f0e823c7411d8b1922462c5a11dc6c30e861d0411d908f2106) (ReplayFast.packedGroup 6 0x28f47c1885315ba28947f08fd302a23c720d2cb8d16fe2e1c96d8c81200603fe4dd88ca81a719342bc80d3049e23ac5588b95170e18944dc8b4b0f6a13842b6875d0d7a1ddc42984391009026e1828b7f172620c41e292dd16b615e44b3897d119626bc47388d5122225bc5588b4b1a7215b456e933b01823d0c7f08fd306460c9c57b846f0c5e191c1a681df0dc2026c17e86bd019e098c0d2803b01fd485603c8b7f0d8632c490a807916722d6c1178b2516fe491c5c6887317294c9e2fe81b50d75491e32683b9060a15e40698ab111ce2d2c488856d1f0a1adc2fe8adca42b01e47204e2d8bfa15b471643eb87d64c32658c07916fe1b0c03c8b9916ea2c945bf822f264e32c43ed887125e932c65ba830516b615e45c6928525064854069899d12de25f44fe8b952722399c55891d1151a2d2c245878b01ae1bc438c886115ee51fc17e89c58ad232c206bc83f171a29fc55d8a3f248e035a3c5c0c30c86168206bce811126015c43089c50f6a1f043c58ba901ae287a99cc0c30b414cae3c281ed18354c9e03c92baa3ab172c8ea531790624c5a507c5cf141d2a6641b8a9892bb19344ae4cd98bca336292bd10524ad448638b912097c70c0c5f1532380224c8a8f1c71727c132063ed91e297d31d1c3008be888971e142254025990200928eac35323a902ae77a80aa941f00845075157828a455a128c2f104a14b8e92d9360a4af2ffc92b48fd86d223f2211c719084545b68b68d789217024448541c589420712896c40b25c5404e2e793389b07003c80947698ed244b25ebc28517ad07f638c81fc9447179c5114c978bca360a2f6c5ed192d11ae392846a8357178c0d54d5d8606357275cc5cd1d71478e37791e2a5ff1e647cc51a1860a4682952c831254948ee1bb923aa1831c5440f4f4f8be63d3a2e9c5d3218144562b691149913087c64452cb87264fba795c5071e5545ee2a692ca8e1b021c8bd418f831e1c32750c2b31d414a0e18280d311cd491e14687d31472093c5c340d3906e2e5204dc53b157629fc51f81df03ca07ac0f68af71126351417e8bc721d2122456e86f70de616c4069809aa42b1a6c5ca50e9870643a28aac0c30c86411a3dcc7b9040a4a7a89ec5c1227a171a88ed37b161143f62fa85c1283616fa03cc81500f142de9d08b6ea0172014718856e9fff0c8c44189109f2f23740994f3ba1660982792d3711e3b144c19e4f0796b221945af4be381820d4c5f14d6d962631e45704cb7a6fe2c72620c5ff17d30e244144079845e2fa403c8b810d86310489d85f108f632dc6bc882915be0dec1c280c116222be49de8c218e32308265bc5f10b8208bc8c78f1d133f15b44cf8828988301e45c08b2717d21a54117860b16ba35b45cb92b9196e2d3438b8c411d8d32de5cb92b90d862c9c88f85fb171e20a4389834d06f60e1465b8da115f224447474d6d80f22c9c5f4822f172e4ae48c78b5d17021d2c5a68c41860a2ac62e685790d863c1a3a5c5fb10524474558407997d208bc03c874b227617c423d8c411af220a41bd83852782485457a87191ad91d2e03c92a90e9601e49e04d798bfe0e1c4144c7986160f141a98fde8e9720c45f48c4100f208bc3a5837b105217ec8838d788e971b0c5f48c4100f208bc63c91071e4a20a41c38d4f25fe1d2a792c6c3106217fc7924c798d8620c45f48c4100f208bc2fd8829069a0e146a78c791026485448d8a4515e93c963a58865201531e694e88651dd931068c7807997d208bc87e834d00f20dec88f8385070e3c746a784b907f62c6494d8ae515962c5c9878a2289732d54987934087f71b0c1fd8b3f27122baa1fdc6c3106233e42bc930f11ce259c923899d122225544be89ab270e50ac620910f09723d9c29d915507f63cec5744079a1fa2fa411780790be2170478e856d133f447435f86b702e606440e0407997d243f4117899f06fe0e0403c8b1925362b9456585d114463c9203cd0fd133e470c1c0837f17d20f1463c8b5515e22b5c2bc85d1060a288c03c8b4508c217ec85b4c79a1fa267c1c08be9069a08bc63c8ab11ffd31e687e899f17d217ec1c0834d1ffd267e5f490fd069a08bc63c8b1f25362c5457e86c3133e17fc1c4911d1a9e2b949418b16933f2c6458f822f1596267c792cb170bf62ac24cfc5d108da12146ef897d189e267a63cd32717d243f49d38f970d8620c4117857918f20e246a78967123e26ac88e8f250b9a455288ec56d19da1adc089911c98f31b0c418834d045e2ac4987932b201631e49c3830b22462c02558c56d0d7e1adc0b992d5038202140418ab1100a200c3c887d8a74f1b0c4188be921fa08bc2fd85ff274e2cb4434900aa74f17242fd88310bfe4cac361834d201631e46a793878af21b0c4b3891f13562fb48aa8b00a1fb2fa411788290b9217ec2f885ff009243f4565929b162e4e1c58a86b514462b929c3c869165143f65f4822f105217fc2fd80490be2172434a90fd0d6a342c9a0cad716aa2d14578857914470da45114d0b878a0c1441885c9248e4d045af90831a154d06361857911ce259c48889ab1e86455457446b585fa098413181d7234a07cc22282b10d694cae564830b248d43f687e8be8a0173bb45a78b5f15c22c4c242900aa1fb08bc41485ff0be217ec2e490fd264f2ccc4348b82a1fb0c1441886c31ffe)) (q (ReplayFast.packedGroup 6 0x1b0c18181eb0e320d444b388cb11f6247c4d58bf1121526162bc88190136491c9e988151b12410c82983930b9611cc32086c310ce2612829c81505fa1d0c1c28e0b273a34d48e2862900ce018c3c883d30286485c402844517fe15bc87381c2921707f44fd82350662513c202890a930b2bec58981eb0e320d44181926318aa45ac57044738b9615e452192730d8626148b58b4d08e611b438b897d24f2422c64882fd0e861e9405586e49b13491c40c809b08120dec1a1834528820194033878f28ba494c83a922d0e86382c8294985957e2c4456f88db860615e4840897d130a326c46d91d4980b15e46c447a38f4649fc602531f859e096a98bc621076148567e7828883cf22ac6a2804103ce08f2890c86916f13ca627f82ea9bd310641904d3589fa516454445d58e2e175243ac875265d31de59e8b13069e0c0c1e58b8315f64b344f98777242d23069b68b10897b036c25e46f18bfe40a22ccc831106e2e5a263d121169d0906131825f059208a206bc867169d02ae3bb87fc8137026c1fd8b7f164a035c26386c3015508c63e387fc81572e5441b8241060a2d6c2bc8b7f14fe2aec51f865f0d3638ec473881312fa26ac4fe89b913ea267475c8b4b046216645c68b9d0f5632a44f1932b289e21840fb84891e4e0f9c1fe8b0f1a260d2c98f8af7019611bc7a680aa8b332e5434286831e320bd42b68de9100a1e94520884d1a6908c65ca86850d063c6432f8b9324c20f142bc869b12fa3ae45a58305106e239c48889fd13560adc53f8abb147e0bd42b68de9100a1e943e3877710c22e1c424875f07fa1004322864704d209bc45c88b51d0223dc468848b289e166437d83270462081a263c3fb0136035c34286831e322c945ad857916fe197c3618b9516720fb41dc8837060a1a6c4fe88611c8221cc3da8b8d098e2e1a06bc3fb16fe1b0c1fd8b9916ea2c941828b5b0af22dfc04d865f11822e5441b869b11da239c8e8897d13fa31744ce8a8d2502035c4388b8c81af032c2bc878b091620dc3ed8e6701ae1bc438c886115ee0f9c1fe8c77161d230695d83fb813623041fd8f290d862c7a800cb291f1f21a458a4f298d061a1479488150d862e041e293c121ca2d5432f853705ea2b5c4bf8b0906f6103c6a3827b088537be1c28dee9e5320543619000986b30d475c43fb81362304341868507f62e0c7c78f2916aa15e458f8b83106e0c144768c5d278214dc6698ad7168a420e2368fe09f1f2ccc4348f29902a2e021fdc09b11821a0c342865f07f62ca47c78815230a4a6c58c92b921062c5c24285cd23a2353c1bd840f068a0d0c06582131e521c845725083964e334c9534f8f965220546d0cb1510d22c9a1fdc81507f5342e2fd8fd687f70c1404d88c10d061a1432f921507f62d745cb8579106e23b4473896711de26744fe8eb9169a17ec6698b8f25ae21849aa837b10521c443a3932b1b41334e29b874127410fee34286830cbe4854182860b10620fec783857911da23bc75c8cd321062d22669c831060a3c1c2bc88cb135e204c49a88e71222267447688ef078a17ec68587110e8e334ca199317156e2e4457a944f03d627eca1586e9064e3c346a28e810b3623747c7839e9a1735e46858828a10721945a74d0b870a0dec9798865274d0fee90a853707f61d0c3a08831078a0c146858b5f21062cfa685c5792242239c5678ae912223d0a1fdd3a100920c1434a86b51a1620a41a6837b07f54e9e7768c7d26954e862fd856d1e224e3e023901a8a6f35e40df83870bfe45ac3a1804b2052048c09080e1220a031c17a840f0a6d1ad61c286b51e21485690a8b5f26ff2cb44348b5ca42b463c2bc830526fe485459d8b97106e1a6c473897d12223ae45168b4d17d22be290ac5ff0af20c141e28831224248544738911271e21a4595874119ca2fa4414877715ce0d344f9538f967a2d3c5168be915f54dfe8c78579060a4dfc59d8b9715be0ee441b938998fa3e129bfc579060a0f14418912111ce2444980886916562b342fd80c106460d345e45301967a3e145705215a60247e2672c7410ada3392117c2f3045d230646088150d86410a811cb2910ce2c9a705c38505fa38cc34881a11c152a164018dcf0ff923064608b6f1706205481148c18136491c9e98815271e205432f88c122d64b1c9bf8305150a2e5c90a8b4c950b15e4182883113521214542516b870e18045e448c1902a197c460937f24b60c1432f857922d629bc5558ad516f22ddc06088370d360f1440988e712fa246c4b78ec9064e3f847e980cf0c8e115a8b5c57924b60c1432f9389157e2a0c5cb8adf106e474434d881311ce12144be891b12de2d3486c93710f161d0406784571b3a45241b4869122d62be29c4c579060a190441888e710ce25bc9c3cfd315c1230692d88c126ff2d7c5a9937b90ce2d72460c8c115aa2ddc58383c512fd2306182937b14862afc5418b9715be4d54588883711814dee2bc83051062259c433897d26c32b846c08b12a683032c4be8ec8a507002c007800d1325491e40a9292a42b121441b91d09e3b3c2450f4cb190d22cb2117c7430ff9069641f9292813701e45bf86c30135034e31481252549026e90a8cb10d2a01e4592830516b615e45bf8abb147e08bc305809b107e1934941899d12de034c5c68b9d2656189427081a5212a) (ReplayFast.packedGroup 6 0x141c4338b1d160e2bbc5a183c506a23c12283d2b91a9e2c4457c93bd0d860d449d6940a87570e1478882fd0e8617e454280491e750ea61bd8985015a0b6e5ff91f4844b07ac757420d81820c9a056c2f5081e141a003c2d70ee9001692380d7000e083440a80050bea02b4345868d232245ac3a08047044a37e4006827f08160bd41d691bd07a6257470642258d1a1a2c0098145001643b419b85bd20ed02b606b80050bea20540568007248e421c8b59190800b02b440a820d000e0e4c92380d700960014345868d2322444c85b898d044a0eac00993bf08160bd42c282db150a2084411912d088646f41ea83a9038613cc063811f0c5616f492a458585a6261a1d5c4a70b0a0eaa4c6d0b70726444c006840b04fe261e1d683b710ce2e0c57d8b1317ce4d222c2c14500160cdc20582f507aa0ed41698a851042208c2e1844301c6070a1d5c9c7260e274a002c815041a001c92380d725d63d6c0fa800500221614206840b044e07741d5862d227a223407985f90b7d16160028015015a0e4c1068007102a444c9e980d725d64eec09e93210cba11ec253854f0a8214ac3fd87111a8e42dc41688670aef2bec5898a7506a207ac1818dd88ae728dc53b8ab31165001640a80d7000e4bac7ad80ad248e15cc206840b21760a2400284f91efe127487c4005828a00148544573815a083400390b707262054889924727a6035c9758f5b0c5e4f942af93bb09f204f4990865d08f612742958523001e0bd49cd88010e22208c3d2912d076e15dc6a3882d0de62e844d544f9807200d42e340ad902a001c92380d709f217d49e9916b015a1a2c346906f0ae616145e940ad8b8243cc6328fb5015a4eec008840d01e525760fa8e46815b4f7c05694210816455a27cc815041a001c92380d727a613e4345868d20de15cc2a98585801a102c87b45538b0a17e42a945738d1a1a2ca10840b0015154e4c3899313aa273c94f898c89f3035c9758f5b0aa613e400a82851a6a07d425381dd2642089c002833689f3035c27c84f70f1e43e4a2d803889f3035c27c92ea841b035c9238815070a001c2b9868b0d1a257487e85f50e8e2f243e88d8308160bc483e931704fe08349fd53179bf205147e783b503e64c7a83ec04521d209840ec81d720f943f61c291911e220bf43a185f9009209841318c9f17fe0b3c106907da34a0eb24aec0d7248e0e146f880d70ae61a343459247102a0e148c88f1105fa1d0c83785f9009209841318c9f284241f22b9c0d7248e20541c2800712ba035c9238815070a001c2fa874721e62f242e085731f6a4eec206840b1b0541de05983d501913fde588830316222b7c70ac3531b392576975919105fa1d0c9ce455f810a020c0a1807d05d60a2428e92f68aa750840a2840d081631ec85d44f98cba04f4316913d09fe00d2003d2470812035c1bd8ca701e20d0c74880070d1613e49cc4007a48e1024003881506f60d0c0fb80d7194e03c474893bb1bee25744168d471c2a47548c88443087e0bd41db91bd17fe13bc2af86250c5e41dc5d089ab0aa52e8664889f110922f9c43393168aa72e842dd85530f4a33dc37a4ba1905216fc3888ba09c2b17d487e90f31e5e00324aed44100ce13dc8e2852b1fee41d227cc2c9059e0ed46fb8442800f035c923837b194e03c42048a6506863a4470a8d891c1e2ffc00384f9093a18b4312813d12ba197429185270a56154c50887d105fa1d0c402498581d20e044c28e90a6db0bcc10982609f672e043618fb298ef31dc5cb4337866e0eca837c4ff277e1f1c8374c7798ee47e298bcaef16e21dec66852e3882643da962c8050ff60b3417f529f86061a7a8eacadf27162be45a691b39022288a889cb4d08da49e26fccbd301e637e287cd3210c593ece38b8c1c848307cc1204e1586fe36247d98e1499932d345c48717183a33246574fb386fe36247d950878b7e17046328497210d422e2ef85e3159d303e2df85c1111a303a2c7c58f0645421e7da90538c5a444c3144fed86fe37c27d9c68b0d1a16e45ff8c689c2b1a2c34692c49b13104c87c4d31869e34c2642c0c1146931962df85c108ba303e7da862c94e30abc0fa49ed8b7e223431243e585660f923d1c2b30f45261664f8346921700d401b83468bab4c5c2674507888610f40b881c281af035c5a98b5f102a4dea239cf891a81035e40a90431216491c9e988151032026c1c980d7105a351c2bc8473145e2aac5bc8b7116ee42dc58387b50ef63c44181911b0b92421c465881311ce2d0c48f897d1376246c4b7916b181e4b8c56a850706a603546c08fd917da38547d885b1079a3eca239c579105a351c2e584730c82219c5898be70606349c4738b4f12de45ac9c340d79032026c92393d31216261440a80d716ee17545a1498588120dec1a2834322d6432c9dd83b51f9e29c46d740d78af2206404d924708120dec1a280cb068607dc9e98815121620b46a385cb01ae2614320886717ce349c5a7916b15c2432c0609201076e27b24c2d24727a6206404d840906f60d14065834303ee242c40a87db08422e5c5c490d9252a25f44c08c4f135e4a7c8f18719169a46cc57c916b18ca382c8658c8481af172c2bc87110e823fb424280d71699242e40c809b248e4f4c3ed88151b12410c82984210af226145e68a6f16f22ddc5838aef233e)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc8de888f00d107be32591c503de1892117c00508120dec653834304a608bc3418685273108be1bd8409000a2e8411781bf0bfa027c8de843e84a70b3c16483b5088606fc865422f86f6102400293bb174238146bc81bf0bfe45fc67b812281af2054002922d01ae1a0c342834f045e17ec3a0856d1052406c7ec82530716044c6858c4525a9094e3a08fd91efe094a117c34f000a035c34286830cbe48b41c98815045e33e4889858b18ed08be1a7800501ae1a14341922d102a1a543a193490092265417984ab098e3f6492790610ad6097411782b10f41131e1798743102a417c5e28fef045d12ae30590f7242e0a0c1f38bb7078e2b048b783b719610d3e00280d70d0648b41a785fb0e8215b441491c320350d3e00280d70d061a1410c865f245a205485b8cf925c6351c97584c7102a33e49474219a54612aa06bd22d07262054002834f0432035c94f80d7000a48b410c8815069e20b440c8743269201243a58cc907ce4cb2664d3490e8620549dd8143027a509c5e289950aca3b1c35f92d5104a0be413182b11c612f16179905f0ffa383483787a08e9743745a68b5d17020c0c55840d7800a48b410c834f1a8e2f1467c80d70aca1d2c664862f263a47d2664c565010e18948a6854b23d931a67658b448e97205483e874b0bfe42223a5cb4d16ba4ef42368579095317344a442198e821d2a06bc815000a035c981841327ca4eec91684a918d22e84a1390cb104a1afc35d834b0ad6188410c847908be00da634cbc519f220541a7800501ae4c0c2098d4707023cbc7fe8343019607dc6348b8316be3bb498990a1169d31a640a8c691f1a33e46a38f63133a307c7e88cab0dea121476c4c699a8e2e049de8cc8978b001406b922d0e864a8c9a4874b095615945e28145284e432c35e8c690c964b54107847905f235d44014bc58c5218b496a82f913692e869dd90cb068912ae8828ba0869f48b41c98815000a34d48e2931f131a09f43c884cf178a485c68f84ab222a4d0c9a49113263a0d3a9a4c74318814d0e69a89950d2a182c1d483e7078e4cb698e8ac0a63f001497180d7001e44145ff84ab08ee2e841a391150702421a951c37f1b114716033864b238948b640a918e985f48b45db8770975f1c445d78777269e4b025d7c585060630bc5d783531326101a926c5fb1bde35e49c74df98ace1ab48de8df9116201a2248c1d900d24f1c8e3924d0922360a821cf3b00b625fc4c98ade985f2ebc203899310563c1c9e088650ba225dc0608579156e29ec1e78c2e975f2e0457c8baf2545094e3a08be904a62654401880505a60f967f783e507593f668308fd908393dfe3a08be904a626543e388029e4b1b2c3af4ac196be2cf45898ae107962f8a1e3cb5d14862e5c55f8b3b16222b7c7bf8ac10ba20f241e3891f189e3c949514f7f96760fcc82144918ac212447bf932c80bb1b0c62b805ca62f2cb457f8acd260f15e48404e2b8d0a0ea2662c5650d06200c17d843325aa1af251acdc523ce4a0c8728e511e3603542e880c106a600f418181ff146912e66a38e2b09723d8c4ce8c1f198a4faa978c7b5097115de5c18b5f169e12142bb4e2b968a2c045a38e2b15d145b68b686850de11ad63a186b518820122263cb83098e2d7a975cb5d17022e5c5a6929525114a7e889834f19f221a492acb3315ce2cd47158afea3eb4c4c931513d9abe4f8a883c77b27c50d3e5c18b4f167a2c4c57d83cb069e0c0c7824ec79d8e17fc35b50fd8af23bf285bc6830d0a4c0a83ecb5d169a2be483e8adea1532ccc596911b1655421e6e28f1b23ce4a0c83ec579144532c6804904319620c0c415886916662ac45955079856207ca83bd2d527e141be1f28988a0bf020c04382d321660ed41d6825d027a1332821cb5d17c62b7a804cf2916213f6616588029e772d7c589897f15c13ca64348afe9d8f1af4a138628932b438c87791e723f239444ca8dc49c8f2ca45918865164d37e617692509bb335e41c381bf0bfe40a467bc74d04ae110a646c38526d51bc61c381bf0de13196326918e97af2e0c5af8eed26262d3c5c88d3320f2371a5d0c37f18d2327c1a242419222363a0f7c0490b0a23043e8882d14ee1c4412091bd00d244b417b8f7f04c607bc926424180ce13bc1208d83081609fc82f4ab3837e17fc35d4a7780b615e46a392c114ee2d1418192f094ef2ae49608c8c94eb0e1c0df85ff0239261e2bc8b0292bb182c34a85070c5e192c96a91bd130e10342058d83269e33bc3bb87a525ca21944ae4987a5aa25b46fd898694232fd4428924d050a182c00286950a0e514c3ce87770f4a25744e7cc8d2781271e1818fd89327219456d47d797ea18949c091c5130e00345eb933f055e1f5a4c6d2d52389261e92684ff10a2192c23c8a51142235d4254495d97062d7c88d8b4e91832e0c88390088a0f2e0488385068b0b230458945079d8e2e021d4c23102864f949d9807c8463020c0428f2881af050c20a8fcf25aa5042002c0d7248e001403c868b0d1a20542c285f527a61d041d48f112086141c5948afb172e2c4c8fc8aaf05ea1ddc1188be68a0f410c4ae8af90e32141a4aec867163a42dc5838aef265e1f1c55782f50155161640a80d7000a01e4346868b248e4f4c1d483ab208633dc6a7858516522de457d8b9716260d449a145859a9e) (ReplayFast.packedGroup 6 0x2c4c8788ae0899b21947838b0d21e22b6a264c6250a7e453224fc4a3227511e62b087d080c3016c26382310752021c40a922d08f21e6c00487a1276e05149f2862d0812152c030447980b6035c312862d0c960514040849f08be1c142a2847907f735e42fd84dd1bde011a1e3d38716bd0ea627e87cd19fa0bae96a86248463131c02d82310e6a0fec17580151a2a00340a1905285d7016c263823107f61cd432e8037111e41dc32582eb237a0bec264800f081a33c46fa42eb898e016c118873507f6197401b9077078e13241758bf908ba44541d444c98e6a020c13a855f07590ea61e3805b04621cd426383fb0cba223c31786fd102a182c38281ef0e161f2c0a1882d0d2a0ebc1f3841504424d241d48ac126fe21a459a8aff0af24eac36283031f110f1e02d82310e6a131c1fd865d111e18bc01b90770dfa205441686950c160edc1558ea10ffa20143e5856d001e0bac0a1845d27761c2c1f3841504424d241e38ac1227a27d4434897327550fee3e1898d04a709f43c8876e84630fec00a84c7102a08c402d9053028600349e682530e7a208c0fa82af225a463a13fcb3d20d22c4a129c01520a6050c006821b04fe4f3440a84b90abe094c16683ad099a0abc6bc81f5070a098441484c90091133600a89930a061894316864f028613321fdc4c7102a08c402d869d0f361cf432e81f1276e48b483b8067238e0f4c98d8143280e0fea37ed20d22750fee32e93b70e7a07c440a879b0c5a18a422e92d507f609d46ca83b08d3b08c4263881500b612e432e8039111e117432592d505d6020c2af879b245a471c8de91cd03e10ea65cb8b1116760fcc1e34231898e016c118869d0e7620541d4898d104246740c9800d279a0ac481b469d80b62054118869d07530ea4248469d8abe10348c7423180b61a7439d873d098e20548e2898d0ae2018c118896d018e23044ca87cf0dfa47c489d8a75210d25b65fa896d00163a8481b499591821f3c87790e3001e41b2460ca5509fe2942118c98d00c6205404182311c5601f48ab8193019217fc35f469d898e205402d91c50d3a38ac206922c8d3b157c9f2803709fe003c3e78a508cbb051432e8bf4898f016c9e98735098e1a7400880151a2a230404287c919c2027c6758705042208740ed91db0096107407b8803086610bc215882907664c94301499380ca30ca4aecb770b962d7234ec05b27a61cd446087c901ae1c14316849f0d3923069e98815098e016c39a855f081a4a4a3ebc279076501862a380608cbb316c6d9455f83de327c6058706898f4f4c40a93e500b61cd426387c9013e035c382849f0a8202047019293237a1fec2958624898f016c39a865d0fae20549f2805b0e6a131c01b888f1eb6157c0f7800f092a0bd43e58a848cbb016c39a865d0faf345400681432775197640a93e500b61cd42638037111e1f5c22e82eb0c5a1f2c09e87070cba0b2429585230ffd00de01b80390e15223e3128629028607bc22e8038898f4f9426387c3176e295409e8c668faf20547ad805b0e6a1c2c38287cb21660a240a18e3f07611f4624c919a8f43127c5d6474b902215e41068ad08bab0e1410a82f104b5162e5c78b1127722be22bbd27316ba49a45884537801e13e600684f8899b13349e64507969e2bec5118ae0898f4f941d49037001e003401c845a89731c2c38282d70fa912ae39e82150e1512465ee87cf0019116e903853887f71f54030434f8d8a498a129c7070436076c9e891aa845f19448dd8a390ca6289413e85d483df1c2c859870480f31cf42528c1300f1035e2a585470e09027e383854f0e1501e625280370e15016e002881900b60fec340807880b72054002805b0d0217c489d85c103de035c11790f3223e027c882840b04a508be34085c103de27b4446864b25aa46f422d83ad0812102c60790bb037e150435f40d7800a016c34085f10b82035c9168741133d07be0a1819d2775035e02d80050d0244ec23d85f10b820e4c40a89ed111a18bc32792d50c5a116c0a180d7181e463c9a48c2f19f2444c41692cd03de0f2c92a40d7800a016c340913b111a18b40a185f113da4b5422d864f0c5e11ec2e088151e1607049168c2f0d7e20b46a385550aca42ec10c841319f20eb41db80d703df33e46a3913d13ea26844528f63168a31a437940d7969a2e045cb929515f22b7c01e85e71fd5016e40a80050c16035c11781ef0cbe1a0c342805b0bf6334c2c28d831bf24934411912d076e46f432586c1037e410a02dc81500b6102c6c191e723f24394728928321de14dc2bc930f105612146ad405b8726205402d86b50a6e444c84390f70955016e34a85070b0a2f5c6c18dd900b6264c4bf83b7075a323414184aa83df035c1178005072620540f785fb1bde447c04f8253081a102c6c1856108621adc35f88290c5e4b540df8bae84a746f49dd93e5069e0eb40a1813d0fa21e6c24841ef81ae08bc1c98815000a07bc025911304a645b42558d35131a1e441a79217081a28d2255ccf9105a351c2bb84b925e22bcc84792de869f4714a2042538726035c117881503de444c67c80050b0a101c4158a7712ba094c2068a1083df035c40a80050d2a182c35a850703de103412992c111822ae44e7425392ba1f5a0f7c60b000a1a5406b88150d6a141c1c2822f27764f940a1813d1bb2)) (q (ReplayFast.packedGroup 6 0xbf41c1922f21d208447f581b300d237e4222819d02ea04627f5c06703e536561c180451b2a09825e5cb8d16fe2f2c5c34fb18af615e45a84f8d842a0bc41304f7f833a107a7b1ceed232a4c4c69b45458a8a154435f4d5d8af62db229bc5c101ce14da487c82905cb0dfc1c282e500123bac59e8b1307122b8459483b917c6243c5af42e586fe2c4c181838915c20e1459e834d16da15ec40a8b97231a0f2c31b8f85244a244417288e6921f2c4c1818b3d15c2002459483b91f0a24445de8d5d0196325440a912a85cb0dfc589830307122b840608385167a205436186c5172e2e0c5c59129079618dc6228b791f0a48fc48c8f5318ba286c5a7429583920ae414a8209121e0b92797c4570b4505761f381bf02b93c2e822832283033bb43348b5e82ff06040bf83329db3173c5964de995fe2b341858de894bb1e4452e87fc9d970ab41598440927f158449f4ec7801e46fa75fc2651e4939c64e38aca9337003c005800d133538fe2e78b569c7b17f435b4e2b920a2584a454e058af20d548e989df13ba32446278c9b199646bc8aa8e670cca19a44594df9836605726fac45d094937a65968b3517da1b147f24dd991de16c26e1c5e90bc22b5229bc00b0a6d34d66278c9b1bd2167a3d7c7af1a6936ce0ed82209b2b43a40eb82289b070d545864cfd916a351444a8cfd01b23ec26bacbc7112a35144708269078204cc1d04665891619926adce71026534d61028a9c9a3f399c62b8d549a2b00c4016909d14cd33f645e8bc701b20222332c6651e7d33de108809e975b33745d68b8c99bb1c9c3918af699a733245c68729169133263918725169532e62368b4a991b004c6464cb18bc22c72646c493232d19a6334905687770eec4494c7790761b144d44c5b894a1c3a171c2e32889230e01688c2988b1cf426344bd8af2277c4ee896719961b3c79f84bd1f2930fe21e8443237a0acc0b883e29867220c58a4c2f8e2a1ca45a24c139242333c1988cdd1e7d303e36288828cbb1cfc32e4bf985f61ff25fac4ed08812b06560862c97bb011412e4bd786fa01149b64bc598a22a3a5d7c04520352eb63958af4974332b45c0438d871a096a560c54708ba414a53bc3831c7929565c783c5164524de49b8b1e949b1b145c44a3586a22c3a508cb1723c62c62428c8510c4a18a427b8137176e29324e7d1e316a5267e0fb8caa932b012c08c497f85f2098c15887fe92db30fc25d4937878a2e02460c14120a51e863d0800e90ff06cc6e14823970e1dec5c947a38e521cac574469d9c3e140c82980652211197610a87088c47117438245d5a1960d2a2bbcb19267a2bf22bad3a9163d154e44780d70c59131e3e78ebe892312940f7442f842e0dfc1d5d0eb1bc907c6591887f164d018606b845d03dd00de3e78774801301840f8868500b6002439a80370d1a382c0d08143010645241d587c3276624da1d5c05b006e00240f8808300c21a14346814303421cd470591490756223c40a865f07ca32741da83b703b61c2c252916b1e7615dc4338b53160e25fc56a43e5810613221d5c735002a088438387c3099107c602d806100121cd444781f10437345400641f1806e016c004873500c2223c0f781f10d2216dc414837b09360eac250855f0cba23042a941f1911e07c4006842e83e31f2c17a8d051c1a1ab4928409585420a22004c0610012205434291908013018401b8009102a464402d88150d021a0c04a873d0e761e8c0258bff220a421c88586f0812b1a0c2af81ef09221a0c263842e8013205402d80950e7a00dc030800910464b9c98d93cd14e244b2004d19100b6025439e81f10f361cec01b80610d021a0c98d840b238e00249db84a51c9232e2004d2d5006e016c0308683263602543cd80090026086c380845d07c912fe776850687cb00dc02d80610d064c6c2058681012a1cec39e804b0cbe4a6441186f1099a44b483e83b710ca3cea10dc40b1c92117c31184f325ed025602d8061111e157c98d823119720ea40f78037012a00549e6821b076a0eb430f8623237a1e6c538838504c212fc03c84750d0215d4296409580b60184447855f263608c465c81ef00721a749068495075a016c1188cb900c200dc6bc80950cbe0edc1e9935f03e63cec97985d510ca41f201bc06100b648b439a8815111e00dc68a83e5001900de02d8061245a1cd44478815006e1f0c75b83e512d90fce59d83f31621263658189870b5925b62af84c7235500de02d8061245a00dc40a83e58d0a4a4a01bc735111e20542af83e5006e002c460c23119710f9639a888f0abe003c3e5823107520f943fe488f8a9a154438247d197221c945a747a3a06e1f3c14187750c461e8c19b469d8d2248340f7465d8d2247ac0f744c9a42a0ed2263c7cf05061dd465c84ff007110be34293af001600da1d4c2cd05921c1a1a7cb9117163ea45a74231859e0b4c3834061898e016c11880610e6a1f242b280d710061fec15682ea80c308c4263842f0992016c217873d0e76012c388922d098e08c424f83a9102a0184042862f0c964b548de8279075a1024378907d099a21945c59313069d133694e847995b62bd45118b48885f131c916805b0462127c40a83a900c21e6c00a809f01ae35e4108821d03ae076c312864b25aa341c8de93c708f20ad41f3907d085e20a435784cd16be) (ReplayFast.packedGroup 6 0x49fa7c3c4991ac53c6e5688aeb14462cfa763c72715d92f763938af8871b2f741c64e5185420c026e0c01500ce14a48c3485f8bfa011442f4c7581aa2fb46c5909e98ab20dc59e4bff805a00bc55e8a5693ab0e0c63a49d39206224409782729337160477e49838af619c46e049418ce23e1a29ccb4915b62fa457a42db9f0a271c57f42258d8623aa01cc087083900ce2368ace801b47e4005c22521ca315478d82db1e324b8c006800f001600e4019886b10da3b1c997836b0a72266c39581eb0d8a207c4ef8c910dd211840808c1d250514e616d8f1910d63b1c11290e5001a003c00580390f8614e242ec3250642057c14f9048844b0b6c78c91f9044a21bc8714225a3f2315478d82db1e321c7c971836b103e27944ee89af177a0894403880b128239446cb885d17d52506005800d001e47e411288351282470481f89d3210e260c3778bd328f90896006800f0016421c4c182db1e32315478d871f25c60dac40f89dd177a44145ff822513aa479e0ff9258844b0b6c78c8c551e361c7c971800b001e00341b5881f13be44145ff83e7044a0c0c9a351c1801e002c006908713060b6c78c8c551e361c7c971836b103e27944d791f9220a2ffc4cd8dcb13ab36ac4ea508785b63c6462a8f1b0e3e4b8c1b5881f13be47e441b8305044b1b0c112503fa38247e26f5c35f03fe43426e2c80f060e0c2444a8e9311421f0437a4dab88120d2a4e8c83913a131568fc84f921c60b6c4378f1889f30b6c78c84f9265e21b48fc4bd389ee1e4c328824f1b552aa6318857b18a913e60078aa9002e479c00584f89553005c8f38681155240fc8728deb25060b6c78c92e317a617cc6e2846d0af631225e9c01717a6479a624c5ed0182312281fd03f1d8e0034007800b00722ffc39c870aa07f4b9c8fc4deb85b63c64006800f001600e401991050bde171491f903f10bf15b43a284dc802f47e416d8f1925c6003c006800b00662ffc843928325d6439400b871d090a0bf49788261069a0ddc1c1881f1ca237144f289dd01aa26bc5de8ccb03c237ac42f85b2a5e3421c94182db1e324bac872871d25c600fc554807711de279c92b881ea5d70b6c78c800d001e002c01c8bff0e161ce481f5087801a003c00580390066005c17e856d0e8a13648438804802f003c006800b002e4b9e16d886b1e31470616d88631e31421e294847685771ce415d47e191f626ac11a87e11539419647785ae85b747e4006800f00160b6c00b886520c9377e18291c098c725cc7f14bd3801e2f4a485cddf060645ca16dd1f9001e003400582db21c621a483248758a52019c96242db97fe003c006800b00660b6c22dc74318c50b6e8fc845b00122aa441a88751216479c33891e725060034007800b0af60b6c728830325c600e4019846d210e1bc4997863125f627ac36290e5133643be39a8eb6921721d4941800d001e002c22d8009155215ec78d8033220a288c6e283870bf205ba43ac45b23f20024554800d001e002c16d8e51007200cc7ed916b265e1a3c6e286311afe479c2fa93de88b70b6c72891f9001e002c006898307fa3c6c1a88039102a43bc0f58c2312222ef472b81ff21ca1cd422d42db801e003400582db06f6242a16dc00d001e002c16d837f25ce371406090e306ca00e4019887523ce4bac02d92f11fb617d434785bea5e32aa42bd8f1b25c6431494152eb801a003c005803917fe1cd43854875801a003c00582db06fe47e497390e3007200cc2d4908710ea3f6e2fd8fdaa5cf0e0416d52e3a5c61724006800f001600e4019910525ce479c2e585cd0ba24cbc9418dc51fb6005c9788121037e4bac87153038b360c92978d2e3001a003c00592e723ce17446e2838721c600cc01c85c90b964cbc2e692831fb6005c975c87323f13f6e3a08fdaa5cf003c2e48bd3801600345e952e39e321724006800f0016173c5e991e6a59b018c13e9198a5972ddc34a9292a54717bc24d85c4a53f05e432d52998c822e5a947c0e701c6086c01a52698b7a067c0f752638bea495624d873b24a316fc44781ef033e170a8c9d1930e1547be6598eff01ce47ba927c81106da0c8a917c33b125e326c1f3891307720c140ef839d0646099490ac0b503ba4cda903c9ff10c1406e80d80851ca6473635b86bf02e607028e3c4e50f6e1d728e2c5fb1bdd0ef63338b1287770ef41dd51c3972e198c5b54db788b236da8dfc57916a541861d983ad033241828b6c4a523b6021c8b64de9965a15e46f44eeb9dd64b2c9854e4d9c9a2c428d5cbe7172d45fe8bf8860a3372dac3bd8b64a32f11b45a6517f8ce24dfa69bc46d1a6d45be2b592c4a2db1f248f6515790d22cba8a6c637167534161d48d049e071a2478151498be24a4a89ed0d7020944a6419883516c9292e3c18a4aa2271e04878510b879643c640a8b96a1bb03042f385a28ba7174c5b650bb842e45da641c73b170607ac641423988fe120c5d540fb860626744d38bbd11fe246c55e823901f60c9285bd10116d618c45bb508ba1162d0c2f38ad4a1433a5c1a383450d121a1c64f509d86aa0c0c844c7291ee541be64d89671f760ca4184906d978e0f246a2505f952a228282bc73d085d410e06b8502800f3bcc0034ffd9dda168a7f5c26104be0bdc0f94f8d808a0e0c7c682fd245e43a45ff81b31fd60abc2224feb808a))) (q (q (ReplayFast.packedGroup 6 0x1f9c3f587e90eca00340cc8429077e03ec5cb882b16222e040c981a107ce11141a6841715f210c41c28b9288630f9c5c08b11069a105c57c838315be1c5448e81e1019a24dc5f889e5103e4a1c2e48430926f1c545418abf02a2287a48ecb810e2a247c4918927192226bc4f491a9174217b440f846108f62d342e484d4882f0c0c668891d17d503ee3e1878d176e1e443b287c70f8a00343c78429077e064c0d081990fd21fac3b3877701f624dc65d8b29082e0d345898b83155e2bec1c1838515c24a140b4843125aa17247dc8b6c99771e343e387670f861f1400681990f1e1d9421483b2926f111441540fb8f861e345db87650f8e1f14006878f08520efc0cc8767126e03ec415c3b3082d03ee4158193034206643f587a50eee0f9c2068445069a353c07d8cbb13ea27bc48a8921189624b443088630d8623ac3168f45070a34245b44f45a21e2fac5768d098c224a9265dc34d10561fa43bb8cbb070a0f1442492810c5e05a265dc777197620ac3bb83c51092219c31790c915dd32ee1e289f281f70d3457e8863164a0e141c3911115ca2b2c38c8cd103fe03ea4b8c30b1fca395a49bc19303421fac7e8840d088a2c7c4b8882b0eee24dc42488670c5e43245b74971869a27d448a886316fe0e145228af0877f0f9c3bb87a5033206740d08411082a32ec4b88d09077e2e0a4b8c415082240021dfc41507ce1ddc3d28199033a06842088cbb14d2342459e83bf0d860c143168b6d0af618dc4b84d098822064c0d087e90f4a1ddc434929324561afc2fd85f1215132ee5cb8b81164e4ae43618b3b172e39047ae830515f20dfc1a3862d03ee2dac2bd88cb11d626bc4ff86fb197645fa214c19303421f9c3d287771d424aac864842908224a4a214c3b707ce4a149979293237a10a46a788290b92463485b884913ea27bc4b98c4b266e15ec473859f1e8a218443386711a122eca99bcb6110ce2db2997d18d172e2dac5bb8b811622198c43086c313fa15eca11532d8ede152c3b94e398f9a38e2992c1a1001934ae1e58d2aa63f0ddc653507b882641ea98ec63116d93d8e5c88b8b0ef23d8a840c3b3075a066420e4f1d9922313c78e4be596a62b547e98be521014c6e1eb83ac9c2b0c0c70a530f9792463a74ac28507651b363668e94a61710b48f452f589424bc62df868724d3170c93485bea5d7341c35b52e78bd22b6a6e1cdc326b54b8e5df86c0a51b223c0f745b1a4162b742f38b4a80f7021c3e6807a8a3f147c8be85b0a4cf2d0c3318b4ea053067c8145257881a0eb28aec7cd21ff1f3c0064fab881a0032709c0690cb2383617b9464847f3834709843d05e208fc383809f0fa9384e0c992af0abd3836222843f047e3eac3834d4b8b8e170424d86089a1f06846a54bcf836e457421f47e390d62d9a040c7a9171901fe39c82fd04b501f603e808100fe00322d8c7650e0912ee8ca926689631f0c3c787ff08d714643b6408b8f1e15ac3fd4017802e49843e187390e0e005c9308e41250a1f0c39c9019176e1e4417e8e0d1006159410a800d01161c12225d1bd081a1102045c08b18223bcc8de840d179d022e8bc917c802f2e5400b87c30e721e343b7876d0ff6297480c8519251a2efc42991bb1de63e9200bcb951722221497a8e1316264be439184b103ee0854108808b08962af449389e9002e173c5af8d0f1ea5112e108821501960cd457080d516be343c9514335837e1f8a045c1f706061c8c5618a87148e2d3c8ca846b0bca11ec40f89df13ba32446278c9b177a112c198833515c20f9c0658383037e421c2218ffd048a022a258cb95110a4bd47098b1306062e4439192f915862a1c52384b10f9a1f3c006817d036e16c423d870b0e7e2d3c8ca85e5103e277c4ee8c91189e326c5de8ccb0976032c0ce819f157a46742258ae1070617cc21f903f16be3bb47fe83b70a0a11f4061832103a607b467e444b8bca0c0c06089c71bae286c0b1844a897712ec91f85c689772e545a785e5103e27944ac89df189e06dc5af8ffd20263f8405a862f15c20e0c08c803b04ae12ec2218555034238da2d8c72308d645dc5af8eed0b9e207c4ee8ccb0b62032c06a8ae10fc717f453b446b8e462b0c5438a4708d512c63918ac3150e291c387870708f61cfc235cb4f232a179440f89df13ca3244627895908d612c43f18ed51a5a1b946eb81ed02c243fa709c21706ee480c6f2840f082243ac00691f10e7e4f3c38784a30a8e15043b6884b1c6d005e5ca881f06da4be457082172506498497a81bf2476480c0748b5f24ae374400b91f11c261c3a92bc34d0f26289432b903f0822495c8f893cf0e1e150435e5283842e1ce47d249cd95f62b842838369139949fe06085e703d60d441818d9d189a30f292cc3870bf220a28edc3510e653a662fc80e90b863a642e04e7b907e2de494c8305078a20c45438a4716be3bb493a926712de25e44b98ccb1296246c4fa8849250a46448ed805b17064bec5b68e590d9a1b2c61586cf0c2a3e6c78788950a1639ea8edcb5f060a0f145f38ae1269631e482b8b1297cf1cd43bb916b17ce1f0c75b876d0ff611748ed51c19dda2d7c1e38be526c1441631b8b68a1cb1f2c3e4800ca1c71af435d856d0c0d421e68785c6a09319c45b5503f947a10fa63dcc7b09fa1a2c312816d0f9a38bc5058a89144a) (ReplayFast.packedGroup 6 0xa2e030805b0e7a31049e9424d8d024bd464a849f0d390506030805b0e7a49640a0421592c632820a0c81500c201e402d873d1af2464203cc05b0e7a35e41c4800905fa4e7470586250c523b8c4da8167001a06644ea406180b61cf440a806100f20e1417e8ee3017203cc8e28e0b273a18a43128df7136a110c0cc800c81e73c4435a86028173016c771905705fa0e14788873d0be217d4670939d00920034542845b0d1a1c0c990862880f3018402d80b9028201e479e91dd0d1a439203cc05b0172415c030873d042a0bcc03c821501e6093403082f300120be4145814103b90856024814100b602e4030873d04c2085400a8cf704361a3411fc009104a1a742e0421580b6491c2f88681192a1bf424f8d588283016c05c905700c21cf4108821500f3016c40a807919c248348a4926881e7016c05c873d102a452441440b980b61cf4004881501e6012405c837f042e3ebc68b8767055207ca05cceeb01722ca45708b97232a2d7c63c8b12817302e46d0937f10d20f145668be315fd03ce02d8009102a4d3c07992930bf6415c9878eeb01720d344348de8817302e456f40f380b61cf448785fb225502e65268b27268a2d7459d8a99162101e60088079001a47ac44780b880f31a3403c40b981ae43e203cc013010a2302030c0610026004402d873d001220548c8918f070a471482b8829009217c403c82630172223c8bd84b881730bdc96a91c500261cf4166862901ae05042484079a34a08fa030c05b0e7a205403c806127a603cc38280b908b208543d093af231e0e140db82cd0c5a066422142cd85ee0baa079c05b00f24f4c40a873d01e612ac10a83a9092a01241308385231d03ce02d873d00c200249d787d5010a443203cc05b102a1cf403e8cf704221c1c3ea82cd0106464402d807d04221cf403c85f122ee325402480f306fe098203cc05b0e7a01f467b8079238a463a030c4f300c113b6222843d032613b23e8cb910fa246549254de99bd22c526ddcb4323b62c1a311cb8b172236ec57d406180c2188c821535b89421c12030c54b0faa36940418060a69f2054416534b966a20cc59e5347a2522e2c41c8b6c844f0b5411353438dde1e943b28d4713f14d065118aeea67b2b2c58b8a2315c94cbe4338aeea5730bec1528e4ea50f2b7c9438b4ca55702140db868923394a1e5118af89f7f3efc5a2523795be35045bb4aa986062aa24eccad316c62d0458289d915d948be7f1857b1f1146e627291b8a42b0c14476520f87fa25c286ecac708da4372731ce630c2945fe8bf8b44a3f7195451e434982160d227dfcb3315e22c7c1b18fbea3270fa44b8517f95e2288c56b5179989a36728bac57b16c5457e2bd8aeca2a3019c031865913ad452e5af858116d942a621c81b320df1d944004e6d96522cf457d8b831cda377a836cae31592288c58050019eba2c127e8c2fb20153d765a08aed24fe2b4a7a2cbf118393cae44191749d1b021404187d89d0b0c145724e7194462b32059c0b300f937767388afc81d705b41d7403581d600d22bac3fd260908966a78915044a15d24b1c5f50e76126c79e89098aa249a203ac53504e224244b180750cee3caa4ded19d00ca05cc8a540ad810602b240dc81b137934263bd8af2887710ec68482a1075934268e78342903b3a145df481b86da2b1c72f81bf1cba0d3440d8afb10c621ac57c8af5197634240068565103a102457283051d0a2efc6ee86bc9d0b0f748af4ddd8aca1a0c2a88aed25fe2efc48e8ae91bb21ddc3c68c1915e53766429842b27a920761a68e5d1cbe0db45638afb10d62bd40df8cbb10c62be4684800d0aca207421f903f07ae19543cb8fa115ca1af42f9865f0a92154457590630eda2bcc362869b26820d12684c1bf082240fc32a856b228e1af265dc2f5246d2b0660e89e9863e168a4decaef10da2bea49bc36b03d6207c4ef8c9119363f244d18c1d162d24760df89138bfa1b02443c019218641b4194487fa3261c123f3c8f11379184e4ed8b0e86bb03541ae91511b0117762a886908a7b10fc22282cb060113262a6819f00190cbe39c9283042e13241d5837f06fa0ddc570853d0696032c5ca8b3d0e161c1c23d90e5085203c40cb819f01d62d7c742807d0bba184c594888716f239042b686bd065e2efa309cb5f17161b14182883b1dda18466ec88ec8a7b13241d58377167a0dfc5ca837d069a4a0c5c586c5042e1ce41f3870b0e0e027c2af87a51bba47ec0cc8b2925b60c141dc87e710fe4c0423d8b8b0d8a2b0c5438a47122e24444dd892d073e0e74137826904da14f45608b6c8a7b3a342c386110c2614f473f85110eb921fe1dc830507ce23ac473893112220e74489832304ca077c90a47e7869a48ba1d5c2170e720eaa264c739042e1c2c2508b5f092a2d3c38390e51dc6005494187e7167a415c5ca85d9172a1ca4264482b86fa483a3f3c2170e720bf41bb8feb082201fc02491a510fd13265c586c506ce207c4ee84c916523bb444144c99bba0d2c0cb84c88ecf005474247658f8a1f1c0064465a2f23cca1e4d0c3064a0064194830907923fe2218c36303d61c643618c911936334437490c3064a1454233880b102241ba214c19303220d2a01cc0850071105e1a88416877f22442328892871b1d141c640fb8f1e2edc3c687770f4a1f1c3b387c50f86)) (q (ReplayFast.packedGroup 6 0x239c2e489111e22444470a52999a9e0304473927792de1682935c05b16522c7c9359058a4db2bf43a38cb6a4d72c6c2bd86c3070e2ca472d926d162e1c5c236926b163217e440a8b27255218dc7889111183a25244ce85df11ce2c743a38d4ea4db45ac92fd2a924bd49ae33889eb0c6e497e40a8b26a0472054811524b83ca44747dd5227837e0de4221520d8b9a269462e8d76a3ef166496d8b2920b247dc5948e5b0c9a4e044298a3d07ba13dc2329377230947de40a8b250f1a43e687c8b22a12f425c56551dd90e62ca2785c80b01863c2a8edc217069507a6392878503d23b528e7cb1d239e13e617e856d0e8a324c402878d0f3229045248169037a1544727844105b213e28e7c2fd163a51948db89df1936313c6488b17159617a441f8afd143a2a5c23687291bba030470a85a30b4e07b4406857b1afa058c19e51b7a82a2c5c8db91c78e52207a8dbc35515f9462e34480e7254545de1c19226a0ab087401a4c8381e6460459441f1a0aa167a079c5a9253620545938cb715fa03cc31786371636016c82b917703e22c541bd80af267a17ec64140af80b617fc5598cf7037e1a0c02581230d8246dc057517795fa205459386371636016c82b862f196e1cd489e83810bfe20a289ec735008e4cf47ed85fb0ada342c24c86b71a0a06548c240f3965216a494d8815164e32dc57e913d10d24aa458a837b143203cc99e513d902a2c9c59485a9253632dc89e8da083e320540f8513d96524a9c6bc87110e6a45ac9a48b1f162e4444361846d095132de65b913c8d1f0e044b185f901d23a4402d85c31d2e15340d0868ea2c72b948fe8b22a14b032c852514d90da2ca289ecb29164e2c7440a886d164944ae18480bb06494476404880d10223aba886cb27102a2c9487cc86b165142f658a90a19652419621090599b4220548c043bf9df61b9c37281e5077d061e0c3818d26293fae48a8f849f9717bc9784faf8be63a5a73cd13d0b4135d641d8d74897b173c25e4e058b9e38120b7c96302dd1f8641d8e788e271c4c3f04a758b5229d2624c5e91891250636589408aeb20cc2ba4db7802a36da73bc3031ced34ae40a947e8f5f0d9469546658d96471a2e5c5cb0cc90f9609f83e4829f1c4c99541458f862f6a09cc7130f5d01f609c807c827f04fc03e40ef81de01f2062c0c500f9031e0a2807c813b027403e40138026031a0a4c01302910536009814e802300440a64f778022052207ac01101e903de00880f69ed745345974f3da3ae012a77bc67301b63e52774cb6716d621945b64e0b96d62ddc3308b5c9bd3038456d49259f622dac588935315be2d7449280d50ba219c48324dad8c6e35fa68dc1bd1eed0fce1f98b9699c715ec5974b73816a032c08f4a75a23a497c2d78d3301aa2b3a534d29916f11d363208d4080f713f403d44c7898e1d32232d2d508c916662cc8a69164d29962e085c70bde129a530d3b323ee305a3a6c00d0f9a33aa117c5ef19c5063e182830316462c34058c4092636276c1eb912d087a10fc7118e51054201a46538e0f016201f4144818f0f2608bc09d42579b0a207a071c72b22c5038607080e304ae17e42ff8b5916e62d2402d8b670cc22df431889ea84af205412b8829070e463a0b7c0e90702012c991816e84af463c1c3874d04ad22ce074838721411d365c88b8f01c62d240708b7d2322448c5ac874781d2428212bd18f161a46440df83870e22038402d8b67171e18dc8c5857b01c62d245be83030e9a1b0c23688e712ce26744b7891f183a169418f80b520ba29d412b80cb1f96110a29cc0cb1579038e0718b6701c2016a21dc1ff06a21c647b540e381c62c341818a65070e180425680e116fa03e429c882906a21c4436181eb102a2e3c417857b1a4a204c4228dac81c720545c7927101c2180453280e30e8e2d645c88af5070e20545c78b7d156e29ec51d81bf11664aa4204843b0686110c1e991ce916718dc338858103d61c6441786c3060a1a6c90a881311ce26ac478891b133a07f4a2786171e1a27eca1588b1825a22ca3a3c387102a03a4850919081c729948e2874716e503865c880e316b237a41c08cf7253a2d242e6846d102a2e3c4338b730bfe415c02580e10b4602d47cf918e81c32e4440a8b8f24d637a41c080e316b22e4467b8b49102a2e3c4338b7320ae2bd40f585ff10521c444ba8bf1183a203ca0f8b8512f2246c4b78ccb009617346e881bf20ba048405a80cb01c247c41938d1b213e031c1db8a5514c222c45b34de9930a2c349368b9101c62d641c3929d102a33dc5a485cd24ee35e439e8af500960d4482e80b52189356662b8eba84830c0c0f588e70481349618181eb1dd133de3008c838e7620a2071d26312c62c342fc8303245a0e1c40a8b8f19062bd4025835103d649c40df905d024202d406580e3064a031c4888175177a3f2c21f4c838e7a1d1c6bc8b7294cb2cdc5c88869130b20545c74963870217e474b8b9f130a29944b149858bf22e7c2518e97034226124b1d20d0b7a3782460c63108da1cb469247d587121e8639e88288e8f1a549e9470383be3eba37ec7471722320c57d469d96de3bdc5bc44b98ece3faa255d0e50e11124683c81f300ce402a1ded05915920d9457f42eb960e0ef4581428b8e7a3102030c14100c22054145934925250b362fc80e72179) (ReplayFast.packedGroup 6 0x1cb48cb8c1d134a2fc462e8da11bdb364c7788e989b432d749a285cd0b460c5c4654d65881e10440064afd95fa2be41b18b3a990742dc4f54afd9a121dec1b18b3495cb2b9450e83691a112b9657c836915bd28763bd8ad886bf0c2c1af80e294231cdc2b187fa932b26540cb8f76932b4e540cb8148926f128c2df450f85f24592268cd45149607b437643bfa1d60d0a02ac0550a2e143c1df8ebb28d10a7e14f8b171b4211b40798b250e5220fc50885e5143a2a5c594886d10d6460458e8b2309a215ec94d8b1b1ed2193412785f316422b2c4c880c1103e277c6488c4f1aaa1f4c19e85a689a303cc5928b2910da2c748fb829f162e11b439485e5126e2bf4268896f12ea313c5f889df103e320c58f86c30dd20c5447344d1926e2bf40798b25165221ac591886d163a460414f8b1708da1ca42f2859f0b4618bc05a80c1159637441bc81bf1e9e32ec8c285651c6e197c268898111de279c40f8c83063e2c7c3618bf10dd113460798b2923022c944368b1d1e9e2c640df837910d62c8c14f8b170bca3e5426880cb23fa265249bc0f3164a2ca44368b1d23ee21ac5919181053e2c5c6d0846d0e5217941958303236e277c62789670b3e1b0c362862f163e2c843e18ded22b2214c39c83b7126e2b9265bc5f31f9528460798b25053e2c5c39480f3164a0a7c58b85e508da35945088cb69acb030c1aa8303103e277c6278c9b216a169a508ca11163e03cc14f8b1708da030c59285e515fa2ca464189df189e326c2d185a70af64a6c0b18b1b249e425a641c0f3164a0a7c58b85e5103e21ac8c0836b22c5284614f8b1708da030c0798b250bca320c5658cb7142226ac4d78c4f13ca168c40f91d325360d342f9926c942303cc592829f162e11b46418acb0d861bbc40b80c30bca47dc50885f313da2c6c2bd909d0c722bf4936894906fa44424f6c64d0d0227b2641c0c30bda336462489df02c6326c9274c438be62e7a508c6c30dde0a7c58b846d01e62c942f28a9716324a6c50884851892168c655896f0586332c47384d126b214ec18183090316230a3dfc7bf1885296e1bc9462937b1f0c7d28a5d1de524e639c9018853f03cc5928939163e0a7c8a68b1c9273320c0798b250e6e43e214fd1f71b42320c38880f3164a1bbc01f8b1b0af62ca48c0906510d62c8c3a2856d15ca44441b589bd163217bc14f89df103e17a45658fcb1a72247457e8d4f0d124d0c8ad429f81e62c941b5857b0d8647dc41f8a1d14b6324464d896724963344374912b1a9e119c7e58895159624e40608d2f065218e414f83d0937b36840798b25190647dc594886b16461d14572836b0ada4604377803f163615ec3888a1d152e296c2e789bc99072ca46b28b1919062c7c0798b25143a2a5c52d918110c621ac4368b2716462c742b691f725361c542e78ffb15ca0dac4dec9bd103e24744ef862f177e313c7dd828d1bb93fee2b68e4309f3213427c4d65996e2ca40798d652301391e0df89d49acb3fec723832b0bde47dc6418b1f165203cc59286c30e2a353c6b28b271ed22c6c2bd896713be207c43585e916462b2c2b6891d177e212c78a4ffb8bde03cc5928ffb069a49b44c84ffb95fa17bc8fb8c83163e03cc5928a9714b642f47e58acb0d861c546b28b271ed22c6c06085e90af6430469786d513be18bc31c83091922313c64d8a1f1e5e1ddc55083289f970de43a34ca18f1222d2484cca1093624245da4c83990632dc7c7c49b1f95320e0798b251632320c19590bd165232dc34a91f71c8e218c4358b27164615b46a7929b0b9e3e3c57289bd01c6247459087c322b53e3e0798b25239e21348e44e4781e60d5459246db8db640ca6eed0470b3e3c247fd4c83996e2bf458c80f3164a173c5948c831bba374467592fc935b103c4d64ceb8ada34148728cea9bbb2c6494d8afd0f5e26f45724da1964e359659480f310c62c924decacb01e62c9454b8a5b13220304395881f1a5e277c6488c4f19363f8428980248f5f085c552837721d51c0e1bd882881e703cc591925f221903ce85e80f31c8e1cd44de8f1110522b94888838706f62b2c57e8e1524fe246458b8c5d24c63f4c58c40f3943a2a5c38185fb0c0217d458e8acb163203cc6b288da8e071c0c2ff90228e07205459389bd1c8e2b2c02490230be22c6494d8fd312f2246c99e86b5162a4d743d787031bb935963338b28937b26f434a881527252ace2d190d7020526f658e862f1c8e359439a873d0e762c8c02589bd25364cf46d080af8bfe2acc0df838702421b04057819f0a861a4a4dece471aca1cec39a8b1d0c5e17c440a8b270c6e2c6c340849f0d6e26f42b88519263136868ee8b149acb2c743178d65163217c440a8b29164e18dc58d8c951f1e1a042f893970d75359689e8da10bfe428458a8d65065603ca6b2cacb0182012458b85cd0af216a47238afd1a9e0d4c06a8825267a12e423681f71ac9368689e8579102a2ca46d08d7910520e1499e513d8c5e391c2fd8815164e18dc58d8b2924d64a6c8508b151af2471489e92a6a4d7126c34085be82df17e40b75023a0462c7292fc8651651391e65b925f15fa49ac02d8b1b217a391c2bd8815164e4cf435a92a89c8f0dec40a8a191c8d497e935805b1652396c58f8b1b15962ca48328b1524be0cac2bd86c3102a2c9c31b8d4f2532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1584349403d9b464ac452a824d130a00f45c5934f1dda0c0c26691c50c45133677687d0807b261452a84cd049a00f458987a906f635e441485fb0f5e12fa6d1c24d21e1362e79f8f5112f932065af8e9d1625295626687a914aa0e1c1bd9263070a09345a78ae1162649fc57d4a55807a26142f88828930b2054126926e92d3030469b47a9902a093495944cd899a093488344cd972209363d489850f52038455c803d2586215c938824d06f620a482b85f10bf61332126d271107e03844b48ee90012295497985f1049925a65869271258637a42bd86371afe3c1c93185f110520e144b44bed92de332c84f47a98f522054886496981c211e22edcd8b17d900f640a8da3007a3d8c875403da1f24b047cf87110f522d2401e846d14f900f64d2895b2322368c87c87a90bb62d64640873d15ea3e7c5a48de9007a1c44340913b08f63e022edcc810e7a43e43d48af51f3e2d246f4803d156e29ec3dd87bd276a1c442d485db10ce507c4ce89a5253a332c62e895b08da31bc04b8969211944369e18b889b47368c87cd3c51711368e9da8c810e7a3e7c3888da30f522bd45b3941f17e225d431b8b491bd215ec23685e70b3d368e640918f1f3e1cf40258afb24de2db45a78da3134a31746ae91950c6e167c2d285e7016a2b841c3905c9b47231c5c84c81a1f232046d1510799022e0a87ccab917213e7e39d8ab917221cec55c8b8b0e762ae43d38b829ec71c445c88b8b19022e0c39e873b15f6012c362919110424acc46381eb134e246c4e68d931f3e02d47b150eb972232045c1873b0e22018457d8815001246547d380f29b472ae45c145bba5ae2e022dbc3c5138d00162f8883f232217c488080050c5e17e42fa87351b463e943e18eb7220e16dc2dd885123c9368e2f88da3220217d42fc90f9001203cc9ff90eb15aa2bbca428369078a3dea883d0f9107e29a49ff928b10ce2b5493f8aeea1f3440441f927101724a4a875c83f0be2219c53450bd9032392c38a801717052fde5fb83370c5218ac2a4800c97ef050c5fb50b590661ea480150978d0e003282ac4851655406e3c28bba9f4f2e5c58992a117213da6409891b1e853bc61db83c5075a03ca726c2d926992b160ff8ac51b2d386e2368ae898771b0c2368c3b242936861dc8be29a13030456b4c5f96ca2b6457983691f71315e236877b2452315c53e4ae581822b4a53cd153203528763448c5e85871bdc16186f2942301942b585271f8d00d601a9106935b471435a488185fa21662b69164806b20fc01a8f68908b16042ec8ba490831c6418181eb0642245c48889af177a365c42c8bea806b210c01a8a79107e016c8cd884122d63bc43bd90f916f61c5c236916b070e15ec9a4804b20ba02d42d2897517e24a42420ca1d107e43e401a883f00b6466c2bd88451082351c53c87f11c9a0dec50c8ef10d6a288c68447f1860631f44e3403594f220fc01a8e4d1b42208c39a91ab1086211443388691ff64ec46bc8a1d01820c0c1a98977138e2b9448c8f8f18ba286c77844c58dc61692238c1b70fe215ac22541018ac6003201ac83f235642f4883837b135a441c2628101006a12b453c87770e6a0dec3fd88290e0a150400684711ba2180a2a3c54d0a8e189243dc6371809131641f91ab10f6131453c883f110232241a590970e6a42f2440c83f01e2219c4318ffb1e06208a43dc4c523e6441a43cc6870d120032262ca79020220fc8d590bd0e6a1c12254c739042e1c22080c83f235642f453c90e502022b940788f032219040601a84ad0b520404886910708e329e439a883f0d6a35e43bd84a925bd00d653c87771de200d410dc7c9142100d677884c514f220fc01a8495235604048758fdb0436011a080c83f1ed100d6778883f0202086c411803506f221ec9d84035907e086c4118035068a359470d421b870233da080cef1221a13140238a790eee20fc2b681011b42208c67285fb001a3fa40ca923d08ed040653c84c5008e20fc7b4856d0bf621e201ac83f098a29e439b8777006a126424a81012762086c023887b104611c467285fb0ada132443cd2eb1fd111c64408ffa8437039410d940c820300d424a8499107e29e439b87771ed235941bd90a120aa0d0a01ac879107e131453c87370eee35bc85a80e5032206740cf8035008e1c2c19f91ab220e43ac39b8fdb0ada0404238843f21c6201415591bd1f4d42d653c87370eee4394384821f1422003243cca790e6e126c6b7887901e242d243cc83f0936170c2f785f51ff621e441144c5907e1ddc53c84c506ee4ec41bf887b1045131610b91ad0e6e3794639819d001a4394165936d0cba13143ff513d8ffa38c43ec51118e6a20a2886c83f21f346ac875c8671ff5435e1bd8ca6a17b218c41150b5a1ca4d6c07750a1a1ca003417a87fc9b4320fc6d050978942128c078821b01dd41962e185bf01ce4a32823c5230add40ce25084a3251d408e87287fe9ff71dec5b84f699046368643191aa95fb17f47eb4ae58ef62d5a254cda11a122bf457292c10eee0d441b58e4d104612a439a8dd121ca1fec89c87050a820032254cda115ca2bf49608d0906d6208c1a88e4d22d63bc40258ded1a8e33e402d919b1f6218dc3bd81eb08da12a45ab4ef18ef62d1a6d0cafd15ca4b045268af9277a0d441b58e4d10464d3c8b5804b169a) (q (ReplayFast.packedGroup 6 0x20a42e489670d8a317c3e18eb7137a1dd4045917c955f27c441883c50af628ec53d8637155d1ea66bc87350f512f8e64d883f17c635e439a8ee897c70f141828ad30b6e3d0c582905715d916564f88831078a20fc2ca8a3314e62d8c9249175155f21243bdc77b0f0e1e244c2892f193620c41e283050d363eec36386d91cfe09cc78691668b2b21a441883c5060a219436189671f62338c2bd8b670b2a457c78885f1266d165664d8c9103d61c642ca832694db2a6c52ac8691585284655b89cd90ca2b0a4c2c9cd130a2aea4e6c9cd13f72aac4338ac2939b27ec553857b106201bc036806b00a201340278305139a399474d49cd9586219455b88691536326c1e283050e6a35e45458f43139927ee64d805b158621a4433886515362aac55b89fb0e6a03046bc8a8a93f7016c1e2830506460c9c4fd8a8b03d60a2c54749fb80b60da44e6c5b7151e415c549498590c62b0a226c44d1db525a617a81bf28c6110c75092be8cb7019c031865a88ab185422a8f3e8a1722ac45688dd1126142c28a90270b4922264c289691626043402d80090e7a2ca448789cd15c2222440a8b97232204348e285f1232a31e45af4889930a319444449cd821a016c39e890f130a17fc9e9498592d22c4c086862f102a1d0c5cb8009121e2ca405c85ff0c0217e48ca8e7b252502e640a8b9700122ca41e28649021a1d0c4878ae106a6489405c914892d3043443ad05700b51f461be90ca8e6704349188afa8e63050c5f9472f8e7200fa393c6c90622239a171c1eb0e5e0dac171901b052e405c0f342e3917222d449e88af05c60f4237ec0e90696087c00685f314391a7e6b290928cff0abc0ba80688baf1f1c3b7827724a511665968459262d174e8c680090b3112fe6f48b67161a36b45ac424d96ba2b7c2e88ccd1fc1043625f8b830d862bec38c81eb049a04345bc8ac3148e2a1c02d8b6d263a35749238815172e46448b58ae106d243542f18fe306120c1c4a4897512f211bc2338bf1123622544fd80bd116912fe0869247049a498c126810d097e45ac9e944bf96be2bec0f5810d16f22b841b485d7102a2e5c77690d50e9a1924181896f00122c4c6658b6d06f6101e8528ca6849b101c12684bf021a2bec9e98b5f169e2de440a8b9719fe465425d896f12ea332c5f885d317ce3aea2e9cb8300b6174a25fc10d102a29a45cb8b79169e177c2038afb19fe4654949927124b21cd40f58b8300b61b0c6ae8948880f04345bc8b4f15c22bec13fd1b30d3d0936923810d849a2e4440a8b97021a2d3c57d84070cfe1cd467f81eb097e1bf460e89a7123627344b18d7904fd1bf69788ce125ea20343628507171640cc3e18fa5011632542e08501244648fa25fcafb049a2e44203867f03d61cd4414834d021a465467f8815172e2d3c5618a47150e3bb498984bf218a0e046bc80bb01862c4c59e8303079641a4399891712321b1c3648bf118ba225475d9479194119fe40a8b97021a2e0c02d8b6d0c6e19fc5a78afb0e421b0c8fa467f80b6357440a918d1706101c0868afb232a141c0f586c31e3e26742cb862387021d1a2cbc6231625101e08685ff0be212fa126d0f1021a2d3c57d87310f02093457d81eb169e27346268ed4849b2bec3ed92b1049a07ac2f88781021a2d3c398804b070e22cc82e8b131daa02d4536424d8fb64ac43c0810d169e2bec398804b049a0e1c8ca931320ba02d46ac8ffc849b043425f4113836e112a086c10d0e82044c40a92b2822704343a08b910b2e17ec40a8b970dfa044c3c08bf106f627dc02d918d16da18dc42483b7078a093407981bd194e2654900411396262e442cb8b8315f62e5c91c8406821b165c5c185fb021a35e438181128b2f14ac2fd873b102a165c38192b28b2f2bec0f5852b17221c9c39d8815172e1a545618a8716261f441818351256603cc6bc9263078a308c7d38eed15c22d7c9128f3b17c624442cb80d50c6e06341fc8ccb011219fa3e8cb130e7620545cb8afb24c604340048d7903d62db45708e150c6e246462e83c68a571cec2fd80070ada45ac1fd804719d6125426f8d072439044e570804716262bec3778113072620542038fdb08f64902203c407172d044e878883f022603cc5898afb0a562abc91c87771722339491f911e89a735e41c381bf088610fc92282ab00d205e40ba86c120ba134c025452b96260d440ff864901e6320448f8c9b1489137640a918c88b319c45974225875a1054209800c8227001c8c7410f8bf6137c08784dc821b48b4003c7410ada001c43a80070fa217ec3a08829021a342c0898fdb021f116423b410d800e17ec3a088290fa20e042b688151a0e36dc22c805b1fb6463494f810d0226170c35f8225010e15148f640078fa217ec3a088290ada205488a8fe902261b0435f854d0a56001c68291ed001a1f0c342865b00c63fbc96240078e8215b42fd88290fa23fa408986c10a56445435f854d021a043c1c0881500b646348be929f0cb6018c0b692c503ea3fbc11284930d1202cc0068fd92766001c9c142258cbe3ec43498083193a47b473687a5044914ae033852b258908967758225240d1f462b687410bf6011c7ed84df08b2284423b47a990ca0382311c30311cd13365c88b7910fa43c2165c5e712d10936222843f0a7a0b2c03380630cb61aec360923f0342) (ReplayFast.packedGroup 6 0xf8c4248b690566208c36c83c712ce222412d87fd0b6e359472687c323ae36d497040a9925e0f9c2ad8265254a001400581df085e2e3417e8831060a02a4097896716d21b1468e83c7170e33143b7825b193e0acc23241f38682002c4978005085e2e340df8af713aa0f9c2ad828f03964a9453f898513e2313c41883c5060a0e4c0f982d502fa068415d88490c5e1aec2e485b71e5d0aee3c382ba8b6f17cc96842d5837e2bdc4ea82d507060bf464f841f1112436c1e3824b0d86364c7d889668683002c4978005085e2e340df8af713aa0f9c2ad828f03964a9400f898510620c141c980b502aa02840f982d50b6e0d047bf45b794fe313c19a91d70b9217cc65c8b5b1aee15e4322900f12cd07ce0028af70706002c0ef842f171a0bf453f898513e2324441883c5060a439c12d807f16961c441e38b7f16d21b0c09681f31cfa0aec42440ab83d6002a04bc005107e4984002883f250200144318add0156025a139c7b50eb9025e002886315ba09cc04b883f07262bdc3068b0f06a616da306c377142516de431800515ba165664d83c5060a34a215dc01f113622d436c88e3112a259c2c3813284e7218c388800b003e00144c2892f13e2324441883c5060a29fc56e83c716d202ac57b87450e722d2c5bf81ed03ca1b3436189671cfa2a5473f8905116a09cc31e8d5e8157326c8a14097801600144f88831078a14bc0558863012e212415d8b69078f1cbc54842bb800a29fc005801f130a24bc41883c5060a18f431d81f3073e46841478e8083e700140058831060a18340f58af70e7239945bf40978aca02ac431800514fe14bc042884303e62da415d812b0f0e025a15dc00b003e26144a6892f10620f14182839f2342216c20083ff0396417c30b409780160a743bb800514fe007c4c28e81012e2e1c3b281eb10020bf457b41f38eee00fc71780348157218c2b2800b03be001464d89f110620f1441f830507262b740608f430b6e0c8c57b8b0f069a0bf4131825b100a012410b8777078e21241a09105045e026a005c005060a20c41e28c9b13460c9c05a859511622e5453f883f250a48ac00e834d125e313c64883930ef62c3c6f1835106a605540508af715ba0bf40df8443255e002c0be81a1033a34e48eb85c90be632e45ad85791aee259c7dd86370d8e356a005cadd037e0bf42219463016a002c64f82d921ce02ac36286c303e62e1c5bf91d705761ce4850807f0be6129400a907881572b748738b4b197230743758711015507ce36286c3170e2dfc15d8739214201fc81982b301ee07ca3bdc305106200141e28c9b13460c9c05a859511622e5453f883f250a48ac00e834d13e2313c648892915ee0da456e81bf1e9e32ec59b80e5001615945578aad0e2218bc8518849170e1ddc3b28f9925aa1dea59bc119023a17f40254aaf800a326c18283c5064e02d441f9285245620c44d18595116224a457b836915ba3d3c5ca8a7f003a0d344f88c4f0aca222417d8aad0c5e4b54424877b96d23ec43bd4aad837e247436086bd0b921a0c65c8fb1220a167a444c1bf1112518a494c005060a20c41e28c9b13460c9c05a8595116224a40608adc94270bf46b28443078e06dc440800b00924db2494c0052456165417e822b06560c1441883c51936268c19380b5116229fc210883f250a00741a6892f192203e442881bf28c60dd41f38d6512524a9444480a10e221d1480b8c1d169522c641f928524560d341b5836d10c6206c97c8ae105fa3d3c42881bf28c63594444872f0e72452c7328b829113159471888031c663a84864487786d6206c1aa8b0715fe391c9ba485185fa489a323c7650edd16560028876885f001441f87db24c10f1e21e9245187d0ea653f8a3f175505063fd87fd0e0e1c142b2856d07522ab41104097800a28fc53f8985125e156c952826d025622c2002c005012e27c441883c5028204345b6863710921e045c8828b8e86243a0a0c005012e313c2e48b6d1aba050431b8b791a82167c57086012329001604b8c9b13e20f14086805b0e7a243c145810d10620f145c88781109249c400285fb0bfe415c5af91951ad90a2e0868061188a1cf4444832f0f863adc5898547138e47e45708f3310a2180427f917a828317c42ff8637078d025e04b9271060a0f1464d859500b6219459b8097051620fc433842f15de3c441c2814105fa1f0c75b939d0ffa200c2a384c11b9d10be64d8c4f19220f141828a4503d63d0c1a68ad5105245ac2e48b4317663b7439688430dd9025e145859500b6261464d8c4f192220c41e28305155e219459b8d79105217242fd85f1085e284c527803315b62b3c56886b50af235dc56380970b46259c323872d1d7602ec808442f99362abc18283c5166e20a42f885fb0b92313c06085b71e862f8c21786b516192f8e8318ee115d12cde39a873d1bd23d0c57a4aaf869a0e141c38be28517165402d88691936313c1e2883f060a4a4c4328b370e6a1ea4414834d064629140608ae705162b323d4c5fb0be217fc5958b2d21062b322cac86913e220c41e2883f0b2a338c7b58b2f109221a45108a5f0ef516564f88831078a20fc2ca90b7266e21244338a6f145e15ec3bd45958b2a326c3d48aaf069a0e145f1c3c5060a0c8c5228ea2955f16545f187a910620c141c988650af62abc50c87350d6a))) (q (q (ReplayFast.packedGroup 6 0x1345478233046e2afc52a89cd153626b455b4237809e205455d42339586013c55d8aab10ce08ca049c441100606dc11b404f8126013c54f42e58ad64722147c5651c661ada027c5e5009d08de2b2800c839706d4360408d85fa0232049cac3009a2a3c436886f10c621ac5558a9b157e2adc048c4f91101023e3cb8a3c811b0e0c873406f80fa01a2036c3430fa20d2a035c3771bce02c2028c68721e5013e027808d012611b4394896d103d013e11b804f06aa2a4a027c04f06da2a2a027c34d06ce2a6c0df804d151e072c55b82fd1c8e518c6b28ac30aca218c55f8a3d0f2e20746ec86bc809b023c55d836b011e2aec561806b00da013c037804d00a2024474d871f04562f1436181eb11f6228c6488c9b13ca21bc43686e9103e2a6c555859b0b9217a42e7832515162a8c1818fcb1525023e1198a1100d601b4027806f009a01440488e9b045602340478a551536016c0f58719154e15ec31b828f153e45ac545836901822f1473c88fb0b92326c5e48e1506f62a4a147c06b00da013c037804d00a2024474d86c30e3207ac11584ad08da288c60e900500962a2c4d285df070e317455585a5016a417211bcaab10da2b0a082c62f10a502460828abb06d60a3c388804f00de0144036804d00d602442b9823718a207ac3628ab711f61cdc6488c1d153d0a3e1b5804f00de0144036804d00d602442b981eb0e561b1476f88fb114632444f28c1d03ae2a7c2e485cf12122a8a11bcc511946231a082c1050467205455f410594aa2a6c11589cd156e1cd4082834d06d220a454585ff13f504164e68ab713f61cd4046808f1af214ac5458a9f0182179c08288d7189e261483f8a9700122a9a0ebc72b103d024604882e5156d024611b809103ae2afc147822b1f4a08c40ed822114da075c55f828f1f4a07dc11988fb130a2a5c20492011586218c55d800906f6329c1e3ce23132908de04882a5051e3e947798ac3051e075c55f87c310ce21a45558a9b011646f2048c7c303ae2afc1478237012208cc1a0c1f71f4902461db8091011e23ec4518985128e2a5c3ce8a2907ce0f5454d8363084d08de14787c303ae2afc1a081f7046623ec4c28a97076630443b78bb7027a147a119c1eb01220234119823706c60dac1b4872d15362aec545916b153d0d061478fa485cb075c4e68abe85ab1f0c3b741d785aa2adc40a81d685ab0a3c11582bb8f861e343b7876d0ffa1fec52e82c70a7e146417f800d147a01a4429816d17e626f2147c711051e2aec1b58c511146279464b81cb153e1cdc55b428f8e22024404680930e6a1cec40a81eb156e2a7c55f878108da3aec4d289a71922256c47f89c9096a08dc3f2847b19bd0a2e432807883e703c48f841d79576072e4358ac2833b1c3c8f8834682bb06dc359906e822b17845bc410d8d0a1a0c00640b985ee01a203cc0b9021a01e48e288150bf604548c740b980f204348ca80b9069a0e24172838506fe2b842f88b3d16260c0c5af910b1fbd02e608680b9232a01e440a8b9702ba2e449a48115065e2b8435a85f116260c0c1a98b3d16be0f2c7ef415d821a02e439e815d00f2043477685f1121d05765a78b970f02067457085e7009201e408680b920ae2c4c392873d232a0d4c06085a312de25d45de8bf10dda05740ef85f104be2d7c0fb927c833b043405c873d188201e205ccb4f00f22e0c02d87170d86357405c8b5f0be204545c8819d102a2e5c2e987811b8e0b2c4ce8ae10e8e165a0cecb4f021a0e24570911305950576487810c822b0a2c08640b980b635745b68b830d862d3c38b919500f204342e68485022a20549a48743172e174c57080490c6e02e47f0894912de077c60f899f04bd04565c18b4f00b62db45c8811521e105660608c3a822b18dc3c09116817304341c4837f15c2242c5894079899a01e40868f11248d01e69238079102a29a42e98b970c022b842fa8eed0b922de43a6896f18ba04548c8810d20ae2c4c8e080b91cb10456665810d070a3bb45af8b8300b61b0c90a8b6d0b2e101c594407982b217e45af810d248e0e145a793d3102a0bf403c8b970ba629a472c84bb13d625cc5c189f517ce02a4424811518d5056640a8049248e0434055d19101530e1417e874308b6098c0eb8490812f17bc935400b9936025c0058005172a1d2457d400b800a02a4005922a8153001493d400b885e025c5c882fd015200145ca800b130a24bc418830502b20d341b692f915c221446b283e71112156c952872f03960a3c5b6812f0155056604b83c51062002c0ef8005172a10bc5c88c9b060a0c8c0ac8b4f02ba028405a82fd015226140f681e50e5202ac2ca8ae1037e0e0c723888904b60f9c64f8d6503ee0674589811d06621724827415985fa1d14874815882bb326c1e28305064610bc04b8b91125e20c41cf83e71c8e05660608ae081572a1c00f8c910e221cbc3a2873916da2d3c5c186c30d9a39f45e040a9885e025c5c88005125e326c41883c5107e0c14915928505fa02a41918c7f02aa2b840ae839e815310bc04b8b91000a48ac17e883f250a2e54497834d06da4be4570885107ce3594952888902561cbc5b64097800a48ac002883f012e218c94280ab125e00142178b8d037e2bdc4ea83e7254a0e0c17e94630016077c4f88831078a20fc1828393015207cc0a881590256) (ReplayFast.packedGroup 6 0xc4248450b935e32aa127ca870a1629fc127846590da29ba127c50b14fe1c542858a7f150e218c541864d08ca17242858a7f150e1bbc017802d0062093a232c50b14fe2a1c377802f005a00c42328a830c9a1c542938a630bb2093e435886f14f6297c1278d471a75149e2858a7f150e149c4358a7a8a4f142c53f846515061c54326802f006215b435b8cab0cbe26c42e788ef1e7d1196285846514fd142e377805a89f32a1c260ca6f102a219c54144a5805e00c438884a514fe32ac4d888ef098229ec3a084cd14c513062528a7f150e219426044cd8b52173468a44bb897629ec5298cd10f02130640a8a8289771b0c38887410e86298c6a68a52894b1c44377802f005a00c440c803f14d61604248ccab136223bc2da8671150d11964318a868527207c6c28f668393173c581415f809a16b4602897d0c6a32446278c9b004904662e785e5167d026e142827d027e04d427a806880d7020c0428225210100463c6881502322dfc03586c302be214c3178b95013601940338bd30a3a1954293810d23121db43b9937716ea15ec3d287c50eca198c008828528960ebc092813f1f36117c249898b08f62d6c5cc8ccf217d00465928287060a004489a829326ad026e3c6811900d6057c42981c90eda1dcc3b284651472124439892b90136387c67944658f1a205408c806b02be07243b687650f4a1dcc5bf8b9510a61b0c086918908ca0bec8a892b902ba1114220888119da10441c744658af618bc5df806916ea05b43318293161e0c0c89a83e707fa0ebc592429393b637445928add060a11ca0e4c119102a2dfc3c6806b02be2e54429862f0d8613840e4810d22fa46242bd8293177e01a45ba816d0cc618544c588f111d64854181861316490a4e3c68815023201ac0af885305f645440ae856d100211043b283e70342343c2088ced266107263c6811900d6057c4298a390ca62a242eb84910c3a0bec0068cf10e6233cc04d41198f1a0a4c3e1876d0232214c28e81c91c5e28e4326856f1f3107263c687c30eda0464429851d102a0a4c49c8af70ede2d2c086917d0af61c3c51181db059e2b741108dd11e3213ec29f940d1f32472c779411985261f0c3c6876d1272012c40a8af70ede2d2c1eb8a3d07ba0f7c77984bb09ea13c428c810d100215ec38782f5086a10e451184a5050e003456e8db501ce0462035c81516961e340e4885300d600fc3288a390c9a3f42035c8150f1a2d2c0e48853021a46242bd846506060c145878b252402485c204816d1bf601ac4ca90908923205401f8f15147111963178b4b16fe1c5c23686c311ce4bec4ce85c90b6217342ef86e916b62dd40f589ed0caa195c7098af6839320542368b7f0d860f5c51e8b2509760c14086857b107a11940e482fd11ce2bdc4ce897a88cb20541eb8b25147a12ec086883d0af60c142368b7f0d8615ac5ba90150bbe4bea0e4c04d102a0f5c5928a3d0976043441e857b0f1a0c1428283b716fe1c5c23686c30ea628fc53f8801172a1e9434d88e7102626ac4ce89350f7e1bcc37a86e908fe07240f68e7f13a63c9c1cf415f947a1e3440a856905262dfc0af8af70e8a390a149c7c308c9057e40a8a3d172a0f5c59284bb021a20f42bd8305092207ac38c815f11ce32d20afc1eb092212b440a8a3d097604342bd83d7164a0c1428283b70ea620dc0af8b5b11ce24441908293146912ee328824e852728f42b4881507ae2c9418283b70f1a3d0c1938add016a17dc8548ea482bf013440a8b25106e1c640f586ef060a28fc3ed883f0b5215e471d809b11ce1a6c498810d133a24444be89ab0ce2057c3738f0d1e860c9c0fe944f1d3e166c05d82931d920e740c488c282bf01340ff8671106a15ec38c830306a207ac69288ed12ce239c62e88ef11e223ec48f8911260e10ec11a90d106420c94020829902be167428544b58e8a4062248c8151a3a1b0c3628b7f170e119639b878d20320aea126cf0901b22fb2086c81516d103b640a80ed021a47148c8810d01da0e1439e87c317923adc17e84c110050436076873d021a1f0c75b82fd0d6a085654285411005043682b821501da0e1440a80790e7a4f4c6bc8049105212e42e481f7021a00247d8823716222d748cb8adf059a0932086c0ed0e7a4f4c6bc804920ae08541c2881500f231140868465046f219425f410d821a08da232d355124909367f0824d06a6313c2d542cda0922d7211bc4b90422425411b87cd001a06dc23282f7088a469413142378e0a33bc6fa8a50842b03b439e925901da1cf410a8049080e08dc2518c45059a0032203c6b501510b369e981b70d1217c48ce42378e7a205475b87050f9a4c2493440ed8e7a03b440a8eb7231d03b640a905700f21cf423d8237077a03b48c78fa503ee0b340048407085f0fcc4924407880e21a45668b2d165e3dac6bf440796062b2458280c10ba219c443d42cd81e63bac1668b3b16222b7c6d08b5c859b001448f90d11e5103b625084a3245a3114006873d1f4a084440a80ed1e064a4a11bc47b188a1cf41c48be9046e1c1c108922d2692101c9ad91eb0bf20b3407385c1033606540598121018a09145ed84b122f9101e40a8079258e4bbc4348b2d16562cc423686670c82362a11bc8150f86463a119d2c7216e2d7470591971b15013e026801b1e92010a026c04f1576)) (q (ReplayFast.packedGroup 6 0x367252ac96915da1cb438c8b410a562d8a145ca4b05162daa529c7b10c2529462ef9004946b25a4931873524b240024d6c079102a26b24b4c81516d625a451a91c50d6a3ba2527c40d0ec925a64b48b2e91eb117447a4a4b9032043251ad33716d523d624e81e2840f183447a8206946732ec0064a1f8f2e214a509c26d04d2243a508c191068908a60428083094e0054114476784221d9a19fc33f0165283e67090e522720032040c5bf0946467201ec03d010127ee5238a330f6a28da4f8cb8706aa2c2a040c081170d25b61a3834503ee25b24f6c0c70c55274e319890e939b397451a8af693833e5c2b949b190ce01e24d6c86716d5267e31d860c930b1904471497b8d862d524b6c3e7115125a6434807892b718742b949478c0215ca454c8a915390ea657a886515f1057e9978af8805700ac0af404d809a0ea2171c04d00560b8a02ac02b009a0152268c04d09a124a6026802b1bb9243e026802b237101d6015804d00e90eee02683ba9217013452548ff8056013478e4887809a00ac44344318056013421842398056013411c43c9809a00ac1e448db809a00ac6e248c3805601347fc48bd809a00ac797485d809a217245cc04d005635d225ec04d097922d6015804d19f922c6026802b1a692286015804d1c09227602688da913701344614899809a3a7a0f3c04d03cd1066026802b08310cf6026833c912f01340158a1e912b00ac02689c08cfb0134015867c8a1b0134015850c912701340159474912300ac0268e7e90fb00ac80b444f80560134227487b809a00ac8d3405f809a00ac02f4831809a46c23e8c02b009a39d2012c02b009a009222bc02b009a115a3c0c04d0056283a3bdc04d1fcd1d360158ef48e9300ac7544731809a3aca397c02b1df51c7e015804d1e4d1b36026802b1d01199e015804d1cd519160158898800700ac00146418056225a31ec02b112118ee01588948c3b00ac5e34613805601345d4460d805601344504601809a00ac45e45d78056013444e45ab809a226a2cdc04d1171015e02680568b2f013445a4595809a224a2b9c04d1a8915be0158e728ad30134749450b8056013469144f9809a2f4208fc387023d13569a4916b000d13360da85ff024220a43f6819f0d7d131e8518a4d232e1ba2260c801257e0bfa25dd247257512e652c8b24896f1d1426a44a58e7e131a248ce3921fd00be0df85f7005e3f5a1dec1b301ce04721b0c2ed08890b1e1638e5085cb173c5ac42ad9032207c66e81d715e90a4e31b8b66849f21b45894031888a0ab429e402f8ada45a44b48878805b06fc57e402b805a29fc54384c1005a29fc0178a4f0bd20a4c5298a87049e29cc435886310da29ec5418a6f0e720bf40488a630092346452b83610e52309c015402f8526294c543802d14fe093c539886b10c621b44378a7b150629bc52f82fd28ca28f43cb82e4805700b453f85e5005600c40174293805a29fc395829286e7374487291de852700b453f837314ce173c2bc836b05250dce0168a7f06d6093c5398a87005a29fc1b9886b192e207c53d8a630b9217a42f0886f0e6e293c5378a5f037e15b471392f51a0e3f5a1b9c9e511463db21b7c73f093617dc832402f8e523c02016c02d005e299c1de8ccb06de0dcc537436f805e299c543824f14e60dbc531873b102a2a0c1de8ccb1a2a17445278d7909210ef61278a7306de298c39d802f14ce00ac01688d5077a297c27c91c50bf635e45298703149e423c06085d102050ef640a8a8710d22a0a1b7c02f14ce00ac01885cd06de293c23683bd14de13344c08959096e1cb43928a53269229ea1dec46d005e299c0168815150642e44b78ccb06e72a34543436f86de0d3425680f9009200bc1278a7306ca0da41a98a5f14a6295c39e821709710dbe0178a670b9a15e4015802d08da0304559402f8976297c1b98a4f077a294c1b7824f14e6498c531872d005e00ac2529242877b12ec1b98a4f049e29cc9318a63005e00ac016905714ae0ef418185e7190912ee1278a7324c60dcc02484bb0e7a0e142038815105229ec54185f110fa29ba25dca53049e29cc9318a630e5a0dcc52783691eda129647d8c9108cb179c0608c3c86e7093c539926314c600bc015802d12c617e452b83030faa294c1a8872d03d6322a127c373049e299c377846500b629ac2bd86c30e2e1c645318a531fda2fa42fa8def102a295c1de8bff15060c0c7ea44658d860dcc1278a67005e00aca1989ab1366324447f846514a612ec7b6924306d2297c92c8a4e88cb50cc4d989271362256c4d58c9106e6093c533802b006211946f88a6308da12dc40a85c9150620a46e3874314f511961a6837f17fd0dce53f8a8706e6295c38a846512460d54016802f1579119601780310a150dce252824f14ce0dcc23285278d0e3eba252c465049e299c1b985f3143a129400644c190de297a252c86b10de29ec52f8d6505ea489a1b9ca4f0982294c1b985e90e3e00bc01884a5103d1306527802f006221ac431886d10de29ec5418a6f14be0244531871d0bda129628589e4892321a452f424f950e1244127871514fd093e2608031005e093c5358581005a19c42da8981135e129436186fa894b124425285a90dde1e943d58a7b0e2e1c645318a530bf615b49a48def105229e44014491849e29ac2c0802f005a) (ReplayFast.packedGroup 6 0x3a474b865f12d902065a68b810e2e2e5c94a805f06fe293403d810d0af6465c56f80490bce030416585a3258225bc4ba8743183e2fc454e90ab1f6501ee02f8b4d0ba6016c00480f3060a21d457c93bd0e5a01ec5c484c7134e246c04089631eea2b7a040d3450b1501ee5a6805f10ea2be439693bd001203cc182805b232e174c5cb807b1676340c1b183b9145a3d0448b893117e20e744398ebb04ca2e3c3bb82d480f701ec040805f06f6016c41080ab0d02287463d85bf1aca32241a140ab80b601ec040873500be0dec43a804b001241f40df80af1ba2134c090864b23e233bc6b2408180be21d43818d790be241f203dc05b00be21d400491d52526464439a87c31f4a297489c8dd1043a01ec006405f9622047c00480f30616016c02f80ab0bf24d142ff8b4d01022be439685d3277a162c8c887c30e6a08ce4de8eb7224a1dd208fc05f015617fc2fc9273268a2d745a6808115f21cb458885d3216e08cc4f5847b1702464439a93bd1d6e0c0c2c540ab969a2c440408af924fe2b7a040c0810092047c0559292823f047c040805f0b92465c2f8834102be2daa1a0cadf16222d7406a8b97213e25f46279370823f020456f805f0b922c448cb83588103017c5a685ff0bf22d7493980811702016c641408180be17fc2fc85c9232e4d14588830301da174c0308a4d216e4bea02fc34100be02043ea8af88103017c1a08b11232e2d342e9822b0e5a012c18181eb023e020459d858b231e1cd47d281f70921162e5c48a4d1ee2131a248c1eb06a20c0c5cb85d3206a247c4918c9112ce228c75d8a4d046a1ddc16e8a668103017c1a083872222465c5888341169a1cb4115804b023e07ac1a8805f0ba6162c5c4808103ee46441c3830320ba06fc05a8121064a032c6fe4081870e08ac0258b4d232241740df80b5024243142e68b5d2556020424885bd0e1d047e0f5835106062e5c406857b223a1ba45b5891f134e002448d80f3064a28b474380b51676032c08f405f9622465c2e98b971702016c086857b0c062be40ff86c306a2483c02f4603969a180c2e68b5d0bbe2ddc02d810d0af62e043618341172e2c442e9838926922e3c2dd830311d6259c4ff89ab231e278c0df847b255616fc32f868710c200341f393688c070d04588860315f2016c086857b17021b0c5cb9197169a174c52183030fbe259c9d288e7135642dc31a899d26923ecc5c781ed03ca278c23f82ea8c07016c086857b17021b0c5cb8b11232e174c11581ff24f20d449074341a32e2c4456f8b4d0bce0d041acc0c106061f7a1a0cb1115be2d3493f8af902be2d345888adf24fe2be439e83030182180c59d83590bce2e5c8cb85d3021a15ec2d1896f177a239c81a8a4d0682463a301cb4d0bce465c2e9878f171e1c9430180c106061f7c0768061149a4b047e2810c8fbf174c5c0805b0d8604342bd8f8a8c07180c5a6478f9e22180e93f8af8889f113c2b94553970216ec3618ac48a8f15341a381a1193d025e04b805a89bb0b3c6d944cd88da316476a44659206184a175c0bb0186256a069c83f252649ec72c805b01a6057e076806081a720fc93d8e59232201e44338b5310b6197c0af82eb22d6002456a80f3290a0da41e289771e8618bc488892d01a50bae41f927b1cb24644232805b099a0bac1bd88290c06374487291390e0a00342a085470aa61fec7ad816d23c1133693d807910ce2d0c41f815f1cb22d4c517832b06060d440048e8b01e62ecc1e28a450e5a3be46dd891910861e1c3c486c918ba224a232d27b107e464472c873500b5085617e8739042a1c1221ad1710fbe34f2154cb43139e2dba145cb2b10de2d3a130c25f055209820a0c86316d904364b489ad16c204347638a5516cd043603c8819021a2dac8ab828b16ce26b45b0896915da05045b1873514ae14ac6bc891716822b4c5f8841786d211920a0c14101e62064145810d16d60f14182896915da07ac5b389ad16c2137403c86c310822c141bd8a1916823c1460e8369133a2b4c47385ff11663ec20a0c07914962dac8ab8a4b1dd205041ea91bd135a2d841db8a5900f225a457684170f1e10d4266808b180e1cd45b1884105ea088c1ab8b0490831b0c1a88840899b25a450c804b16822bb43b287ef099a20a456985f11f62288a3c7c78f0ad629544b48aed03d6200453388050eca1d040db8db108860e1c4ec4417a37a1e3c206840b08561d94089414194962dac4d68b6100f225a45768a6314d22c148ab81410eee28d41f3841716c61cd42958d791eb928d603c8a4b16d629a48ab8a63135a2d8452c8141176e06f484289692076110416e87f514d63e945b1414180f2292c5b5915714b228d40a0840b1c0d28d603c8a4b16d6455c4d68b6114c629643b287c3081a06dc5b1844105ba29aa0a0c96914c601e45258b6b14d2455c4d68b6102260b745358b630e6a28d40a04a6b92d22bb45348b0506a20c0c4d68b6114c629540f584dd0d8607fc11a8eaf11f5044e40085650ad6044c0064a6994962dac03c83c722ad299e39a87c30ff90f1e1bd8ca708120f1c9004a6394963ba252fc1bf21e929665258b6516d601e48ab8a4b16d625a457689ad16c20a2c5b38a55283e269c48d899d183e01e452b8b631b9632bc58281f706f60d5a52bc96915da07ac2958735168235e456983692366)))) (q (q (ReplayFast.packedGroup 6 0x2a441f81a682a72d4c054883f02a649748b5929282a72de496481a5021a46fc0698b53015245ac5fe907f12de332c03c8e1102a6427a0d2d1bf01a62d4c054883f001203cc002897d252645ac92d8ec91e7e054e065847b22d62b546c08b0706f6358c1a2841121c902a60d280a9070e054c290835900b6002439a80f310523adc92c80050b9211ec5a980d312fa3cfa1acc1a50a422ecc0548b4317aa0434880857b06b217e474c92591e222c1c39a8aef06a20c0c5b7919f03d6108c36193a5095e3b021acc5211766054c5a192c716a6034c1ac87352062362a0a9c15316860d741acc05b16de44041ac435d82a606945b886c51ff62ecc8df92c716862f541ae800900c25214577872d1f850d7636291bf17aa440462b92fb0e5a0c0ca428aef00462c1a0a9cb71015206942fc85211e224964577804b1bda1cd45838b6f273e01e2054c04921162b540d28b4324e201e41ae810d00b600240799485078a001446b891f02a62c1c82b80a915de20348a04153821a0024a4280f3018210841a989c71fea3a1c1fe8e57122207dc496845b1bc62bbc67d8153014606bc46f88e886bb0694938857b0153012456a8b4301524d021accb5301a627aa1a0c63127490b5686e8ae8859b0ccc6a9810284bf20dc18983970c7a218433b8612841f3034473875d0ebe0c440b7c4e709c609a44ad41478c7a1c7c430411f8af60b2a012c8150049017e31d8904804b2e5c02f8025028e047c0b784d50a56498c82b802b085d05be965811f804a051c02f87410ba62e5c521916b15be498c0608b5d268a17440af8b7724e605bc57c93bd06d2083c588837b04be203c1828b270012329c08f80cb12fa436212fc3251222332c47385ad20622932107c5d106ba22720b7c05f028e0094931815f24e62ddc5ae916b15be03b482b8061162242dc7f9415fa38a14aa0a3c05f004a1d045c086c3028e13542b685fb15be03040af8f110e060fec57c93bd162211ec610415f828e009402f85fb0e8220a426a8adf0ada016c086857b17021b0c2e98b971676001c1bf8b1107e60c0c3f8892512ce0ee448f8b271a62032c11785c11e06197c0068fd9226a43dc94a4147828e25745ae805b16ee470c85b810d0af62e04361805f004a174c5cb815f15f24ef438c894908ce05bc0d3d16b266505be5bb8a4315be48dc060847312de301460f8ccb091631bc46d415f828e2d7402d90b716ee04342bd8b810d86017c2e98b9725262fa456f92371afe11cc4b78b11060a332c59390d901964c7a0a3c05f0bea016c85b8b77021a15ec5c086c3004a1d042e9929324b220a456f837b028e11ca012c025232102ae36189f8804b009402f8097021a15ec2fa8b8f0ba6463c9318def170216ec57c8bdd277a1b0c0558b1106f622cc56f80c106d2047c4d58713174207dc23d834322761a1c6b2411f821a15ec5cb8c9b0d360ca459383b7078d02ae36181ff06a20c0c4b38712804b017c5cb8b5d004a016c004873b01e646442fd918f1bde20a46bc8703277a0d3456f8b111fee31c49d1402b82be016a012c05f231e00948e29190804b463c5cb82cd021a2d745c785d315f22f740558adf0ba203041b4802b170216ec08f8b1106f625b4065909f12fa32446278c9b1cde009208fc36901aa0c0c2a9402b80be02ac56f80c115f204345ae9345171e2f742e88b97059a0da4015847b008e463c39d91910bf61c0c876801510fd02ae02f918f172e0b341c380ab023e33dc1c38b8f17ba2e5c2e98b810b7622a48c883e7037e297c7c88442823f02ac8c78387171e2f745cb82cd268a174c08f8b810b761b0c65488a913560f9c4b38343028f0c0c588411f870e33dc02f40ab83ee017c8c7838715f22e5c16693450ba633dc5c085bb0d8607fc588834306ae0f9c5e180f2810311bc31a8d7680f727f44a689ff12e618e42d081550c2d017e02f811f0702051c02593bd02de01ec2fc80e91d222e7c74b834719ae44c203dc08100f6465c5a68b9716ba0b342e680ab216e27ac6c58b8108f643ba055cb4d0b9a017c08f838100f604348cb8b970bfe02ac41487351f6505be5a68af90e5a012c02f811f070201ec086857b232e2e5c5218b8f232217fc0b7896316ba17340558e6f0dd2118c0f486c905d643142d1836312de2cec66581bf104e427a055c57b133a02ac4d2416f823e2d3403d810d232217fc57c872d00be0e045cb8b810b761b0c4c1816e828f017c08f838100f604345a68b9720ae2e043618717028e16ec8c889830bfe05be3a38b5c828f047c03d805f169a4d245bb90b7238627ac3478b5c823f01ec086857b00be465c5a685d3172e290c56f80490bce4a1c51180c10b4625bc4ba8979183e2fc4453905717021f7c7d986c30e2e30ec183830903be07b418c8315164e047c0fb8ca919561bd45c7847f0f82101c31e8239167624340d383f705ce109a08fc37f04be0d5c3a1918e815f083c0a3408180f604342bd8081250e293403d810d169a020457c872d015e2e045cb929513062d740b7805e815f020403d810d0af6017c94380af12c62d72057cb4d0b9a017c1c0808115f21cb40258a4d171201ec086857b232e2e5c9de9005098e42dc4ce89a50bfe02ae6658c5d213e2dcc2d1408180be415c02f837f149a01ec0868b4d0ba62e5c5c092950e2e260c5ae80810bf2) (q (ReplayFast.packedGroup 6 0xf1411980f3047f0ebc1d9840d181613743834233907e174c03c870510fe1c2c3d281db10c20f9c77840fd9f6202f2002c83f015201e400388650432038401580350ba6016c004873501e620a46bc8703000a0f141a6897d04661c143e4887f002a00d40f781b70d0a414c35d862101f908ce9c283c508f6035c07e865f1e7e263459f8aeb02bf49fc56840fd8c5a1894092862f109227d44f78915125a378c88740e1805602a403c8865000e20fc2f880e100b60184340815f043216fc39a84a1047e20a2070c10d0c6e15ec05480070be200ac01a807910ca20fc2e980e10466086439a8d790e060b44836830311ce26744b7891105aa0fcc07e42d1800e15ec01582378d8a2b645798a23168d08ce1c287a081c304342f88d4704660e1435a882901c22b6c5a48711023d08ce6a3810d0af6174c03c82190027004c8bf8233060641b418283cb01e508ce2bd88e7133a25bc66882d482473ec43388a7512fa260462789af20fe054c0d78d09090a048a0d7c0c115b1048e6b589d10e420c0c57140af8c762582015c0af015201e44348865000e20fc2e982190056016c67c810d0af608cc2ff801316562b9c59991230d8607ac5968c1d133a239c18186232011004e2ff805b00960e1c82e81bf0242048c0cf81af0026425a119c079000e02bc41f8865043200ac02d810d0af645fc31b88690ba6016c086857b0d8608dc5678b2b15d20da40f5823318fa3672119c05b046508de361805b021a15ec2368237159a2b1c0f58f1f133a239c119c305046508de23686c300b604342bd80c11446179c61d8ae725f608ce0798303078e41b210cc0e115b62d241d484790182179c0f5836910223aac61e402b805602bc00380a900f21f0c39a8fa50e0a20a423d8a5d0b9217fc2f880d718223bcc004810d1f6218dc78d8671180a362c076c46d02a5035e06b8df4805702bc03c8865000e20fc076838706f600ac56d8b49161a49fc1d4402b81da0dec057800701521f0c39a8fa501161c1426e802b22fa3042015c7c30e6a0dec7d284dd0ede2edc0de879100124b5401588251ec103b605780a900f221a400392c316562b9c39a8fa503d61cb40fb80ed070239c4566881111f903b639a87c30e0a022c7d2838b0bfe297403481bb09ba1dbc608851f08ba4b547b0916c815f03b403c8869000e20fc2e9805b021a15ec31b80af06fe0e241c28aff1656089c5998303274902be054807910d2001c41f80af0d6a1d0c5958b331052448c2f8937e815f016c08686370af602a403c8865000e20fc2e992c301c22b6c5a493c10182448c2f3846d0e2e30ec9d286c31a4e3c1c4a480f306061ddc2f892ab03be161410c80af194e1a1c07788f50b7d089e56685e71655019e033916e82ef1dbc8a288008247048c35d86bf0cb605dca0b41dd836a039409041af8bfe35e40df8387024206bc0ee8cd7033e110c3fc916883bb0e1c0df8a330de106be2ff81bf070e048482e80850aca1bc48b486c10a92153499a817708be36d4a064013837e03a417a9463088629c40ba822705a2077400980b682bf1a1c24f410f864a244448c88e718ba1b5c2d240bd934225cc48a835d05aa07ac07e80c106d2169400c8329225602f41e688c281fb07ac1ae8acf00661cb475d85a5183a118c3c487870d920baa04bc46d0e5a29f2015c7c30465001e05485fb00f206bc079823709aa1d04414800512fa043c003837f012e00ac4348458812f02a411b810f012e03f4086410f8e8215b426a91c5223e057c02386870d12043c7674237835e03cc054883f0ba601e411b8097021a15ec1e791c524c60c141e2886507524f040708adb0d863da211bc079258620fc05481af01e601e48e288651e0e0ea46f48005123e02a42fd807906d24e8c2e88fb9161a0434381873b00b506be0548079107e00240d7836307a608dc8e285fb0e060f2c39d83c687e707ac70a43d3907e02a40d78363079f4b0c03c4363801217ec26a856d02be0d8c35b86bf239a196ca138173032640821b1c5fb09aa1d04414836300121a4c64e819513264a7c68543638ada02148e68e3322a6394a0afc7410ada057c88f83fb0a9a49320d7c009021a02a42fd836309aa15b43a0805101fa37bc88f80470d123fa4087c10f001a14a467240fd8152498c1e985fb0e8220a41a684d5107e18dc2bd84ad0ba601e434a8007045621a45998aff14422b3418186c301821fc44738967079a0f3c4b7891111aa247c2d28e251fea11bc22b8595009e033447481af01f90f4e2fd874110523fb41bd800686c702a403c8363238a4b0a1b1c0a90bf6495403c92c3001204342bd883f0ba601e41e98363078f0dec20483c7068a0d0c1ea8995276641ec11143d3801204342bd883f0ba601e41b183cb86f610241e3834506860f4c1ea8995076a0b3c6d743638b0a21941818b7d01c22b6c57a81eb0d8631f470a435d804200742d2435989d6409a0d3c94b1f3506963968a5082a7030456740d38142055409840a9936249c405480d30bea1d045ea890900b62dbc361810d0af6054c56a81a5160e0c0c3f888e7079624445988e151bde2fba0d2c0a901a61d042fa883f20b620a20a9d16b22422cc2069cb7902a62dbc02d91010d8606948df80d316a62f5456a925b17ca3f4c583896f1996239c764948510d2032c86b8b30834b) (ReplayFast.packedGroup 6 0x2b4c2368cd886f7023c0a08b6b070206dc216876510a62d949a3837a870b05045b58381011e35942048b6d0f8a154472d8b6506f6214c2168362870304345b4835506d60db45828aed15a621440df823f1aca37641b1437f811e04345b490e506fe0d541b5836d160a2bb4569841110a10dfe04787c316ca43940db934702822dac0868b690e520dec42991ff076e0f5c2b58fa1163647242e48aed103e07ac869437b821a2da43948a2b0c5e2efc14685e508da207c4ef8c91189e492c6aa889286c738748ff431b85b221e2149ce871fea033427c408f811e08f60a08b6a811f023c11e8b6705a20c6c1b182930d5a1fdc2204363863608f45b3808f021a2da48ad88530eee1e345208b65037a1b1421f84410d820d3417e85c915da075c39581eb1ae50c6e11e8b67021a2da41db83d7147a2c6c32a856b0f2e1fec400871105fa10e457686c106d607ac2e48c2485a30b4451e86550ad61e5c35e843910010b4604d829314821fdc70442938ad645648ff87f927cd026e8ad885302d22902037c28304fa026c00684f10e1a01ba05cc52508d502a651e903f087a06f405c408f821a2da4054814106aa0dac1b68b6b160a2bb45698d6516da023c3f1423f8cae2efc32a83dd1c25023e17e85651002023c03040a9821a2da45b6823f16da0b441f3810d16d202a411e8b671002200c8ad878d0f2e29043888b65268e28f40de81690d82197c2e48293103e2bb44ee873918964c145b1423d847a2db2070c8530d7a06f451240a996da0f9c0868b690636359458280a9147a15ac3f140a9847a2d9c181810d16d215b45a080a90bca456442987110c5e207c4ef89dd1922313c5de836316c62fac576806101c10d8e0868b690bca1ce457681eb1db90d762058faa863704345b485650fc50b465b682d1021a2da418c87f90fee456411f42d185a22db418cc23d16cd0b46219842b05fa2bb45b68293821a2da40f5872b10c62dac8ad88530d821ddc3c685c916ca075c3628d72847f218c5b5423d821a21ac5b442378ace24720a0c10d02822da2119c49b0b8d089e3e187fe84330a0c00641cf8d8a21120afcead1501048e2bd89d081fb08141f7833081c32b4c1b68ae50ada2d042f2856b015247fc31780fd01c2277a07ec36d238d03865a08c4f143502a62f287770f1a2d9439486c520ce207a00fc5ef0151006e00d801f047902a624d87371ade4bd407785c280b722047238606807f138c31a861480130e0c71a400795721e9440a8f13000e048c317805b0012057c07e81bf007e01848ac8bbf103a02f42658711051a0bec1a6837918d211040708b09192e0f9c18180a882bf20547898a3d0caa00aa091c12310a6057c51e412382462ae440a8f1314820f7c07e806109960dac0704123902a3c4c0158ab90246057c51e88530eee275c03481b909962dec40a80071e2600fc35d86c1204a150c3fb83030d3e2c220afcab9102a3c4c436869d037e00fc7d041239572205478987a505fa0e0c1538a3d0f2e20042b5802a81fb20540158f1281c32ae440a8f130f4a06fc01f80bd18d2325c4ef89dd19222ef40708fa123fe1ddc6a38d3c81c306fc55c87b50caa2efc40e8a3d05f60de42208b0b07ce479a05ec56d22b63f5a054c9fb13be27745de80bd16c617940548f72817b1ed45f58b0a8153313c406859f0b42113423482eb0da61b3c5bd403f95721e9401f8bbf0d5e4bfa01fc5f30bfa172455c81bf102a3c4c4fd87a5015214143cb856b10a6456440086bd076e0f5c388803f05fa197ca098fb109960c141b5881f13be277464d869b1996268c1918eb1039e160c36882ea815317f463485c9157220547898a3d23fe1ddc6a3872900c2132c1b581eb131d018617e946480b72ae440a8f131482195c015c86d0d39002601f8bf91471001e55c87a5105a44a496d803f07ae001c51c884b17f1001e4298bf7027a2902002c83f00f2174c0038869005600d40028b2b166a1b14236806115ce025c39689a517e231744fb800900b602f2004c005015201e4434806100562cd40038b2b006a2b9c04b89a518ba1ea45f889f7134e246c396846d0d8a4b0c41f85d30e6a20a41a68a4501e6002405ec10d19c63dac7e285a506362122030c0a900f221a40038005165611b40158b350d8a4b0c01a883f0ba601849a48ce31ed6089c9d5897512e62fc44fa86eb10920c6497d4005805600d4054807910ca001c070800500c21ad414984bf20ae4b92009c3fd2099001605480050bfe038400380fd002602f42bc898720c6057c59f40bd815200142ff800700f2038407e8013104217240158035107e174c78d80bd131627d44ff8849076e0f140798009021a048c3388f9b0466049411f40fd815217fc0158035000e20fc2e98637108e043400480f3060a03f41828237242a239c62e899d12220b540f58f4300661baa07ec80d0af2418c59f914115a1004e05480050bfe03840158035000e20fc2e98013021a002407983c5109227d448a80bd20c607ac3a54013815200142ff802b006a001c41f85d30c1615ec1e580f3078a212405e89f4800b03840158035015201e44328007107e174c10c8005021a3ec407e8d47002503f6002810d0c6e03847d8883f015201e40038865043200ac01a85d30e6a35e43818f1b0ce203f44c589f513fe3e6c4248125076e))) (q (q (ReplayFast.packedGroup 6 0x1a541a6864d0fd62604699889f0902197c0c5885701961be415b83a7036a1af42aa91e3198245c21d3c64d001a159435e81bb1482214c3148345074e106a37cc141113625540008c1f040e1be23f5cb3d17e226bc36191e3183a215c42a831513511fa637b82c3040e000444d47e388f6310c42f905516591f7e43c8fae883b31545d14055901a1072029c05300a91b6e18188a08d27203c36d413b9c5204ea01fc839007d182e30586928cb3182c32c462b8c163dda0a4c60b02910536305814c8a03182c280414b8c16052a047c62b011d1896312808e8c5318a404747d5a6de023a063c0c7011d194e329808e8c4318840474137826e023a30fc61f011d04f609e808e8287050c04744f389e6023a328c651011d1a36346808e8d0b1a1404746838d06023a340c681011d193e327808e8c9b1934047464b8c96023a27ec4fd011d1a2e345808e89df13bc04744ff89fe023a27bc4f7011d144e00a84a110fd1076407841c80ab144c02a41e7860a22e200dc01b03cd0f3641c83cc8f5f22c47db43c98e5a4012010c02107911ea62dd91c08f434dcc265407b8af601ea1b9c73706e50d7e41d835e82f3019468d40eb82f203aa175c581128100fe2bd803e803b0074175479d86ce21da035d25700d51e4639f8f8c8f1f008446147898bfa24fa3c3c40f227d1dd639f87ae8ed71f247c3451b8a363702332c8390cc91c4e3188d688d73007c35c428586fa1c4a028c5ef00a101be142806e85170a2c25741c98392134a3b4d0bd00f11d4697384ca8e9f3b64275474b996203ca3a3c99101e51d0e97c80788e834b6426a473da46a01e239dce4b00f11cd60c9930a8e4b206c29040e59cbe17ac0728725110903961a685eb1cbe0db456680e518e51c9687290c68e2703a463946278c4e023a316c62d011d1c3625d874517ae01140ee856d1c5a00342a7854d0ff625fc35b878d14911c0e7d7887904261b5a378c5c70a8233cc25346d781d20df41a340b7816e2f62002c0051e25057e002815e80b7001402d46d3800a27c2368c00513991b3e0028bac8d6b00149c844b9800a12e2356c0051a950136002804c8b6f00142db468f800a3d2a32dc0051e71061e00281868c6b00148714017800a005a311c00519a5186e0028bde8b6300142d84609800a370a1c6c0050719181e0028bca8c0b001465c4603800a33222ffc005104517ee00294488bf3001471d45f5800a426a2f8c0051c6d17ae00285ea8bcf001496e45d3800a4c522e8c005176116f60028d488b77001499d45af800a4cc22d6c00526f916660028da68b1700149404585800a436a2c1c0051c81154e00291828a870014867452b800a3d5a294c0051a390e4600283908a43001457b451f800a2dd2286c005147d13ae0028b3889c7001430244d5800a2e1a1c7c005071d134e0028b0e899700145c644c7800a205a25fc005172512be0028b4a893f00145ad4497800a2e62248c0050c0d11ae002860888d3001456e4465800a2dfa22dc0050ea11166002874e886700145ce442f84ba0e0c024442b800a4a12052ce610b02029478788ed11e2185a06bc0d70e09108e36191d30606414220ec6c70d9222d2203c745175d0ed64ef8d4f1cc90ec60028b5b222e2d2a007c00f105904ee3b7806f0ed9003e8c68599001e050c09d80c7050a0ec43ba879d1c521da427e835d27fa10721d8c0050b32101c007413b8b32003c0a1813b000a4a1493090770eca094a09dc0050b32003c09e861f02762edc930400f8b320ec41da8c6709fe003a1dac005076213fca02862a876300142cc83b1076609f4a028bf6876300142cc83b11c8200148de84f7250a305c32589ec876300142cc83b109fa1dac1da835d1c810ec631680050b320ec4530940513d90ec613e83b305661dca007d4610aa209f426782b30762407416c800e880f050c3b2926087f700149304295906a186a012c30b1fca359a002c005004908b6116829487df13b442943d387fa01e2039c07302650f3e242858113510f363af8a130eb90f2e2328270878f0af448743a98b0245cc2d7438b860a04b44758e5487131384230852c81e703cc592407980f22e521c3c4e709c6256a1c2d33f0ee61dbc840854b04490cfe1b39038827f0be415a411181d23a5c2e384a124123a441a58de102220cfc09f8c888703125c00640af815e13a21bfc3090c750dee10b8e391aca2a92086cbbd1cad023e0478b61021a2da44368b6c86334b345df4189831206347ca423d8ada17bc8e641418c02429c286408f96da023c597810d10de2da2047cb6d0632023c0a0823d047f1fa43f58797148228f432b81bd08821af416c81a10aa200320a0c23d021a2da40a08b4111022bb41b5856d047e214c48e83b707ae2b4c58d83050bd23d0c18dcc9b13be075a11fc10d16d205045a0888115da0dac2b6808f0c5e2efc1ee82fb100a1c4439b8b63047e207c2f485cf15a62d440df8d390636110211fc6c303d604345b4836b011e1e944ef89e5223a26bc6978d9715a6296c5824141821a2da4394814116d60dfc5b186c3070208fc57681eb183a300c64b423f82822dac1c0837f16c604345b4823f10a60edc1eb8b1b06f60c147238ad30bda277c64d8ae506450dee0a08b6b06fe2d8c11f885307ae023c16c838506f60d8c0d0841e847f04345b4862f047e) (ReplayFast.packedGroup 6 0x147c23486ad019606aa000c4d500f220cc3b085ff0efe1df4362851f0a1a1ddc18280010cbe1ad4331866d0cd605940328129122a049c0d2861304da23ac362857f0afa000c02b85ab12ca238c6808133103226fa001c57d0afe1b141e18f0d073a079449980031376259468041a5922a1cc42ca81d51e1a07943a64127922a20cc36287bd11d63b342bf812682531354419850d126226e4094839d034a0f0c22741298726147c26a850d04da09bc309874d0e6216540a880c30786174c09281290c5218b40268651088e01a42818da50a7e128c97f861b0ff23eda032c3fd00ca134a0b2c6b50a3e01e4335866d0cbe1354362850d000a059449889b910b619ac33686630cbe20cc34c81a504da09bc30985950e9a239c4b7878a834b0e8c3b1812509c218b20b2c4d50d8a01e400284bb08ca20cc48a88a511d63b342bf8127056e07f429082fd227a1c443a287b9195a12bc269847b0ffe11ac2df41278a1a184c026859503ca3c32000c4d50bfe1d84182800103f501ce346868b00190006000807910661dfc3be86c50a3e14340b280730f761ef4093849f092e15e4475921512623174477878b1d921654366861303060e8a093c7bd0f761e94419877f0efa1b143bb81a5024e12ec49c852103d6303c4ce81a8824f14342bf857d024e245c4888bf1125a0e8c25d887b127218ec29081e503533bfc11a41278a3e143425d89390a4207ac77f8f0d095e18142b9872d04fe1d243748469133a0de40748cd5117501ce0b2800100f220cc3bf877d0d8a14340d481a5041a0c9c2bf857d024e21840f289ff13fa245449789b71e1a0e8c02b85ab12ca238c0398d00864f01e441982e98d8a44d211acea7095d0836362851f0a1a206a0d2c8330efe1b1428f850d07fe1004032857b0c620694234820d1fc6243c731420d8c6215ec0ea898b0c6501961f684eb07ce147c03285211e4211a413f84af0e6e283c34680f10d5906a603c88330d8a147c286849f092e15e463b88eb242a44d44dc8c5d18121e2c29986cc82cb000403c88330efe1df4362851f0a1a09b4137837507ce0fb41ca839909d60594552849f092e14842bc8c7703d648544098c5d12361e2c19386cd090e00720b2c3ed09d60f9c032852103d63c843bf877d0a3e14342348235018208343a489150ae6190c0d48164846b0fb4275832b0dde1dfc3bc851f0a1a11a430480c1041a245c48c83511146317439885a300ca23cc48686dd0a42082c174836904690dd61378757000201e4419877f0efa1b140934351923231743628d41041311a40d2c2851dce14840d284ae83ab030c4b989150b4a1b8c78641278a3e143489a88610af21d244ff849f0ae625cc48a86431e1a1b8c0f588930a420a1430440018dde01e4419877f0efa1b14286877709a60ff400081d504da1d5c89a88610afe15e43a6874913fe27f446788f30ae62454490892f07863b146f189c706a2049c10480df0671075600084d307fa20cc362850d0976075443087a50f761ef449c85210da207ac1ba83c318723c321bac5950ae6184c3a488eb102624c44938ed1074507564ff89fd1d9a24bc187861d073a0f0c2b9400189a60ff441986c50a1a000413781e506ea15ec27681d5127212ea0eac4d30a421b440fc81d51cad13b63d290e510c205f44ff89fd122a24bc78689c107450dd61fe8813226a231425d87a503f224e429041fb89aa1d84182807908ca00140fd84d310661b142ba89fd061e24bc4ff8ecd114a24541fe913514061dfc3be850d273e14841ba8749003a15cc1e18f0d1bc6271c1ce86df024e11a413688a9195a07dc11c84af011a1a8a1bac6c504de079410188c483f717fc28684d50a3e1b143bf80790efa1d8418280051036119441984bb06ea48544098883119644d462e88ef123626744d783e709da07ec03285210e3207ac78f8a9d1e1a07dc3c7921922560da423444ed8a3e143424f84970b961e2c366437588420cac286851f0d8a1dfc40d88330efa15f42bc849f03f600743a687491256253c2b9864309da1484032886113fe25cc48a8f0d1d8a1b8c1ba85e30b4d13b63218579093e15f438c81eb1e1a245c488891917e226bc62589991e3e307454e8cad10c216340fb848d07ce14c490c86a1035211a20fdc6c504de079427685210e3207ec7a688c5136513b6137883305fa019443089ff13fa232449789b703ee1d8c27084ec80cb0ddc17e83e71a56110c03291a3068a03c40e144ed86ee0e8c1ce8125076e023c36b84ec903720cc2bd863111d644d44c583ff0802274c30a4819926a0e8a1d0c3a1073a04ac366481790660e843ac8294902b12e489b414b8336052a351c4d30bd61a8a3ffd1e30e2e127c54e81f70dad1fe62f5852b218e14821ddc39d07460eec09686128fd720e44a687eb09ce18523f5c94d12ce3e6c18888908ec313543bc84ca8c3318e43c7439b936e2534408880f10161d841cd86188e3b0e0c222817502391c3626a8465000e30b237cc3051ffd106e10e83be8317014400640e5897617ac72f836d159a03943818b2c81cb12ec2f58e5f06da2b34347834d01ca2cac2fe870d0b05039625d836d159a1a3c2f580e51666397c3f185790bb21c7459e818b1c221fac4c0418b897617ac1aa852b06da0394599868f1cbe2b343f18583167a15e42ec871d0fb6)) (q (ReplayFast.packedGroup 6 0xc0c4b3891f11ce244447688f106a614843be877f1d8615cc46688dd1aa207dc4b7838d095e18142d6859f0b4a03e42e680bb014219dc06f43538efa1dfc1818ec30ae623742bd883903d60c34087912b06a50ae615082ef21010906120842705720b9a1bac157006a12fc2bd84d51072134c000877707ae214c32d87610c5e2efc32a830305f601e4473896f12220dd40df84690182131470a43758606259c48f90850882112c006811307ce302c9ea87a5226a0b04338849e86af0f5c4298bbf05f645644028e3108e21acc842800c86a70e1c813435187ce391a0abc1570bfd0ce62e490fb0b610c9e1a98468858316fc2e385f3019611a41a98332857f117479b41678d021894314816b221232642e3845d111a128c2814157857e00043b084b901e64b6c26984d50eee196c1e981570c9a01e442991ff076e0f7c1608579093e1a041b186250c5210b427984ef2212059c16887cb14c90b064098935073a378c3ab8125226a197c314415787a615ec40989350efe1df441f87db08421a5428682c107460e740ab8595140e222a160c83f0fb6108434a80790eae44d433b867504da1804502888a846724c44ff8232857f160c07984eb077217ac26983e909724b6c00084d5057e193432d877d0efe083416081e504de30e46c7420d81e60c8c37c89110af224b424f85d30d020832160c0f307720fa428680c3003a15cc766857d11ba24c401280a30ba50afe2bd80f309d60ee426983e909724b6c26a850d00f2196c34d888311d627f448889311b1e0a743be823284d71b2c6e642358a4215ec07984eb07724b6c269865b048108ce1cf839d025a04ac3ab826d0ae6218433a8600841b049431441ff9dae18a20fdc6cb090a18420eac6b5095e127c96383ce835718b4314851d208506a62898d0d0d1a283a03fc2fd085e01fa0d3c0730c51069616983ac830b0afc1e541318ca604c20c1c83f0855059618280f28007069c4b740018a3e13543bb85ff00f220cc00080f30006204425d83d7138618bc18184d313b61024092816d075a02541bc84691bee3504220896f0542252c03486510cc63e6a04ac409075a0d5c896843d1c060252098c65100d104a62e48e97092d000e2ff800101e6135403c87610d8a1ddc0018005014a04a42bc849f02620f9c25d815587ae270c98d83af0ca619440ec81430c3e01a489793c705f60034063843d088212740e181090b8d04c60948579093e1ddc26a86c50bfe01e400080f30006001405287610262134c25d83d7138642644ed84090ca619446fb8f9c826304a403c8003000a119400080f309aa20cc3b085ff0efe147c3bb832b026219ac43089ff13fa248445289b702aa22a419887110e32148409985ea82ab01e42be857f000a119407984d5106614340ff82030a4218ec4828fcd181214cc6b58711097604ce17e8251227904c62bc849f0afa15fc36280f3014a20cc3bf851f0a1a04c4336886113fa26dc09982030c7638aa099c8330a3e19b443089ff114a24844548339190e1c5c06580d108f612bc5ec846882630cac2bc849f0eee1b1405288330a1a20c409889b3135e249c500833906622184065834d0976197c1eb89c30da2194c3288ce700d2171c1ae85410a9e4bfa098c5790afa20cc3be86c5190e32bc38b86df091a253c4a9895f0e9a175c274826b181223144df412980f2000c00284650bfe000407984d510661d84362851f0a1a1ddc4b388e7135625bc094865f0d6a19b433584bb0d321a5c09892fb0b42102436e84670176134c27c8a9c8263135403c8005014a20cc28f83d713864c6c1d7862f0ca619440ec8473028601a4897846905f609e484c913d1772031c646845882531b1405288330a3e44d41f384bb07ae270c1d7862f0ca61944239806908d20bec21e8bb906f21484088d39f09a50296419851f0cc615ec318913511d60f9c25d898b07ae41ac7cd4003800213543b086ef0006029402b851f0af601e441986c51f1218c42bd80790cc620cc3bf877d0d8a14342d088eb13163e6c0aa85ab11c602862bd883311d6262c4ff86151f361d540508131030a2182052c51f0c6215ec03c866310661dfc362850d093e125c4d483a911d6259c473881325f6262c4ff897d12de1b8c23686151f3602942d087550eb239a40c1815510c22314160890e8007000407984d500f220cc3b085ff0efe1b1428f87770006127c35a84970af226a4473847b12de12ec2bc89c30c5e1e2c6e98fd31e1218143c784690e6e358c10d81c706e61c2c3e587910441000e2ff800101e61d8426a877f0efa1ddc09483e7000647bc08885f507ae270c98d8065075e194c32881d909ba050c034912f278e43949094111822203a49af807280071ddc02b850d08d204cc27580030be904ce28f83d7026612bc032827f0a4104a63b085ff000203cc26a877f0efa1b143bb81290975000e0b280730006235c6278c9b024d05967718413043e0e441a1412980ae147c28683d7138618bc0948133095e181403285211d4e09fc4ce89a508d22ef462e90991126134c36881f9066104ce77f821b21ca0d740a183ae8253270c329865100d20bec1eb81df03d644bc290807300ca24e41198cf121c9049e06083651d86367400c85730dc61d242d1406587ae24e48e488530f92411a02bc51f0c12177c8f784ae8007) (ReplayFast.packedGroup 6 0xc14275856d095e068c09f8347043e08be1be84690b6203047c2891918ba3b8210fc34d095e3dec290413f8dde161410b833b166e04fa0d1c34b068a087c10b8391001a012c08d86a90345064e3bb80ef000200d40c98801100a439437f84290d7a068486f41938eee000402d80ef10a6056401a822f05e600340c981a1033e476a0c9c6bd0322064c8ed422f8eee000402d80ef10a6056401a84d50a424b1417f87370fde020c95f821f0cb612bc3be877f039a08bc9088f30845f20fc34a850d093e173430587f9079243140b0833c839b1af435b91e9022e0d220acc0870aca1f2440087fb05561ce417f40ef806a00043bb862f039a1594087864d177e15ec07787c90436200432d84af05f214840ac849f0b9a0f220acc57b0a4e04fe511846881df1ddc0008035039a043c23284d50d960e6403c864d00b613ac3178bbf0caa001413a8671093e08bc07780f30af620cc257852708d216c40ac40ef895e19342bd8655177e159431791bb266a149c38b84690b62288c11d852103be0be409f880104f2152c2a785c708be03ba13ac6cb0af60a3441985650a5e14343bb8353073e03cc8dd877d06120c1c13a886107ce0fd41fb83af009a061409284e718121f9c7cd42758d9615ec146850d13fe27f44b9894d04ea185415084e7070e200400e807b0a9e169421885c908c2181425b8520873f15ec41983ed10c227f44a6803f0fd50e6626a84650d9601e40028001021e19345df828d10660734317805b09d61ddc32f93d505420aac3be827513fa21841f383ed075a03ca13ac57b0a1a25343f58f9b01e604941d9423d8ce23ae2117c085045e03a411e41cd80020734352865f0c5e016c27584d50a1a1ddc1cc868110f21a2441c857b00f2043c5df828d05de20043d290e508ca1b2c1a9877d04ea03cc1f687eb226507360e68399893e15e4317805b09d6000426a85ff0cb619345df80790ce20d4c0b2827589aa20e43bf877d00b613ac01a850d0bf60f647e783ad024a09e413a8309060e3e6c006898b07ca065c4b98915088e0d1400e834d098a221a1a9c83911d6262c30b8615024a1d5489a83e707da3f3c07941cd80b600d400087770bfe01e432682e7000a135441c8bbf0cb6073450e8e8d0d5e17bc3fd880105f211620e6cfaf08ca19342bd862f09d6003411e84af0b621c5c9d2823b03be07341a986051b3d0d4e23284af0e2e2efc17782b700f21954326832b0de62a743df847b0b7e1abc400880505a6116415a822b076e46ec10380f307ee0e2a173c64d0af62efc317801f095e18147d782e708d216c400690e50b3e0bbc4ba88010ffa25642aa87110e723af429042e781e2007c257862f1f5e28742e3833908d21abc23d859f12ea2564173852105f233a2173c72d1e69043e2c1805b80b61ddc08788530bfd043e02d8353000200d426a862f0bfe19345df8657107215ec17d82e7036e06fc35886b308d2026c8728399087a0d341bb8521018207ac087830501e6276c98d862b029209d411193951b550e660db90e508ca1b2c3d2807907ce102460580f30af620e418291350ce216fc24f42e7800217fc5df82fb0c9a15ec01a862f00b60d4c26a8441088a10246b2837901e615941cc84690d7e119406085c90d96220c93b42598c96193c034405b80020e7c01a805b06a600043bb85ff07ae28f41b192db01e615ac0db81bf0e6a10dc21c86b708d20b4440285c90bde030487284af08b201242328e0f187646942bd825905ce42ca02dc35300021ddc02d8565074217c435e85ff1a721cd421c8a3d138a0b449a8854b0a590e86000839fa3f617fa1ccc0010aca1f248ad85fe80b7196c24f857900b603cc1eb85fe80b700d46b28353000213543bb8305110624442ff83b7147a15ac32a86bd0d6e06fc02d84691e8614821a9c001006a135428687770bfe196c3be877f00f220cc1cf849f0af20e8c1db83d701e60c1490a881311d623c449a8353073200346e8914708d20d3406086f8873320cc32f852f0d060e841198399102d0e8e4298bbf0d4e1a948ad82fb0aa23594220439f8d0221e42bd840f05ea0d4c8b0885286a7103c17a922708d203041db83d7147a03cc2b5835327d21be21cad289093d0e362b285510ff50dd62b2816886a70bd416b8800861b0bd4169880085cf152c3124241835a0032100c1430d0a18a20d6c5650d061af20abc5790b6e127c34086ba814320342bf857d0c4a13843b18fcd03a2017a01ac0a1006a055c00087770bfe19344e140a189aa00d403c883302ae134c000877709d617d42f583030bfe196c3b0864d0ef21df43bf8853076e46ec2b580a11d8624445de88e7066615e4065849f0d02170431486bd0b6e509a050c3030d2a14342b9859511d22434050874911d6259c4738945123e244419881ad06650286181807903ca363c4888c9b177a239c4a18331061a15e4100849f05ce1a048068426806b1d841ba84eb02ae00d425f857b09aa20e426980010d2a14343ed865b00f217d42f5877d0efe0c0c4b388e7123e250c4888d511a623b0c2ca88e9121a02841db81ad938e06b412040a18bea134c27588390af60c0c4b3891f1a6223b447888e7122226742f58079072614343bb88530c5e2efc15c83530a42028442c81df03b212bc60e90610e221ff2050c50d09a613ac2f588390af6))))) (q (q (q (ReplayFast.packedGroup 6 0x14b42a484f50c16020c0d0819f08860e8414380b3233202d43d285a317c221821d0cdb5255a1d9a08ec327007617ac0df86d104c647ec51e83d707ba0f7c1a686bb25c614642ae834926ee461c0068db5033e04721a4c2d700020d2436941578bd61b44193803b04c60f5c1ee8a3d23f606fc12482d70606180c30282810002196c0ab8fc285030abc27b9187011e18940cd828087331d0c16b887109950e4613e84cf06ba188497b438d8c8618fc1e885ab12750d56336823883c70b5c3a183fb04920c0c01d83270da217ac1a68355147a0f741eb80f307fa17448fd80f3106e132c23287ab095e1c6c1c685190aba0e4424f84850af236a40f184d4872306fc07988370be6467432f88790d020bc42bd844326521c321c6c1bf0d7a4b8c32f85f310c230d424f435587f600ec19386d10bd6098c2e8434985ae12bc12483030c06306211cc7ad0dea1bcc1028238867717cc07d42f78d0a1892159c7b314a50abe3e682ae85631ce4718424b84961db2119c791010a08ca131d46510a60bdc5df424b89ee01a207dc8790a6d023604684b481ef02e497140c58c9a214a01dc24906aa17ac3688327018a083421582b10bd61b4419380c5041a12fc1248303001e0d3417e81bf1c8e518c1598ea101ee17242db803b176e0f8c32d835d25f618dc0d6403b864e0d342f586d1018a092418182b105fa098c1068e4728c60acc07b85f3093e172475081bf097e12bc0078fef07aa03ec079800b12ae25f412586bd0aaa1fcc5068ab1007611946ff84b28497197c3548eb910061ce423240f785fa518c75082b31c8e06fc13184af041a003c3bb8fa10d761b0403491bd034215943f9871d083e327c12d91a501ee092c34084650af61b0c38b8fc285630d343688327018a17ac17e82630c09083617e820c84c701143a28a0d0562098a193c24926ea0c9a16ec687126d09160df85f3048903161a485eb0da2031416e85d085030a0400642dd8be60b72140c281006d0b760df83fb048b0acc19d40c58e860d243118245095e092418184cb0eee1b442f5834d093e0fec06285d1056606fc19d8bbf0b9216dc3028fc30cb61b1c364879300b202a422283e705ba0e344be89c913fa0df43d988610fca197c2aa80e0871b324462789e91da90df624083531d92427c32f8f830c490d4e06d80d900990d263688045048a17ac1a685d10bfa06e42f38121837e289402c8009109634441788879024106e60df83490f3503164198837106a13540798a2500b206e432980c486930acc3cf852525c5031609e8e9502f6031427f808e86772efc97181790a4a01a2073c0e70bee29da17fc5250ae10ace17b82b328c90b5e1aa8248855f13f43b642ab89fa1a0c312424989a6091458984d326ea0d3412485eb0da20bf4a31827590da2c1a127c4f70c49092626993750bd6091c586824f160e1e740df87430492095651e83df07ae29048fd856b255e4afc9928362849f093c269424b8106021c2af424990c62c42123c4d310d62c4a122cd8310d61d0a090c12120521aea046c08d0e8a0bf416b8d950f921e42119c74505fa021c2b190231b2908be0d990e4843f0bf4721820d8f2e290451e800883bb04f404741cd86d61c920d8d1071721068e1ae83ae800300043b041938ce20e7a095c6390256000c2cf41758c9a189208bc57b0c49043e317904b0c9903be0638628806b3ebc50e91e90d75000626a810f08ca1b2c077805b006a00043bb85ff10a601e40028175010e045c34185510d0e0e340cb849f0e22260c25741178aca021c04280790d7a1adc8f4810b022e149c2fe83a7093e12bc38b898282eb043c3bb800100b617fc077885303261f640ba81978ada20043fd82ab0e8a0bfa0bac10f006a00042ff81930fb2003403c80050eee03bc26a877f0efa214c232805b09d612bc3028717032e068c0ba856b1baa1fec20a8255048e0d0a0bac2ab076e1b2c8dd8069041a087c0d8817508d2090c1228ff083471ddc000805b021e17fc07788530c0a065c23284af0e2e00d40c987d9001a01e400284d510660edc3bf877d0d9613ac89e88010ad646ec079820d043e0c14234824904961f7c0ee849f0b6e3bf20c9c10f006a00042ff8079000a1ddc077885308ca016c26a81090c0a065c17982130eee04242578193010601e44198853076e1dfc3be86cb09d6068c10f91bb07b617ec2b590ad039a0d0c32f837d25123f1c2dc849e843f20cc36580f3060a083423486d721fa127a106c0f3060a0fb4419850d1f0a03041b28915046608320d1c213095e064c1db88050ffa15ac16c91bb01e60c14558849f234611a40248f8504ba245c0ef8f44832f1194275852108b2019c8dd8fa301e504262b692bf032e216440082d70211065e2b692bf05e60b24084c56d06960d0c1c881091225064e38c87170a4212bc1798858827f065c1a5410f827e043a0b8c00d21ca3cc209fc0ef0eee0004429805b006a04fc2bd8579093e1a043148faf284e1af42b591bb02cd04fe07787770002214c01a86ef00b6135409f83d9055e0aac079865b02d614842c288590e72096c12e837d009105ae79584ea827f1ddc077800100b6214c0ac84d5006a0edc27581930ada15ac2578069237605ac0b8817501e60c1409f81a30a4214ac7bd41a38346379472690c683470c1411784ae827f) (q (ReplayFast.packedGroup 6 0x14bc2a784d708c2341c53e8fc3088e05244ce8c4b183e30340fe8dcb1e9a3c94269825f13b603ca0a0c57b0ada20cc3a980010a1a11041f392bf001a15142e485ef093e03d433880f310c244d4189831113fa01ec1c3839a822320cc3da86cb030628f40308521022212bc016856d177e068417d87990e222012088c6cb1066060c51e80610a4206fc3da87210342214c0a087f70aca1a7c08841a1837e193440e857b06f22ad426941418d7a05043604183837e1e5c2b586551f420d8c48e89c30b9217cc32f84af01e64bb424f41418cbe17cc1ca411389fa189207ac56d07ce10242d740b9881208741a1834b06f203d2052c00109aa12bc302920d012d00ee23484d3064e2aa2007c13d045e301c063400b814a002c24b86d10bd602e401d8327011a050416b80a500161ad43a1849f0da217ac05c82fd064e092425781d50f4a044c00887c30eca003c2328227090a078c4ff411383aa1e940a082d7014a002c35a81830e861b442f580b905fa00ec19386d300b620cc08984650e72439411389fd136e1d74270819983660bf4402900b13aa148c0d081990c4d089e43083e71bf1044e3a186d310660b5c05c85eb00b607543d284af0282029400586b50a3e127c12486ef0225075616b84af0282029400586b50a3e1d0c24f80b90076092436885eb03aa1b4c02d8833127211940028113890a078c4dc89ff10ce3c9443084bf022609941f3931a83c7333c45281e30b65075600582d70bd60ba405c414181720b5c01d86d10bd61b0c294893908c9002e0c180a505ae127c05c8249060600ec19386d10bd60d340df888118da391c25783b704aa003c25f800b0c5e096432782a50b9a15e43028d7725f625cc4fa8849000214a4514400b85ae17ac05c834d0da20c9c63681bf0306391c12a84bf03aa46f4079800b135625f44ab803b110212bc34a8743014a127c3ed80f9049208ac113893920321194388848519561b0c161832d0f7e17340a0867b0b65089e16b85eb01720d34368832718da06fc0c18e4704aa12fc0ea91bd01e6002c4fe92af001e0f9c3a187a505b22184006865f033218a20f1c32d0df507563259245035a0d720c1c6d10bd602e416b803b064e0d340c184bf011a07540df828718d9075616b80a50bd602e40c184bf00221b4c0f1883904920c0c11381d508c9089e16b80a50d6a17ac368803b0172060c25f80110da6078c41c849f0b020924181893900ca1e9407991370e85078e25f80110cb5060e16b81e301e6089c0c180b905ae00ec19386d10bd60d346368e47074a0d74996865a844f0b5c0f180f30bd61b4419380b905fa0d3411384650e72060c723888906b9089e16b8249014a20bc2f586d1007602e43a1883f044e22042154227893e1604181896712fa08f425741e385ae029424f85eb0da200ec12480b9105e1d0c3388581001625f44d589fd07fa219c430851f0f4a324c49c9019095e119438884850d861bdc19685b4814b078c36885eb01720bf412482d7060600ec193834d0e860294008800f097e089c232834918da391c1db83e7045220042b58565237a03cc005891f047208bc34084a7058108e625787170d8603cc00589ab0f7e247c1f385a90606143407c825b06aa24c4475839100e21f0411c43918b0e16a407c839102fa4ad4006439189f218348a788d101bd0d56079800b13561efc48f850d0ba6156c096826504721dc43e085010c1a111c46884f901be453a12dc589025e330a114c5f31c8e31b417e87650f8a3934344840d077a171496992450cfe08a43f6825a86930b5c2f580b9014a0ba6008842a845f13fc3b6422785fa1ce40c38eb709623a0c11340a5869a17ac3688327007602e40f180a5045e061c032842a845f17ac3688327007602e40528939045e09243a182d701e60ff41a685eb0da20c9c01d80b9014a061c28f87390da620cc0f182fd060624e4402900b13aa1e948728f230a4606840cc86270cc615ec17441878e720bf4723901911124394726868920e502963a186d310660b5c05c85eb00b6078c2d4824906060c9c23280050d9602940798113107e002c1e2858b10ce27f40df85f30aea197c35d862f1092183c4fb89ef137624b43ae875f030e14d4136867c822702e416b803b064e1b442f584bf022606fc131828784aa391a089c2d701e60b5c28f80b90bd61b4c23286cb0e860014419805b095e0924181850d0c0a1c5c7e18a7d0afe26746258c1f06aa15d2085c42d255e107c4299047257d029636982d708ca1b2c3a18005017217ac02d81e3095e1b4417e8249060600ec193834d022612fc1eb8263088a10f488c835d014a11ec34585bf0216171a089c7430da217ac05c82fd00760c9c41f858b037e391c2f9835d0816151408941e38da217ac05c803b011a0c9a05cc2d7017201e2073c1b301cd02e616b80b9097e2194265415784fa4cb41ae414ba65a0e4205cc3270da202e42f5803b0ba2047613191fb123a159c51e40b985ae132c01d83270da217ac1fd874303c60e6428f8263147a0f5c079883702ae02e41a4851b08e902e63a182d70bd61b44193803b04c60f5c079883702ae04742f9849f0ce206fc8fd8a3d04920ff41db8303069a0d24302814b0d7a146405c87730f4a099475a8860829717cc2e4857b037e098c8fd8a3d07ae0f741ef86a90296) (ReplayFast.packedGroup 6 0x137c23d849521c2341c7d64195a5b61cdc2b6886f0aa64164596874f15fe0c2c362857912ce002c48f8e5727460efc0fb8acd0c9a1c1c2fe83bd0d82065487243c5874e1a3c39b856d00161dac682800d04020ec41df8eed16262e2c362830310721b5407180c115f62b842fe804510be06d426f84951a0e1b021dfc86f0aa620d45968aff0af61b14338830311da26a407188ef08f62b9c42f9316834b1a3c3a2856d0c9a08047ec83bd0d06003417989c5100646ec0d243bd8d6e1af4a148628876317242dd81b50d7e1b044278c9c8403193410043a78d2a20fc005811905160ec45238b3d232a3bb45af8b1317161ca436290130606207c4ef8c911936259c3e98d551d860e9a1d8c00b10de154c9a58b2d15fe15e439486c506062e921d3c83906790e963948b00874334bc570439ba346104c3ef43678d0216fa0f9c367073607ca1cfd2a307320e6e3e788788733126c38741f386ce07cc951436789363cc41b342f98bde1c44219849b25e10b4e169879505f10e5e39f8217077d0a8624f85790b760a8203dc49f0ce220d44ff8ccf122a25cc2dd8469213e01ec0608fe1019e430c3c743958c2618042ca890b08de440a1c8c5150a2e35da1bfc68300190dc624d865d06cf21e47a943558d8e00721a4c01d06490cb63628bba864f0cf43c042c39922313c16142f98c9a0aa416986810c52044c27f83d904fa050c00680c7075a0b647de42ef88d203041b28fdc85d332446278967058751dc60e40ef8c9a03bc16186850d064b340ba800d07b604f419b42e78d86478c242843485af15ec62442d3977e1a04154862909ee04f403442c38f9e1f3416182cf8d0a0032077c64d05864b3407742c38f9e1f34160c00d028618a215ec83723ed092e2bd846f1eb105d6512824a81df19340ba84f709fe46ec03480ef027a3a5215cc9b702460ad65d382b189c20aa63408174854331bc23442798f4a11ec2544277860e0dfa138c83d025a0faa12fcb23181e2e1212ec49f09a60c0c4d4425b8f06358212cc7291685023e27b808f001f003c0a187648427084c12e41cf8e52073a12acaeb1d0a2112124c36701c901ae41e91f6807301a48dd827900d60eb434080390a06189211cc313072e302427384e5133d08d6a0c8b9080d709e43eb806b0c5508a63b28bdb233213ec13b800c844f19843318b5e843b1a74154421b8e522d3a0f1c14d02f506361678e16813b2cf41b88afa8133063404c402795b206bc1b68026809b1d4c000804d03c609bc04e89aa83c71434306804d0ad225447a686fb0e4212320b7c8390ea60004286875d02de1d7a0eac57b10721d4c000850d119623ac89a89bb131610043af83cd0c72142a0d0c4d3102a03ca0c9c05f028215d4088c65f284902961f6883310c20e7c4fe8269013b26dc792405f8ea60004317864d0af6017c232809d01e6044432d81930e721cdc290804b095e18140528097093e269462e859f0b62364c69084ea83271d4c32d8111013a03cc02f84650c9a15ec5df87990c5e000428681930d4a15b42b281a1095e181429082e705f2127c3fe86710b9a1e943e8896f0b3d064e3a9865b02220274079805f08ca2efc3cc828d0c9a18bc40287fb05f61e943e484eb03260bbc43c82e6832714340c9849e83432efc3cc862f0d4a15b42b280a505ce127a088c09d00be11943268bbf106615ec25c87530cb6239c48888eb1372134c07980010a1a05240058ec502221e94872817d079904463cc87fd22b20be411a409d80be1194326857b177e1e6432b86550c5e20cc3a980012376196c088800b09a60c0c4758967131626e448f809d0f4a05243fe83570571052638887391a4a148204ec8330ea600043ae875f09ca139c132806b07660eb409281490c560f9c30b809d066219dc0e882bd009904465df87990caa46ec232864d0af618bc08881a10a42161417c8739056220142fd86a505ce01b41d741a1895e196c05283c9093e16c40c1c5270bf61bf2088c7370ada086c40282a10449017e5df8799051a04442b6850f0a42060c0b287190f6a1b2c4198753000214341c98307061233444ce8c1f181a07f46b5875d1e4a09c4228805e830704445df87990ada143c29086cb0c9a15ec419875300024c42088c64d0ea60004257811102d31c5c60c4111895e1ed4326857b0c5e1d4c00083b12232349c181847b0b62310c26940f588ca1d4c000811101ea12bc0b4862f0c9a16c42bd8d2682d312bc08884690ea6000436581690e2e20441654169895e1c5c41987b50ea6000436581410c0a3f1488d8a7d093e26743408c0d281e045a0a0c4af0e2e20cc3a980010d9618147e140f588ca04442348421107e1a543ed88330f6a1d4c00086cb012215b429081410306290411f81bd02d202f438c865f0b9217bc24f85791b72122c07a8967111625f44d58a0518de07f430040f58ea600040888469030629040de823f017a17bc1ef80910a4220cc3da816519a203d44ce83ad181a3afa0c1c0910a42214c4e18369076e42c4079414188ca044404880470a4215b441987b50ea60004365850d0c5e19345df91fb22b6195c14682fb0f323a342bd88050e22050435881830fb20adc16c82d3056a077c60d899d1896307c60688e71ad63d343ae8f250cca114412f931b01e5060e2bd88330f6a1d4c00086cb0a1a))) (q (q (ReplayFast.packedGroup 6 0x23ac4099193004a1fc41c588ef126227fc48d82050ba60e7408889a3025e037c7c9890711a5064e07984d306061e3415285f912620e740ff826502831a1432341278d860c0c3c6850d04a6485c41a857b11d6204c4b388e713fe246c493897d133a25bc5f583330a42032c088849f10f232642e084af0c0a17242f987171f8a1ba41258469053a049a088c8350ce208f443084af0f4a15b43a287fa81471e3427587c301161dbc07982bd04ca26f41dc839d0e221cdc39c89310c0a4104290403981021354269807909d61a3c32d803908ca001405180f30972044424f82a50af6048c4fe8192822312e4079883300be134c2bc8a9903420504234865f0ada38f2051c08108ca01e4419868f00be134c2fa83030146127c152857b0282044489a40a38102134c03c939f0a420c0c41985f50af2050489a8671034900e6040865b00f21354419800109a617d4275850d0d1e1bbc01c80f30972028c24f822f0af6259c473881311d6247c48889351372002c1dc8ec5261a09c416d83cd025e1eec33340a3897203cc41984d30af2259c473881311da247c488893511e2065400583b91a6235447628a2d261a0e740e980a304da41c447041958af212e407988330a1a19c40d0803f0f761ef41dd82690eb6142c14a8639025a113a01cc0810cb601e426a88330002134c2fa84eb0a1a1a3c0058303032a127c01c857b0292259c47388eb1f1e247c4ce89111372181481a8ec30dd607dc0f687070f4a43943ae875f02fa0f1a0cac3030cb6135441980010af205244b3891f206a07dc38387a521ca44d4338820081031a3c0408195001609ac152830b167a2c4c5c1857b06061b0c1ad8b29107a377c4b383c486b71b0c1818715148e1e343a987db107e485c43c835b01960e9c4ef89dd1922326c5de91af1d8634c41f38e19177e50944298b4f237634f42828898874f207c18e85e9169e0bcc570435b993217045a791950be63124570430b8d1e020413582a5106a0654005878d10de2bfc599857b0d861c54181909d12ce2cac48f89df0ada207c2f48acd05e63bac5f58ae70e8a143c8ec8bbf10f25092179c5ef0f1a485c02880fa84d71a3c0ca800b0f1a02043e1808b205e1dbc14f89bd0e221ce426e870f08f609ac57d8b3d169e28b4600831c84d70a7c00582bd10de2cac573846d0bca0c740f589df13ca44746488c9b1f76256486284631d763ac48b8851100390656040868f032a4b6c17982a5074e2cf45898b8b16522e0c1ad857b061609ac4e883c595f6277c1dfc68f063a43045a785c90bd215b43a28ae110be011424984df08ee341c0e043a7874e21bc57f43a785e6351c3478081054a065496d8eeb0016353c4378a21166a2c54599857b11061ed438a8971133a244489a87d31aaa081476286750cee251a179c19525b63bac040868f045e0bcc59e8b1317162ca42bd830b06b61b144b3802512e2277c06581f7063a2d3c39b849b25461a24255431d8bca471a179c22f25b6002c6a782f30d722c2c58086c521110bce00592db0aa621bc82c857b0d8a42744b88b2b03ee1cdc618422f8c9a1a04154862903820afc11785be8383375450f419581021a3c00581c1148e2cf45898b8b0d8a0c0c0ca82a5170615ec41c871513a2239c84e88fb13be26744888b4f23a646bc6aa8ec30ada17bc02885e90b2a2b8445680fb008210ec57d8745008a217c17984df0926271423b419583822e2c34786c51626020401c8839213a06545a741c18d1e002c04081c11a8e0a9441a855310de2bfc599857b060642743da8715273e259c1458ae71356277c656881f08f617a4157c85f15990a963268681055218a4a12888d06ce08be2e385f31f6907063478081007220d42a9886f15fe1b1484e828b032b1cdc7c740fd8d8a508a063cc4f1922002c35c8b01161611b436287290af617942d186e9063a3dca01cc68f0c9a1a041008629038a04f406380390ad61adc35e85f303810206347819500161d4c3ed883f01fa3bac6a78081148e2cf47768b5f16262ca41dc87690b9e39dc40f89df1922326c3d78ec3067e28b457d801717061b0c44b8d7d113102060ca80fd1a9e3bac005886f20b20af45108b2d0e9e2bfc0408d87077d0206347878d0f861dbc132822f0102207c38887290ff615b414540818af2277c4ee8c4f193624bc4b38bbd19960204762839d1dee0f0402a422f8f1a1f0c3b7864d055e08bc42989bd054a1cdc7798c5a81fb1a3c0ca800b0116094c1d38a47167a3bb45af8b1317061da436185cf060643044ef89e513ba32446278c9b135e2ef466591af01023b0c29d83f101fa251a1d3c86f106a1d3c57f8b330af6108a0ffc78d0c9a214c0ff829e84a71e34326808f291905de580823d1605022e3e1878d206e094c5df8853237615ac045873902ed06560ca8d47074e4b6c1df8b3d1dda2d7c5898b291706173c1ad830b1ae10efe4379059165a1d3c57f8b33061615e438a8967001636f21d3c1951a8e002c1d38a47167a3bb45af8b1317162e0c2e783030e2a43044ef89e513ba324464d89af177a332c8d78d551d8614ec3dc83f1128d0e9e347800b032a0e9c43785530e9e2bfc599939f077e069457341958d1e0e9c2b68737078a3bac96d8195167a3bb45af8b1317162ca436285cf06b60c2c1af904d15f62b842fe804510be) (ReplayFast.packedGroup 6 0x8642687990102196c26a883300be0004275832b093e01b433885210a56008447d897d1c22427c23d803f0e2235bc3828ddb0f92089201fc47b03d615ec377850d0dce2674606894b11ce00fc184830700e212bc7348a151ac501c623e8a23218a1904322801d11a623dc16f80dd00e2082a010c1eb1922326c04b86e70dd612bc38880210ada1dac0608d05001a11a464e9326802b009434780150f1a039459e81090b92173c2f48249013a2d7c5708b83165200d4381857b107a377c57d4109802a039434787690e7a2cf4523878d0ea600943ed883f103e277c6278c9b04d22ca432483b91d8a28b4980833f15f60cbc3818b8316be04241c8889884d31a3c00a80e50e7a1da440f89df129a326c6278c91167a291c3c687530fb620fc1c9808b04a62e0c2bd824b03a61b0c0848899051a0cfc86181ed177e202c60e86e910a62d3c23084670b3a46ec2b682770a5a2384270902682131b0c64d8c910dce1b9444b88ff08320c243178aa10645039634780150f1a009408485c90bca17a4134809d10de2ccc58a80e50e9e2b343618715060a1c0c57381eb006a15ec20e8d98806b1934340803510a5027634780150f1a0274145cbbf109e09f41c2409d8f1a485c2e4809c84e71d940cb42698d1e0054012928305761cdc14541098d1e009400a810904d20af44378a2116662c5407287150d86430418289df1d5e32446278c9b24961a6c0f681eb1d8a15ec2bc87490ae62b9c3268b2d1afa1c0c3409425275509c67dd824b034909a63c687530fb620fc1299217106a15ec4378a211666039438a86c32182277c4f28c91189e326c7dd89671146092c0e981a50612214c44b83b72376226414c829d0ad6307437483291656119c06081970c3a2b3400d87c505e617f42038ae682131a3c01280150ea61f6c41f808b25060aec72f87110e6e0a7c40f89df13ca32446278c9b12b221bc5108ae716563b140f58eb1082e3b5476e912b00a6226204ec85323760f6c2b58fc70d821adc0da88790eca065c08c4015802a2e2c59e80250d1e1b1404e8b8304d217242e785e516be2d3c08492db16521cf432483b904e2277c1df8afb1f4616346ef42719936163c4b34269802a2e2c04e8b8304d24b6c59487150d8a291c39e86492182277c6488c9b12ce492c135cd550fa63b143a4857284d3005404e8b830e2a2e2c362873d2182277c6488c4f193635543e982690af620e44e881d324960c243c794770dd109a6347873d167a291c0128695107e05645a79195183a0794449833d1d86030c647409d802a2cf4012868f065e1cec04e8afb0492207c4ef8c9b04d228b459442698d1e009400a8249065e2bec04e873b171608e404042498b9e17945af801f169d08e60f588390af61b1440f80e313be0c1c1848c91189e1f4c37481d30f1d049e40f901313be18bc64d8f7d10a50056012868f0fb6049c6a38015106a09244378a21166a2ccc58a857b0e2a0394619869b060a267447c891113ba26ac7b98d550fa63b1440f8d6b0b2a17a4456890d159a01043f18ae703d63d920a3c7150f6a20d433882eb0916122411c90c1069a25b4065909f0752333c188831313fe051a11cc83513be27744db896718961c9c43083ff080208e2124c015024e351c012868f072621bc5108b3516660394124822f0b9217940848b2a845f1ed438a857b106a207c4ef89e51922313c4db8967249626bc3e981d3045e0c24657838712023f3460442498e2a15ec5108835165a1d3c175881f0912277c6488c4f12ce1f4c6aa81d304ee165a11ec5ef021328742b68051001a104c11e86c1021229044268df2847b2efc4278988845f074c12582138fa615ca0e9c57b0c724ce20d2c62f177e043c2cf828d08ce00720b8c77714821b9c372815108ad00560938d47004a1a3c32681710d020aa431494251f5e138444682490b620124a1385c7035a1af4078800d0ad6140c00a819525b6059c429877720f21fcc3fb8213236a3efc40f89df136e21bc1398b34832b193401c948c82e3049c6a3817125b621bc5998b1501ca2cb43a78715060a064e40f857920a105c63478127004a056408c886f166a2ccc0728b2d16561ed438a94012181057e22c806682b3193401c8853237615ac10083bd0d0604240064127804a1a3c09392db02b2057c00f886f166a2c540728b2b0d8a0c14844415f8d1e00940ac812725b621bc59a8b1501ca2cb43a7857b0d8a30cc182867113ba038c36a8c77063a2b9c060847b055e2caa0acc1270c9a07040ac868105523ebc31482bf284e171c0d680f102e10566093864d03824b6c0978e5f10de2b9c59a8b15165a1d3c182857901c504be3268739042e431c38590e5057e0bda093c081106a15ec124886f166a1b14093801f165611b42f28729063a3dcc16189de824f1b1451082490af62cb43a7806d15ce1cac0f581d701c6277c18383091922313c3e986e90c3224a2036d0c700da1054872406d8e72431c10b8ee321ca1c2c1a5882b00da10a42648fcf177e18d206fc739042e42bc50740818c9a080487290c70072214c1ec91bb02b229c42b58067271a05c42608701259e1664279852c807308043268a41109a04f419b837f0c510096347808100f217d401c84d30606002c3c6875309d6028c23286c3024e03cc15e83b902be14840c9857b242a)) (q (ReplayFast.packedGroup 6 0x2c34a883f10d6291c5c58b1316be3bb436287790e460c0c40f89df1922313c64d89670b7a0cb46aa87d3107203fe78583268083014c005801517222c3494e8b59060604245c2812300821b3c252812f01fe0cd40cf9326825f00541eb840d10a60ebc09a8a24808319c441a8015060628ec256881f0082277c4ee829f1922313c64d8967177a332c1eb81d304961b1c77b812f10a601542b7877703da1a4c3764123802a03bc59180410d9e129406cc685007e18a48ff81371449010651d84ad0842207c4ef89e513ba326c34d88a3177a3a1c9d180cb01b22b6c3978335115a243457a804103d63ac47b241099066038c3628af50daa02d40608adb037e45da029c00b002a1a5441f8623103e277c4f28c91189e25640848a4717222c4c5af8eed232a2d3c1818d770b463f840b080bb00a6134443e89670dca1ddc3c28853067a0f5c0354109821221ac091412f81b2427a091c00b0c46207c4ee8ccb177a312c4f2895913be326c6278c9114762c3494e8b5916920c0c23684811aee168c7f081610176014c08888350ce23bdc84e872f0c26100c1628860822328ec34a883f01de0cf459181ed07820c82084c00b0c46207c4ef8c91069e002c31180fd903e277c4358b91170a2c3494e883301f903fe5c88b0d16462d6456d83fd18e9037e2ed8d80814b160407140a381fe1d7a036cc4f00da3c244c2405d8f0611bc02e824a813f32743484015802a12ea047cc4f1e12313c2bd859f08ce3eec4c2806c81171e34007808b0ca2023a045d07b23760ebc1d9841504fa003403484fd0ca60772040c03f0c52194c034407b8bc22c1a03bc6530ca250e2036c57b189e01b2038c5e116e101b64a685a101a63e6a033cd55042500fe328824e806b4b340ba865307b604f4314833700e500960f6801c80431c4465286ce803f02ec02940158d1e009400a84eb00f2007c3c6802108ca1b0c01f80f3057a0c141dc8067006a15ec6ef88130a42246c3818f8508d100d6326803505521a0442985ef111a1aac314406781e60ee418283ed057a1194361878d093e17e42bc893113fe1a6c6ef839d12fa14841328111028207fa01fc68f002a01e400f80210f1a009490b806710a646ec2b5806d093e00fc2e683b104e612ba036c853237615ac11e88791f5e057c35e91e90e6a10a40c890ad068a090c40240678d1e007c3c6828a807f127c3c6921704a60084232875309d61f6c41f8853076e46ec282856b007e065c3d2876502fa019c2fe81ca80cf15ec41a86c308d24e2423480c106ca127c338857b106a1434184830700f621841fa877b1c2230144be8639189e326c45e8328807f19c42bd88350d861434257860500ee27ac38b897d0c72324403886e903da2262010c4eb0f86022c3fc80f307da0c14051401f802a01e427580250d1e135402f80210b92007c2328005007e019c07980a50cbe19c435b849f0ada3ebc2d84067802a01e400f800508ca008400080250d1e019c11e84af0b6201b488c40678d1e009400a8079003e00fc01085c909aa017c24f85bb0b9a12bc2b686b70d820ec40dd860b1482021c2a8819710a500fe00284d500be000427580df007e03ca00fc021002a01e434784d500be0094040857b013e03cc06e801f0b620a14033852081bb172424f85bb0b9a12bc2b687370d8206d40dd90e514821fea04fc0010cb6027424f85cd095e15b439b876b1a0a0ec400640818d1e0094040809e8043005403c84d510661a3c02f800109d61434012802101e60374232800501be029432f8671093e509425780e58af61b2c38b816908da349c37283130c72083c4ce40a58af6135436583ed1066000428680a5226a218431c8311062627f44db816e81bf135423286cb000a20cc02f8001060a0ee406f82a90d0213847d7875d08d23fac4dc40df860a119436583ed1066127c2fc8579126226e489a930d0eba197c09284e10c4d037600a802101e61a3c26a8025013e15ec06e801f095e13ac1dc830500ce11b4290828505dd037600a857b00f21a3c012849f0ce20c1403c84eb07da20cc362806718ee44d413c8520813f005407980790d1e135402f800109d600940e0865b013e007c34084af0c523ebc6908167284e148442990c9218d027e00a868f09aa196c012849f025e15e40b5852080cf1b140b54021802a01e434784d500be000427580250cb600842328005007e019c11e84af0e2e047c88c846900db11ec62140678af6196c26a883300be0004286849f0ce2446c257856d00ce214c1db91bb00da25f44d589fd1c22427c61588610912032c1f383f707ea10941a2834b0c1a07dc13b8caf13e61c442908243138901b64db807107121d72033c49f0ce2196c26a8833148221340a8806712fa27f484f886101960f9c1a583ad03b60632033c001093e446c25786710af61354419850d192226dc0918fbb00e23344792866506121184233878f0a420994133863d0e8a08941d686130f120f9c61b82a0807f11940ac8039032a080425788530ad6057c88d849f0d020e6c8f486bc80430054347865b00f21354419805f000213ac012832b0102027424f806d004219c429088530a5607ac1db91bb00ce1c446c888fb12fa384401f909e813b15ec377801f095e060c2348a23023e14842c2871101be027c2fd40719922313c4b394770dd5) (ReplayFast.packedGroup 6 0x10cc55c8b7d02b2430404789df13ca20442bd857d1922326c4db924b135e19343408d550fa61d2411a801d00ce3cb4050415986da073456d8111837e48ec3ef40db970a20cc51d8695107e036c047857b0d023ebc7a98adb0c462d24060881f13be32446278c9b1aaa1f4c50d8109249d036e1b681cd050a2b6a010c01f0d2a20fc0108a4717222e2c58987230ef2036c5c1800b21820c0c4ef8c91193626dc2de8d55065a1f4c20c8323022220242bd82b48223313c4e885a10213058c19e40db80422e445c58723003e002c40f89df192216f4463919515f6008e2f7873f1211008643580231572351c219801f002a28ec5868b7d170a20cc00590c10606277c4f28eaf0042324464d89b7061e492c4d781ed0af615f46aa861d046a00742b9864d0d0202841e187a0804721ac0114041802a108441f80bb22560c8c14d83d08047007c00a8a3b161a2e14419800b060600842bd857d0d023d4c3118b49103e11b44ef8c91189e326c9258d550fa61d24449801d00ce058c3d040218d8a20cc0848052803f005400f84330042008c5c88b5f1dda2e0c36180db0082192407f873306da1e1c5708dd1001a03f4035896711ce255c4d5899d05ce2d3c08e85611096247207fc6c3002a207c4ef8c911936259c035864d01b203f4006878715f607ac66881590dd1036e3618a471626002c18191d313be27944ee8c91189e326c4b389af177a332c0a78f0b027214ec1ca80db03120782011c021003e21ac00a802300824a745ac8b7d0d862c8c34d897d13be43040e6836d0f0e2b6c6e8800d01fa384484f926501960cd207ec64d0555010600a83d70812276c058931b1bf60de41bb828304461752011c86b0866002c40f89df1922331c64d8c4f13ba1a5400a883f161a4a745ac8b7d06061b0c47391af106a0af478583d7018a1ddc37288ff08de0cf2010c01f0866005434a883f1a8e00845c88b5f1dda2e0c0d88b8b0ef2446c5a7804101864304399836d00462b82061cb91002a277c4ee8c911106231c5948afb06ee02c2020cb9117161de45238b1300160c0c8e989df1922313c64d89d112ce16f46aa832d029e03fa010c01f004221ac55c8d470866005494e8b5916fa2e14419808f069a07341b6818f15b63bf45a480238bfa06e408e4021803e10cc00580fc803f0054020801f17222d7c77680c3022200841a6873306da085c1cb8aa515c210446b281bf22ba06742a685411ef21af45058bbe80432ca400a8723103e277c4f38c91189e326c0108ec50496008c57d81eb2256048a088c015081238645df81108247326c5238b290c9201ac758816112cd044600a89db0162057c1bc90ca80473244523837700460e5c9018b290c9201ac8ca80cb02d6259a010c0150e46291c34a883f0c9a03bc06c8b290c9200847628afb03d639bc758912b067a15cc809887d02b21b9a061cb910e4600545c586c50ef2044440f834d0e660db4058821715c22ca432492db11063f0c4ce896f232a0cb4061862f0f01044636289df13ba324444188c71652008c57d401f8082005400f8123022221ac1a68b590ce207341b68217072e2a9456d8b49082235940df846d033a15342a0847b02cf1af43178d8a82230104091886b002a04440e6836d23f62efc7068ada8247007c020812310d6059a0b5c8b710fa13420b3c8350af600545ac816b13be059c627827082d70c7415687751691059e51d801513be27746278c9b1996092c0e9909f0196480c57a81eb2256057c591869b1d62058643e857282bf005490183d708123864429935f060205067048a248247007c41a857b008221ac047c015170a1b1404780530c5e04240c7837906ee2b6c3678d2e803f010400f81230c9a005406c80210399048e020801f0c9a21ac088c015069a02c494e8b8504be07341b686c5133a25bc10b8adb0186188c5a4846d1581030e00a873f046e011408e82610f3d007e020886b003d00861bb821724062a943c3819d1aca1324089401f8c9a005451d929d16b2023c5c280ef01b22c8c15e915d060a008440f89df1922313c64d924b12ce3b14363801f16921dd457a81eb1d620c9489589290f1e007428b8eba803f03bc591881f13be326c76289e512b2313c648830508da404c7f085a3003e0442047c01510661b140298109031e0c141bb8b230d9e0ab457a83d713be07ac4298c91286d014e3118b49103e11b417489de80830054210883f00160104317864d177e15ec1468053148e2e445898b5f0e460c0c40f8dbf2026277c06180bb08de1e3c3d7859b1f7624f441e83d080a701043268bbf0cae00548fd862f00a6091c5864053851a00540298a25001621ac41a801516b235fc1268adb04c61b3c1568dbf2026277c061924b0f1d014e2bd800b10d620d45c283030d8a042484e8b488083002c00a80530082048c3a98141148e2c4c5af8eed0ed2207c4ef8c9102be023c403806b07ae04bc42984a50eee486c57d408f903e27746658ef713be313c0e9824b177a253464d8c910606259c92586c700aa07b43c28321064a44ac37683c10b3a18ec04788e112c219bc1ac415f8ed2207c4f288a313be326c6278c91148e12b434a883f01de2ca476280d9094a2bec0f58e6f1d62385419e8597125207e44578eee81b3036400a41598eee1b8c6bd8852828321ac02041238082)))) (q (q (q (ReplayFast.packedGroup 6 0x128c0fb82110a72421a05fc1ed07864344743822d019a1f9443e85590ae502a600a85d100ea007c03c80c308ca02a41bb87030f0e02c4234816301e6030405f84af187615ec32680d901fa003205fc5ef02bd02a600f84650d86132c2e880790f56005403a80a10186002c2698111060615ec4b388ed1196204c4d58c5d17e2246c4f187ad029e11ec05484af0c0a3f1412d847f0eee00742d183230b620edc13140a9818602fc028865f00fa068203ac075003e196c26a80010ba201e426580a921760a14257862308d23ea408f811c815301d400f85d100f21354419865b007a000426584d3060602a425786231f523f1408ec99d0552303427090b4815317bc1b7849b02423d4c1b885c30af6197c43c86871f6a39346a181a080eb007c2e8807909aa20cc00080150996119403a8377016203cc182811d095e17bc0544075803e10cc23285d100f21354419865b007a0004265850d0016134c18182b9123e26ac09c89e319521eb423d811d095e17bc02284691fea04842bd80a311d63f0c3f889b908ce0a443328ba7052601d40c2913482431a0405f411d9f5205a44ce82a9181a355a089c01506ee0f5c20489db1b12383c98d8df7197a0a22082cb6f15ae18c469740ff8bc208e200fc01f0ba1039e00a84092635036e07480db01ce40f41c040db8bee2e7a034c36d15b1018e00a83d700d2036c99f80ff00e632742ee8063259a05d207fc1130581027e2df85c1111a3ed4316408195922c040608dd680c700541eb8063027a077404084fd013d036e0348015144a094409781dd09fa0032034c0150ca61944512806904fa052a05bce3906b9010639786e4803f010400f80150bd2173c5708b5f196e010400f85cf16be00542f48ae10bca2d3c0df8b910e461724589804501b6014407d80b723f62efc42582ed256e110205bc01500a203ec04181bf02c22bec11b86bb147a47fc3408777144a00c4035857b1a4a1b0c5c1849b19664574722810703c602da06dc041003e17242f48ae10bca2d3c0228afb16260c0c5c88b8b0ef2409441c80db25b5011600a8383008a047409081b88083010400f801501fe32dc08241638b9216ec2d8815f943a062a054c159002a0ddc0ab86b70caa02a48798d6482b300543c3887882af00541bb85610ace359405440418082007c07f815702b221ac0af416180fa1a1c2a283190d75057e0618111161a2df457a86c30bca15ec1818b4910260144493807d1bd60a7a0acc157003e21ac0ac411b95ae046c5644159802a17243a885e507062d2402281210239055e020815710d62c345c28b7d273e2bd20abc01f10d6172400a87510bca06e408e8b48820b21ac3a84041803e010408280ff10d6172400a82dd0ea217940df80fb16921f3c24d83991c8a392491082c90ede0164220412380fa1f342b092cd25c50416020801f01fe21ac00586cf0b922c345c28af510661b140f585e506062d2424d83670af6366a07fc01f10d60b9206dc01507ae06fc32680c5046e24743cf856106ba3b2a03ec01506ba386498d8bbf02c1017600a85c9023216ec022811d07060482020c01f10d60102029c64d05521a041b386b70a320afa020c2e50ea217941b78b488043248466790d11852384200fc015003e0084050805300fa2e0c0208cb701b62b8440f80c113be32446278c9b021e28c40a08853165219243bb8ec501fe15fc44b404180a601f45c186c3002a00845c88a47003e0284210883f00160444589881f0af6017418189df12ce32446278c9b00d620f40a781d307ae166c49e804107a2225c3d78777020901f602980150042007c047857b00fa32dc1bd81f30a0d01f600f8021011e0054091806b00fa2efc42581571c31048e029801f0042023c050800b103e277c62781d30496326c6488b13060615ec5c88a471f76259c0d2807d016a46543498f8f0e7e3c240918afa816b02d42d1407d80a6007c010808f002a0284005881f13be313c0e9824b13ca228c64d8c9116260c0c5c88a47107e0e4c1eb812f10a61ddc03e8afb03d644ac70a83211daa0b8a03ec08f0af600542528245232a3d54570405380fa007c010815f10d6014a0a0c01507ae1024058931b10a60ddc163814080a7005465b80a116fa2b6c0ac86c30182207c4ef8c4f021e014c2bd911d01b203f40f5800d0f0e2bd2029c015196e2b6c06080a102b2207c4ef8c4f021e030c34d805316460144204931b02c304bc10c415f81860284005881f13be04442bd886b161a2df408dc3031cc9044600a864d05521a0407e862909ee13fc7c18fb514c9030e41a82d3057901f600f8021011e005403e8cb706f607cc2bd886b08f101f6050886b00f902d626880bb10f9028617c862280fb023c2bd8b0d002a0c0c41a800b103e277c4ee8c4f24962ef412581a500fa078419880cb03ee0e7c5a4846d0b4602d40608adb037e17cc79e811a80fb2c3400a83e707fa2c8c1eb83ad025e0ebc4298dfb0506289443c81c500f9023e00a864d05521a0407e84f71ea615c451e80e08043007c00a8021011e2e445c586c501422e0c0d880db2182277c06189b7101215ec158900281b71ccc1b6811115c102860478b9117161b143918021003e028440f89df018632442bd85bd0d023d4c8ca40a18e660db41428ae0811f21ac010801f002a28ec5c2883301b6) (ReplayFast.packedGroup 6 0xc9400c829b0dc21d24504857281a30ff448f89fd06620a4c33588608187005417e8745138a28f425a913d10a63a3416c8bf4808708ac28f84d51066013c2bf800508ca005402d850d008603cc0998799148205c409889e103b9010e2be857f060603041fe8bfb04061d244558043059a034427c866b0aea27fc4d089151d8a225a03fc023013e02b43a284ad0102182441a807f106a01246a38081004615ec061811310da03b6a428ad517fa0db436a40c38af620d46a3822b001602fc38a8b6f1612013c56b40bf801615ec41a8d47002a207c4ef8c9112ce353c09980af861205c203fc0490046027c0568d470102147c234807f245e044c0b240ad802a0bf43a289c5147a1e3425a8e430eca33c47278cf2813f01240118015013e01e45a7919515c22e0c61785ed189233641b680c10d86277c2bf862f01d9027e040846b0c120124011801501e202fc057809f002a0ddc08980ad00e617042df888d0c4a18b43299108813f0124617800b103e277c6488cc71a8e020464d8c4f1922002c00a809f00e6094496d8d4f053e259c9258eaf1d8a15fc3a481ed08ae019c2b986e516e206bc31f902a815f351c28684af0c0a016c26a846908ca001438b8a7d059620cc0609119133a26942bf857d0906307c6068c5d195e1d7c3ae8a1b03a2142405740bf81e202040248023002a040c05f81130185040e6a384af00b611a42328717023d03c6040846b0092008c081810500e617042df809f01e222343b29006820b1e3400a87c726ee3c8c9b141038092008c00a80110f1a020417e80bf06ee0fbc1eb80c38af620d46178609020a21b458e8b4317fa30ea05fcc2f0c1215ec05f86c3020902060118081002a06fc10683830be620747d091fe8103008c00a8091009216c406180811a8e01e45a7919515c22e0c61780f718920db406090c10c9a15fc4ef80ed9922326c0b88a3110a502060618023002a024402482fd01020ddc0ac80c701da19341548629111a171c3c3810122120dd400640ed8102056402480230186005417e8377018e03d404885b10d2a00cc3c380ed001a0b442b2915b01361cd435e40ed802a0ddc080823f01da0c143a34101802a0f5c04a40ed802a024407a8c2f1a8e207c4ef8c91198e03d42bd80150122009c034c81f13be313c12589dd0af620d400a924b1106069411789c3163d009e0138b46806715ec41a8c2f1a8e16c44b388e712ae277c4ce896f103e331c03487db045616c412587d303a60db42ca8acf006625aa040c0490046005404880c301ea30bc6a385b1054a002c41a881f13be3244627857b01da259c3bb8303010103b662780150af6259c6a789c30c5e043c076859e81eb005407a84d48187008c00a809100920bf400880cd054a030c07bcb4f232a2b8416b8b82819b00543c682fd06ee1e1c0638765001a159440040c7836e104422140c3818600540088c2f0f1a16c4005881f13be021c063876510021db42b585650a0222348ff8f5f0d5e170a063c5b1002a0044005881f13be030c042807d1a9e15ec4b340879936313c005880d101e046c0608323021e2a8203ac6c50125012603a80230e72005417e804906de126c4e28a3d010e4394401865d0201021e6788e4f0d5901fe03c865b09a6147c2348835060648ba027c0c1060623b4409847318ba236448d863f0c86168c70a81ed08ae013c0668102809301d403f801500460bf439c804900160104043820d043e019449c8f231a9e4b6c3d290e5033237e41f380c7169e2e2c58986c52139031e96d857b01261b144b3913513be0c74933409390da2dc2043cdc9002a0bf439c8049008211ac049857b018e2d3c5c58b13010e20e484e40938082024a063c57b010e02fe41a800b04ea15ec181909d02a61b5203fc01500460bf439c8049001601d402080790c0a016c26a865b09a60c0c41980bf041a087c03289391e4603cc87283fd00fe15ec0cc40bf802a01e4011804109aa20cc17e87390092134c181851f08d611a491780938e723b8c928807309421ab47da81aa80eb008c00a8091017e16c403a82fd0e7201240058695008220fc0498a47169e46545c58b1315c21ca418e80c113be32446278c9b1aaa1f4c2d18a1b138e15ec08440bf802a08341c18186812701d400a802305fa1ce4048804900823b8c6708879001a0ce419d8093014102a600a83d706ba1102050c015036e19343148363026e2902049c00b106a15ec043809302a62c0418186d48127002c18e89df213a031a043c6c5168e1ca4013c46d004d01d600a802305fa1ce404880490082196c03a404986ee0a140248d1680eb002c03a84d280ff1ce4465897117e207dc37581df00fd01d600a80790046010426a883300be1ce417e8ee319c221e400681b70d7a0d8c2b5823f109a112c9ad8707012603cc82181f707ce045c4b84041802a1f0c3c689388047007c2e88079002a01d406180a10152023c1bd857b0016134c18180230c0a021c23485b1008203042d1896f12ea25e44738bf112361b6480f4087802a008c0df82450be6098c9558a3d07ba457407b4041803e00542e88075014202a401184af00f2030c1bd84d30606023c7e28605001615ec37784cb0a1a108423485b101823f742d184cd12de25d45de8bf113963fd4043807d01e63a1c05f80cd00820aca043c0871c72)) (q (ReplayFast.packedGroup 6 0x1bbc004807325b60a7c04280650dde30bc6a3830510da46fc77e8b42810b00543c3837705fa1d144e2913d147a083467384451aca37dc71989b50c590206009801506ee0bf403f876508222844221407f819a1e3400a82fd100212d4791900680e700541bb83d70812339a033c86d16dd01165cd804500cb21b45a940459a8e024c2c0886d145e051c58e4019802a004c004849f0022135432d88330af2011426980190122181418188ed18ba3f842348061837e0a1c030401980ce11942698009093e15e4009801500221354286851f0d6a125c00c87a5127208342348d3f1139006600486b500ce119424f85790026005400884d51066016c0d08019041a08cc03240678012127c2bc8013002a004426a883300b61bbc3da911b01ea12bc35a8745034204cc1068018808b004c00a80110cb60ddc02283ab08c9011600a83770012127c2bc801300221354419805b05fa1bbc3da911b01ea12bc35a8745138a28f467383e70812059489a402387fa037a009c01f00f2174400f8009093e132c01184650f560114000911b095e13544198579002a004c1bb832b0d8610cc1158157016203cc033864d123a0c1434d87e1014625f44d5848b04de09b415082070c0d019e004849f0ce20c140ea40458ba2002400f849f0af2132c01184650f56005400983770d8610cc05880f3057a1a6c4d589fd153a07dc68983e71aca218433880fc8027007c03c85d1003e002424f80130002132c011846509aa1e9c88d84af0d86011426a800100120066269800b0031004e00f80790ba2002400f80230866010c26984650d86002c0228303093e15e423485bb01aa012407e807d01e60af40094049906a0122021c01f08ca127c26584af00f217342bc84850d8600543d58871223636e44c1851f0eee197c326803f23fd008e2e8801500461dd400f801500460ddc05880f3060a01e415e8009093e188c0218067002a06fc257821706ee01e4004849f0c0a17346898dd11aca067407e93cf08f6150433881668087007c311801500460ddc05880f3060a01e415e8009093e010c033c0010cb6019a021c009270a11a410b801500f2127c3028fe11a26480c4b78d650196332c84f80fc8047008c02180458bfa0112021c01f09a60c0c03c8009093e188c021800109aa196c41980678c0a4d9a021c623002a008c1c181bf003e1814021864d01fa036400682f1088a110c02c92b68087007c2578009093e17342bc84d3060601e426588350ce2010c46588e71f8647445f8896f0f061e1423e8c1d0b46079400e40438012007c24f801500f219c441a84af0b9a15e41c181bf09a60c0c00584cb0d921b1c02183d700fa10fc131852f0f9a0f9c3c9884b182627fc43087b306fa0d4c6c640438012007c24f80790ce220d425785cd0af200541c181bf09a6143426580f307fa04ac0219465087e098c17892af05fe212c5e7841e80871b1c3648579060600541db8a3d1cee3f74282887d003a13440f689a712363f22011c01f09a6002c03c80090046010c00084d50cb600f400cc833093e11a406a83030b7603042bc896710264134051897d123602641fe808900320c8c1488184808711a42698303001601e4004849f0b7603042bc84a5010a01f407993a307fa247c06f8c4f0ce2043c06c4023803e127c2348623270a12bc01180010cb6010a024c6710751010e06085791a6d008e06a80790c0a3f844b78bbd19964e8c84f80ef01e5002604080490046005417e8043041a00246a380ad00fe2de403c8b4f232a2e0c6e48c2f00ce03a484c903d25b61924039857b0681019e5c58a4700f200540058b13103e0c0c4ef8c91189e1f4c60e8d5503ca224c31786431386019c96d874912cd01fe04080150046010c10680ad013e3724024800905fa02bc0749099207a4b6c03f807380e6171c6e891a3181600342a0880080ff30bc03f40af985e372400a8007107e002c40f89df13ca26bc027886d1922331c64d8c4f00162dbc5b88fc116862ecc5838cad0fa63554925830308fe007444981090645027e0248009008600540038023041a02b46a3808100b6135428f809f08c902b606d808c813f20cc28684af0c0a1c5c88c8a7d090626746258c1f195e07dc36b84d30606239c418866d080a2182004c043010201240118015002202b46e48c2f0012027c5bc8b4f170618c4389857b0d8608ec62789df103e002c18a9099274a20f4594409f804601240408043001202b400a809f0021002605680150706083417e8063020a01cc01f8a3d054e00242228ce7026206cc08582290eca03a43788800813f30bc6e48835009e426403fc86d0af62dbc5a19485163a1b0c61d8f7311960c7c7a2404f906a21b45b78b43160e1b0c84e4043810201240118015084220fc304809f015a351c0618777148205440218b8b16f201e45238ae117060db406087152182277c4ee8c91193623fc05791a90fa60c8c2c888830719010e01180490102027c05680c3148205443cc801505fa1d144e28a3d095a182403f81310206013c14f804300164b6c52081510eee351c4368b6f01da1c54860857f1806225a021cd470c12010c234404f86ee1e1c22280731bee18a2021c30509aa20cc00284650a3e1434115800b09a6013c021857d01e20342081c015027a09440d340f1860603046278c9b138e) (ReplayFast.packedGroup 6 0x19942c4858708020132004c0130ba2005400884d51066147c24f800901e6276c09281010c620de465f846918c6262a004c013093e160428f86630ba2005400884d510660cac182869b110648544be896f11e207540048631245e2a343de87bb017632fc096889a8027174400a801100b6147c0038521002e03cc0098019004612bc13f846901d237441bc8f21068e359434591e480471dac39b849b03de06a46b7868d0faa06aa00cc30509aa20cc2868465000a1c64668899d1896307c60688e7195a3d3437a875d0afe15f43a685330ad21c7c3368860802f00541eb840913b6040409e814306f229040e189c308820bec0984013802a174424f8579092e1ad4003852103d6004426a805b060a220c63b899d08f6334404b86eb0dce119425784610e220dcc02384e309b5002624f85810a3e125c74440078012001c5af80230026005400c8091000e00ac00b800b00f22c4c5c58b4f060620e40e74017802a0244008801700c203da015c0230016004c00a80190122001c0048069006601e45a785d91dda00e2011c013002a0064048800700ca03345c18d4700f22d3c38a804500122d7c2c0801300ca2e0c24280790bb22e2c03992db065608ac32489d1108a266c01581fb13560db43db86730fd10066003800916be00240208b9b0032002c0098007004600fc2c0801516f22c4c5c58227060620e436288ed12ce23bc4ef9361103e0834046821a8083001c03c403f802a002400b878d16f22e0c31882270f5227ac0468b4e80470064003801500260bf4004807924ea291c5bc8b1300163bb40118b8b0072094402e803f00ce2e0a01fc6db0e2a474c62387b880732e2c3628b13060601e4009801516524b6c44186d513ba0304860831d15c22e0c5a7820d0465008e5bc8a47001249d403c801700c61da45c18b29103e1b6c4ee820507f2043200cc00700122d7c0038009002601e40328b830e2a00645bc822724ea16040118d470057004c03992db0b0201945c18079002a0bf43248967075226a44ef80cb090a207c81e8b4f06da1d14570820d2279008e00a82fd002201fc5bc87650c621da42088df907410066009806500e6001c0048b8300f249d459486c30e2a3bb400c8b8b25b602144418b4f133a277460e815b1875006600a837705fa01fc3b28411228e10f401f8a3c800f004c00480150032001c020802b012201849c2800b00460e4c2488033009215ec6a38039144e2d5c1178b548093005417e87391dc60d5c02e884b051d00e6338800b270a30bc12b8a74806700541eb80390189008e0038013005600540488061001600249c2804100324b6c6a78023144e2c0c5ab8b191da62cfc5688729103e277c4ee8c9b12ce2ef463f8e871fea15ec053892f19223554925857d03cd008e01986710b02010496d8013002a00ac0488009000e01849c2801905fa353c0408739004626a4024847b03ee1c2425587a5047e06dc89a91c907ce15ac51e84408047353c00592bd0d8a2c2c0118ad88093353c0058581270a01244b3804f0aed02066a3917314e900ce02092db0026001c0158061002a024400c82fd001219340058d4f092200cc39c8ee3051e003403ac685014101860308014809f247c4ef90d1074a207a019c1191a8e30bc0c9402b8026001c02780410032005417e8009005609440198b5500ba019e3e4876b0429017600a83d701520d74710800c8067005400980090032001c020804f005600cc4368bcc80670064020857910da2dc43628007160e004c181800b003200245cd801512ce1b544ef8bfd103e08341c1803304b100ae5cd802b1a9e4b6c005806700ea259c4ef881f10da09643b5879101d9013e02780410dde00640048b9b000e004c00590c113ca26bc38a886d017e1d1410e404f80821bbc6a3801900122e6c0038013001643044ef89e5135e013c040874500b9020600a83d705fa04cc520884b03ba04f44da81a280bb21b410e404fa5b6353c01589668083001c00c8015002600243c680410016013c5aa8b090b9e01740488069185e2d1441a881f213a277c030808680bb004c0208066809f001c00a8013001601043c680190012013c048805d185e207c4ef89dd1922332c663806902ee0204044c07d138615943e2915a810315ec41a89dd177a277c0058d4f053e259c868897b040a19c425e4069802a1e3432680c513ae03641ef876502e9013e00a801300821e34003801905fa00245cd80810af601a44e1804f0e8a2714718865902e602a2034c83500d1020600c80090056018c14f8837000e00640048b9b00d3002c1da90c08067005417e8745138a023451e83ee805721b48df400780320054009800900e6020496d806500561a54048804500d22d5458f867101120c14003803280d30064040801300ca002400a802b012201142bd8119185e01a400387b5004d01a600c808100260194004801500560244022857b023230bc6a3807325b6024c5138b5716322cfc0728777110601a461d899d1dc9024e00c80810026019400a802b012201146178d4700e64b6c3388983162e02262bd86951a8e0c1401983512269011600a82fd06ee031c04880090c9a1e1c00685650d0617c2015c01300ca0064033801300320204032802b008901968fe8014808b0064040801300ca0204009807300320024377804480cb))) (q (q (ReplayFast.packedGroup 6 0x26a489a81491c01003e00b800f1a49005e0f587110e5a12bc8f7849b08d21c2c70a81f72465003e2be85a903d60c0c28686e71d5e269c48f89971236434474383f31d1e0c940fc80cb08d2164c3a6801d1966233c2578f470aae19b40bf86a08013001400184d3000e148426a939f08ca20cc32d800103d60c0c28f850d00160024007849f0d6a15e44d4814911d6204c692847b1372246c396887f0e0a44ac0e387a51cd21d72007c005000e14840f5800309a60c0c0058015002e0f9c206835d21ca128c670870f0e2207dc75783e080130e4c26980070a424e7c232883303d60c0c318857b0076198c46092fb11da12bc2338c5d11de23c42d086150c2e13948f7849f04ba19a424780d311ca254a002c01f0fb6000c0058007000a008c5cd80090ea61e3400c800f053e21b45af8a4716262bec39d81d713ba332c0c081d713be326c75889dd19962ef46278c9103d620fc093846708de455444a80550dcd003e3c6801507ae003c4e180770765006600f80090f1a008c5cd80050006002c0038a2f15de2d4c58391bf16f23f040f581d70e560c0c4ef8c4f1936492c19083b710a618bc098828d125100260118b9b0006002c0038015084220fc0048019148e2c4c57d873b1dda2e2c181881f03d60d7c68f86c513be324464d80388033001c001802317360062011c01f000a000c0058007004604543048dc900f647bc8da802b006a353c3a5883707fa21b4577919f16de07ac19886c3275900ae003807110da2bbc9cf8b6e8047007c00287db0006002c003883f00561d4c01f8035053e21b45238022806b005401a8a4f002d00fe00f802b0f1a000c005800715de2c1c5bc81eb03ae1cac1818fc113be313c64d911d1d5e0c8436183b716de214c817862f1766167a015c0030016001c00a8421107e00ac5238b1315f61cec5c5830303d6075c36289df13ba324464d911d1106355401cc85d0dcd00ae0038003003321b40044017802a0f5c0aa83af027a2902004c00b15de2c1c5bc8b7103d6075c39583031f821b149bc4005803200242bd8b9b002a007c001800b000e108441f822700562d7c5238b1315f61cec00b81d7060607ac318878d13be277480987af1b7e00146488c4f1936332c237844908da411478b839310ba43342b7402b90da00660048b9b003e000c0058007145e2bbc5a98b07117e1cac0eb81eb04720c0c4ef89dd1d5e2dc464d924b19961b1c7e4878d1dee0edc5bc800510a619c41c9862f00d9002600480390032002400f80030016001c0158afb0e76005c0eb86310af640bc4ef9195243d00660048019007321b408a40198006002c00f800900321d4c00391b50fb620fc40f89df1922313c64d8cc700562c4c57d8b830606074c1258cd1235e2262015c86d0011006600391b510da005e5c580ff15f5002600f80150006002c0038aef160e22fc181800916de004c5b8878d00721f0c81b83d71c5204ec11080b7075d004e2bd81eb0e561b146cd8238801315ec0018b070606001c57781eb0e56007c5bc88bf145e002c00a8421107e4e7c3618b7111ce349401c899d12220e4c374846f10b9000e00a85d1000e000c004802b00260f5c20489db01ce426400b8df703b218240e6908508820bec1448e03240a4a5c31580eb13861ddc3fa8ce1236a207c4ef8c91003221b457d8cd1170500665778cd116dd004e01592db0012000c0038015053e004c00c81cd060a2e2c57d873b0d8a07ac9bc81d6805700242e88007002a1e3401583d70812276c07389c31bf601bc141816d200e05143b28223240900e60e6803916f22bec39d8b290c92045441e86310af6075c4ef8c4f19363eec8168d2d03a63c24758878e8073073441a886d15de2c74a4281eb0af600646e4902f16de1b0c473899d12224c0c78f402b802a17443a9800900061f6c003883f053e07340098019148e2de4011cafb0e7607ac0eb89df1922313c64d911d1cce1e2c758912b113215cc43e86e680330c140e6886d106e2bbc39581eb03ae277c6488c4f193644747dd8967064a3ac4762912b0d8e1e3c0f8801c802717243048129173e03a41bc85471e41002600a85d10012004c1eb840913b6039c0808379219637dc1a590850882076c17d82888027004c0048003000e006496d8b9b10da2d7c5c5873315f619240524019a5b62e6c5778b7116a652141b580a4802700240018b9b0ba2001c00b829f25b60734182801310da2e2c77680e315f5004e5cd8aef16e246fc0714009800600542e880070f1a002400283d70812276c07389c31bf601bc0b69007028a1d9483a813e800b15ec5cd8007000a2d7c5238b790e662bec39d8b290c9219840f5863103ae049c41e8dbf13be277423680bb129a3abc6658454800b21b40028b1c801317443c6875300062e6c3ed8007107e022c14f81cd000a2d7c5238b791dda2bec39d81eb03ae049c4ef846f1922313c64d878b1d6244ac44c878f0d921b9a002c305000e07345cd886d106e2bbc5a991bf0e5607ac0eb812713be11342378c9b1f763ac41a44003802a1744008865b00f2174400a801109aa147c41980130cc6002400280f313b6426409284691fc618c400140058b52198c00a801109aa20cc02d80070a420c1400286310af648bc1044005860a13544198465000a33444ce8c4b183e3034473886103fa) (ReplayFast.packedGroup 6 0x11a46ce8a23122e24442578bf11396332c39388e719a23aec23281f3093e0a84708909f019e1cbc3c7894f05660b8422985310fc9003e004801f060a000c0008079106a15ec00a80070a4207ac28686cf0996214c8ff83b707be14141908917122224645f88bbd125a332c4a5872711ce317436186c708ca003c008801309a643447438de303ee032c448839f03d212ba009c1f3196e16c2008c49f0b76173411b84ae801f1b0c23285050af614340e980b508c2181411b8567019214b427084f109ea003c26983fd1d0e16bc0658c60801f07cc6b2849f0ce2427c14a80cb024a378405940018012007c00386cf0cb601e400f84cb000e148426a88c7133a30340008003106600f485a8c1509c2099400785790af60aa424f400f800e1484463899d1a4a220c26980e701e5002600a8003000e00243c680690022006c00b801d00322bec742857b001e18bc8fd8bbf002634bc17d8ac702ba110495b841f004e393c5758d391c36404a007c00300d215ec00a801b053e01ac008878d10a647fc00783b70a0a172440f89df1936492c34d89a306461b1c0124019802a002400880170031007600a8011000e1c4415d91b48033005400480110e56000c00d829f00d21e3400c81eb003a15ec31791fb177e004c69782fb15c2057422092b7083e009c7278b5f1a72173c8ca81268033000c00d8019053d004e00a8bbf05f647ec3c6815d0882004c1d184110d5e1d9404d401d802a006c14f830503d600443c68853001e0edc2e4831b0641006e00a878d011100660018015002201a43c6800707260c1401185c9001e47ec5df82fb02ba111422092b700264abc20f838f0676393c69c8118802700541d186bf0aca3592007c78d002a214c8ff856b1f421adc0db827b08724f540064009802a000c00380090a42196c009864d00ea01e407a800f00160da400c8469147a21340df856b26ca0902007c00300ea01e407a90e5006603cc182864d000e14840f584d5000200540078579093e3bfc02984af0be6025c8bc84688027135400080070a42000c00a857b00f203d402f801300160da4234802d009612bc6c9872d01ba306418b8d368027135441c857b0002001c2908015000603d402f800f01e60f5c4e1823f148206f4842801309a634940a4872d0e0a1c1c257849906ba40ea009c01507ae29040de9085047e000420489db01ce0274168819b0172385a007c1eb060a220c4ce89111d4e3674257802d08d100260018007001200cc96d829f001e01d400e801315f62bcc3928a170035007638891b519d61e8a00dc6c5103e277c6488c9b249609ac34d40138012005c00940198c9a0054062823f148206f40d68d6508820b4417a82ce802f001c0e640138e56000c0078033053e4b6c0eb89df1922326c9258ec503d63ac44d1912b076e1e3c7b780c4801f193400a85c900a616ec01681188013001c0048afb0012003c5c58303000e073441c8012801f001c0e68b8b0e56000c00a82390bd2173c5708b13196e2d7a004c0150006001c41a80090656002c0078af30d8a0c0c2bd909d15d215b400c8ac7037e00b42fe801723f6195c5df915b14820bec2a287d9257e110200cc5e901821b5200bc5fd0031003e004832b001620d400a8003084220fc395800f01f206fc00e839307ae42140f58303004e005c71f8a3703ae277c4f28c91189e326c75788a30496074c895832110fa21742b982971daa006a013c015037e17cc19d88790aca151404d401d80060054004800f037e0cac00588351a9e0074590857b07fa008c2e487411a7202f400c865f0f4a351c89a402383d615ec395883503ae277c6278c9b24961a6c1258eb106aa0c9200ec32b1a9e002c41a8012803300540df802d0ada1cdc05e8bbf047e3c52007c32b001620d400780178606004a007c32b00162b641f985e90635002641a8003000e005400781bf00122bcc57187250d8a0de440e802d00961e8c5748d93063a3dcc12a89df0612270c64881708013000c00a800f037e001c395800907ae42140e68017003208e458540198b9217940e480fb00a22c0200bc379012900263958003002a003c0df8835000e00245858b21039a07ac1bc8305103a00b40258b470e82364c236831d1ee63b4c09389df0eee32449744009801e20d400381cd0006005400480130bca173c6a78305162e521c1bc802e801f20d40018007002a07340078af315c6285c56386c50af617a406086d51d0a0c1420489db01ce08bc57880170e221e8c1ab82310ed6290409a800c802f001c56385e9008e005c40f8cdb05a9003e00381cd0006003c00c8b2115b21cac2f481eb060a207c6008d9c8033000c0078007039a20d400c8acb060a004a007c007039a011c00a800f16162b64395857b0bd210244ed8017004d003e00a83d7000e073400c8ac90e56039c11c920b02c615b40074019800e073439585e90471005e2b685e9018200541eb8d2f103e18bc4ef89c3189e08fc52085a305a206f409a8461210a110400687f50a9a1362007d085061a06f452040098e5608e2002c7ab0155000e0028015001e001403c8009092e001c290800309a613542e8939f00ae1192004c005002a0024007c0110ba1002600280790006134c181851f000e1484005800109aa196c419939f08ca174400480f307fa003c24f86b50af2)) (q (ReplayFast.packedGroup 5 0xda423481bf001a0164018400d802a374465b80110162001c367885323fe0f7411b845b0086106c8ae80d7230d00160008009003e001c3678003001e004c26980050af2127c0478110800b007c00180fd00fa03cc182864d01b2003415b8079057a001c29084cb000a1194047849f002e1ddc69286c90d8e00645de801b1d0e19e41a940198d8e1b2418281eb133a24447378e8f0691005e32680d922ba03f4006807d002a47fca3582808027007c00180fd00fa03cc182864d01b2003400a80070a4207ac6b2801708d2004c6ce880d0af2245c24f8bf105521b9c27b877723fd005e1bc922705920d0a009c015000603f46b2801f00fa03cc1828079057a193406c800d000e14840f58469018236745118911123212bc66588e711b21b0c232808f22ba4d7c24f85bb22723cc406584c30051003e00180010012007c03c857b106a003c079807d00262efc425827d2659004e00a83d7003e01e400385210d9e132c0a0885309a628943ca8303000a06f429e8465071e004c2fe8122802701f43e6801507ae214c51281bd000e1e5429e845b0a86223c2a080e0801f002400f8003000201e441a857b000e148436784cb060a003c5df884b051a004c2e4801709a60014232801d0032008424f401989a60c141c988350af607ac33880190d921b1c00d899d122239bc1a4401d8b922efc00a91fb000e16ec2d8838f176a1a9c1b08878802f000c5df801523f6007c03c88350af6001c29081eb002216c40b1801705da0a8a009c00310962efc1828007003e01e441a857b0a4207ac265801308d20044269800508ca007424f85f300430b7419d87cf28d500762698393106a15ec0038521000619c400c86c90d8e006c4ce896f1cde069200dc3fd18962ef44308e870f661ec41a9401989a634943ee81a0802703046ce8c53021d004600a884b23f6001c0df8379088a10fc163932d1ac9003e004801f060a0e4c001800100f220d42bd8015000e14840f586cf0996003c02c8793144a1e540de853d002217240bc8d110d82158400b84d3071e001400984651966126c8c58879020e39240bd8037029a140200bc37908d216ec6ce81f3122233d42324011802a000c000800f144a06f402c800700121e5429e81f502a21e4c3bb801f060a0e4c03c88350af614840f586cf09960044269838f1a4a001436486c708ca005c2f981791a2232cc24d918b10f2041c724912702f605349ca4017803e01e41fe88350af6001c36784cb002a000c24f86710026116c25780211daa27fc4ce886119961ecc1be4013802a001c48e85fd0ac2344430580830602393a008c305106a15ec0f5850d06f2) (ReplayFast.packedGroup 0 0x26380150006001c004801f0a420004002834d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h42 h50 h58 h59 h64 h122 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2909 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z3884,Z909,Z909⟩,Z1550,Z2269⟩,⟨⟨(R u71 Z310 71),(R u64 Z3280 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3974,Z1043,Z1043⟩,Z1751,Z2409⟩,⟨⟨Z550,Z3517,Z550,Z550⟩,⟨Z1212,Z4065,Z1212,Z1212⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4156,Z1411,Z1411⟩,(R u57 Z2076 57),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3092 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3913,Z945,Z945⟩,Z1587,Z2311⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3992,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2457⟩,⟨⟨Z578,Z3575,Z578,Z578⟩,⟨(R (R u26 Z1291 26) u58 58),Z4085,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1453,(R (R u42 Z2140 42) u58 58),(R Z2804 u114 114)⟩⟩,⟨⟨⟨Z163,(R u64 Z3160 64),Z163,Z163⟩,⟨Z981,Z3934,Z981,Z981⟩,(R Z1637 u128 128),(R u42 Z2341 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3385,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u7 Z1127 7),Z4012,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,(R Z2487 u128 128)⟩,⟨⟨Z619,Z3613,Z619,Z619⟩,⟨Z1365,Z4104,Z1365,Z1365⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨Z786,Z3810,Z786,Z786⟩,(R u26 Z1486 26),(R (R Z2219 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3237 u59 59),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3954,Z1002,Z1002⟩,Z1693,Z2383⟩,⟨⟨Z503,Z3445,Z503,Z503⟩,⟨Z1176,(R Z4031 u127 127),Z1176,Z1176⟩,Z1852,(R u50 Z2557 50)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1385,Z4132,Z1385,Z1385⟩,Z2042,Z2725⟩,⟨⟨(R u26 Z847 26),Z3860,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1528 u90 90),(R u42 Z2235 42),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2924 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3897,Z921,Z921⟩,Z1561,(R Z2275 u106 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3284 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),(R Z3978 u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2415⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4071,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,Z4160,Z1421,Z1421⟩,(R u57 Z2083 57),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3103 u123 123) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3920,Z950,Z950⟩,Z1614,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3341,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1797,Z2466⟩,⟨⟨Z586,Z3581,Z586,Z586⟩,⟨(R (R u26 Z1295 26) u58 58),(R Z4089 u127 127),(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u70 Z1950 70),(R u50 Z2661 50)⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,Z1462,Z2170,Z2808⟩⟩,⟨⟨⟨Z189,(R Z3183 u58 58),Z189,Z189⟩,⟨Z986,(R Z3938 u127 127),Z986,Z986⟩,(R u1 Z1644 1),Z2353⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3408,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u71 Z1142 71),Z4017,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1834,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1373 u123 123),Z4109,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),(R Z2694 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1493 26),Z2223,Z2838⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3268 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,(R u42 Z1704 42),Z2389⟩,⟨⟨Z510,Z3470,Z510,Z510⟩,⟨Z1187,Z4036,Z1187,Z1187⟩,(R Z1874 u5 5),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1389 26),Z4137,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z2049,Z2736⟩,⟨⟨(R u50 Z858 50),Z3864,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1535,(R u42 Z2239 42),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3902,Z928,Z928⟩,Z1566,Z2289⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3982,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1773,(R Z2433 u127 127)⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1427 u90 90),(R Z4164 u127 127),(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u42 Z2122 42),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z3924,Z955,Z955⟩,Z1619,(R u42 Z2330 42)⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1820,Z2474⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4094,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),Z2666⟩,⟨⟨Z769,Z3791,Z769,Z769⟩,(R Z1478 u125 125),(R Z2194 u59 59),Z2814⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3204,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3944,Z992,Z992⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z480,Z3425,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨(R u26 Z1377 26),Z4123,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u71 Z2004 71),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z804 1),Z3835,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1505,(R u42 Z2227 42),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u64 Z3272 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3964,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,Z2394⟩,⟨⟨Z519,Z3486,Z519,Z519⟩,⟨Z1194,Z4042,Z1194,Z1194⟩,Z1881,Z2600⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,Z4142,Z1393,Z1393⟩,Z2060,(R Z2750 u125 125)⟩,⟨⟨(R (R Z895 u90 90) u114 114),Z3874,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1540,Z2255,Z2895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z935,Z3906,Z935,Z935⟩,(R Z1583 u127 127),Z2301⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3988,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,(R u64 Z2441 64)⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨(R u26 Z1274 26),Z4080,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u70 Z1935 70),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1442,(R u42 Z2130 42),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3930,Z975,Z975⟩,Z1627,(R u42 Z2336 42)⟩,⟨⟨(R u42 Z428 42),Z3378,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,Z2483⟩,⟨⟨Z612,Z3601,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4099,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1977 7),Z2680⟩,⟨⟨Z777,Z3805,Z777,Z777⟩,(R u26 Z1482 26),Z2203,Z2819⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3220 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3950,Z998,Z998⟩,(R u65 Z1670 65),(R Z2377 u106 106)⟩,⟨⟨Z490,Z3437,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,(R u50 Z2548 50)⟩,⟨⟨(R u6 Z642 6),Z3656,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1381,Z4128,Z1381,Z1381⟩,Z2023,Z2710⟩,⟨⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2231,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3276 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R (R Z1745 u106 106) u114 114),Z2399⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨Z1202,Z4046,Z1202,Z1202⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3715,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,(R Z4146 u127 127),Z1407,Z1407⟩,(R u57 (R u42 Z2067 42) 57),(R u50 Z2754 50)⟩,⟨⟨Z900,Z3880,Z900,Z900⟩,Z1545,Z2259,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2910 u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3886,Z913,Z913⟩,Z1552,(R Z2271 u106 106)⟩,⟨⟨(R u71 Z311 71),(R u64 Z3281 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1752,Z2410⟩,⟨⟨Z551,Z3519,Z551,Z551⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4067,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,(R Z4157 u127 127),Z1418,Z1418⟩,(R u57 Z2078 57),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3914,Z947,Z947⟩,Z1589,Z2317⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,Z2462⟩,⟨⟨Z579,Z3577,Z579,Z579⟩,⟨(R (R u26 Z1292 26) u58 58),Z4086,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u70 Z1946 70),(R u50 Z2658 50)⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,Z1454,(R (R u42 Z2141 42) u58 58),(R Z2805 u114 114)⟩⟩,⟨⟨⟨Z164,(R u64 Z3172 64),Z164,Z164⟩,⟨Z982,Z3935,Z982,Z982⟩,(R Z1638 u128 128),(R u42 Z2342 42)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3386,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u7 Z1129 7),(R Z4013 u127 127),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1831,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨(R (R Z1370 u89 89) u123 123),Z4105,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2691⟩,⟨⟨Z787,Z3816,Z787,Z787⟩,(R u26 Z1487 26),(R (R Z2220 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3265 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3955,Z1003,Z1003⟩,(R u50 Z1696 50),Z2385⟩,⟨⟨Z504,Z3446,Z504,Z504⟩,⟨Z1181,Z4033,Z1181,Z1181⟩,Z1860,(R u50 Z2560 50)⟩,⟨⟨(R u6 Z653 6),Z3668,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u26 Z1386 26),Z4134,(R u26 Z1386 26),(R u26 Z1386 26)⟩,Z2043,Z2726⟩,⟨⟨(R u50 Z849 50),Z3861,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1532 u90 90),(R u42 Z2236 42),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2925 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3898,Z924,Z924⟩,Z1562,Z2276⟩,⟨⟨Z315,(R u64 Z3290 64),Z315,Z315⟩,⟨(R Z1054 u69 69),Z3979,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,Z2419⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨(R u57 Z1229 57),Z4072,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1422 u90 90),(R Z4161 u127 127),(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u42 Z2118 42),Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3921,Z951,Z951⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z391,Z3351,Z391,Z391⟩,⟨(R u70 Z1097 70),Z3999,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,Z2468⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨Z1322,Z4090,Z1322,Z1322⟩,(R u70 Z1951 70),(R u50 Z2662 50)⟩,⟨⟨Z758,Z3786,Z758,Z758⟩,Z1468,Z2185,Z2811⟩⟩,⟨⟨⟨Z190,(R u122 Z3201 122),Z190,Z190⟩,⟨Z987,Z3940,Z987,Z987⟩,(R u1 Z1647 1),Z2357⟩,⟨⟨Z474,Z3410,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4018,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R Z630 u69 69),Z3620,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4110,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2000 71),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3829,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1494 26),(R u42 Z2224 42),Z2839⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3269 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1017,Z3961,Z1017,Z1017⟩,(R u50 Z1705 50),Z2390⟩,⟨⟨Z512,Z3477,Z512,Z512⟩,⟨Z1190,Z4038,Z1190,Z1190⟩,(R Z1875 u5 5),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1390 26),Z4138,(R u26 Z1390 26),(R u26 Z1390 26)⟩,Z2051,Z2742⟩,⟨⟨(R u50 (R u26 Z860 26) 50),Z3866,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1537,Z2240,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3903,Z929,Z929⟩,Z1571,Z2294⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3985,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,(R Z2434 u127 127)⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨(R u57 Z1235 57),(R Z4076 u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1923 6),(R u50 Z2648 50)⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R u42 Z2124 42),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z3927,Z972,Z972⟩,Z1621,Z2333⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1821,Z2476⟩,⟨⟨(R Z602 u5 5),Z3594,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4096,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2667⟩,⟨⟨Z771,Z3792,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R Z2195 u59 59),Z2815⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3208 u125 125) u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z994,Z3945,Z994,Z994⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨Z481,Z3427,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1844,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3651,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u26 Z1378 26),Z4124,(R u26 Z1378 26),(R u26 Z1378 26)⟩,Z2005,Z2700⟩,⟨⟨(R u1 Z806 1),Z3837,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,Z2228,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z3273 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3967,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1742 u114 114),Z2395⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨Z1196,Z4043,Z1196,Z1196⟩,Z1883,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3710,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4143,Z1395,Z1395⟩,Z2061,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z3875,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1541,Z2256,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3070 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3910,Z937,Z937⟩,(R Z1584 u127 127),Z2302⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3989,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,(R u64 Z2443 64)⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨(R u26 Z1275 26),Z4081,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u70 Z1938 70),Z2653⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,(R u42 Z2132 42),(R Z2800 u114 114)⟩⟩,⟨⟨⟨Z141,(R u57 Z3123 57),Z141,Z141⟩,⟨Z976,Z3931,Z976,Z976⟩,Z1634,Z2337⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3380,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1825,(R Z2484 u128 128)⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨Z1353,Z4100,Z1353,Z1353⟩,(R u7 Z1978 7),Z2681⟩,⟨⟨Z778,Z3806,Z778,Z778⟩,Z1483,Z2205,Z2820⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3221 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3951,Z999,Z999⟩,(R u65 Z1673 65),(R Z2380 u106 106)⟩,⟨⟨Z493,Z3439,Z493,Z493⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,Z1849,(R u50 Z2551 50)⟩,⟨⟨(R u6 Z647 6),Z3658,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1382,Z4129,Z1382,Z1382⟩,Z2035,Z2716⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2232,Z2859⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3277 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1746,Z2401⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,⟨Z1204,(R Z4047 u127 127),Z1204,Z1204⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨Z1408,Z4153,Z1408,Z1408⟩,(R u57 (R u42 Z2070 42) 57),(R u50 Z2758 50)⟩,⟨⟨Z902,Z3881,Z902,Z902⟩,Z1546,Z2266,(R Z2906 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2911 u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3887,Z916,Z916⟩,Z1553,(R Z2272 u106 106)⟩,⟨⟨(R u71 Z312 71),(R u64 Z3282 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1754,Z2412⟩,⟨⟨Z553,Z3521,Z553,Z553⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4068,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3724,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,Z4158,Z1419,Z1419⟩,(R u57 Z2080 57),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3094 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3916,Z948,Z948⟩,(R u64 Z1594 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3337,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1794,Z2463⟩,⟨⟨Z580,Z3578,Z580,Z580⟩,⟨(R (R u26 Z1293 26) u58 58),Z4087,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u70 Z1947 70),(R u50 Z2659 50)⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,Z1456,(R (R u42 Z2142 42) u58 58),Z2806⟩⟩,⟨⟨⟨Z187,(R u64 Z3173 64),Z187,Z187⟩,⟨Z983,Z3936,Z983,Z983⟩,(R Z1639 u128 128),(R u42 Z2346 42)⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u7 Z1130 7),(R Z4014 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1832,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨(R (R Z1371 u89 89) u123 123),Z4107,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2692⟩,⟨⟨Z789,Z3817,Z789,Z789⟩,(R u26 Z1488 26),(R Z2221 u123 123),Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3266 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3956,Z1004,Z1004⟩,(R u50 Z1699 50),Z2387⟩,⟨⟨Z506,Z3449,Z506,Z506⟩,⟨Z1184,Z4034,Z1184,Z1184⟩,Z1866,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨(R u26 Z1387 26),Z4135,(R u26 Z1387 26),(R u26 Z1387 26)⟩,Z2045,Z2729⟩,⟨⟨(R u50 (R u26 Z854 26) 50),Z3862,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,(R Z1533 u90 90),(R u42 Z2237 42),Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3900,Z925,Z925⟩,Z1563,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1768,Z2421⟩,⟨⟨Z561,Z3546,Z561,Z561⟩,⟨(R u57 Z1231 57),Z4073,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1424 u90 90),Z4162,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u42 Z2119 42),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3922,Z952,Z952⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4000,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,Z2470⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,⟨Z1330,Z4092,Z1330,Z1330⟩,Z1952,(R u50 Z2663 50)⟩,⟨⟨Z761,Z3787,Z761,Z761⟩,(R (R Z1476 u89 89) u125 125),(R Z2191 u59 59),Z2812⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3202 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3942,Z988,Z988⟩,(R u1 Z1649 1),Z2358⟩,⟨⟨Z477,Z3422,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4019,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R Z631 u69 69),Z3629,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4111,Z1375,Z1375⟩,(R u71 Z2002 71),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z800 1),Z3830,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1499 26),(R u42 Z2225 42),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3270 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3962,Z1019,Z1019⟩,(R u50 (R u42 Z1707 42) 50),Z2392⟩,⟨⟨Z513,Z3481,Z513,Z513⟩,⟨Z1191,Z4039,Z1191,Z1191⟩,(R Z1876 u5 5),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u26 Z1391 26),(R Z4139 u127 127),(R u26 Z1391 26),(R u26 Z1391 26)⟩,Z2054,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u50 (R u26 Z863 26) 50),Z3868,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1538,Z2243,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3904,Z931,Z931⟩,Z1572,Z2297⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3986,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,Z2435⟩,⟨⟨Z571,Z3566,Z571,Z571⟩,⟨(R u26 Z1271 26),Z4077,(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R u6 Z1924 6),(R u50 Z2649 50)⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1430,(R Z4166 u127 127),Z1430,Z1430⟩,(R u42 Z2126 42),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z3928,Z973,Z973⟩,Z1624,(R u42 Z2334 42)⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1822,Z2479⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4097,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨Z772,Z3801,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),(R Z2196 u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3213 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3946,Z995,Z995⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z484,Z3432,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1846,(R u50 Z2545 50)⟩,⟨⟨(R u6 Z638 6),Z3652,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u26 Z1379 26),Z4126,(R u26 Z1379 26),(R u26 Z1379 26)⟩,Z2011,Z2703⟩,⟨⟨Z814,Z3839,Z814,Z814⟩,Z1510,Z2229,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3274 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,(R (R Z1743 u106 106) u114 114),Z2396⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨Z1198,Z4044,Z1198,Z1198⟩,Z1884,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1400,Z4144,Z1400,Z1400⟩,Z2062,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z3876,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1543,Z2257,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3071 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3911,Z939,Z939⟩,(R Z1585 u127 127),Z2304⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3990,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,(R u64 Z2449 64)⟩,⟨⟨Z576,Z3572,Z576,Z576⟩,⟨(R u26 Z1277 26),Z4082,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1450,(R u42 Z2135 42),(R Z2801 u114 114)⟩⟩,⟨⟨⟨Z161,(R u57 Z3124 57),Z161,Z161⟩,⟨Z977,Z3932,Z977,Z977⟩,(R Z1635 u128 128),Z2339⟩,⟨⟨(R u26 Z433 26),Z3382,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R Z2485 u128 128)⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,⟨Z1354,(R Z4101 u127 127),Z1354,Z1354⟩,Z1979,Z2682⟩,⟨⟨Z781,Z3808,Z781,Z781⟩,Z1484,Z2214,Z2821⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3226,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3952,Z1000,Z1000⟩,(R u65 Z1679 65),(R Z2381 u106 106)⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z1850,(R u50 Z2553 50)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1383,Z4130,Z1383,Z1383⟩,Z2039,Z2721⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3858,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2233,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u64 Z3278 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,Z1748,Z2404⟩,⟨⟨Z548,Z3512,Z548,Z548⟩,⟨Z1207,Z4063,Z1207,Z1207⟩,Z1892,Z2626⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨Z1409,Z4154,Z1409,Z1409⟩,(R u57 (R u42 Z2072 42) 57),(R u50 Z2759 50)⟩,⟨⟨Z905,Z3882,Z905,Z905⟩,Z1547,Z2267,(R Z2907 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2923 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3888,Z919,Z919⟩,Z1558,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z313 71),(R u64 Z3283 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),(R Z3977 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1757,Z2413⟩,⟨⟨Z556,Z3522,Z556,Z556⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4069,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,(R u57 Z2081 57),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3098,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3919,Z949,Z949⟩,Z1608,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z383 1),Z3339,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,Z2465⟩,⟨⟨Z583,Z3579,Z583,Z583⟩,⟨(R (R u26 Z1294 26) u58 58),Z4088,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u70 Z1949 70),(R u50 Z2660 50)⟩,⟨⟨Z745,Z3783,Z745,Z745⟩,Z1457,(R (R u42 Z2143 42) u58 58),Z2807⟩⟩,⟨⟨⟨Z188,(R u64 Z3174 64),Z188,Z188⟩,⟨Z984,(R Z3937 u127 127),Z984,Z984⟩,Z1640,(R u42 Z2348 42)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3390,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u71 Z1139 71),Z4015,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1833,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4108,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2693⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,(R u26 Z1492 26),(R (R Z2222 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3267 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z3959,Z1008,Z1008⟩,(R u50 (R u42 Z1701 42) 50),Z2388⟩,⟨⟨Z507,Z3454,Z507,Z507⟩,⟨Z1186,Z4035,Z1186,Z1186⟩,Z1869,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3682,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1388 26),Z4136,(R u26 Z1388 26),(R u26 Z1388 26)⟩,Z2048,Z2730⟩,⟨⟨(R u26 Z856 26),Z3863,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1534,(R u42 Z2238 42),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3901,Z926,Z926⟩,Z1565,Z2287⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3981,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,(R Z2432 u127 127)⟩,⟨⟨Z567,Z3547,Z567,Z567⟩,⟨(R u57 Z1232 57),Z4074,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1425 u90 90),Z4163,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u42 Z2121 42),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z3923,Z954,Z954⟩,Z1618,Z2329⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1808,Z2472⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,⟨Z1334,Z4093,Z1334,Z1334⟩,Z1958,Z2665⟩,⟨⟨Z763,Z3789,Z763,Z763⟩,(R (R Z1477 u89 89) u125 125),(R Z2193 u59 59),Z2813⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3203 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3943,Z990,Z990⟩,(R u1 Z1650 1),Z2359⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4020,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨(R Z632 u69 69),Z3644,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u26 Z1376 26),(R Z4112 u127 127),(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u71 Z2003 71),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z802 1),Z3833,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1500 26),(R u42 Z2226 42),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3271 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3963,Z1022,Z1022⟩,(R u50 (R u42 Z1710 42) 50),Z2393⟩,⟨⟨Z516,Z3483,Z516,Z516⟩,⟨Z1193,Z4040,Z1193,Z1193⟩,Z1880,Z2594⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4141,Z1392,Z1392⟩,Z2059,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z872,Z3873,Z872,Z872⟩,Z1539,Z2254,Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3905,Z933,Z933⟩,(R Z1582 u127 127),Z2299⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3987,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,(R u64 Z2438 64)⟩,⟨⟨Z572,Z3568,Z572,Z572⟩,⟨(R u26 Z1272 26),Z4078,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u6 Z1925 6),(R u50 Z2650 50)⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1439,(R Z4167 u127 127),Z1439,Z1439⟩,(R u42 Z2128 42),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3929,Z974,Z974⟩,Z1625,(R u42 Z2335 42)⟩,⟨⟨(R u26 Z424 26),Z3376,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,Z1823,(R Z2482 u128 128)⟩,⟨⟨Z610,Z3598,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4098,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2679⟩,⟨⟨Z775,Z3803,Z775,Z775⟩,Z1481,Z2201,Z2818⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3219 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z3949,Z996,Z996⟩,Z1661,Z2371⟩,⟨⟨Z487,Z3433,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1847,(R u50 Z2547 50)⟩,⟨⟨(R u6 Z641 6),Z3653,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1380,Z4127,Z1380,Z1380⟩,Z2022,Z2704⟩,⟨⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2230,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3275 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,(R (R Z1744 u106 106) u114 114),Z2398⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨Z1200,Z4045,Z1200,Z1200⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3713,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1406,Z4145,Z1406,Z1406⟩,Z2063,Z2753⟩,⟨⟨Z898,Z3877,Z898,Z898⟩,Z1544,Z2258,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3076 u58 58) u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3912,Z942,Z942⟩,(R Z1586 u127 127),Z2306⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2450⟩,⟨⟨Z577,Z3574,Z577,Z577⟩,⟨(R u26 Z1283 26),Z4084,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1451,(R (R u42 Z2138 42) u58 58),(R Z2802 u114 114)⟩⟩,⟨⟨⟨Z162,Z3158,Z162,Z162⟩,⟨Z978,Z3933,Z978,Z978⟩,(R Z1636 u128 128),(R u42 Z2340 42)⟩,⟨⟨(R u42 Z434 42),Z3384,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1829,(R Z2486 u128 128)⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,⟨Z1356,Z4103,Z1356,Z1356⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨Z784,Z3809,Z784,Z784⟩,Z1485,(R (R Z2217 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3231,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3953,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2382⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨Z1174,Z4030,Z1174,Z1174⟩,Z1851,(R u50 Z2554 50)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1384,(R Z4131 u127 127),Z1384,Z1384⟩,Z2040,Z2722⟩,⟨⟨Z845,Z3859,Z845,Z845⟩,Z1523,(R u42 Z2234 42),Z2862⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u64 Z3279 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3973,Z1041,Z1041⟩,Z1749,Z2406⟩,⟨⟨Z549,Z3515,Z549,Z549⟩,⟨Z1210,Z4064,Z1210,Z1210⟩,Z1895,Z2627⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,Z4155,Z1410,Z1410⟩,(R u57 (R u42 Z2074 42) 57),(R u50 Z2760 50)⟩,⟨⟨Z907,Z3883,Z907,Z907⟩,Z1549,Z2268,Z2908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
