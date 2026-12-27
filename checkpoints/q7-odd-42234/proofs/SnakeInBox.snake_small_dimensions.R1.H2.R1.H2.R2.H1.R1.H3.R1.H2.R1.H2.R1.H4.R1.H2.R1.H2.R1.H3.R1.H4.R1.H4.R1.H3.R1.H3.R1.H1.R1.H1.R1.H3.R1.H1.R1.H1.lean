import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477968 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8389599349) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4722659250934311747616) (lf 17114587351)) (node (node (lf 139273) (lf 70926889590849) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 1062977070778040516)) (node (node (lf 18143619751945) (lf 15435874309) (lf 18143619751945) (lf 18143619751945)) (lf 855785096552530070) (lf 14027448523) (lf 1925227)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 999917878962176150) (lf 132507192090831))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 869299194036617376) (lf 14967054497)) (node (node (lf 14161191059) (lf 3162383) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 114912858317001) (lf 1062978719843958954)) (node (node (lf 10805813401) (lf 2080913) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 16711885015) (lf 8855513644349823500462))) (node (node (node (lf 684626317392527492) (lf 136904768684216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 6778806307)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 4279896855820162596884) (lf 113813212455107) (lf 66528037642343)) (node (node (lf 120409073885339) (lf 14362402902) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 5839151171) (lf 68726792429613)) (node (node (lf 8338730055520019054755) (lf 17046896664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 121510733373595) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 4722929499901061201980) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819243183) (lf 15704342612) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 1876069)) (node (node (lf 118207768879251) (lf 1187973) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 6241755205) (lf 132506789404901)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 48934106488855) (lf 139104127590573)) (node (node (lf 1026919682161262724) (lf 100067638165556) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 105015911309471) (lf 16980353243) (lf 958515)))) (node (node (node (node (lf 1597573) (lf 8389566565) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 125356540198966) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 122610245099727)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 1080969475564863632) (lf 126459138850916) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8486466157489772093574) (lf 1062977070777794724)) (node (node (lf 3246879176145877762056) (lf 16107044869) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1515577) (lf 13893198023) (lf 131407546245323)) (node (node (lf 8191210140627843104918) (lf 15302008932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 1777753) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 70926621024313) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 14832771233)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 138554572243056) (lf 12282388643) (lf 12282388643)) (lf 128107668906181) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 12080701492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 630801) (lf 8389615675) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 810731505810817156) (lf 3318163) (lf 810731505810817156) (lf 810731505810817156)) (lf 101716973740197) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 120409073868947) (lf 15435874311) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120780468) (lf 14698569923) (lf 132507057873069)) (node (node (lf 55528894275619) (lf 12885426216) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 120410684874907) (lf 132507057660081))) (node (node (node (lf 9961593105864873607174) (lf 16980476124) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 2080852) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 3984965149814424109092)) (node (node (lf 100615985488019) (lf 12214255621) (lf 100615985488019) (lf 100615985488019)) (lf 4353683833214512447510) (lf 14832738507) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 12080783412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 4353827965996922093590) (lf 9298240007368015970476)) (node (node (lf 56627600613411) (lf 12080283700) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833775) (lf 16980353229) (lf 974899)))) (node (node (node (node (lf 1335443) (lf 7852564533) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 136351656640566) (lf 57727112224777) (lf 57727112224777)) (lf 106115691323553) (lf 140202699612319)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971396) (lf 61029808136231)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 16040714439) (lf 130307900137643)) (node (node (lf 10625473221738958618640) (lf 15704662122) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187765) (lf 66526426882121) (lf 131407411994831))) (node (node (node (lf 581639) (lf 4464643554372395663416) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 12885590080) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 122060556402848)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (node (lf 6863008549520194945170) (lf 17047715964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262142083443769540) (lf 1044962122311188646)) (node (node (lf 32437673615379) (lf 12483354682) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 16174948557) (lf 68726792478797)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 136903761928345) (lf 4722875450107926216752))) (node (node (node (lf 1417361) (lf 2072701) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 129207314800843) (lf 62129454227497)) (node (node (lf 1286173) (lf 16107044871) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 48933972254741) (lf 139104127639757)) (node (node (lf 55528894341157) (lf 14630469672) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 999920078253801626) (lf 8892402629997261095088))) (node (node (node (lf 1302663) (lf 139104060407996) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 130307766132963)) (node (node (lf 6715326495144419672198) (lf 12885991488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 15906513101) (lf 136904835899593)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 119311441748119) (lf 62129856929895)) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548574) (lf 52232909938767) (lf 811091)))) (node (node (node (node (lf 1089541) (lf 8121147447) (lf 1089541) (lf 1089541)) (node (lf 3837174995301750325256) (lf 109963645616186) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7121298999747529801888) (lf 14967087321)) (node (node (lf 3025491222364862709779) (lf 3227913) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3691405331) (lf 136354877866086) (lf 3691405331) (lf 3691405331)) (lf 114912455614661) (lf 4353927054535982366758)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 62127843434569) (lf 129207851638955)) (node (node (lf 106113677910169) (lf 16644186232) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 48933972287513) (lf 140203773452495))) (node (node (node (lf 1630343) (lf 16712007896) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 126456722931776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 1859683)) (node (node (lf 29139004497941) (lf 3326257) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 5839167571) (lf 62129722662957)) (node (node (lf 12013854883) (lf 128653061865496) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 122610379350219) (lf 132507192107241))) (node (node (node (lf 1679493) (lf 70926889361469) (lf 1679493) (lf 1679493)) (node (lf 4228243495) (lf 14362001492) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 15504007331)) (node (node (lf 47832447049751) (lf 1089543) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163571348) (lf 1053962173398221003) (lf 66528037642313)) (node (node (lf 12684861595) (lf 16912539772) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 4280040988602572242964) (lf 132507057823917)) (node (node (lf 125906229436579) (lf 16107044904) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117047) (lf 68725718605909) (lf 974965))) (node (node (node (lf 1695903) (lf 17114579134) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 17047404630) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023060679) (lf 130307766132933)) (node (node (lf 7896026205551422750854) (lf 14362386518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 8707854109071898132676) (lf 1080992019110461640)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 122609976631447) (lf 61030076833871)) (node (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 14967070927) (lf 1859795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8121131109) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035927981531652230) (lf 12214501430) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4722659250934043246624) (lf 14967038111)) (node (node (lf 270353) (lf 70926889525313) (lf 270353) (lf 270353)) (node (lf 864788446912544912) (lf 136354072559706) (lf 864788446912544912) (lf 864788446912544912)) (lf 7896134315035445444742) (lf 1062977070778040484)) (node (node (lf 3246879176145877778452) (lf 15436128358) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 828762948696850582) (lf 14027448519) (lf 59930565173291)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 972895731106496662) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 70926621139049) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 14966988961)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 138554169589866) (lf 12148170915) (lf 12148170915)) (lf 128107668906183) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 327687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 14027448525) (lf 1071985919098699946)) (node (node (lf 12953329821) (lf 10200875032) (lf 12953329821) (lf 12953329821)) (lf 106115557138605) (lf 14564384921) (lf 9372026984762365821102))) (node (node (node (lf 900799099506311300) (lf 136904768684216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 17047224384) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (lf 4279914870218672078868) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 102815008776339) (lf 14630838362) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 14698602707) (lf 132507057873125)) (node (node (lf 1351717) (lf 12080021544) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 122610245066955) (lf 132507191877809))) (node (node (node (lf 253969) (lf 4612235521360850026556) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 16107044948) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 100615985504407) (lf 10201636888) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 7315497029) (lf 136904835916005)) (node (node (lf 12684861589) (lf 327697) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 65426780905495) (lf 9298240007368016167116)) (node (node (lf 1026919682631049348) (lf 102266661453876) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551866551) (lf 14832853149) (lf 1007735)))) (node (node (node (node (lf 1204359) (lf 8389566549) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 126456051843126) (lf 57728185999399) (lf 57728185999399)) (lf 106115691421857) (lf 140202699612375)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 88520954929301) (lf 16107217008) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 14966972619) (lf 131407546245291)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 48934106603593) (lf 140203907735759))) (node (node (node (lf 73735) (lf 4722911483303528562776) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 14564335777)) (node (node (lf 14161240211) (lf 3277079) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 17047617648) (lf 12282388627) (lf 12282388627)) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 1269787) (lf 12214255623) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 16174948559) (lf 62129722712141)) (node (node (lf 3422855203) (lf 105563317338136) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 16711885001) (lf 62129856946257))) (node (node (node (lf 630829) (lf 8255266907) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 125357748158536) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 810733704834072708) (lf 3342687) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996995749) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 837756402579759250) (lf 15436144742) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628740248) (lf 14698569875) (lf 139104127639781)) (node (node (lf 29140078370853) (lf 13422362664) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 999920078253867210) (lf 132506789224625))) (node (node (node (lf 1302673) (lf 16980476092) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 4280113054993776934948)) (node (node (lf 118208171532435) (lf 12214902838) (lf 118208171532435) (lf 118208171532435)) (lf 4353710855362368028694) (lf 15906480331) (lf 136904835915977)) (node (node (lf 1302559) (lf 12214255633) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 4353854988144777674774) (lf 9298226494919463764140)) (node (node (lf 56628003282983) (lf 117659824472116) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 16980353181) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 7852433461) (lf 1597587) (lf 1597587)) (node (lf 2066251531580122365960) (lf 138550679928886) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171377) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 17047519332) (lf 3557187603) (lf 3557187603)) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 101715094462601) (lf 16912523388) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 16040845519) (lf 131407411962059)) (node (node (lf 10625612834976808796176) (lf 16107044881) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187757) (lf 48934106505241) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 4722911483302723125304) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 117660629778496) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 122060556337312)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 12885426183) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 16174948553) (lf 68726792478765)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 1117012018962432152) (lf 4169459615997977296944))) (node (node (node (lf 1679505) (lf 70926889558125) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 6241361941) (lf 16107233392) (lf 6241361941) (lf 6241361941)) (lf 4501284810151336230938) (lf 4280059004650550607940) (lf 139104127639725)) (node (node (lf 88255274378863047984037892) (lf 15301640232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 990912328639266970) (lf 1085498367919390896))) (node (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 128108474425541)) (node (node (lf 7895918115861830975622) (lf 13422362629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 14832738501) (lf 136905372803273)) (node (node (lf 3468267126628559306774) (lf 12885426193) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 846779546229620890) (lf 122610110881991) (lf 62129856929871)) (node (node (lf 88858040197222780681601030) (lf 128654940913716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 52232909938719) (lf 811059)))) (node (node (node (node (lf 73733) (lf 7986798679) (lf 73733) (lf 73733)) (node (lf 3837174995301750308872) (lf 12482936890) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 869299194305118384) (lf 14967087313)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (lf 119310502125765) (lf 131407277777123)) (node (node (lf 101715631349897) (lf 1105937) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 62127843418185) (lf 1071986469458690250)) (node (node (lf 10805829785) (lf 16912449553) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 66526426865689) (lf 140203773452463))) (node (node (node (lf 40134926082057) (lf 16712007864) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 128655746220096) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (lf 2213861519564692815892) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 688135) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 6107603027) (lf 68727060930637)) (node (node (lf 15235080355) (lf 131951596797976) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 122610379350171) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 7449468967) (lf 14630469716) (lf 7449468967) (lf 7449468967)) (lf 1026930679425286276) (lf 15772442819)) (node (node (lf 84022336846697872777953286) (lf 1106053) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 828761849185206420) (lf 1679437) (lf 66528037642281)) (node (node (lf 14832345243) (lf 2080775) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 4280059003001081724948) (lf 139104396091597)) (node (node (lf 125906229502117) (lf 16643981352) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 68725718556749) (lf 1007733))) (node (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 125358956118106) (lf 106114751783085) (lf 106114751783085)) (lf 118211393151171) (lf 130307766132901)) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 5302214727) (lf 1117020816129425608)) (node (node (lf 14966595743) (lf 688145) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 118211661586583) (lf 61030076833839)) (node (node (lf 127005875364007) (lf 17047126068) (lf 127005875364007) (lf 127005875364007)) (lf 70922862469153) (lf 17114587355) (lf 1859763))))) (node (node (node (node (node (lf 1204357) (lf 8121131093) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 117659958689846) (lf 31338833174565) (lf 31338833174565)) (lf 4722659249834531618848) (lf 17114587343)) (node (node (lf 401425) (lf 70926621089857) (lf 401425) (lf 401425)) (node (lf 1080961229026328720) (lf 138553095848026) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8486430125394151096454) (lf 1044961022799544484)) (node (node (lf 3246879172297385738248) (lf 15704342533) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 855785096552431766) (lf 14966989007) (lf 4501501009324950700106)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 1220741) (lf 70926621139033) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 14832836817)) (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 17047568490) (lf 12148170899) (lf 12148170899)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 1105960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 132505178595533) (lf 1941613)) (node (node (lf 12953329817) (lf 98966247473176) (lf 12953329817) (lf 12953329817)) (lf 106115557138589) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 237585) (lf 8389615723) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 13422461000) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (lf 4279914871868140847124) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 120407194820755) (lf 15301640199) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 14430134467) (lf 139104396091627)) (node (node (lf 29139809902627) (lf 12214255656) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211759) (lf 122610245066907) (lf 132507057856721))) (node (node (node (lf 385041) (lf 4722929496601989447740) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 16643981396) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 4280131071041755430980)) (node (node (lf 118208171548823) (lf 1089576) (lf 118208171548823) (lf 118208171548823)) (lf 4353710855362368127014) (lf 14027432139) (lf 128108608659657)) (node (node (lf 14832345237) (lf 1187880) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 4353854988144777773126) (lf 9298240007368016167084)) (node (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 139103053766861) (lf 974947)))) (node (node (node (node (lf 1335431) (lf 8389566517) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 128655075131446) (lf 57727112241161) (lf 57727112241161)) (lf 106115691389105) (lf 122610245099679)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 131956697071716) (lf 3691421747) (lf 3691421747)) (lf 1646665) (lf 61029808365607)) (node (node (lf 119307280507029) (lf 16643981317) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 16040714443) (lf 130307900334283)) (node (node (lf 35736342749209) (lf 15436226662) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 66526426882133) (lf 140203907735727))) (node (node (node (lf 188423) (lf 4722911483303528562744) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 17047175226) (lf 129204361715875) (lf 129204361715875)) (lf 14161584323) (lf 122060556402896)) (node (node (lf 7748434236364146507923) (lf 3244321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 138555109113976) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 1071984270166999238)) (node (node (lf 32437539397651) (lf 12214919222) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023593) (lf 14027432137) (lf 62129722712109)) (node (node (lf 3422871587) (lf 109961363914776) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 14564270233) (lf 70926084202545))) (node (node (node (lf 9887797121271134814212) (lf 8255266875) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 97926681079912863791333380) (lf 15504023779)) (node (node (lf 810733705035423876) (lf 3285391) (lf 810733705035423876) (lf 810733705035423876)) (lf 103915996995733) (lf 120410416439491) (lf 66528037642341)) (node (node (lf 981871590655615122) (lf 15704342535) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120780440) (lf 981902380672499858) (lf 130307900350669)) (node (node (lf 55528357437477) (lf 688168) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405495) (lf 8191345281055680184474) (lf 1085498367919587536))) (node (node (node (lf 1433745) (lf 16980345020) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 4280131069392286416932)) (node (node (lf 118209782145171) (lf 12483338298) (lf 118209782145171) (lf 118209782145171)) (lf 4353710854812276670486) (lf 14027432133) (lf 136905372803301)) (node (node (lf 2214846487) (lf 12215001142) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 122610110882003) (lf 9298240007367613317292)) (node (node (lf 56628540153895) (lf 119858847760436) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 1135028616763637916) (lf 1007699)))) (node (node (node (node (lf 1597603) (lf 8121147495) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750325284) (lf 17047142454) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557171361) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 128658296356966) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 101715631349909) (lf 2080773) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558553) (lf 8781650092566125297862) (lf 131407411962027)) (node (node (lf 106113677910173) (lf 16107315312) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 66526426882073) (lf 140203773485263))) (node (node (node (lf 1237127) (lf 4722911482203211497528) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 119859653066816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 122060287901856)) (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (lf 31339638579237) (lf 8560226109437932765320) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 12886007872) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 1794139) (lf 4722875450107657584688))) (node (node (node (lf 1286277) (lf 70926889492573) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 15772475619)) (node (node (lf 47832447000599) (lf 3211649) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 4501275802401721630746) (lf 3394597273064513765396) (lf 139104396091621)) (node (node (lf 99517413499043) (lf 15435874344) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 999919527894007962) (lf 1085498367650955440))) (node (node (node (lf 1695879) (lf 17114710238) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 136353804124246) (lf 62126769446957) (lf 62126769446957)) (lf 118211393167559) (lf 128108474425509)) (node (node (lf 7896026202252887867526) (lf 13422862408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 122610110881943) (lf 62129856897103)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 1576312102422429726) (lf 679987)))) (node (node (node (node (lf 172037) (lf 7986798647) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 117660227125306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305118368) (lf 14967087265)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 17047535718) (lf 3959840787) (lf 3959840787)) (lf 128106595147973) (lf 128108608643271)) (node (node (lf 119309428007049) (lf 1187975) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136281) (lf 12396576851988690042896) (lf 1071986469458690218)) (node (node (lf 12953329823) (lf 16912621692) (lf 12953329823) (lf 12953329823)) (lf 139100906021045) (lf 66526426767385) (lf 9372026984762366017742))) (node (node (node (lf 79790579942186610048679940) (lf 16711876792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 7181475939)) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (lf 4279914871868140961828) (lf 1663051) (lf 57731273498697)) (node (node (lf 102814874558611) (lf 1106004) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 5704933443) (lf 68727060930605)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 121510733439179) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 4722929499901061333084) (lf 1679517) (lf 1679517)) (node (lf 11879702699) (lf 15301640276) (lf 11879702699) (lf 11879702699)) (lf 1026932878448541828) (lf 15772442787)) (node (node (lf 87421443301523) (lf 1187845) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 5167996997) (lf 62129453998121)) (node (node (lf 10805813397) (lf 2080903) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 4280059004650550493204) (lf 139104396091565)) (node (node (lf 810742502000967812) (lf 16912449576) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200686117023) (lf 68725718556701) (lf 958563))) (node (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 126458467762266) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 15301640197) (lf 18143619768329) (lf 18143619768329)) (lf 105015642742935) (lf 6375989319) (lf 1117024664621465800)) (node (node (lf 10671579287) (lf 1187924) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (lf 2398355985748246003744) (lf 14967070879) (lf 1728691))))) (node (node (node (node (node (lf 1335429) (lf 8121131061) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 119858981978166) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 17114587295)) (node (node (lf 663569) (lf 1729453183732678720) (lf 663569) (lf 663569)) (node (lf 1080969475564880016) (lf 17047437402) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 8486466154191170060422) (lf 1062975421309026468)) (node (node (lf 3246879176145877778440) (lf 15704563818) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 855784546461073558) (lf 16040730831) (lf 131407546245347)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 999917328870719638) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 70926621139001) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 131953878499386) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 14832836769)) (node (node (lf 14161207443) (lf 3260687) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 136355548954736) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 131407143526599)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 14027448521) (lf 62129722712165)) (node (node (lf 7084274890716363292816) (lf 100065759117336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 119311441666201) (lf 9372022478413690945710))) (node (node (node (lf 368657) (lf 8389615707) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 702645114753925252) (lf 3342673) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916265447603) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 120409073901723) (lf 15301927012) (lf 120409073901723) (lf 120409073901723)) (lf 864792845495992472) (lf 14430134419) (lf 132507057873101)) (node (node (lf 55528088969251) (lf 12482723880) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211743) (lf 122610245001371) (lf 132507057856689))) (node (node (node (lf 647185) (lf 139104127525053) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 16912449620) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 4280131071041755430948)) (node (node (lf 118209782161559) (lf 12080685108) (lf 118209782161559) (lf 118209782161559)) (lf 4353710855362368126998) (lf 13758980293) (lf 136905372803303)) (node (node (lf 14832607389) (lf 12080021521) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 4353854988144777773078) (lf 8855504637150434525356)) (node (node (lf 30239321546787) (lf 109963242962996) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866527) (lf 139103053766813) (lf 974931)))) (node (node (node (node (lf 1597575) (lf 7852564565) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 131953610063926) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 140202699612367)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 44535120453701) (lf 56631493189671)) (node (node (lf 101715631349911) (lf 16644087928) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813337) (lf 14966972615) (lf 130307900334251)) (node (node (lf 35736342732825) (lf 15704342545) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 48934106603545) (lf 140203773485287))) (node (node (node (lf 319495) (lf 4722911483303528431672) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 999920078052524192)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 17047683192) (lf 12550824083) (lf 12550824083)) (lf 128107132035209) (lf 1071984270166999206)) (node (node (lf 50031738724379) (lf 12482723847) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 132505178579145) (lf 68726792478821)) (node (node (lf 11208532131) (lf 10201235480) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 16711884953) (lf 4722875450107926216784))) (node (node (node (lf 1286289) (lf 8255135803) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 128656283091016) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 15772459235)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 129206509461699) (lf 62129454227529)) (node (node (lf 981886983952629915) (lf 15704580202) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116998273120764056) (lf 51133264076869) (lf 130307900350637)) (node (node (lf 55528894308389) (lf 14362001448) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 999920078253867162) (lf 1085498367919587504))) (node (node (node (lf 1695889) (lf 139104060407996) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 98531217785703672605851654) (lf 4280131071041755185188)) (node (node (lf 118209782210711) (lf 12885426181) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091763) (lf 14832771277) (lf 132506789388489)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 119311441748167) (lf 1957999)) (node (node (lf 56628540137507) (lf 125356405981236) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 1826911) (lf 1007667)))) (node (node (node (node (lf 873787397950718084) (lf 8121147479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837138962656239321096) (lf 105565599039546) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115288670369) (lf 9371950412022486253726)) (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (node (lf 3691405347) (lf 131956831289446) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 119307280490633) (lf 2080901) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 1712209) (lf 131407411765419)) (node (node (lf 10805829789) (lf 16643981329) (lf 10805829789) (lf 10805829789)) (lf 139101174472891) (lf 66526426865737) (lf 140203773485231))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 125357211287616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161633475) (lf 120960776274080)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 87421711769747) (lf 13422362631) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 1728595) (lf 62129722662989)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 122610379350227) (lf 4722875449008145956912))) (node (node (node (lf 1417349) (lf 70926889492541) (lf 1417349) (lf 1417349)) (node (lf 4228243499) (lf 17047289928) (lf 4228243499) (lf 4228243499)) (lf 918844288368394372) (lf 15504007363)) (node (node (lf 47832446984211) (lf 1105925) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571364) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 4501284809600976371738) (lf 4280059004650550607892) (lf 132507057823949)) (node (node (lf 125905692565667) (lf 15704342568) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 1810525) (lf 1085497268139327664))) (node (node (node (lf 1433759) (lf 17114710206) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 138552827412566) (lf 62126769446953) (lf 62126769446953)) (lf 127007486189767) (lf 130307497681093)) (node (node (lf 7896026205551489900678) (lf 1089620) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107859607) (lf 15906611405) (lf 1117024664621465828)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 122609976631495) (lf 62129856897071)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 9371806279240076607646) (lf 14967070935) (lf 4501537042519412064306)))) (node (node (node (node (lf 303109) (lf 7986667575) (lf 303109) (lf 303109)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305052832) (lf 14967054545)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 131957099724906) (lf 12282405043) (lf 12282405043)) (lf 119311039013063) (lf 128108608643239)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 12396716465226540220432) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 2080785) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 14564384969) (lf 9372026984762366017710))) (node (node (node (lf 79791760533807327459983364) (lf 136904768684216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 6778806339)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 4279914871868140961812) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 120407060603027) (lf 14362001415) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 6107619411) (lf 68726792429645)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 121510733439131) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 4722929499901061333052) (lf 1679533) (lf 1679533)) (node (lf 11879702695) (lf 15435874388) (lf 11879702695) (lf 11879702695)) (lf 1026932878649892996) (lf 8634112179769926238370)) (node (node (lf 100615582834835) (lf 1089553) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 5436448837) (lf 66527500509225)) (node (node (lf 12684894365) (lf 10200743953) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 1761367) (lf 139104127590605)) (node (node (lf 1026915284114751620) (lf 2080808) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 105015911309487) (lf 14832853197) (lf 958547))) (node (node (node (lf 1187857) (lf 70926889590897) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 130307497435301)) (node (node (lf 48930482233367) (lf 15301910628) (lf 48930482233367) (lf 48930482233367)) (lf 855785096552530086) (lf 7449862223) (lf 1117024664621449416)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 999917878962176198) (lf 140203907735787)) (node (node (lf 1035923583015338118) (lf 105565330604086) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4722659250934311747632) (lf 14967038159) (lf 15168323762))))))
set_option maxRecDepth 524288 in
private def p2477968 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x327e3eb8994993b1b344ca4c9b92ea32664b689a1192f0f642104c9587a625c2649c38b11022182648c32716a9323e05e82be991b18f4645c72f19093226394885c990f12d44bc4c85889219925d0c5431741320e3ff843718de16f44344c818fd21f6405e81cf064a0b0263fc72f0cc9230646888c0876b10ac273845c87670ed402d83b297b314c45ec4c7d814a03c25c3c3ab170d31ee27884ed0d0131e60fb86b098ef150c2f64c758f1207dc3574c7198e217a43af886898e32e746384c73834617ac3184c7190d221ac2f58b8698df2cc426a4c6d90ea21e41ee8b3c984712046114c6b89ee01842f5876a98d313cc22b4c678a8a11fc63286ad0b0e1e243c380ef00f9319600a847f0d5a1ac43c481fc98c716845364c618b5616845234c5f89e61172623cc4718be272c3688a4a98bf1b7436789d298bb1e243ea4c5b8116023c4c085a10c6930d661a892513b2272c03e86c30f32275261acc5b0dba1b2c4a98c35152d316e49c8a5100fa1b143cc8a4c98b300d401c85871281315e0288053011e1dac3eb4c5594ae1b5c5494c47988e2a32626cc490ebe1d846264c53920623fc628c64d0d09313e624875d0eb63136582806118970eac4364c4990d221ac1d48b04988f294436b89d8988b310c52686d713a9310e35e86bf13952c162f38b0498830f6c3c6887a987f1e2c29487d4987b0f6443c4c3b8b5a18d261cc3a705b130de23b86ac986b1e6403e4c33865a20ca618c61d024130be196882c985b1ba43574bdb8b222f6a615c81716d52ef60b084f7177930a63eb8c2784c61f32612c5ff08ea1612611c7870d5930863928680983f201c4164c1d8b1220ca60dc8191059306640b882c982f1b7c4194c15920a1cbc47e4c13849a0182608c6d51059303e36d882c981b0d0c41d4c0b8b5220fa604c77f10e9301e2348696980b0d0c41e4c038316049a600c52309f12ffe3ae8bfd875a21aa5fdc8170c861b045fcc4690d252fde32787fe97eb0ca45d94bf385420e4416b48a9903220ba44ac069112a22a25f8c38106a52d4e4068b5297df1fec38e4bbf8a862efa5f6c7f50ab12fae214848497d30cdc41f4be7873a21ba5f2c14906e92f8e3ab806097c31b244164bdf874e21b25eec60110f12df6010801f16f92f6e40b882a97b31d5c3eb4bd78eb62ef25eac3d917252f4e31d869297a311a4337c63b0d2d19a633487dd0cdd2eb61e68bac979f0a9c1f1836e979b09dc10d4bcb8c262f263cc8874978f11e43564b8990ee2e2443c4bc584d601f25e1c33710792f061a0883c977f17dc2c04bbd8eba01825ddc6f310712ee623c8584976f0a54172455d903222045da45558aaa1f7c2ae4bb5900220ba5d9c807105d2ec637381fe975f0e9c199841c975b0a9c1804bab902e20ba5d4c78b0a561f4a5d3c5390ab12e9614f833706012e8e1bd8860974318245cfc4d10ba92e763b0806097371e1443b4b9988fe161a5cbc5a10c0218d42c085850a8a140c41c84a109092e561e98aea97270a7c1998300972318042c04b8f8c1a161a5c6c4d30ba92e2e3c28874971318543c6807c970f0ea40304b85910a20ca5c1c80310612e06401866a96ff182c2c3446788ce1a4a5bec63b0cd522d646788b496f70cec41d42c590260b0215dc2bb0fc20b125bcc33b10792dde371883896eb1d2c43544ff88da159427f869296e711842b24b71868220ea5b7c5a110712db6301863496d720144184b69903614fc2f8846d0ac92d9e1998b5e96cb1b943584b638f0a1f525b0c59f0c0218d25afc3a708452d7614f833706052d6e2d08b598dce20e25abc3a710d52d56403883096a70a3c1c082bc96a313cc0304b4f901e11243354b4d8c76199a5a5c5af10792d264258b478a761fda598c4e916612d16342868309ea1d640304b438d0a1a0c27a8456967b144459e4b4184621c8a59fc80510552cf6137807c967713ac1228060967308ac1ba4b3789d6174a59ac6b90fd61f8c599c1ed0d292cc62758868965f1ff41b085ce965b0f9c1f2807c965719643ff4b298ca61ffa593c78b10e92c9639386649647036406b81ef03e22b6e56d800296430c5c4164b1f814a1ffa58ec3e70c2a21f258dc36f030e173a58cc1490b9d2c5e1e8836e962b11243678664962703541734b1183da0b92587c0d50acd2c3632a87fe961711242c58552961307743434af58006074457a4b078a96152400b4b058bca0182581c3a115dd2c0638e872304a213ac03048a384d6070244ec8a3111f0134447889c95ff1dc434a4afd9112000a57dc65b09a61c8257cc0b7017e2bde0018af5809a2224468889a95e71b343334af18b1220aa577c7530ea20182576c4d10c1e172a575c2a107220dba574c80705792b9e360882a95cb1cd4571c38b10bd2b8623c857e95bf206c3494add899a10ea56dc069111a234c4514ad5914601a2095c12b15a92b6618b8ad7910220b256ac0af01592b4e14a87f695a310bc215871a906b2064415882f0d820c5c51e4833906a1f644194acf8d822b3640a882c9597200c366882c959320144174ac793e21b044fa4ac5864627fa561cabd13fe2b0619689c4957f297c3608a62957b0c6c18b89c895772ae44ff832313c12ae6188831713c92ade55a8a8f15321ae45534ab5956a2a243608a8c956b1aec3668a96956720ac401880514b9) (ReplayFast.packedGroup 6 0x14e46514d29811e0224037891d00a62384245845d0969349e35f89649a4325f44c086191a4234a4693899912ea20142c68d431a832eac44089a11a8226726a1c08b01120c24197812712c1350640b808f011a20c45d586b7110a2654695c7d50fae1e143aa898d0d762622693c97d130234a44cc858d102e201469085d700a6013c6958961134217ec65085ed106234e435b808f011a022c1d3841f10e625943ea8d269a7f0cc44b24d3d99ca2622650c08d01160c2418e8ca09a571634402808b011234aa694cd29107934e665389689a6f2c3c4b64d299a4226044be85ef0bae022c04483091a5225a469b896102420cf4057896d12ca0a3441c897d1026260469c89891a77073c1604d398de225e42c58cf89a6f34a469289689a6b073c15d4b0f903e2c3a694c539178634a41a1896d12c203542c785669a6307b4697c27704313486067897d130214e42f78d2112fa175c2f78d2f12d2204c4c08d3112c234ce2c78ca69a6325a40458089009e238469880df067a032c0944d31819e2604045808900d624744b680f9103e0a34008809b014602940948309068a25944ba806d00a20ba417381ed077a0efc4c689a112e221dc1ba878f046934be045808900d624746978d3113322f0c07b8343025134c60678d2d130134be067898100d6247404d80f917862664696c58d0a72205c2b34d2b9a3e0482694c817103e266419b896c9a4f1b6c4ca4d258b1e3472691c06b009e02ac0a64d219332205c2c685669a3f02bc67c4d1d9026329a68dc83d080e01b4035839d17860fb268cc08f011a1dfc3a287d29a2f09dc3d84d158892154a67fc991195e01fc31e8cfe9a270ddc15e4d118bae18ca687c72f0ccd34362fd8632995f01fc4c8863d0cce1c9c4ca86f3195e25e2685c5390aa534263b786929a0f152c0a54d058c7a34063938666995f01fc4c8863d195e199c4c8808f011a01bc036872516c61b9c3d387d2995f3404666807f1322023c046883b0dce26342348b4d0e4a1f4c3b78cae9a071dbc43a4d0180fe264431e883719ff2d8c3334cfd896a33ee21e855899f314e42ab4cf797f22632678c6cd106533be14a8cdd8a721fda669c1f90d6933160fc86b0990f023c04486b70dae321a64fc5e110d9315e2eb8556976314ec2ab4af390062bca46ec4d70ba903f632f87fe80ff070c66e899900fe33c44ba88dd12ca073c4b480fd05420b6c16b80af073a16844ce8981176225841958cf9019e03544b6830107c626825d8c8090b1216c44be820f12f103f64b281cf12d225d42c4897118ae02bc2d0898101fa25842d8897d12f2203c107c5390892156207ec97512ca25c462b80af0b4226040e1858900da247402788e101f60cac67c8c9f019e035416b896d06ee2d7418081e5077a20ec35b820f01fa086413b80c7132a00445d8420f8656042410783fc98af070c045808905b60a2c14f896d06260efc17380cf023e258464f8cee91bb33c44ba807f19ba26641848cd312d20cdc1a1896d12c223744b883bf052a0b9c06a8cee91bb33744cc8cd312d20d0c4b0833712da259441b830903860a8467b898101aa33e405782dd18ae10f446e8cc499f31624082803b19e5315e4c88b630c7a1984046839d133a315c40489950da2199267bccdd0b422662678ccdd133233dc1a08cf099ef070c66e899900fe25940e7896917e625c4046808b08420ef467b8cf912da0f644d04cf9852a0b9418c85af12c133de1de820513420f642d085af12da26044b08cf581aa33b614a82e6993316ac37c407f99ba26640e1899119da01fc4ba8c9919e325a4669c1cf12c932663ec863d068232644c085a9198e334c1d38c7f13393266046808b103e326203fcced19ba2664678899512ca01fc679c5ab12f1158e19b829f05ad01fe0e681c70b1216842d7898112fa2584224803b0926125c66d85630a3601fc195810499e333744cc8ccd19df16844c04ced99ba26646758995199a26042d289790dae2592675c6d112c9339640188150d7620aa66ec58919ba25d4672880319d2339c4184ce98daa2592672c815102e26844c6898119ca339c41986b70d9a2462673c32d12c93396442899519c71e14670c60110e93376046808b12ca073c66e8969103226844b683d90666108266fc33110653376401808d01161b54418830906363262223c4470cc9336e22084630925327e145829f193e25b266cc3bf05cd335e397885e99ab07b434b4cd3809e238416b82df054a031a668c6e71075327e1df8b1296c7023c04687250e4e327a48ccb63132923764be85390b12023c0448837066e12d44b68461103e15a203fc91911ba01fc05980bb15ed333e0dd81fe999b206c4d0898d19971b9c5b14cc9909a2b4a663c5a5198b25e4224897c91a7200c31e87270d9a1992446c8d31119227644e8068998711842b44cc181aa0ba265fc28d05cd32f6046808b06460c446508974997702e415f4ba7817a2e9a65cc379080132de40a8830996b0c8c147837915d12d8e047808d16c532ce3c287d29137226c0264cb1839e2d3a64ac84d192a2682657c63d011e02343928727132a1f5c3c286b70d262632656c7d1132932ae1bb886099530e044304ca78a72329605e855695fb0cbc417488b91162bf2651c4690ac9326e046808b167e20c44408309063a326a650cc9712d9)) (q (ReplayFast.packedGroup 6 0x3484047808b0bae25f429c86350b1216bc2d5896112f211a470c89950ad2268443c880b01aa25b46ce83e312ea25c470dc883174538664c6881b0a7211a470c8989011e023437687d70faa1d0c3b789910c861a4c36589649c33202c68a4e09854e0c1a583cd211c122c1a6cac80b1b29385e29c8d22960f264458386b70dc61b9c3758989132a25e431e872712fa38564078c84960f2c1c41c4cf7854e1ffa657c80b10b92c1e64185e1195e2c1c326898918b6267440485ab1c2e25e470c8994995f316c70a897c960f316c6f8899d160e1b8c4c48809195d2c1e6f8899d1a420144029883b1c2e1da470d8875160e202c4be4b0799060144470891d00a616ac67b89890d021a0c22b8b07002a077267bc5ab19ee25e270dc05300a237c43b48995133a01b403787a30d5a316c2af891d00de16ac4be89790906202c2148681131238663678cfe9c2f023c04687d50f0a2682583c2c903b22c1c3ff4e158dc626244078cae8e0b1dc43824e1387da21f2708c72f10b9323638c85d498b732344cc8d2118b5383e31d86bf1af132364c08c8d1341326e672898c991b320c2f0899d100232344ca8d21011e022c4be863510ea16242cf85a30f0a25e44b0898d102a1b1c64d4e0d8026028c46e4e0b8e320dca702c71906e9380e054814a9bfb1dc43494c8d990617846464d7386f2359a646c97d1ae6162464185431a4226742cf85a312f225846fe898d1c061b644028e0512d2381c4c48c8d132238266ff89a09c0f19346fd4e058db221fc19488329c0725e436c887f12fa20144b6881910553806009847f01e2161a6ffc78f10e937f636c887f100a35cc2c48815105537ee14f87fe9bf318ec6fac735190935ce64185431a4235cc6f8899d100221fc6fa858101ce25846fc898d102a25f42cd882a9bf337d46908c830a86160407389610afe37c44ce887f1ae611e44bc859d1a7e20ca6fbc59712f937d66f8899d1ae625b440c887f100220b46f9c31b12c937c62f08c829bdf028c1b74d738db235cc4bc4c839a42023c0458c830c6937b62428013002a10d46f5c2b10ffd37a61ce83ec9bcf14fc6ae4de584ee10126f1c6e30d5d37862ce88329bbf19d43ff4d73811e022435b86c11ae612e26eec08f011618d26edc2a10ffd3766036806f0c9e19343d04dc58db2165c59f4dbd854a1ffa69cc755011e023437687d69907348402780530b12320c4c08c5b0b3e168c4cc85ed12f225846e08b671a72268448c8dbd0f0a32dc4c64dbd8b12167c4bc85a312c237046908b67134224644ca8833106222146de89749a73348443a89a0990716244c285d70a7e37144cc85ab12fa25e464189891a47203c68a4cf78f0a1e3c4ca899100fe1b3c6824c839b8a2664029804f0bda16ac4bc85af12c225f46908c830fb21f743f0881312d22d7c4ba89a110ea21e41de8cf712da035418a82e699ef1dbc19b883b0d6e1b8c67b4c83934237144cc85af12c2014c02785ed12fa16242eb8c831a722d7e046808b06822d7a641c053009e37144cc85ed1a4221d42d7896112fa157c2c4806d00a201bc2eb8c8312e2329c4b482a1073a21ac3aa874b0f4219343ff8d2306e608d46e9c011002a1532641cd2110f21624036806b0bae0d441f68c8319f1371e14782be9907348443a806d00a201bc05780bd12d20cdc14f82d905b620ec43381d90dda1b8c33a8c8304661c843d04dc58b1234840278053102e37044d085ed1ba637145b38dc69baf1bbc3eb4dd58c7a199a6e9cdd310e9353e1848cbd1a9e25a26e9c8170b12374c2d689791232375c1848cbd12d2353c4b68d8d12ea22146ea89949baf25e448c8dd6914b22940344dd38b1225845b38d4116ce205c6e988789baf205c4184dd58ede1e146cb8cf69ba70ef41ec83d312da33d667a89709ba311a42b44dcf8db220aa6e6c6b71061372e370868096cf0cbc18e832912ea25b45b389689b9332844ba4dc792c216b44bc8919105537162c48baa9b870f6443d4dc1900a25f26dfcca3131936f640c8c3d12d936ee3aa886a9a57023c04686b71a5536e629f85669b6f200c3334db5877a0b9a48cc6b70d8e1b6448c898c9b67004c0a488dc9b630e2c40688649b5f1dfc43e4dad900232264228c889b571ff42698afb06d617526d4c5d71745369e0e186669b4b1cd44c44da38a7e2c3a6d0c84710c1367e39a88649b3b023404583d91b370cec2104ca9909232a22aec3170ab92e8e4248ba29b330e044314d978f0a1dfc4c686431321365639a885c9b271e9438d4d9185420dba6c7c38b101a21826c6c08d0116325a6c5c7711b13190c3494d87877a0b926c2c28d0579360e0f682149b030ef43b788769aff351c3ff4d7d9022073c5a64d7b839e204415e4d219a4218044d04d79839e19aa38ac71506e935de2d48c049aeb023c04686e70fa935ce23c898c9ae3169441f4d6f817a0b026b6c4490aa935ae14687f69ad316642a94d67901e35960e782bc9ac709dc1ff4d61889219a26afc1cf0cd1357631d87f69ab71b244b24d5981ce355e19c81269aab20146a84d538caa1c6a6a8c59b1061353e046808b06120c5c5af89749a9b02bc2ad4afd900a166c57e4b67811a022c5b34d419a8225d2651c81b1945352e29c8d149a93014447081b303b9351e00880130cbd32be35b8cae9a8b10f42a94d439036) (ReplayFast.packedGroup 6 0x7ca237c03108dd1136010844c807f021c28e401b803600fa01ec01b0079147e043851e9ae31bc46b84ee786822fca5f5c03917d531a60148c6898bf00a462f4c7d806a31f2245c0390915120e01c8482890f00e4243448980721222242c0390909116e014845a808700cc0214535811e14d2064c0250191031e01280c6819700940654285811a0a12141c08d05050a1e04682868513023414441a78116069a020c03300812cf601c8b3c81e300d407840f3806a03ca07bc03501ed03d601a80f4840700dc10141fd806e07f207cc03501f1115e0148456819b009406641e3804e078a100c037040107fe01b81fe88bb00a422e44598052116222fc02908bd077e01381de83c3009c0f041dd804e0772718c4e71c610ed601483b491a30bac17381e50fea330c35948898c761914323800303a6222446888b09dcb017c1dd4ee3959e297a770c4d10b953b7e366882a9dbb13443904edb89021ad276cc6330c5a06942d94ed78346108a76ac74510d53b4e268871a9da3144c28287d49d9f1f3c28387d69d9b201c5674ecb8496108a764c4d10caa1e4438d4ec78b3e15fa762c1e508c21ac2761c70b0d053b060aa841c9d7f11543444ebd8e9a1c6c27386809d7706041b74eb98a7e29625dec86b177a21b275bc7470e920182450c8a100d13ad612282349d67181443d4d8988d23622758c53f0ac93abe3fe836e9d5b2114755c72910bd3aa631587d69d4f1f3c27887d49d2b0a3440f80d51d293a962d0883c9d47068c20f488d911a000a5f7cbef06d922f646788bc9d4308bc1b64e9f9cc221b274ec39710d53a6e3938a60908316c44204e99837206dc1b64e97846a0db274ac30f05d13a4e1bb885e9d2320740f786470d293a3e118836c9d1b13c42594e8b83862ba2744c4510d013a1e3948a609bdf0abc6f74e8588e215fa741c31115953a062a187fe9cff06740a381889cfb1cd442f4e7b8bfe15fa73cc53f14b539de29987d49ceb11543404be386ea0db40ac8b008ecb1d645f147638ec6017c3b24d7f815635fa739c6d11a2d39c650a881f14f139be40b8819140939b60fc83069cd7017402d876687e3172c1288159166201821f7c3f100ee0fba662c659198939a606a85930ad1399e1f08b3c9ccb09a411a4e638fc620ba730c5e90bd6018272fc05d00be0ec272ec18707e5396e16d82d702c6031a72cc3d701c60c02721c81d18b3190c3fb4b89944a0dec51d4b4396862cb601486848aeb18ec642456d8ada390c5968c59171200d401b807100e6236c4948b5d1cb237a4436886b0e8a1d745eb81650eaa24f446d800d128e077c40782dd051615d26f4c3a71bd139667218b89129600d401b8b2d12522d74496892503da392449c86cb103a21dc3b7877f129e395e32186949ca70a545cbc3bf05c92e26728856d17122e5c3c68ce0972f15b47288e43172e01f2726c80f0aa5391e14a8e09903a2c426f6c4490076124a667c53b1a45329640e869298b339442b6855f0c16150c43c8875181231643c6807d02fe060c2e785d50b0e17947234b2d9c863944724856d0abe0acc652860b0a8621e443a8c59165a1e3403e83eb030637b2652ce431c82382465289470dda2dba652ce510ada2e247218e411c123944724856d165a393466785890b5221b443585d70eaa29ec3368a5d136a14ec6524e439ca215b43c28b8b16b21b9c43b86150ae61acc5e2c037178939063bf8ce09c1339442b68e531caa39047218035006e0f8c7044e558f1a0f9443b4e439022390c2ba8e409ca716847264e518c262c9a727c81d0fed15d671b894b1286253c49e8575125939367248ccf10d620e43dc8ce09c9316945dd4e478862135a667ce4710ce15b4670878b0f1a390c3c283771c92015c12683a91c9a003c667894718d2392a726c07d0c2a21e45cbc17903062e5a667cccf12693926723816719c20acc1d886011c91392e37686889c9315b43c5878d1c860ddc43c8c3d080e0f7441d807d0dda24b4492893d128e0c346b34e4799c221a43dc8b6e9c8b0fac43c4e4385160a3c1468e429a3709241d84ccf924a0c7c6b3893c96bf0a3c14689fc8cdb204c4088a5c8aeb20745a4456d8abe02340478c5b1a72346443489890e4a3914336887510ee35d43ea898d0d6e25942b68d7d12d115b62af8c5b10da01b4035891d16be346c1f688370aea15b414f8303199e1ffa336c725132218f43dc8839198e01fc4be880f0cd939162af8c5b10da21a43928d39131234644c8863d073a25a44088e450f7220e4663807f0cd9391669c8989011e02346ba87d5131a1adc6be89649c87390c7208035006e389c4964e4180fa2cb47204e43926227f403e83eb1c83185443c4e3f92ae01f26f6cded0b0d38f600980151bd538ee29f87f69c73173c2e8843709ad38de31d863d1529332640f8cc89c6b073c33348a191a22282719c28f0fed38c621584d699d337c44ce8b07133234844c689a119d221fc43a8785132933a66748b071332316c40b897d1c5f163459f4ce993122c1c67489989c5b200c4154e2b80d2036c45388cd1155363614782bc9a9f0c246a78d8d12d938a606785689c4f0f8c1834e2590361592711c1ed0d31349e6938cfe9c43350c4bc4b07990617845834e1f8dda2dc270ec28d162538464228e109c3310f43324b07933a316c583898d1036))) (q (q (ReplayFast.packedGroup 6 0x405e4ae8720a02b152c809c2ab0ffd4046370864d0eaa1a0a807caa10c7a2a3a806c0cf05cd402e15490098cba1ffa803c1810ba540160fd86b4a00707d417f50018dca2f1a65dc74b10dd0dfe147837f19753ffe2a18f949ffb25a4005800f001a236a7fdc63b0d7e19aa2b5c00d1191036e0068920812f15ac2b2809701b53fe639a8b4c9fef1bb45bd4ff581ce04927f9c1c515ed3fc62a185a91f293fbe05d81089fdb21b4435876116093fae22484929fd31ba45e34fe78c8218fc4464fe5887a1a127f1c64f0d053f860db82329fbf033c2b34fdd9f7a2bbc6244fdb8b623dea7ecc53914f13f5e52183bf14293f561bc82be9fa734ec5494fd18b523dba7e7c2a9055624727e6c0e71f913f2e2a18fc703f2161c3048fb49f93169c23c85829f8f07e42408fb49f8b0204042821a9f8716947b64fc18c7a29c27dfc5a911c53ef62f38c4a9b1b23e47d188e286fb0df40e58d8c9f7716c47b6453d8a7a19243fb4fb98cba089c38e4fb78a72159a7dac00f001600da7d9c03b04313eae32687431f553ec6327874f0d0d3ebe01d84969f5b19347d5c6e10d050fc6436886907e2173a7d4caef10d53e9e2858e30889b1df43564427884e11327d2c6e318a13e8e2d48f609f431b5c5a74f9f946e1b8c51c4f9d9eb620b27cdc98b129222727ccc6df14953e5e193882c9f2b039c2c041e983d607a456d4f93838632d27c8c6850d02093c0ee4f8f8eaa1f327c6c0e706013e2e50a8ae514853e26517833b14013e1e15f837710e13e1621e81c318a13e0e0fe8f81802a06bc5a14f7f8a7215927bec6ed0d053dee37888389ef309dc18f83fe9eef0d144214f75861a2c427b9c51109053dc632686e30d593dbe19e883c826b04d457b4f6d8dd620e27b5c63d0fed26164c2800f0016003445c4f698c7618f453e878f14fd3d9e19e883a9ecb21a443683ab15dd3d8e0f282189ec30d1441e4f5f86ee36327aecf5d065a0c8c4e14f5d93920c9c4f24f5b9eb60c6c19389e09eb7270c18889c49eb30c9c4174dad86f236b27abc2230e3d3d5621485829ea7184c30a800e9ea3141428784b89e9f3ccc21a85829e9b0efc1bd83fe9e9708c45f14f499e92271419889a69e930c7418d89a29e8f28343978a089e8b06040a64f4395263d0636a89de9e7f09a413681c09e7b07dc35a4f3b9d6e1c6a79cc07b0a161c8c5a482329e6f1ba43564f35909221145124f33807200d42c14f31830a03da797c593161d3cb6287848a9e57211c4228a7e9e5301e428780f10b053c8e7918f27954a1cbc5494f258302052a791caa51e3e2a4a63fce3718fd3c8648d88cd1e3f18f43324f099e122a7c3978a8c965b009c5964cd59526277c54e8a150c76207466a4f1d804e009416d4f1b8cba3c6615187fe9e2f21245164f15830a03ca789c18501f13c4632b86ac9e1f1b4436d8a8e9e1b0b6416f82a303bd010604480409e173c2c4e2831513453c2e1958313134d3c26394873515153c1e487899900c13c16002800705613c0e5048eeb13c13c064d980d5140d3bfe07683009dfb211c4248a1e9df708fc38e4ef98d5e1ad425186fe9def01740a54ef5804e009416f4ef3807200dc35a4ef18e362d243b64eef8d0e25760d8895c98331b6c60c4eed934a0cf44f04eeb839e2d4a774ca09067a26d2700c2db05b209340ef4df98dd620fa6d6c28f063e359266bc3bf06260ffa633c4d308753196378883e96931c6c122872295cb20744ac495d848207724acc295077e0c4c5884957839a2d324a9c80f1691253e43f8dac8aeb203c2ba494b8cae319a4a3c65718c9250e4058df892831514700493d8b16350a49cc88315c924d64228cd6802f242c00b493191f22502496c8f7127924a64788934924b23ac4964913922624e2490c90f1261247648b89289237241c49248fb91ea248246dc8e71239235e471891a919f240c46b48cd91fe233a464c8e5119922ee47688c8917323ec45d407d91c201f2459c8e11171229e46f88b28067008c01940438032229a020c023008500f601180408037020400d402b810200f200dc02b003500f6015803c80fb236c03e400f801e01f2006c00d00f9002e005807c802f254c00b49419282005a49ec93d002d24d649a8016925b24b400b493992b2005a498c957002d24a64ae8016924b253c00b49219272005a48ec929002d246e490801691af252c00b48cf928e005a466c925002d232649880169177250c00b48b9923a005a459c91b002d01ce039801680e301c400b40398072005a01bc037002d00ce0198016914f235c00b407580ea005a01ac035002d227e45d88b8800723240014069919a01a2448c8cf1121226646788b29127233c44c4069914e01a2026c89f0099000e4498002912322440014b418cba2d025a4c63d169115d635e857498cf003c6334c65801e319227fc81b09fd2c8e0168b22977b022c5de4d7f815235fa706c54b1c1937e63618df89d7b21fc5654d5586523552700c00f1c0136ce2a58db298db00e46364ae590122b92444c01f111139b63278ebc9cd3207c7344c93901a324a66bc80919ad2fee3b88bfa9ccf00e47334e59855239b26bec3391cb132a64068ca8997b1afc6be4c758cb231d263cc65918f114761848cbc8327020c0c941918106064213cc08504f1074e00f81d281b700b406d41f3805e) (ReplayFast.packedGroup 6 0x428a879c0bd0012001c00290f2a1eb001c0028009219a236c47b8de511ae23e45858913101614e414587fb0052009c34286f10dc623d446788c908d240841c088bb054e39a447550f39a7623226f2c007000a002486688db11ee43bc58589130516009401185af16960d1419e88f1071620e487880171bca062c0908f1301f2060c43c8916a1e31bb486788fe9bcb2d2c00380050012433446d8b0b12260d14478838b119243bc4418de4a19b2c2c012802321e2238c2d790cd068641f266bc27719ad43c614588f9053e23ac06a881f21de0a8447690f10682336447850f1800a001c0048b0b12260a844768849053e23ac47c828b107620f42c485ab11ee23d429c90f111fe1b8c85588cea1e3202c29c86b711be236400480070032001422490f112061b9c46480170e6a199431f86410cd207342ac8d0b017602cc2ed8af6a1e3207c6ae50ef800a001c0048b0b00ae015418490ef11ce0a8414f8ef511d60edc5e085af11ae0c6447250ef8612009401190ed11c616bc09481a521b323c468ec31f11c92c2e47c828b0012001c0028b0b10da23dc1bb8d1d107a16bc46b90d9124a0a7c46d90eb21db0c9447250eb817a43a640982bea1cb11a486fc643216d4366436828b05c24314478831521b2239c15090df11d9436617088f7000e0014159908d056217bc86c8916a11b14e470bc58f161d35960e786d1211934761848007000a0024585886d058e236c145837711ee204c47c8e171aca23fa585c8f90012001c00285e111ee22e468e8e1711fe2c2c47d85ab1eda233c87280290046002430d8f2d0965439631d881b101e43a415388ed109e4392874c91711d60c24145887921b20ef478290bd0686238a585c8f711f2347470b88ff101e14e42eb8b0a9c2f23dc29c87fb005200240038059000a009c81186850de21b8c376874b0d6e23d44678017120e162c23486430ee238942f7891710f20bbc65288ea9a3b23e447b80050012001c2eb87fb00b2009c41e85890b5e16ac46b88f51c2e23fc81188671dea347446d4e17907a162470b50e78012001c00286b70dc61b9c47f801720aa2322872c53905161fda871c925053e239a870c53f1945437e1df90bca1bb1abc35a90db8dd6120a86cc87910ea09bc3b787fb00ae00a4004800700b2001401382a707ce0d64475807d10d61e643c58795119e241c3b386430d0a1bc435b88f508d2329286bc3d310f1435635e90d38c762b7e2348ade9a13342443a50d18e6a005a6b2cd651191433e0048007000a359c46450cd80ae01541508343076e3bd2865c44b08862bda864c7250e6a1a1c47f50c38012001c0028f05058e2d2c86188d6a18f05fc1f650c5800e00141d383970561430e78288ed11d60a2c0048007000a3bd41d388f1077e0c5486190bd0c0224c2861c8eb1e0a3bd41d388f111da0efc41d883d05161ff40048007000a21d443c826f07da01e40c190c1126216942c386a10909430618a90bca17f23e485ec81f162542ee0d3862102f221e285cc80106622eaa85bc77115bd42d63a7874d00c142ce0f6864505d2035c44850b180ba016c3b54ae3901a2b8a857c81b0ad1429e40d90a6a15b1bcc25d50ab88d239a256dc46b08da2b6a854c3ad075e01825a8c86b10d20eb41d78b50982721ac434868302ce304a853c469214b1b2c34b50a38a72163c81b50a18a6612e284fc429091542762998636a1370e2c15e4d139a2621aa84cccbd1525425e1b7824306e942560ba862ea12736441b982671d694246404838b063e073c846508f8da23c7a82ac81120a94236333908b8fe60af20bdc17b034d2bd61f1836c8393072457a444d8caa1132844c33705fd421e636857ea10b204c1c082be97e70cfc5f950838c2615063cc887c88c705f4078417189fa05c456a425985ce096417444418a82118c2b440b181620a4c15f40b987160c8440482bb057a02e405887f30522199c335873f0e82110457b4aff8c862bfa840c67b0cfa13e283fc00d001e00d283ec1a5025141ee2ce8a44a0f31df435750778a1e2faa83ac637082a20f2107c8f9041e23d2839c0870102125c4bb50718bd2178464188f7170e28c2837c5310c6d41b63aa8868a0d7107c31487d6a0d30a0420f506785021f4a832c6cd13a52fd62cd8bf4a0c702f40825061834a18c282fc321191d417612883b0a0b710c42848482a0b317ac43650578c6218dc2828534a06b164c81a5055839e3412107c0bd041d411e2d58f7a9ecb3d942f59046a0a7180c2ff8fb4a0a3022c0478c5b0c652e763af8b9ca09f3f140e78986a09b069419c841ca097410453f89071899410682090498c9e1d2c01380290d0d37766ee808b011e348431b4d59834a168c6ac50479eca3ea41d48e60a08b00c40168568a08717842fb8630a0832dd41d58c70964b18f459250018c9a400204bc591012d40fe2658534a07b0c9c18f8a3ea0770de46b150398b1a298a81bc0bd0ab12b862cf8ae0a06b11a434987f10ac9400e1549002a0670e0c39e885ea06307b45db502f8856139c22c502d9eba20b2815c469092140a632686fca04f16c46325025887a124a811c6830d0e1bc422b5021864a323a6fcc6e3107d300e2d88df886ff033c601437d864a0dfc1be888e9ef30de47bc501f88c210ea80ecf250ba5401e80385caa0371d0c34050198d0e)) (q (ReplayFast.packedGroup 6 0x1c002885b12420c2459683111252239c8628ef49bcb438c78290c51bca3bd2894c9310c1622e2871c009000e0014177801710b62484489887f21c622ec15082a711b623ac40c83112235449e1e991258bf621e2871c84906a2438c0048007000a216c49082ef002e21fc40087fd00aa217442f85d706f624a447b85d91172245c2fd88790b9e0f740a55123853e0024003800510b6248440a8817122e240c4988c3d1e0a185430988770f3601f2890c009000e001442d8921223f166c4965107800e0014004829f220e236a88dc009000e0014177801710b624843fd8029004e2b2c47f86850d6e446647b88051059445e2d18580a1c70024003800505de005c3fd90c98052009c8644b2d8012001c002885b12420c8c18b90e2961708bc38e42ef8012001c002885b12422c2c59691171032245c49282ef10ed445e5968b0b0612445c0048007000a216c490891710ea446447f9109223544760048007000a14e4496511b8012001c002885b124220c447b86010b1a23e288ccb0b165a245c43b82ef11d60ef41848009000e001414587fb0052009c34286e11192445658888ce81ff062c06780250046162407f812111c52cb648b8b0b0612445c0048007000a216c49087fb0052009c3c288cf102a2cb434388ff0d7620b488a88f116160024003800510b6248402b80551102244c43590fd058e0d641d84b2d801200140038785119e216c4908815222e1fec3dc87bb165a23fc35d88310012001c002885b124200a40118589097623dc2cb88f4a22f0024003800510b624843fd8029004e2004401891311fe1d5434351159616245c6f2878d0f1601f41ee90fca227201c3fb4de58012001c002887510ee061c1de82ef1e0a0f6c475833f00fa235c3098de511f1443636a910ca2231df47f44b0b8012001c0028b0b12593c161e983d91e09443e1ec8b9aa21b201c6eac1cf1ba9442e0048007000a216c49087fb0d6e2cb447f91098daa2392883c85b1242441619388e4a207201c60850f9830e43e287fc87921f306041b84b0b9616245c87e90f911c643fc880807d1caa0fa478251018c0a2c9a87fc0250046066c0c1811ea1fb21dc43c878d0f1643ee303807ca1f343e443a8b270f1a01f41f383eb1e0943e60048007000a17bc30086050c0e23e403e908d07d2249287ad0f310e92c2e585891691530c5c4544ca58bae2182585cb0b0c022c2c14f88eb0012001c002885b12421ff43fd887910ea1dbc3c2878d0f161dfc467807d120e060c32185810b0e118424284a3165a23fc35d8ca496172c2c0048007000a216c490829f11d620641458025004623e487a887910ea1e343c5807d07ba05e40c188f1023e0c5c58988d6a1eb23e4585829f11d6009401180051e26379447181250c42047a879c78d0f1601f26f2c009000e001442d892110320a2c06a831d05cd2c2e14f88eb054223b477a8009000e001442d8921077a0efc4948917074e21dc43c89130f0a1e343c5877f1002233c03e89070c2a184432188f9117214fc664485b90b6239c5858009000e00146f28929218716845e04de590b6239c14f8de51dea0a8402a805707f20edc86189169bcb2c2c2d08de4a1db1ab4867c6b10f1207f27eac81d176d379641c885b11ce0a7c47582a111da0d044788009000e0014464834311ae0b1c18488f71bca005c7ea890316ee1bac47f88f50b3211246b6891310da175c2f088b90a7639327eac85b11ce0d044788009000e0014464829f11d60a8447683bf06120a2c7044f29903a0b926f2c85b11ce0a7c58587fd001239243738f289adb09dc4418f4c9a2718fc320888a90b72c2c42d8b6e858b073c162485b9ada002400380051a2623fc46486ed002e2c2c37188cf10b6244c3fd802700b2408c3a589070ee2190c35b88f7017a238c2d48f6f219d35b60048007000a344c47f88c90dda005c6f288f11616157c6b686e3119e216c48987fb004e0164811874b120e1dc432186b711ee204c1458fbf124a0a9c7ea88ec9bcb002400380051a2623fc37680170dc6233c42d89130ff6009c02c90230e96241c3b8864311921adc6f290cf91d63efe0f6881d0d2937965858d8d8b422de26b6c009000e001418f83251b1a24a2689cb0b0abe35b46c690ed1a2535b64788d1316160c241908fbf1079344e6b688f511ee1adc00280070012216c48988c9039e1124409828b1abe1c946894d6d8d6e001400380091616169437886eb0de620f447f88c9119e005c0e78309161623dc409855f05160b0405e88e31b1a0cf447888eb04ee360a42dc8f71026002400380051bca1adc42d88fb0de21bac37988ff1192233c00b81cf1ff1216e58588f721ea23fc2248de50d6e157c0048007000a433c1c589291b1a02f42cc88c91ada073c42d8668a19f23dc87a88ff21e60a2c86750f5891a43d46f28b0b0dc620f487c8b0b0ffa00245bc8fa31e533ca42c0857f18fa01e42424f298ffa00240028f290c06121463e8582a10f1ff43009086a1f30acc3fe88e1122e2f7430082ef0b0215fc43a834701ca2cf287ac5a1161543ce8798309161643b44718ff511d60c344724ff5804a008c7fa50f39616002400380050b5243be87688d6a19b168441f4de596de2c2e1458009000e0014585891321de23dc40590cd11b6379446b90f521e623fa87bc8f50892) (q (ReplayFast.packedGroup 6 0x140048007161a24c42d188eb051a180443a887922ba09bc78989211e8a403408780e522c218d2806c5a311c2009401181210b0a066c59e4f4591d620645d888e3000a00240038b0d1262168c146885b11e20c2c0128023201a0492789c009000e00148b488c8961b2ec447188eb051a0024003800522b2232448b915d22d223ac1468bb111c6456400480050abe16bc48b8f45107223dc42d88f106160bbc0148025004617ec789854d02422c343ff861d0c463cb48ad8869096643c433886f8a2bb216c47888eb05de01540048007000a0ef41df887910ee22ec30286070bf645728b5c22f07ca0dd28b4c5af00b221d443c826f1dea240c5ac87991eda01f429a90e7833618d27a2c9170566216c02b80550012001c002891307763d148738849108a211c45d891b117217ec43a88790f2a1e5c1f3807c9e8b216c47888eb05de01540048007000a0ef41df88bb10f20dbc2fd8f44a1cf216c478838b22b22ec447185af11ee23ac146830b21ce220c48590f11071439e42d88f1071645640028bb111c6157c2d788eb061600940118401031604847898d8f0bae18c2586c2ef0012001c002883921ce2c3448d515991ee23ac40f8bb111c6216c478830b0012001c00289210b1a45642d68c5316a93fce0e58ff298a723d401480270d6e1b4c3638c52841308244725167831604828acc2b310b62ec4471855f0692456265cc30b077e32e28b2c5ef10e945660128023000a0494094817701f12ec60028009000e216c475915912422ec42eb916510320024003800517ea24b28b2c2b311e2015c02a8009000e001444288811216245c489886d076234ce8808e5500fa0f9c88b4bb18012001c00291591242201c47b80bd0b362ec400280070012216c47888eb22b2248440c88f722c6244c40382b300ae01542f089170bf6327c1d88d331262150c5ee835d0b9d458e4408bf4a2c3141c03e515f87162034647515d9e8a01f41348374a2b323ac146885b11e20c2c8a08813017a0afc8ac88f922ba45042c780bd1026216c478912f22b5457600280070012244c42d88f107162034475828d0616323c47b515b8012001c0028377071621b448951498de645226cfc8831b3d45662d080fb10b60acc8abc3471079216e42d8916a2ab02f41624e9583da3a528a9c5ab107145462848586a28716bc8a1514f8de6210a8a6c80d10bd452e0fe86b4a24300a401386b70d9244828a4c029004614cc2cf84baa28f1adc5aa5145852a42f28a1c34520f943de0048007000a16842d785ab11f243dc46b51418012001c002892ca0fb0094011907ca27f16bc83e44bf85b6101c16e4425884a12fa89ec8d7211a24b242dc85b227a21dc1ed83dd0c0a01f289ec85b10e92c4e58988f8a277103c3185139868a2d2a89bc6b70052009c36686c118a54486628890290b7216c88dc3dd222f181c43c50558da24152648c0bd210930c61ee887890b723ac890807b0f1a09a43cb879b1862002402c84d710b600240038005225224b2618c907223630c40048005000e233c40e805700b232443b4911711b63164838c8131259324688d8c310012001400388cf103a0fe462c8c91122621ac88b886911b6204c838513590fe44ce400882ca263201c62c511b85de00240038005108a2134489911b117544a60048007000a14ec29c9128a247207418d8c0ea24323ac02b800700fa144c3cc8795046a30c40048005000e233c43c83bd11ca3bd640e81ed1dea0b9288dc3d3072e0db288bc2ef004a009c885c3a705b943162cb88f69deb0bbc184830d1bcb3c744734c91903a190c1778025004e2114648890f18b22034473834105b5324640e88010fed30c60048007000a0a5461883d31175216e02a800510f2216c1e9814a98630bbc0048007000a0a5414688bb11ce2cb61c8836c90b714dc0048007000a175445c853b12590bbe02b8009000e0164002885b12420bbc00b8c31110a24a448b90c5165a3bd46488de50ece0f6c1ee879500f9438e42787f6a18b0024003800510b6248417780171862221449490e311c2410448390c5165b2cb447250c58012001c002885b12420bbc00b8c3111ee201448b88851252438c14588eb218a206443685e1117214ec4258c911bca0f6c1ee807d0f3231644674de59922438c61880070012001442d892105de005c4428929218a21b448b88790c0a181c30e807d04c6107a648c009000e001442d892105de005c6188917110a24a46f28876965b0024003800510b624841778017186223dc48b8885125230f430088f90b1a0024003800510b6248447b8805221632444758819165a20c2648c0070012001442d892105de005c61888851252442c14f91231922236a883c263050930c60028009000e446c4928c31220e23dc153829f21c60024003800510b6248402b8055004644842c688e3126235641d8886c986323dc0028009000e446c492885b12420094011913111c6441c2c4858d1262039c6189116a20f0024003800510b6248488d89252216441c41951318012001c002885b1242446c492829f11b6442c19491211065446e0048007000a216c4908819165a446a897c009000e00142eb85e117632ec445c512d900a33e288bc7fd222d44ae0048007000a18f431d891b0f1e240a782c35f04653bd687190c510d52cb617090e30012) (ReplayFast.packedGroup 6 0x43144878ed11076009c0148ed10d121c9402c9049120e00240028007218a243c7d288cf0ee203fc19d88c921e623c2768d0c5121e3e9402c9049120e00240028007119e1dc488c88db01fe1adc37888c911ea3b4419e833b11ae23c413b87b10e4a45044348813017a16648974ed1800e43144878fa51da23ecc00280ff05de0c0c0c1883d0b4216bc0794fb384d607fa7d2c029004e3e92768ced111e2016482489070052009c7d986890e4a00240028007119e1dc446490f384ee1b143d84fb38012001400388cf1da2431448786f11f66232285bc8f908d242da7d9c8f1000e0014004911911b60c7c47a86b701fe0bbc7d982ff060e0cf406788d7007623dc2cc90629f67001c00280092232236c18f827701fe0794879833d1f6543ce07f82ef0602033c41e858921e623e4234911d215d43ce00380050012446446d831f01fe3f447d9cfb311ad3b4607f90c5121e0bbc003800506760bfc180883d10761b8c0ff807704be10840888d338b4203ca02cc91701fe431448780570052009c02c890b1fee1bb462890bf07d20fac141807d21e63b4443a4059a25600240028007218a243c3d491370dc6233c35b88c9122634cc07f82ef0052009c02c86870c9e241c3b88d1712520cec17f887722bb09b40ff511981fe0bbc0128027066e0b6a02cd1370dc603fc177805700b2001433887690ffe446417f8307067a21e42bc8f14a2330024003805903fe01ec136826510fa4464391513780ae00a402c80270d121a143278768a25700140038009122634cc07f82ef00ae0154012802707b20f8c47883b711da0b744248ae311b544662e184d4a18b446448180270052314437288f50012001c00288c922424312894c339034a1062862cb0d218a20ca88fc1e5060d44660048007000a23245869121102a4462864c84910bd42fe07f82ef000e21dc43c90f30f1a061477ac1ff060d314e0048007000a314c47c8de58b1a24b2629c58901fe23dc2cd88e306723fd2589c0ff05de0094013833305b52c361778309064e379242dc19d0c5d1fbe1ec8916835b447c46b41a9835a06a415e40ff91ca00240028007162623fc3f7892101fe16248b8912110b620ca475c6e118a1216e0048007000a1fbc4908b0d11ce2c4c47f90c9121642fc42d88f111d6009c440891322521d544768fad052a3bd2589c8eb0012001c00287ef1242206407f858922e2200c58988e30b5a314c4184b1391d6001400380090fde24848958803103203fc2c49171162623d4369883096271fbc58688e710b623ac0028007001224844788881122644a44768295217e206407f91710b3e2c4a895c009000e00143f78921100623ac40c80ff0b1245c441750fb887e2bda864c009000e00143f7892110b623c444280ff0b1245c489b88329a670024003800521911fbe85f8009000e001407f8d330012001c0028b0d11ce0bbc012802705b60d0c46b917111d6207c06a82e710b623c40048007000a2c3447382ef004a009c46487ef002e09dc16e837722e223ac14a88bb2252244c44183fe8fdf245c177885b11e223ac02b8009000e00143f783bd077e22ec43b8e5510f243cc3bf823503020dd23f7c009000a001c07f87ef1a67168449848d18a7242aa3f7c009000a001c3f788cf11d6207458688e705de009401382db119207b48b8834311ae035417547ef91d645c407f858905de00940138b0d11ce0b6c41b87850fde23e40048005000e0d0c46b80d51a66207c4684d33877a2e6a3f7c5a101ff03fc3ec88eb1032243c0028009000e207c498881d1206245c47b8009000e0014300883916b23db45bb8dff0d6e005c47a88ff120e11243938f2081ff2c34473885b11e223ac0048007000a03fc14a88bb2252244c3f78883121634cc48b47ef922e00140038009161a239c47580ff052a22ec894891322e2216c02a87ef0bae23dc2ec88b90bf643ec60288790c620f9c0d3512985de00940139115873a0b723f7c0ff0fc21fbc58688e705de0094013886106ee0b7287dd1671241432639487352192246c32788fe81ff03fc85fd15d122d368630290fa81ff2c3447382ef004a009c8b88009000a001c16d80ff121e0d0c46b88eb2282368448b911510ea180485f5115a2e203fc4878009000e001448b8839119223ac894912b11fe2ddc88a512b91ea1adc0048007000a005c330912b0df238543c78727120d44a60048007000a3db477acef5119d410e2f085fb0c6221e40bc81a691c323840048007000a14dc29d8539225222e4498857f10ea21e48218bbf02ee2cf26d0c0ff121e45c40048005000e23244758b59222903fe8b880ff10b623c44428917121645a447b8f451b4220c27a2c009000e00142cd858d11c624c47a2860121e945c658688e705de0c2478e51678012001c002916722df20144965167905a368647286d5224223fa104c80b0bb2368207fc8eb05ca03fc8b3890e81ff23ac17382e5161a239c42d88f105de009401382dd06ee10041ff80ff041220ca8b6c53b0bb2155a8b4c80511ed459e58688e710b623c447582ef004a00240038005004e0b741bb88c907fe07b413b890316b2242a8b0c0cf22cd3366146830b19b1456e1178374a2b3212c3fb500d9132074a7a2c5a3004a008c0cd80e502412c3658689169e27099438e4bb184de0fd2586cbb111c6))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc89b8300841f002400380051262001c002800901fe0e2400b87f5121e16845e188db11ee009c47f883d1fa220e45bc830911ae1adc47888c9017a083c7b682c511e91fd648380248fdf03bc1804389922e2f74880807c870f009407f8009000e00142c4838711c60e2449087ef12623fd419c88f1110a242c48b8f4522811fbe0048007000a0e24348cde512410e261c388e30b123dbc07f43878b1203fc0048007000a03ec47b858f0b32166c49888fb121e0e248a4820f16f224a2107c3f9122e18045ee887522561e5403e41ad87b22f72012c0ff0012001c002820f004a239c1c38337066a06b44904387804a3c744734025841e16240128309070e238c83e90d8870f0e1c47c8009000e00142c7892c870f441448783090012001c002904921dd0096107858901fe00a401280230012001c0029141070e24842cb859b0b1a23ec471893101ce0484348890308f2161431184b28d23009c47f8009000e00141c3892111921b544088acc870f23941078589107a009c47f81cf2282204410780ff0012001c002833d0676235c47885990b1e02f447d89310712233c35f83871ff5083e01388ff01fe002400380050fde083c34888e3067a1fd28c1c6550f262c2a348c0ff041e1fbc01388ff0012001c002869111ce0cdc3fa517d8f1e21da348c0050012001c348892ca2f305f4079517782fa05328bac7bb0c65424636890908d23009c47f820f0fde03fc0048007000a1a44494833b0feb248446486d510651a463f780bd11ca1fd401388ff10221a442ac512f8dae0b123fac02711fe073c40887f505811a4601388ff07f2083c15980fb069e1a444818009000e001422488fb217f1bac8a943898dd600a401184790b4a12da1c3c02711fe0e1c5a682bb07120b021c3c38703a20aea85bc4850b0d1a460048007000a44bc45c892d004e23fc0048007000a232410780ff0d22073c8be41018202100a348c009000a001c8ba88d7004e23fc40790bf11f214fc40d88c90d7e45dc478863b0d161fbc46f88d900323fec5a7844311f642dc48785ab22fe145c299801704ee13fc7db82150f6a07a434880d10ad13ede06985f31f6d45d601388ff0012001c002820f22ea03fa897c02711fe00240038005041e03fc47b9175004e23fc0048007000a083c07f91790012001400388d7217e23e44649177041e009c47f834f1bda23ec2d5912e9bdb1afc2348deca25f45dc4788009000e0014464820f069e42fc47c802711fe1afc345912f002e09dc8bf85170f6a1dbc48b91818bf621d28bfc0550052008c00484b309163cb403c911ca25f00a4011912f215945ee29990aca17f42fc48b5175867a45d2271d11f0d290e261c484e2a17f42fc8bd80ff07c6182c43c517b81fe009c47f8009000e0014464820f22fa45dc478917f11d936b64088daca17f00240038005119242fc476917711e245ec8bfc02711fe20448bf517ba2f6239a8bfc0271b5a23fa8bed17911cd45ce1de8878a17f03fc85f83e3122d42fe00280550d1645cc0a68009000e45ec85f88daa2f700140048007041e009c47f80ff22f30cdc8ba50bf8012001c00288c9041e1fbc01388ff01fe0bbc0e79179067a235c47b80bd05760ddc1b744e3804e23fc46f801909c6110c85f889aa2f3009c47f8009000e00148ba5177804e23fc10780ff0012001c002833b22eb3394490517381fe0bbc003807701de3bd28b8c0ef060d3c4e78981fea2d316ac8a7516784be1082789c26d1e2544de07f8057000e001407982fd00ee05dc0ff84210dce0a12162c1cf058a1fcc5a750bf91b2006414982911115083e00380050012083c85f407d80fa03fa85fd0bf124144be01388ff0a2e14cc47a84492055448629587cca2131adc419420f804e23fc47b880f0012001c0028f1d11b620f42d785ab0b42083c46b50f581fe0bbc1f1887705fe21e41368da0a18b0f8c43b50bf8fde009c47f9109106542de0138ce511fd1fbe0048007000a1fbc496504981fe16a47fa47ef800e001400483091e3a236c3f790d89f4b11a485747ef8fde243c8a18309000e00140048f1d21de236a78ec2ef1e391fbe4728fa501fe00240038005065a1fbc4944fa581fe009c47f830905de002400380050602232436a8331167e238c40b80e712613b4629c856898a7172c586c5130e3523ae1c0885e91c3039c2d18bbe80b316345d54027805200240038005004e016447089211da2244c43f890b11d60024003800511c2248402c8ed11226220449488c9161a44846298801196e233a768c009000e0014470892100b2009c483890b0eaa3eb44838ed1121501f61f483eb00f9241e07f82ef0012001c00288851252245c61e83d91b42181c300887704da0bfc183833901e5238607f8009000e00147d288cf217e005c8629049120e190c87a833d067623243628917208e23d485b8009000a001c46b91410b32233c470912b0bde180465188f8a25703fc02a887510f209bc3d083eb0a0e44760d38634a1eb00240038005217e005c7d288cf218a41244838643107620f435b86f111ea42de2d090b6a18b00240038005217e005c7d280ff00b20bbc48988831252245c19d8b7916960f642d082ff060207fc03b80f2a17f3e94768c0ff122e42fc1f483eb1b4243d202cc029004e431448780591da2242c3aa8e4a9da3) (ReplayFast.packedGroup 6 0x26144b68ffd0a7e0a348984cf59966267467a87551a1337c44344cf599ea2634659899d1a5634644c48df1100621a43928ddd00fe2d3267ac08d011e1e143e987250c9a32cc4ce8d191a5637744c488030c7201fc3334cb3811e0234028805310a2268467a86550c9a1dac684899910fe32cc4ca4d0999ea1a2c3268ce913122684036806b00de37742d590510a3a16244be8979130a14e422485d91c9933d64c689a10c7243844cc8881102a25d46ee905119ea25842d6897d12f21b1c2348d0920a211a429c8ddd0b12463e2f78e24a0a32604300905099eb328440a808d011601b4035806f12fa33d44b683d908420ccc7fe89650d92355267acddd231e21e41de83d319e9463e4be85390b12463a8c8c6c7106143864c689a1011e022c036806b00de2c1c6ee851d0c6616842d58589130a17bc4c090e112f1463e2f78b0e963f029c58f518d8252049c04d80f8a31716344be51898972427c25d51878e9a114c38d8511087546161e6917f02ae2baa8bfc33305b145261bd89fca28f0e74150836ca2870c0c7d98300a283059463491378026031a895c2310e4143de16d82d702c643da88cc2a105ae44161cc839b00c143f6151865305b60b5c341868502c613d487bc25100c1228e32e8709049e228c58150f5855a0abc49250f187ca43be3cb887ca1b30d0c01e50b58c7a203c3fb50a99006221460c508b91061ec283fc593194541f63938c84a0a7194c343504d8a961524492504989ee059c030504382aa053281bcffb0bd62c14566839f10d53fee436886907422b327fac59716a93fb647a83af10d93f7675b866a888f202439f84469fa30a0420d4fcb97963ed47d48fc78c2a30c27dac79b07b621da7d4c96d001a002c00789249ecb194432989249e9f2ac47a5c88114853d165208a2b172e284a79dc3af05b60a7c79d88f500d601b44d08de922f93cee15282a3075a0e7432a8f3b0f1e1e4c4d0891d0466347426487209e770a9415186550e361c7459d84c911c601b468e4f338042007c3344f1d814e3c52783c961001a003c00588d685cb0a3418582e49e0b1ff417f8303030603ca779c0a101913ade3ee908a9d3f279c65189ea9cc31dc44f94e5b9c8e207c17282e703da03544db4e4794de391c50e4da1895231a26a8c2db193b028457b4b519a563272002c00516a1347600290a89a1b00148294cfd800a41fa5cec005173931c600290b498d700147d44c13800a304a1f8c00507e1313e0028fec989b00147ee4c49800a31225f1c0051f8d2f5e0028fb4977b00147e54b87800a3d2a039c00500e52dce0028f3a80e300140384035800a00d203ac00500e900de0028036968b00147994039800a00e259dc0051de52c4e0028f4e961300145de4765800a1d92582c0051cc12c0e0028be29603001475b4af7800a396a577c00518d52b360028bd692af00146264917800a31c2487c005170d242e0028c4e920f00145824903800a2cea47fc005168923e60028b0880c3001403048f7800a2c0247ac00515dd23c60028b028a3b023c0458d0c809f014c028804f1e0e23c4037806b00da261429f8589100e157c04780890b66258405e8cfd0a3a205c8a348f180de01ac03689850a7e17bc2c4881716e523b60b3815b06e1239e36190e491cb139c26a48e384863c1246fc1590295236612082328feb031c16e4389800a1fd41c483a700e621ac12582848feb0e9c4368005074e236421188b30fea3ea41c4886b173a13dc3b3824f05be069406348d9800a0e9c45987f50712005c1848341067e0ccc49088c911ae249440c86db10d62e7446688031aa224b23fac0051166016c7308bde87130e9c1c4875d10d50e261d3838910d913f60ae841e871300144598e60870f056c0a642ef8622306a162c6550f1e1ad2107c1df05b90736002875311662bbc00283af1d3d072632a86b481ff00147b2407d8896110c0e44055834e18ca013c5330dd212d2012c56909fa159a00ccb4d12ae0062011c1cd0033071c57b4009800a00dc01a828b051a0a3c4928e27117500160028916800f1bcc8a94005800a008c01290bf121d001600c80ff0046083c2af802705de01540048007000a009448785ab1ede2de4821917f0a9a149c3ff807d0cbe21dc43c87971b41008e0038005001224b401188f4804b0b140124023804a0024003800500462484162c9071216245c880807d21f9008e07f802311c6015e2d78f6e8047001c00280092232236c01388ff0892083c29c880f070e40da00cc0250012001c002891300ae23c4440890f003216ac47b838911e9006601388ff000e001400480251226015c4788881121e03fc162833711b623240e7833d11ae237c46c8019004623d436b80b887130024003800501fe0094489805711e2220448782c511920cdc46d833d11ae0c2401388ff005302f48974023804a001400380091226015c4788881121e220c4858029004645ea162c005000e002402b88f11e3a236c68e8007000a0024012891300ae23c4440890f1e3a236c48b90f511da0a3c1c588f71106242c01388ff101243c487b884280af245c07f83d9000a001c004820f070e009c47f8b1311b60b14490881700ae0c2446486d516a9015e07f83d9041e157c177805700aa001418090f507721074826817701e50b16107855f01fe0bbc19d914316f6)) (q (ReplayFast.packedGroup 6 0x163c027899d101601ac4cc8afd1b922eaa035c9a1192a14e44b0858f009e2674405808f011601b4035806f160e18cc28e85ef19d626144238b0f0ace25b4067897092d3154c653844912d2262419b8c838dc620ea4b8cd9d12ea363c5d1896912e20f8c5d24c2b87ea06dc1ba4c218a921ffa5e6c0bd05752c662a58b1896cf076416e4b158dba260601d832b1799246621e8c208e0f21241bd885e8acb1ff42a387f4858f134c2e5404f809e268203fc2330e45013e6f8804f10d901464428de0809f01444cc90511be21474047808b0c6637742c4897d009e16b44bc807f1a9e339c4ba407f923230aa027c99912fa20142c48961009e2d9c4b483a71a810146684808f011637c431985ef1bba16242d085ab0b5e26044be897912c214e44d0851d10da01fc6df837712f2014466589950aca1c1c4c486e3058e20ea383cccb132a25f43928677901e2c522b2c97d12f21c94036806b00de3ff44098565162a26222b2c97d00de01b40358ffd1026260402886e310760c242b28685087a428a2b2c97d00de01b40358ffd017a070c15d407f92c225e44be89810e4a0144036806b00de1f7403f89890e962644321898d0dc620ec1638ffd214610f462880511f2235246e98b28858f0b3c16386851686022621687fe80ff25f4224863d0c7626444c68d1922fa2654367805100da01ac33481c312ca357c4b48de9066e0a7c79d8c9d0ffd014e36c8de080a33774641898d0caa19dc4c4807f0b12014c66687071332200c2b28639011e02340448c9b1302205c656897900a2199c35b86cd096a265435387d480a301444ce8df10e4a21a2656c6d31c59326e2af8c95a0a22682641c97d0cee262438389990aca205435d8cc71bb9316e16d809b15ed2bc621a8484916710d4245486586ee0ffa33bc7071332370438389990c9a263440a864f1322159431c808f011219dc35b86731056162443286ef096626542308dfc8cef1c1c4cc864d131a205432789910aca18e4047808d011222cc415858910ca12ec25c867708c21a4c3b78771195922ce326898d0c9e01444ce87071332023c046806d00de1b044ca8d2b0eaa33d2028caf10ca6194445980511a42320c3fc805300de193c26b85d5013a36cc4b88991108a175c3838999100215943fd808f011a3224430885d195226541bb872512d20b7433a87d695e3014462d898d0e0e266457885651a79316e345864d19d12f6e0a4837295e3462c62d4051811e022c028862f00a21fe4036806b00de014c2c48af10c9e194426b85cb130a2f6c4be89610ca2194c4598707133219344c688151002159464a882f01160224184811f01be37cc4b64c958e0e266440080af22d92f6e38389991a7e2bc438389990c9a263440a8589100215944174af18b121c1c4cc856513122bc432a8c9a823304640664af190a22bc44c487071332200431c899100fe343a578c9890e0e2664047808d0112014c35b86cd0da61aec4ca8979131a32543e886a7199a12d2028c051134121964bc87071bee2662028cddd10ca214464a8051131a2f6c4bc8cf30e0e26644c486bb102a20042b28af099e7023c04486510dde19dc25a84bb0ae63cb2028c05100a61da4327876c992b014402986550c9a1daa5edc707133220042b288150d8e2bc46ee486599e621944ca8c950d6e1c1c4cc88010aca18045ed898099e725e44b28707133215943008ddd0b5a26042c490b912c121964be886519d701b4035806f0bb217ec4c248658e0e26644008565191226443278da50cb619744598707133220042b287fb0ff201b4035806f10ba2194423884906ee26144b881491c16174a663c589167d32be2c88ca2992b023c04687d68e0f37743838cf2990f1ca465747078e0e2624326898d1bba321c4be4b638bb22172383cb630e0e26543308ddd011e0224029897d199a32544bc85a50de633fa64acddd16c62634643c589160e023c04585a10c6626042f78d4296c7321c38389951bba18e432a86e7132201fc5b1897d101e199a643c6b70cc23774047808900a63334643898d0d7a25e42d28cfe990f1c1c4ca8d750d4e321c4b2470799d625f46638707133a1cd44c68c950aea25e267fcd29086a12d264ac5ab1bb91c1e663898d0f5219846ee8b0700a2014c43487670e0e268464a8874998f331c4c08ddd0caa25f44078cfe998f377431c897d101e331c4c686551bb1331e6ee897d101e16944bc8cc7160e18e433289430e4a34e26ecc99100fe340269cc8691339349e39a866498ff202463f4cf58f4e1f42666c42f08b932ce40786cf20f92d460a485d28ce309dc84545659bba15945a889990caa19c44c64c958bde16242d590511c4225f2338cb07011e022c64a4565996626745a88999160e21a4047808b00a2014c2b287670c9a19c44c68839192b25f42d085ab0b5e18cc4c0897912c217bc29c907e8acb32cc4ce8b5113322c1c43489a10aca1ee441c897d199626342b689811a7226244078d268acb37745a88999196626744d0856d1302332c4c6808d011e1f54379897908d21adc43a85ef1a7233344c4858919fe1f7c2b24b51934232cc4ce8cf5132a22144ba8d4f1bba41442c48817192a26244018b511061325667a899520a2205c442897519662674036806b00de19346ec864f131a21d443b89911a4217ec64a83d917be) (ReplayFast.packedGroup 6 0x485e35f863b1af320446bc52158ff61ac4788921384da07f25c8c5a1172148460e18214a41f0aac0088b5d066e026c700520da40e482e2a592098a922472903cab1108e2a1a0e6c04f0016003c0e65205838636da901c7210e3609a41195201809e0034005800f117547ee02791f723f60eb458251ff8e361c7c32e91fd84ce08ca8fdc04f23ee17ac63551f9809e17942f38d1d18d547de0278fed10d147d67a78aac989b013c62650a583da4292096c5090862135205ac04f099601842f1813b0b9d0266447888d016a04b404c51f381da0c1a8f8c2af055a236a8f7c01301e547b63cd887ca3d718c4319859f0a6946760be919ca3d305740d351e78dc21aba8f2c6e50d5d478e0a08372a3c30c744f04b2190322c828efc3eb07d23ff28eec1a50c69476e1ee83db1ff947661408422a3af013c3e787cd050214c4582890f10e147560758070a3a7060c05651d18e4a145c3e64897912e473e027803ca39b15d44f340dd81ba01c28e5c5350c5947263e791c7847e0a0a8e2c4611c49470e2d0857ea383112436b8664a37f07ec35748a3809e134c2658141029201844518072a37b0cec17f51bb81aa42ba8dcc5d91a1546de2348bd2a36b013c37985330b56453c3168345007a42b425c842918bd46ce23491b18d7a2f4a8d7ce4313e546b664489f2a357278c14a89e0a35313a426b51a79442073c4e34f039e0627128d2c30b063e27128d1c18307d946862ea85cb02b6052a8cfca270e6a28828cec0a30295466e0278879211221d28ccc6bd0d7229428cbc04f001633f28cac1cf1a91464e31d91929cc327d473089f0a3271a4c35f86b913b1462e2ba8a50a30f08ac1b651799096390a8b6c375036e07fa8afc63b19b944c60f28988a25b0fa4870512b8c26440e3ca8874a1c31e5c43b50b984de1e82851c30f2179423e027800d001e002c489508b896e12e4276845ca113060c59e508584da2f5a83ec0ef0b012f5e0278bd6a0a332044dd50358da219c2819c735197935964088d64960f20245835021864a45527fcc727211d3e9632d8fa498ff1c0463f4e1d861e3872708c6b91c213bfe1558efe8f3f013c0ab80608f3b1e7403d879e812f205c04b4d65863e35927f0c7352115321e4228c869dbf20246934b0790fe3b7a011c6cf160d007e00f802280fb007c03e4adb80622b6a7dbc28f210907a601781e89f4b13048c34ded8b1e37b27cdc28f19213d6640d90349e7b204c8514f3b864e440a79cc9011f35398e4038e6299af220c66b4e1d903e3872716c32122bd0bbe40382ee9b3f20246cf4e218b1e3eda708c8091ff1382e42490329bfb165485c4df7902640826fac5131e712c4e3fc8b129be720247084df18c7a32ca6eec58d22593766405916c80b3201402c4171806205c26e4c6591e79370632e912a95eb0a9c57a496184ca3f82471c50912c106f60de88e291b306c446c44638146118a6dfc4b70a0612ea6d2c04f001a002c00788ce9b3b1cd46cbc8830e0d36164418f789aeb013c006800b001e24a261bcc371abd35be05191789abf013c005800f001a2cea5e2c04f17892f5e0068bd6979b0e2c1908bcc872f0e5c4364d5b86660f6417f4d4f8022076457b4d4b901a0e2c6a4c30b1b0935060f682e49a7f10b422b4d3d855a1ffa69cc1ed0c86429a10dc03b0656086a69bc1af0d6134ae21b84d49a53201c7ac4d21854e0f8c17f4d19853e039c19a83029a13204c6b74cff853e2bdc62d8011228523ae42488ea99eb02f418782be99af0dec66b4cf3851e3162475c80d11d533b6400885c99d7206418d882c99d306e40fe4ce78362077a665c0e717a9331e05782de995b08c438e4b7f8a862dfa653c011019532861df8cec993b0f4c43b4c9b81aa3e9264ac011035e2bda616c0d518230a341744b07901237d24d0c32b007634ba4cec32f1bc1266636688031a0926563c28c2c93232de47d180f0912f42b484f84b88037225c00d498d83be0b5a4c4c63b0d2925f60f181c092f30a7c84449758a8633da4b8c1af03bd25b6196896492d31ce444d4965900630424b0c431090914762a387fe871b1d14434404f809e25f2047c801105502363d2871c809f013c4d0408b90160e342ee886080df202c2ed806d888a154a035c31705d5013e035804f133a377482885af0b5a26644bc881700da265443f8dc480db022c828806b1bba16b44bc8589009e2674405806d00de26343708d4b131101be036806b1bba16b44bc85af133241442c4804f133a023c046806f0fa61c942ba851d1312190c3a189908117013c4ce808f0116175c67586328a3b11a435b88170a72202c4b28ca30d2e32dc2f781ed065a21ec4b683d912e901be0358ddd0b5a25e4828846900da1adc2d78999102e1dbc6cb869280db41440358ddd0b5e266440b85ad12f2023c04687d50ede1e146cb898d08d21b1c349406b809e26740468c950abe01ac6ee806d133216cc43f8995134201bc4c686e90f0a39da037c96100d6013c4ce806d133226844408975194232542c7880b1ab632da036c06b1bba32544b0804f133a023c0458b070b5618cc4bc89a10bde14e42c78d370a72163c6ce8975110626546658dbe80d732544b0804f133a202c047808b1bba268403588171036207c4cc898d12da2c1c2d5863312f233ac29c858f12d101ae4d08961192a))) (q (q (ReplayFast.packedGroup 6 0xa7c95c830725d24bae0fd854117ad487e90f8a72a5d3205440b8bdd14dd4b7e0fd8be30b0d4b4636d89d4a5734ae4076860125a24b7c43a52e3a3d24b6c31952df8f1a1e2c67e52d19d66205496892b925be167c5ee8a4d152e26dc1ec8a39133b221436c899ca5bf4b4495c86011d6603b414f882125be4b8c23a85270afe151403a8bdd05ea353c37b92e7a39e12e2972c5d919114b8e95c919707d22f72970d08510f54b7e40a92d12572293440a8a9713aa1b647598815136e16745ee83d91472221466f52d1a57203b495d92d125a61ad4240857d232e4b761f4887aa5b34b6496dc165018d4b6606392d580ba057496a52d7876e01740af816725ab14d431752d38cb2195c01a52d1a5764ae407682fd03f633f4309887aa59f3804966caf7018e4b2e02d81dea5931abc0fd8c36a5734ae496583e925914b2e40b881514de4aec43b52c98c0a465a963c24705094b161bd8eaaa573205c40a8a6f25634aec43a52af87d247b2955c50309053ace14f8335255e4aac95892b901c64aec95f8cfd1d6601d40fc86590d6a143c43a52c38b2e20ca960c1d905b53ace95c80e325560a7c19a92af25624afc67e847d1d654afe0fd92bd87d20bfa759d2b1255e4ae40718eb325771e643cd91969d674ac432b92b901c64aac95786b505fa07ec7598cfca5734abc9588335053e0c0c18083eb178a4ade3cc92b58c0a21d2959c1db21ee1a1a7a9cf530a8a161a958d2af066a0a7c40a881714de3e3407383e907d6369440a881714de184c2d185850a2221d27cac5a31f294aae19a829f0022037c8a18335053e037c1818301255e0fac5e283e901820044955879925621fe4700926f0082049408f862110e94ac619a829f01be0c0c18083eb178a1e640608011015a21d41f5860f1c0e053c02d815903be0b7a957d2ab066a0a7c40a881714f22a747c68d1901ce07ec0fc92ad006e151c0608fcd015a01040bf811f177a0fcc0cf814ea55b205454e881714f2039c23f92aca5570cd414f8815102e4aac53c8a9d1f1a346407381fb03f20f845f192af123a4ab62a292aca55f346419a829f1f1a0f840fd8be301ce151c956c5a30b054aae19a829f07c634841808f8d01c629bc0fd8bd70f3218141f1887c816b17f405a52a9854a0a8c48e52a784be0a12952c4f7254a107c0b08061048a0dc41b68175055e17840a652a589ee092c030815b11da0dbc12e82ad050a1d1411a4b6b8dbe2daa951ce5510ee1e2c8cb52a1818a0b6294fc5ad053e34640738f8d1afa30945e2529d874a0e8c030529b8b9e172c0a084cb00c14a663fc87231692258294bc5490a96233a94acc0d180a16c437c5293867a473a948c8151032282a947d28f13560c5c4d3528f865e0c744ff417b8c6e05ec316528d909a212c50f528b848608da944c86d10d21d6c68e4f738d5e3dcc3585287a4fe1e343c5911b00194a165678a6ea507473c2595281845a003293fc87510ee061c30283db001949f63fe81d5075a0b7293dc81518b149e635a86af0dca120a93bc79b10ed49d60fc86fca4e70dcc0bf814ca4e30e541c98060a4df1b9461b526d90de49ae1d0839f00c149a63fc8b410e3a23c412884eb0ed9499e3fc879910fa143c35a45418c0a1502932c38b1d55498e1e682fea4c3273c1968a32a4bf08941b6525d861220b292dc809101a27ba92cc30905b63d6a92bc7810f06002a92ad2550cb6197446452558e361c8413487810ad5494e299859f0b0612e407091cea4a31fe45705049a092274c3648a88a0931aec36a89d4809f013c82450d9809e436287bc04f21ed446602791189fdb013c7f65037809e40da7fdc04f1ff543f602790fc81ff013c07f4005809e001268ec04f1a3934360278d0c99fb013c67e4b9d809e2e72825c04f209531c60278c7098d7013c6355041809e4102843c04f210d304e0278c1287e3013c1f84c4f809e313a624c04f18912f8e0278be2977b013c5de4b87809e2e1a5b9c04f16e50036027800c8017013c005400f809e003a7a9c04f1ea51d9602787649ccf013c7334b05809e2c12581c04f16052c060278b009297013c4a54aef809e2bba566c04f159930d60278c3492af013c4ab4917809e245a636c04f18d9243e027890e9217013c4854907809e241a481c04f120523fe02788fe967b013c59e4061809e018247bc04f11ed23d602788f491e3013c478438786e60db40bf838697c320545f0524f8dd21e1c23b86b2a49b013c5eb800b001e003401c86b2a4971e144ca86ad08ee2f12924c63b0d761992923c7450e3d49162c88dd0a48722144038323159d343e31e8d0ea48305640a6523f8ca2194c490523d809e3474435923b849e0b7206dc04f001e036a71fc04f0c1e184471f523990ee42141834dcf8b2e373a91bc57d1e61306e18b8c1aa46b18c431a84ef0a69306e4418801183548ce40e8d8aa46318045ee887504de0fb48d181790b0a128431a522f809e18045ee887507ce2cf4916c57f0b0a48ae2a380f0a20b013c8825229849a059c1db522784a2093c16f5225818a0cfc786403d809e1bac25a84b10b6200f2911c04f11ea1c72910c57f0b0e169c078456b809e003c2b55089809e0c0c35890890d5d487e3948706a43b14342a185d516fe172c0ad919c95cf2054573521b90fe220451e5219813603c275dc1871d75) (ReplayFast.packedGroup 6 0x205454e881714f220840a787fb05560aa41538fcf145a11fc2c3858317321ad43589313060a3acc1a7811d0d513ace28988210672270430186210b3e003c534878904c63e6c37f841f156234061d5891697330aa498b414f902a2a7440b8a7900a220840a78d011d660d3c18181fb03f234345cc891c9d67205454e881714f23acc0fc86591cb20f5c1ea800d090240942c34eb3829e205454e881714f2247423f85871d664c627f5c4e909b13ace40b8a7907ae0f542ff800e9a03205454e881714f23f3402086a906720c0c956930c8d53290c7a788851556168c2c08583024217fc301847f0342188c48e8acd1cb200347f7857384c21f4a0a7c815153a205c53c8011015a15cc7e680410b4623842c085830242060497a81a103f6053c1ef91f28ae7004440a8a9d102e29e402885730d5247cc0bf83d5133b002c97a85ff25fd1aa6028881714f2205454e89c10026209c4fd87e9133a161c23c86a50d52295c53480bd1a1244bc0e18b43152526760fd80111a1915ce410834f06020c0c0bf81fb1a1a4b7a028c815102e0a7c7599117138229e454e899d1a024c2402884810ae615f423f8479168a295c4ef859d0dbe4bcc0c39315178a4bd4521830307be17dc95c88851e9e2aac98d80ad029e29a40ad81591fd621c43aa8a92a637205454e881714f211e452b86df0b3a0b4c0618a69159a3fac7d68a92a5730cc495c52f38afa4c6a028d117102e29e4680899d102a2a7414f92f300a2247498b91f280a3445c40a8a9d102e29e4979899d1d66270432b931d030a4c7c52b80510bfe465a028ca9d13be1b7c198829f03f60bfc35a83332606290c0288aaaa63f267498e8185102a445c54e8657102e29e497989df053e17fc00781fb05fe1ad435883330ede4c0c98286e514862aac5528a93110a1c9c739531d902a445c54e881714f23404979899d26370a7c98cc307262f07ec68652f3a22e205c53c899d030e4bcc2ff8bc4a5e7445c4ce8d012626205454e881714f23acc4e0829f0d6a1acc3fc86570c9a1adc48e80ed0b060c0c184833325e62aac37493171bc2295a98bcf4f0c324a22989c1870a2609bc93ec00b001e2472812cfef0d69340640a9117153a19640fc899d102e29e414f882113be2e146808a57204a12042be8307030e003413381c10386076454987e5169e29a2812c65903f20a7c66286b50a263fbc72c8185232e4c0c79f81d90dfd340688b881714f2205454e8b850cb207e44ce829f0fca1f6423c8cc50d6a1b94374851315262aac7f78e59030a465c9828f3f154a070c6804fef8a26061c137800c970b1adc36f8cc508f2295a4ceceb3222e27045c2881714f2205454e899d09024c54521832f08f2295c2ce9025182e277a0c7c18f1fdd26768128b85102a445c54e881714f23acc4e092ff24fa290c197899d123a195c2a285870afe0bf42c4930fa2121ac24ceceb3222e270493e8a43065e409440a8a9d102e29e466286b7133a30742c252f390421ea498c499d902a445c54e865903f21ad43b78cc51d66270493e8a43204a2e1440b8a7903064c2c9828aab154a267454987271ce6277a4cec6e5133a295a93ed117053e205c53c8815153a2e1419983d7261e2aac93e86db1d662704198902525e629a297fc0ed0a8e161a93ed11713bd409688b89df222e205c53c8815153a2e14989882510463acc4e0927d0c9a4bfc230848108f2295c01d93151486221455586e10eaa409434052ff8c9a4c4c14f92ff0b0e33dc0c180ed05ea0bf484486b504de465c1f9850d074e0b5c6a7867d0876247297fc29f0a8e151448e8cc51a9e1b841999300a4fb445c40b8a79102a2a745c293131d660a7c410931726361fe42a38545123a07e466286b524fa2f7c4348a430f724bfa93ec821053e29e4989931b0a8e151448e85eb160a031c93e531b8b0e15fc0c180ed05ea0bf498592d321124c662cf86fea62f445c549882510463acc4e08feb14d14c561eb93149fd7205454e881714f211e452b803b08c23faa98acbc5053e0ccc1ea919706054c4e14f8ab11e9e21fc19983d707aa2aac98784812623003497a530fa616161c18185470a8a4c360fc891ca61703b417e9303260f4b4c35a4b85902a445c54e881714f23acc4e0829f260e4c2c07692d30ffe03b496980ef13be0cc414f854514d224742cd81f9198a0bfc35a86b706664c0c5218b8515554c2e72c85872613151c2a2891ca60f0a7c23f9307060e3964354851d12394c1e14f80ed0af64b4c3ff53058f261e448cb53038f0e1e248cb530194864bfe4428aaaa5fb1f543e6824b05054bee36d92f38b3620ca7a9c61501de0fac03b8e590d563d4c2c3854700e14ae636f8de0a22f4ae41f59116a5d31e1443d52e3a54e091c16b52b9902a205c97483e9257229bc95b92f0a5734ba41f483e325722f54759860125c63b6c97a8f530b0a161c2cf854711ae4bcc49452f78e5219c2979d2f50b0a162419792f2a5eb11fc240800b00714bce7a985870ff2151c59d8785186a2e1400b4edb83f2196400687991db54b8e30088151472288c6d28a5f25ea2dfc2c392f314fa151c97b8a9b10ea141c971927d160a18cc43692f982be069a97bc88106f6082297acb3d19c14bce7a985870a8e233a978c00f0016003449852efa49a357c34e87f90b0d4bb64408a9aa5d3)) (q (ReplayFast.packedGroup 6 0x283c50086d913fe22142cb8c32a22f01447378819142a180440a8a0f13fe22142a385870afe03842cf8053934e4a3c0298a00a21319543c78bc6986730cc4e24833a51e20ca09ac60110f504be0978134a07720640288a1525221e6c6708e6ea04b09ac0fe48178c2a205a7dbc6590cae249240bc61317ad205640c8051252239bc6718a14820719349374051902a205c0288fb702053f3e1f48876902b205c028881502061e643cd92f107d63f3c43c4fd381c60d3a7e7c103102e014440a879b0f32181c9784fb790ee21d41f483eb0c0a4bc2028c815020601445cc4f9390f620941838f5325bd1fa630a86131f2607ec3f487fb0552267435a47e983f60c1c3f4857d1b913e4e155800b03f647ca7c3cdad11992e6630088750f0a2e62759c037060d2e665cc8bcb187a21e46398f5d077a0f8c1f483eb23be480476d800b1aea232481d801697332f2c61e887910ea31cc1f483eb0f0a3b6c0058b989bc330f451c4d59855201c240acd59102a205c53781031d662f7461e83e9147237844428a969d6720546ac805113e22754193881714de040c5ee8c3d077a0f8c1f48a391446378481d8a969cf7039c2d1858517ba21d41f58b3c9bc321e459383eb1b49356640a881714de18040814d0d86720c1266fc78d10ed31ce1f483eb001d315e7cd89b6973335d44428016970b02f450b8fb71481267623f8038904b03bc95d47e9823a0c1c8f992bb25a6209401a412b8b36165c4d6411d87d645c2081c9df00a227ec40b8a79102a2a74081930903f21ff408e830702563e1c521857718ae28b41bc847906060c2453487f90fd22e146b38a93133a22147a78aab0eaa1b846098e5f10d5267653492c314ad04ae40a8a9d102e29e4081930903f21ff408e83070ff21ad460e85850256168c4e04445888a43ea095c82101f6205c53c811d102a2a74081930903f21ff418387f90d6a30740958a5700a227ec53480bd04de0c0c18489df069e44bc75983cd081e2a4c0068a2d0a0e3e6c3198ab10bd6245a095c81714f2047440a8a9d02064c240fc87fd060e1fe435a8c1d0b3e161208ec815153a205c53c8103261207e453487f900a227ec073857b13821ac408e8a570dca2e644ef411d902a2a7440b8a7901de040c98481f90af63f4c55587f90d621adc53480e71382166c35a85710af2047454989df19be221443f8a43156231cc48b4103902a2a7440b8a79133a04ac077810303f62f8c73d8bd6820704ac40a8a9d102e29e407389c10206295c23c8d5907f7166c53441038256205454e881714f2039c4e0805113f60fec5218103104216746868d5908fe3f3c1a782fe9ab3205c53c8815153a01444fd810307f6290c09580ed25a60c8c9874d0d81da4b4c19182fb05ea4424844412b902e29e44ce8581102a2a742c1847f1f9e34341838187090201444fd83fb14860c8c6ac812b1239356632c800d07be099c5168f93038104ae1de87e90fb21f8c00583df145a0de415f812b06a5343640a8a9d102e29e44ce858103f607e46864c578902399c1ef83e125dd267602889fb07f6290c08189df0b120c8c4ce88170b3e29e260ecfef2625267660b8a568d53421435843fb8206205454e881714f21aa46f083fb03f607e460e899d18462f5c0778d0d0b0d267640a8a9d13be040c3548de1102e29e435b86e914ae26742c4859d0b06039c4e0499d80a226744fd4c1d80a227ec40a8a9d07f6277c19381f902061aa46f0881714f2195c326891d1e8603b460e43fb82061aa46f0805113f6205454e881714f20fec3fd82a90d621ad435b87870f12277c93e832701de307660e858287f7378440a8a9d102e29e47598fd307f649f41ea87891ab24c1c18343fb902a2a746f0881714f20fec19c89c106121e1c9278c570d653f4e32c86b50f0e1e240064eb381de0f5c1834de180a227ec40a8a9d102e29e423f84791f9e295c4ef83270dbe3acc1fd83391bc13e1e24083d707aa4c42759c815153a205c53c847914ae1b7c02889fb064e11fc7e781fb17c635f46f0cde11381315e52b86b71bc126761938832904b11fc35a46a99556040c40a8a9d102e29e40288a6913f620944e089df06524bea081c815153a205c53c805102061aa455588851486315c0088825019a016c0ae81631ab20a1420f83d71339356615581fb07aa47ca62bc0c90196039c7e685a3034a01740b28581104f18dc2ff85348d53040c4138815153a205c53c80510d523d3c62b88250191315e057801100262094066805b18ae11e4374925298af295c53489fb13be07748978a930c9a1b845a14b65879a0dba412cfcd104701046ac46a994d2040c05788250fce1f6462b8103015e209c02889fb0fd21f644ef8f870fd21f643aa8fd287f70c0c17f80ef07aa4c2c240919685ef14d431b41038206277a08ec0ef260a37c45524103904e2094411805113f6205454e881714f2047406780e701da4b4c4e08b6503ca0bf417b81f902062a4c53480bd0d520fea67dc87f15551aa63f387d919f50fee02889fb102a2a747c886e50d52295a081c1cf042a09cc53480bd0206062c1fd842114852d9640b8a79023a039c4e080ed102a2a7496980cf00a227ec5348b65173332045494b6580a227ec40a8a9d102e29e43548a5708f22d92354c0bd104e20940a7c03b02090476413805113f6) (q (ReplayFast.packedGroup 6 0x28529c7c8110cd54c4e2fb8482a03b3c249c78a9092fb4c4c00a901d12fa194c33e9395273200340a381870ba238c4265823108ae1c7437286ef0f494e66156826b272f08ac0e0539587ca0f9c006497da03a0ab49898015087a1adc22e83b508b6017c2768dc1095218b40c3800d178a08ac1f2897d27274cbc791538f95461c9c554497d97ce4e3c4be5391a51e20b29c7c7f910de0d742e95385a3ea4e0e5578051262e2a4a791cf2315614dfe99f8ab0a62f277c4b68a42a03b005400893170ff219cc22e83b500ba40742e55317a6264e0c25384a9270a19f49bf8e31270e4c5c006538784de099c38e537fa6fe4e1c0c3800d178a099c0e087fd0ba6055431b538b93be2abc4fd832727154e36400880b14c94e2e4ef8a9d17c22aba9c3c5d1027600345e2826703821ff42e55385a6264e0c24e8015087a11741da938100ba4dfc006826f0e364e146e49386a633277c5588a93153a2a945218aab04ee4c629c3c86903861adc9c353899e2e2ac29c3ce37265e4e1a7a7cf4f14d14e1e3358a92a70b00440a585fb0ba14cbe9978a91101e299a9c1c01508b6115c329867d00ba139c9bfd37f2703061c0bf85d0a6ff00440068bc50296099c2e987fd03814df61f583e900194dee0ab814a846f016c11b5379a63e27d29bbc05110554dd615487fe980f4cec53c8a9d180e295a5f8c28f17e14c7e4f889eb13e6239c4f35313802a4c4c26185010a164c7c22b4bab975629845318a5f139a299c9b98a3097574d5c5d59371167e16344e78a7714de29c451993738ee24bda9b8ca9913b628fc5508aad26df09dc3b887b18e521ec25d5caa71552276451e8a73100216341968baaa6db0494093815d01954d5e028935714e94dae531853914e54da6530864314bd4d9e5568aa914ce27745098a9b100a448a9afc5430afd4c4e98985f926bd4d9694e936386660b5a9b0ca1d0a72286a9afc079002a00449aed3590ba1173600a80110a8617340a5805d08ae4d6e254849d0afd4d660a5805d02aa115c25484a70c5d4d5e028881b15314d5630785d0a6a72a945588c7f15254d3e3358c7f13e6073c4eb534d9562496c791533ba67629e299cc82b266f20044018a90a64b10343e94d0f9012343a8faccf123e94c4e9898015264a4cae37986ed08b54c962fc9313266e4c9400a86ef08ae139c276805d0dc219f432982ad00f6004499593390ba20da41ae81c1269a080c1e6862d0b124d3a9a8ca99167e297a9a7caaf156229e44008f4b1eba2eaa992c6ef0c1e1e2c99c9324a69b01ec03c82d705ba031c5f9833507e94d1e52a934715514d2e5488a9b13ba485c4fc534993be2a4c54e903313f54d1e53b8aa311ce2a6a9a2cd4315394d0e54b846914a14d0610181c09c6f38dc545864315114cfe4228aa4a62717e499b932126254cf6253862ca677206c54e5313a67219f43299313055a005422b932509ce37042e8879d06d21a8c0e053398ca60ab47404f3b80a23cea99bc5f9002a116c22e84a909da18b299ac5f90b954cce32c8d3ca6632aa45568aa311a62a42991ca5d14c2298c4698a64a63729b453988d314e14c4e156807b002a0f8c30793232626194c378867d0dc6080c0e0845706d2139c2e85313802a183c22e83b508b613b498d84a926254cbe404880b14b94cb6996881f103a29ba996ca051036282a995d32b098649b2995c5d106ba21ba991d3230cfa194c30783e3055a01ec5e4820303820da42e893298a1a21d2993c4691b154c9633e8653055a005422b84e709da174428a8369090e1a940e053238c1e2f2437a9321894e4c7e254862ca63b0144508881f14e94c6e22e845b09da127428a53198ee23f8298bc5fd02f218ba989cfef0c594c46252930f89da115a986c30906220c0c7d44b7380c2132c5b9530b85421c743a38b0123c744148f15309830605f41ba530782fa028c07c52fb9536176453e43b980ba017c1dc52f3808204a2977c0510d76262282cc2af06e93d3e2c685f714f10f2e184880500a220b44188f4f0b360cfc4e042c78a920b1a1e4c3c907962b5248bd059122d4646028832923214b0e3fc864d0b0616042878af0a57307ac3bd8694a0df06942d1833f20de108c13f8281255a18c431a856f0a620104030816502514ab630185ff24f941be19f85a3034a4a741d1853120de18d402786030bfe49f413f8421183a1f4a93ec00d24f94a4627684f30c6d36de39a8db6a4df0f542105115854244528f9c80f0cc940ee4018cb69033221443f8a4300a7255c558405180a220640294e6f8fa609748e34cfd86ee4a744308cf19e962aba61dcd0b0aa614ec535483380c24a74950456f8a6630ea029d03b1cde28542b78053140520563c7887c8adf184c30a8fa880a7205473792912076014c23c84811f5233f40bc88330ade48d2419d03b1cde4a4402984811f52285467e83dd102a283c4ff888519e211e450085970db216042d18832a22f1ffc15182a500713f2e3948b6299fb28545ee8e6e99e340ec737929100a612047d491f3142930ce3fd82da80a74a447378a151f9620545078e6f13fe2214619859f0b46014a619d291222e2854737903b0b0a30cc9378a0919e2039467e92bb256933c640a8a0f13fe22144d3928f0b3633c2937d291142a39bc8009253a57647ce0c18bdca2e317646434c33902a) (ReplayFast.packedGroup 6 0x4f947d4800f1b4a15ac48d8017289320749f6531392fa4f4433e80a9284650b433986b7262651249a293df1239512658c9209284b2c64a0f85caa6270f4c989542380f6099c13093c31c622d442e9807306ba05042299448a68b002c2858b518a962d42992c92d126223eca3488cea62717ec1f183e5285a2c64a11941f263a4f946ba800f211e036c97893eb125902a643480a89767295c4ef89fb14f20c9c2c88bb2a027295c4fd8a9d23222702054d42520264f44339897d264a4c4c37686e30de24f24054934528ca17dca3353458bde2f042c485f7268a50c2054d42d07ee4f0c0545467945a2a9453489fb153a29e450a828f27895196a328a67102627e2a32c80d101627a2a2ed45d13d5518e7218a22a8bb278c4f089f313d24f1c4f854598b0e15fc2d48462a7834f4ca1c53af945a2ac44fd943711d54c4ea129325285a0fdc130826f27a225f421e945d26264e6c9d78cfb27a61adca1c53af8d6e1bbc37085f70fa6145ca299458a62725f49e89013284a4c94a2e942d07ee01ec71893c304d609bc33e9313275e1bf425484a708aa4a749e09462a75f5094a16932507ee01ec718897d2786404c9e8867d0d6e1bbc9d794630bee5194a3354698a7232baa33caa114a62a644ed8a111a7229d2a32c3cb14d1518e16f937b0ba54c4e33986e50d6a10a4989545da85a0fdc9e186730151516652b8a9d205629e2a1ccf9d155d4c9680983d5284a50b49e8897d264a1bc4a2693f50dc607fc19d86f10ce61744a1c8b790b5e500c18187fd015150e62a194390b42502a992d01307aa5094a16897d0d6e51642fb93d328ba4e6c9928cfb155e20aca30c5f9001e002c6f2cde525e1517e3d18d5ea64b4f44809942528b225f42fb85ef07aa1bbc37081ff264a14dc2a4854b252e24c44908caf11f54c96a2683d5285a4c9415585d3029601749ef8456a64b0f542fc800f261e4c92a2ec5f92629516e028808ea8b350944be920b27a219cc4be80a8a8af29142c88a58a8ab16442c68a44a8a751145344cfb99f62ac2a28c4a9289f12749af544d89ce10ac22b540b8b02502c9af5439a32e2fac2c35425a7a225f4a16867328725092723ca051c8e273aa25d29d05b950e62a4854b283e17ec9ae54258bf602a2809d42d27a219cc4be942507de0fcc03d93c31c6250e443785d302b2404c0a5544984a60182a20d3e7146150e6a1c85ef284a4f44a2086e30de217dc9df54479556220c521544594ae162c53c534594ae4d1453c544380a220b2a20d42523ea50e435b93d3155e50f4a1fc8051002299aa1ecf4f105544ce1848ab127a644cc557543b853e316c1815439a85a50941f9807b1c6225f49e185caa86f2a943948aaaa84b17eca125435a6c228744fe8a19144650ce85589a8a863298452c8a4514be239c531542f946628bc51c88e7147950b603c8e31270150ae533805914ed50a629a8632a84b25f4a1294290a92152c9e1807107d950a62e785cb02fe38c4a13c07b07d950969e8867d0ce625f41f580a90ffa15242a58037006600d4a0f83030ba24dec0a5805d02b2055422b902305ba12a4090834ea847150c054c7ff0b9e172c054941ea84307b4853541f9c6210ac03a541d933a160aa0dc29f05b5503e92d940ea34f469c4f15419942627e453b8e1d137d505e50a831113f550565498a7914ae46dc54e541386663802a08c3251dd5503e548881113f150360288bb4a81703b423d8038a8131274a02540791d627d2a02c4290905500e05180f2a80327d444189e4a7ff424450b53fd944228a45658a26a7f70ecc12953d190d24f429fcc00b002d4fbe2a5891ca7bb00d48a153d192fa4f749e893eea7ef0d9c3ff53efa7de0ed49c093f2a7e34fc449053f3a7e64fd62fc927ca7e70ed458c92090b954fc648d88cd11a6005a9f7d32f076a4e0421e86b727ca003c005908f123623343978f20a7db07b457f53eb910238ba9f4c82d155d2b165628a11061628fa562cab915894f9e7178597148d4f764be93d110d24f729f0c29f18714f761da9381274e1adc9f083f707e64f7477b93e326694f769d883b50ba61ff42a4854b08b600d401b93dca7c30ed49f2843d1dee4f829f2c60f0b964f8e2a4854b00e94f869aa85d30ba2003c0058bc5211e1fe4439891b119a1ad463f4ef7801e002c77b845ca64b465c3d3932506054f7e2fc800e80472a4c5348aa514ae2ac4555863d00454f7618184a927814f6e46f886ea7a321a49e853d9901e201454753d7945a213455253d595262a9455588d3155d4f4e0288aaea7a325f49e84cfb99f62aba741caaf1d0627ea9bdc09d26f54f461da93c30b9617ec21e93cf8d6e4e4a9e5d36b2796220c51853cda17a26d29e5d36b0a72220c51953c99e6a28ac4268aa2a78f0a549e2c5391c854f0e2a4854b00e54f062078636a77f29a452b8a9d127a29e29decf0910bd4eee5338e2f14ed4ee6527859714c14ede55793b580a240b29d9c45b08be004c77b53b1894e13b422f53af84c209bc94e93ad89da1f4a9d5ce2f14c14ea602e805f076d4e9e24e842908b54e9651b838b13dd4e8e54989fb13be2a747938cbca743285440e8a9ca73f0754129539d942e19c44e3536f93fe28349b789c49d2b2a5c4ec8a0f13763a54539539ba736200440689f6a7372ab440389f89d0701445498aab1d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a427985d7087a1adca27897d0bc617840308c691b42129c37286ef26ae0ac42a585bd0e42089ca1142b180c24e1c5cf869128e64e1c15854ada5e238747834691a70e0faca568edd0ffe5204155869125e12e7e6fd946707da477494e932905ae0b7c15280c685633b743ff82b11c062e7c005497d8a9225f2a56c3eb0ffe520415482ab25e2036c5d5892ca94f0c6c5f054678ffe3c6c1528070a89f0fdc0548543081625f600984d312f9102e6348da1289d0fde60e867d015213cc2058187294e52b49eb83f70dc617dc2fc85e30bc21864007806104ce098412994af28ca0ecc1ea9466a95f2f0c94e83ee9c0f277c4fd8df713810fde60e94a708a2102c05483f70dfa061c2fc861b0ae6003a1fbd4ad183a529c22884290152102c33e867309e61b84a5783f70bc22eca1fbc1870b6e381c1f783f7253a099c13082532963178c03054af830e18245e2800f04de1ad2a56c5fb081552ae9cd882aa94f102c0548c1d0cfa19cc2798c6920461b9437785fb0bc24f4c35b8cfb294e5194a54d43d155d529e2db87ff053e0a8c152946aa94b0a8c1528b44a8c301cca30440b8152102c0098549085625f2a51d447156146b68d689f4976733ec9e98bb3155d528616e82d7066a031aa4fca6514ea294c2c58a651a1629d2a42c16502ce0b72a3dc079290951de50e80d5135147a62349232897f09bc43a440b983a19f433980a909e61adc6348da1204612ac24e84a70dca1bbc20585e1097d355e403880513d112fe2798cfb1aae0fbc9b3938d097e4ca49c5929d05ae027c8f45329881e18d225fccfb26ce4e341f7938b097e51dc8f4c2a328d5355e279932902ca01848f493650196033404d81a51aad4d9614f9364a3d318d40bc91e907e609ac133826104a60ecc16680c127f7070403953298f3a13cc2f1806126520f541eb947b0b7a4feaa3dc3d528f552262cd858d13614fee28a927ca65318d40bc81a707e6524c133826127f5102e2f0840a97572014685440b89e6408c9af93570bae0ef42f1840b293e4ca42a580c723ba52849ab93c917564d9ca448a2906f628faa44d367271a4d5c5619488a65351a49bd85d5265238c2a4fd3c90bae0f641f4947b0ffa152c06580c7066a0b5c1bb8bab9756526ea519497a4362a9c4418a3e97572eaca0cca6714ee38bc5564baba71a2182205c4f326be178c03093c90bae2eac2059367292e4e3429b87fd293e4e349ab92591059102e9ab83bd0c6a528420781a508160b7ca4d941910fe298c4dd8d5513e952869e494a1294729045568885155152869e5921b271a527e5148aa1153252765089499852a390aa4bd469077a4d9c9c6949707da18d420781a508160b7ca4c949b94ea28444fb8e1d137952669c693571f39525e9e4826704c232ae655825297574d7c2f183eb07b22eac31a8875034e1dbca49949715422ab44ed8aa725ee28faa4bd21b14822a6c5549495a48627e2a49c33528352eae1ec8baaa8f751eca4087fea8ef0a9425f4f578a26003a60ecc1d015251dc2dc8f57030e13cc62f8ccd002a37d40074edd844e003432e8edca8270a7ca09549187020dec4f2548f9eba3c2c51f548d95362ab45f089dca91728845d18a36a91320b451489db153240c4508548789e6117a2b9c26f0ae5521603d83f6a907284c5208a9b15ca2772a40c2a9055601d2a3fd337151e2024556547d951e2a8463f8aaca8f751a4718800b12f951a603c817f1c6217529e7ca8f155a3b7c5534c1d815217840548c5f076a10f460e93cea663098413794690fa64cc2a34c26104de4cbc2eb87d328d151de05483b518be1524009897d92fa1752a39c1790c6951b631a840f107951a680e8ee199f6217260ec01312fa15242fd85d492fb056c0bf814a815302a477094730ce625f465d839f07420d6c03084e70e4125f605494730ce64e1c770897d28ee51a40c39345183a114448e4c1da8d23b840549477289a3074a365469a8ee02a4a398673270e19f4770897d0d6e0b1c58c9469285a24b403a80350072132ca26902309521bbc06d858527a633eca3cce2f126151dea3986731dc202a4a3b887328da1c742e1836517ed51de77083e707a60f8c05494730ce64e1c33e897d058e2c64a34892d00ea00dc01c891312522494265944d058a202c81186ef1b4a036c464921b062e2f82a3ad10505b94d269a48aaaa8e73b8405483b528d251b4a38c873183951be37986eb0f4951b638d871f0ff20da42e954698b9617443fc83690e413bde005891c9dc302a477b8673270e25f435b8ee1030e37d4007800b24121bc4377801728d221a48475469830e002c06d800f10fe2474a30c00b01b60144007892d0c16518459f4ee181523bdc339938712fa1adc16392090952127437886ef285a3b8401a89210b0a014443494229dc3152c770800aa85b05fc038854b0b9d508e49689131242005c498880b0b1a21fc4155209a89a482422b53d182aa18ba989c87f167d3bde054897d1ded47fe403880313dd3bde1da93811eae3bdc9f185cb1bea144c666805f23fd3bde1da8ef7001e174c22e87f92413017c9014f5784de3d5c8ff40a990d225f49e8867d0152508ca1686730d6e4c4c37686e30de251345a89469241251ac2a4800f0bf25092a35d3a1124a246c00b88c927da233a904c2a724121ffaa34cb5107c6) (ReplayFast.packedGroup 6 0x19f433987fd0a964fbc9fd84d10bf24d729fdd28127f5547ea658cfb08b2544c92b86730d6e4c842fe85f92a3e1ffca9493c0aa3f152c2e195012a3d495ea6584590ce654b4a54952d08b219cc0548ec9289a4824a8887210552396492b81850ba12c362688b0caa5f27ec1918a42aa5b532c35b84a9094e4f4c67d862d0bee513aa54d44d08ae482438d87212a02017400894a900f21e92a95c1591c0554a615182a528ce01cca8f55278bee4d7a99ac4d126694fee38e908527f61e9242dc5fd10b5545e5378b0f136d53be3fe830717ae545c01b534390fa53bc2e8435594a226ec50793431cd10d4e12b8a7514ca163c4de4257a91229642ca89ae843b0d541a98257043954960548878a9f3002c09f94f900c1548e2fd94f6aa430e2c50b551f81b600348478d751f52306c00b4ec182b23b02a8ec4692149546e50e8a0514660efc72355199402328c50555178ffa07d418355158ffa3cfc9e144fd82c613f2a89d38d287e2ab2a88d44d2412540400654618c1e5182a87ca2913b62a6451f8ae51421543651e83bf141d53aea758a02aa170a5450855099abe372459d550790220afaa82c09b0069540e4018a5ca9d70efc518445988b24f5662f886888b34f5422c87f90a96317c22e845b27620ed402e805f09521c6c3909203295253362fe9094a953052c94085130ba1116622c94eb19f651fc35b94cd27a652a2a80c71b04d21c82a66cc5f299953fe1888329134d2ae655c882c9a4f18ec69352498016423c6d2800d119a005c39a9248a9fb0c2421054fb80ee1e92a7cc79704461c72a78c14500e135661558d58a7ab116421e94f118be117422d93b1076a0174254854b212a17ec9ea54f790fa53bc2e554f5951e3c7c55054f38c6605d40d354f1a9d6533aa77c50d1c61533e21e86b7299d53b62fc800ca7530b6c16e93a9082a18daa75cc5f076a17ec2e554e19526200c5574459a9c211643fc8c5f08ba116c1da805f0e361c84901878129d24a02a73c65d25021c7222ccc5f08b1539632e82270e41536e09d814529ca018292bc17d028a0c1c0db807088b35384a7386e908b2495c35b83b529b6172a92bd4e10152495aa74c5fd2641535e2e594d70ba5539e81786fb0efa354a92bc45d076a017402f85cb0ba606047928e03233a495c38f8961060d53967dc807088b33d5c2fd8458a9c729dc54d8ca314a946ae5af91aaa9c310f435b94cb18be21a4a6754df8ffa0c1c17f83351e39537618082ff006a07d48cb50958ba242540a554db95262abc54e89df142a3d3c40194d9863632daa6bc18126f553563c4948ca9a751fc41654d18c1218342c18eff232e400c5a24ab995722b144f054cfa8fe3c8aa66c3b50b951166817845909e6172aa65c0a9224953160e789f89eaf12a42538f56a91b09fc3e953938016052a7abc5fb18be18b21accaad13ba284c18d948c86930efc51b42b1a91621846f98b88815302a427982b106921524215842f1eae51a49c9867d06b14fde54b8a5114e6283c9b590ab13754e4e15883491eae1524a34842f085602a4279843d0d6e15249fb94b1298a4e4aa64c5f90a29531667b8e9d073e0fd4a5e94750ffd0d2605484f306925314339867d2045531e54e8a571556285453c91e91549531662f80a8a8eb0a84a3a53318dda1bcc22c434986924cc433e82b10a923d5ca34842f085602a427983598bc601843ff836706b217549ef94bd84ce09841294c8794ca2a845538c8715594fde2a494bd27ed530e3948a3ca6630ac41a493311eaf10bc21585490e424e1c56883690baa061c7ab53318152178415883490a9251a405493b1085e10ac21e93310a924fda9e7ca8f154218f49e754c19552221452054bf94ba29b47178a8ea6634cc4a5ec3e50c1e003aa5dc2290e414fde9fb85d4975729a453c9489175552e628a800ea663061c9bf85f92662003aa34c18728d152ce3ff82af055a2d127e0cfc114d952be33987fea8eb0ab40f04c1d8c16307459e8874983b182c9af497d854251d21a4c0a9056213cc35b8c5f18d219cc33e849d094e1b94377834927a6178c2f0806119f652dc3ce94b30ffa152c2df85bd0b6e1454a5c897d183a51aca57939907a20032a5cc061220a52841b9822528d552de9c38229296b1c7439084d10f4952ce2f08cfb27a6376ca32897d1f3a30724beccfb27a60f34a57897d155952bea32902ca6cf38bc496511d8306465a6fac34b084530769e98aa113b62a6455393ed142112ae5068729141d0fde4838365873e313a1a4c0a918be31a437786e5094e12ac33e86731b420ac427986b707ca0f4c14383f70692178c030822906ca1c842de8bf686930f8c1f283d3050e0f9c27985d7087a17ec2f185e100c20d9460e854b01f237d41a4936d223937d6882911905ba04541a64c1d87c64cb41e98ddb183a525c5338a77155a16345d54c1da8ca4d9c7ce897d9542276c54c8aa726e628fa205c7710ce10d961b2835904a5045608a863487ef182c20542b1815213cc60e86730cfa0fdc9c3897d20460ac24bec01512fa37d40c3800e856302a46d082b107ee307433993870d6e31a424e86e50dde4f4c34885e119f64d7ca27ca69155e2e7e7178a788d2316e438d85130f490ac61fb8c1d0ce619f405484f30d2225f481182b08d2316e4439871a85630fdc60e867d0ce6)) (q (ReplayFast.packedGroup 6 0x565e5a88be705424494a96891d1b821e74a64927d04560db41c89582ab2b196403c8077028e1e8c1ba957f836e1ad2335d32508b619ac11c8be7265e02a49ea8b512a5a5654374843d264217e4abf88c9123623347fc8016aaff0a8432c957eab2b08e405493d52a5a482422d86e916a22f9c35b8ec922fa37048c192f119f64f4c490892d0b1a4ce2ac8c00d272e3cfc12f87d2ab1f00340fa9396a97f17141ba5249924201cc03a8071249119ae992845d00be08e45f393b101524f545a8843d0d6e4824abd95912b1e38dc99782a10386077c0d8836d072219aca5f558f847202a49ea8be716a24c9422e958f08b64ec4abd959100ba0a84aca909d07220694990836d018e17e416f84170fa609a43d35595aaf64e12ac9c92128f351e449654bfa3ea52faac8cdc11239563e99286f6aa5b051ca96558794be163453754bfa6ae52fa992c23901524f54339867d264a1bb43719586aaf30d8c115934326aa55e2ac3cee716a22f9c89295772b0d5636501880b1425562e558880b14d156269e18234ab0f1adcac1558594162bfc5075583a9462ac454e8aab13be290c55294370ee2345a992c67d047202a49ea8b5117ce0a84a8993250dca115c02e84ed0fea449461754f38a8637eaa04c5430cfa19cca049580985f19f47d68cfb0ce608e45a886b729e618b4a8f93d30bf2502461795810ffd4e5e9cb800cab035424a8a945e985f540461755798c220032992c239054202a49ea957916a21bbc22b84ed0ce6482431685ef0bf217f4992957f801a08ac1ba85c50ffd4c969928920aafb29342c88a6e985f15ac6ba8c2f01b51fd6150839117e61fd2abdc5fb0c5955e611c8be701524f545a894a10df955de6e080752aeb1c6ca8087a4a943544c33e82a108aa44144be836d1b2205043cf94a1018e08945f989211192233c00b89252436448a9eac2a109ce0ed4882867d06da36444be81490f3e08a4112941e847342549ea8238a7ff4ffc4f15529aa5203caab9c1fb05fd349ea829142847308e484a845b0dd61bcca65843d0d6e4cbc5498ab1153a349c555557198d221a2ab6d56d14f155be4e18b3313c155b64ef8a5713f628544e0803b061a03542c98104aad7270c4f28ae513c1364ea808c531b2555a65168a9d1f173e2c4ef54a995ca285284ac2390de21b8c376867d0ce6532c054902318d252a484a5567870237da84ac4ed0de25134634867300ba11643ff84590dda1b8c3ce86f10d6e150c2a5848729921a94ab49095299a559aab4c8372a3e5372ab3d4dd29de0cf478e55658e261ffaab1ca8913aa28e46d689f0aac328848d38a231c22289aaafc9d92abb28f46d689f4aab72564509555993b228f44ac8a0eaaaf274c51b8ae51411506e14f833728361ffc0da8e009d2b3a544fa555594720efc505555384ee3f82701cae514052e7e16e82d70686031a22cc7fd0ba6401c70142398472178411c845929962e7c67d86ef18d155464ac8a10973f532c55794cb04722e7c634554f890a16125cfcda10d6e1274a938b9eaa9b3c5c430949114592e7e9e98b9eaa9720b41969540aa9328c47178a32973f2e7c53455478ede1a62aa2c2ab00e55486a48952113c5550e5d18a3ea983038c8cb521ba43653025c4c86110ba2e243948a27174628f2aa0c9cf1c5e2732a74ca6928a62cfa904c5430bee172a11cc86904712ae69e98ab8980f2abc54e89df14ae285453c92570b9b0c6c2c88cb68473173422c82390dc21bbca7494cb0cfa1adc6039513289a115c02e9208aa7f2a74a9ec9df24b3529c50a52098bee17449bd919d1c062efc2c48aaf153a496465b4c078d6e482422c82390dc2532c2e686ef0d4b2a9454e89df142a07b43218c068b9b116411c86e10dde53a405486a50bee115c02e944d0a8617342e8919d1c06161c183848500f607faa9ac7cb084153462fc862ca90327ec1938c1ea753295c53c85912a651a9622c82390dde115c27694cb0cfa10f435292f5a7a62abc53489df14ae514c4fd832716d51a96a8986a5015e4bd29accbd7232e0c1297aca6928a62ef67ec85588d4b0a7ca4985b3275108e6a749209299611640548bbd29a2520433e84572a6a1bf422b805f00ba5134a89854319f61adc2fb85d126f646749ac8e030b0e004435286a125ea08e413893c12a6f0b6c20982dcaa6b13b402e944d29e717dc2e8862d0b4653caa68caaf29024f4c67d8ab113be514c50a831b1769520667d86e526eb544c5558aaf153a44ce4ef912314292ef6a74920929961164054953522661bf42a1867301522ef4076937500692ef6a9b8bbd28be520418351338a8633ec35b84a9093a4d6c89994d0a7d30c249f4553b8a9653baa9cc0a3006954de72c81fb00e60aac1835535a9961adc9e98cfb289d3f5e7eb8a2caa674f4c557925710552e3e2a18b8ea9d34824a745529830a54a2a98ca2d1562290ca1b8706aa5305f42e854e980f238c4a74952908ad3f667ec8a68aa5b17f42e855118c46107a92bcaaf10022ac2904c45924ae1bbc339944d08ae482438d872109da1e04a8f9280a4af116433992570dca3b24a2684572a2254a6276951f8bfa17440ba8632a4af532c22c867324ae52a2629c4d118a54fbe111935d84f6094a92bc4592996495c33986b726ba1ffca898cfb25524f029aed51f094e12a442d84592996) (ReplayFast.packedGroup 6 0x3812acec3b52b413e5ea91823901523e5c747c2ad1d1d3e5e6bc92550df612a4aca9523022208e433580a90d6e21bc7cb95938efe21da7cbd39b27a63e5c27385c706de0dc415782292b2601840d1909cab3756842e3959718a60d7c1ba8229045e01840b193132b3a4d12989d3d32736248498988da86bf0abc1af808d80e6023264dd39b27a6326caba5313a99620b292ac67d0ce65654a918111047219ac05486b72b3632ec9899255055a08c474c81c0a4ab4e6c2fd93d31f2e326e2e38c9b06dd3e5e9cd8b51200e49544908f9711b54c4ea91959b197604443398c530cfa56546bc82390cd602a435b9312ab3719ccaca9523022208e433580a90d6e566cacf93d32b42139c2e3959724d62fdc9cd8c9b855e0a9c64d55a18ba60d8c390559f822219cc62982390efe18448b5871d29ce01cc0de8bf6ab3719f433995952a4635e4088866b047202a435b86fd08aa49ac6299313ab3655d42e393132b2f0ab4acb559d830a02b2acdc61122d65184156959aa2d71844157814922d64d12acad5950cd6548c9d3939b0472044494d82290b9e051c2e584d11af202a435b86f71b5e4f4cace836d17de51d43e08252ab3b2c645978393049a564c32e959b970e3cfc00655958472548c088929b045219cc38e867d0cd64e9c9cd8b191af202a4aca836d04a60ab415387c11242233c46489252246005aacad523047204445978bf6ab2740b4490552390d2548aac0c2830fa5548ea919581299d5646a07902cab1f0db4a76c22b29d952363c6948caa4704440549522ab03044411c86731a7a5602ac2c5cb0b9e139c0a08060ab03044411c94251f4e55e65a8900700e617ec9fa54cb806a00dc1848311060a2492989d39b299535e611c80a91af23b248c19313055a08c40069533828e0dd2989cd7926261954088823929a224729d3c11104724e9c94d54cba996534615787fea99733ec49088db11924fc60288f96a62702a48be4d7982224c4c11c93f10dd240bc35b866b16a24ccc6bc54c5861a33026bcc43d11b6233448d88c90c7a35e2a55c50f0a261ad29f8d313022208e4335843d08ba0ed402f8b51200e172c0f193f10bf2508e15694098cb24e5c9f9c1f700194e9e1cf886ea68708940e053138dca08e408886730dc251345a885cb0bf61ffc933c2ad1671326e7ce8920822308e4335843d0a9604446178c9b076a499c6e09312a67b0a3450790551389485e54989df242e27ea989c8db119a4a5c90b88c8a4cf532c2a58c9b022230bc22d86f3123a1e749d383b527621ff411c80a92a5a532493e822b06ea17149904c9b822230bc2a585430ffa1fe411c80a90d6e1bc4a268c9b1b821c6c01b88fb006a4a5c49888c90ede0c1c234881b1c46413264dc8691935373e54e8a5714f2285485589c099371fe4088867d204613b402f805d0a8630bc3788487289a1bb411c866b015210f435b8dcf224a326a7abca15051a390a64dc79d26fe150c99d85430ffa14dc3fc952d299200349cb958f0456079474c837507761714319862d034a16247ab89e713e227ac4d28c9b13c13d5e7ab8a6114e23cf44dc4f57a8ca561414687f726d2190c5378f3d136d373e2a5854311f64a5c498801721ca246a617c6e30dd6116a088c239022230bc6e7845d00be19ac22d81e309520ed49d88f572a5a499a936d4c513b9499e3fe87f929a256427abc54b00e601c49f94dcf9eae116a617cc2f02221bda617c8690222117402f866b08b6078c37484a9274e0ed49d8854b0a8608e405486b729964f4c67d8c2f1b82564a617c54b0ffa1fe459c959529a2560259cc07300ea01c4a2f41118a9619ac59c84a902221b84434939b185e248449688fb1226005c028887f1b9d30be08888690dc208e459c84a9289a162433e866b01521adc6e09267155e33ec9e994aa822308e459c84a9289a150ca9685890a961ff433586b726ae49b49cd81111242236c01b803500e601d4acd4111847219ac33e8b3909524c44a26854324da54b422b805f00ba1ff43fc80a90dfa54cc76c86b70a8644942d987fd07763a643198111060e301a59cc54b0a861adc59c86e10dca21a46178921125a23ec4898931002e01442c59312985f19ac59c886927361b9422b84ed00ba5134370867d0a96150c3fe8239015210f435b8dc124ce4f4c67d952d185e50242fc862f034a0d4c4158a6514ea27dc5d389bca4cf1ff43fc9343267a3a649339396a67b1ff43fc957906ea07042e286a310f92ce633e854b0a861ff433582390d6e4d5c59c944d267a4e6ca969423124224b446d803711f600d403980751262162cacdd30d1061508e11c944d2a5a115c276805f00ba150c3fe87f90cd602a437e9423077654cc76c54238ffa0dbc2e2862ca67b2ce411c926da06e1bf259cc23908aa49b4377854326ae152c35b94230ffa08e4054933d0bf217f42e28b39001956662c68ae6ab2f08c41ba54a1903621dc234876f17a54f5615094aea64b28dc3978a3a8cd708e4054866b09e6317c63491050dca1bc43778d9102921784a50466b8cd612a422d867d047202a49ea8b5105424c9441b85af15ed4c96054823927aa2d4433584a908b6115c02e867d0fea1adc8928be7264954ce2fc9590a64b16248fa95328cd708e405493d50d6e4c9422d93b1274e19ac37986eb2b2d4d0e0a386112685))) (q (q (ReplayFast.packedGroup 6 0x152489285f70bde10bc21e86b71c0a11449fdc6e3277d49561319254a7eb0db412e841aa64349c49908060a7b70d84a3a8252a7674ecc2e953a794aa299c54d893d14ed4d362c5858f13593c965258a5d0b3226d2702c7ff05424d3237fc111085615242e581110856152400986ff1c0a174c80393da8d4b47d435b867d08a2114c37092f526ca1a92702ce0522d61bfc088842b0a92004c05485d3200e3c9446f85fb02aa4e9c8fa53e78636280a9efc5fd0bee4e9c94e92f4a70b4f4ca89882a9c0b17ec7024cc1940633044d7434986922882702c111085615242e986ff00263c940aa805d085e236c9c293df1c0a12a425386369c0b10f4a3f86b70bf214d49e986370b1220ac70253df822210ac21788db270a10f435b93df0dd24d4a9efc1110dfe152421585d300263c949c2805d08bd4eb602894d2a74f17e420f827f001d4e1621586b708a248249e994e9155d4d7613f841ea6834c0455746ff8dfe0444217842b0a92174c8c3886e9d9b27a40e789cc9c0b2a845478aa70e4e53d237fc111085615242e98141200e02a437f916b0bf647d49fa827f1c0a5354276862324e2107a702d35d0bf617dc9e993f522d647d413f86b727621f4c3b78e05089e5052702d16b27ea47d413f8e05015201849388ecd26814d762fd867d08a601849a0d1f527ea49c499046ff8bf61bfa6bcc38b1acd2ed612f82528dff044421585490ba605048038d790dfe2ed49c25331a20a0db237fc42f0a92461c0a08bb50bf2003c054933100c2113c37f533184424c84766d47506d92ed621785490152114c67b8061176a0a848828ecd06d92ed69e98aaf15623d3ca0b8bb4a6570e4c990c22126b9497e13286b4a05f073c6874fa7a7ce4ce2766c22127bd35e6088842b085e236c2a485d30282401c21480a91d9a35e41508fa7220a0e641c884ed24be003c1418f209f4f10bc1b68fa704ba38127d3c0151f4e08d26bccecd0222152421590070ba605042178d79015240bc8c3c3610ffd40be00a81e1085e10a4817806109da33dc8c3925f8f121f4c92ac25f0d69461e00a800f03fa52aa817c42f1f4e09f470282529f4f003c790823f06da0a9c67494aa9d9b044421585490ba6401c6bc814101523b3415086fb089e0184882836d044208fc0078f218a0a144c3e94ecda7a6044421585490ba6401c21788db1af2050400a843d0d6e17e400786fb089e01840f0822104fa094c938959128f938161108269275a01826bcc1410a9219f422980610bf2003c110827d04a60d84a574bef9c5e29a246dc549200e314ca80800e822302a411c81111af2236c4348bef1632172cac288791c0a4c84a128e31205e0ab4595822500f619f47664e058472139c99880a9294624741c98e8e97df02a48928239022221a47028fa716a219ac21e86b7123a0ab4a57934c91b735e408882390cd602a421e8bef1e420ddc46d85cb0b9e5094ac28b2f09ce38c41b18b2b073e0934998807b1d9a503c9a594f71f2f4dfc9de4ecd8ce63b3246dc86904723c840888bef1f4e174c1b08141200e17bc1bb8d790cd602a421e88db1656461c307860b001a52bc92a845d08b6017c25483bb16f220f49a58345108a3e5c53052559caa503c1bb843d277a4d2a8c3c239022235e47908bef1f4e174c1b080a90cd60ddc46d8b2b087a1adca5793529f2f2834538908d13713b3667b934091b73e9c5a8891b11b601d44898845101a3b34305893124aa4cac9de4f2197de35e408882390cd602a44378f21284a5614156925e9e4310f47d38b51200e3e5c307860b1e420ab48c3800c9e431adc48d88db122624c44069255002e1ca4790932b80e61b8c3d08876a4ab1adc37686f30dce233447d94a1119d3e5e7d390071d9a0ab4ac74ecd9f4e49225f7cd79022208e40548bef1c0a2c642e585cf25362cbc0a3824d1d9a559443e4ecd89ce4cc42688239123a1974a0493fa9c0b02a47668bef224a02a411c95a324923e5c05482392b4635e4088850b1c0a40bc375835f0ffd3e5e05482392b4635e408886730dc6314c1af8bf69d9b4cac6bc4bef9af2044411c80a91d1e3b347cb8b190b964a6c039807504522fbc89287a528de1b8c8174f978152449405482391d1e3e5c924cb5112393e5e2e3836f055e2472766c0a904723a3c4378d790dda08e4379902f16a2233446486e7119e10f4335940f1c1e236a6bcc111047202a4a918d791d9a3e5c924929b274e0e4ca4d524990d245ae2fd8cfa9f2f21c48928cfa9d9b35e4a918111047202a47668f9725364e9c1c98daf23e93e5e05482390222548c76695a31f2e0ed45a885d3200e01cc1b1871f0efe4fd27cbc0a904720444a918d791d9a19cc434959f2b4247d427392709d9b3a3c7668b191b5e2472766ce8f2af23a3c2e3836f06e20abc117871700e221dc9fa4d79aa4635e408882390cd602a435b959524aa568c7cb959d22d638145a8892111b6233c00b94cb1d9945ae21e95a109ce49acad1939b2b3645ac924559d9af249547cb80a90472548caca95a30cd610f4ace8b511242236c403887124915676a918d7924aa3e5c05482392b2a568c335843d0b8e21bc1b7939b055e49227cbcf97015208e4a9195952b464954088866b0d6e5672ad1cdc10b8e565aaced59d0ff638145a8892111b600dc01a830705de2492702c7fb0b8e) (ReplayFast.packedGroup 6 0xda43fc86510baa135c286852b20cd16de2ef85e300c2544c37786b70b6e19f44a082a103b644645f987f50b6605246d990970a564ca24a0d3d306be0f34a1c435f850249c4a5c841f054e44a40ce909706da500c112824106be0c1a33ec5df0bc601842a1867d0542076ca2587f5029236cc04d91510ba919f62a185df0bc60184377867d0afe2efc47185d5029204444ba87ff06ce52e233ec5df0bc60184140927120d2189c2d183cd1be916de35b85df0bc601842db951327a6076c9f491188ce71adc2dbd513276d11ee2a185d502920894110803908f60ed2254d02d155d1176126837082231944329803481530444279828728c202a211cc3411c0102a605485b710f208e21dac549001e051c2ea4239822217842db811108ba0ed411c84f30a9210ac2ea815b0026052c0ba93b108be12a431a43b588ba51fc08884f30769117614386e119f61b9433e86730b6e044427985d70d6e513422b80130a9210a42ea815b08ba46740a58b8f27a6513a22ec0610a921754009951319f633dca5d814727a611746438cab0fea3e7222ec57f0b462502143c1110bc202a48928286876b33341da843d0d6e178c5d58060850f0444279828708ba15242db85e3076a1754009845f09524ec45d9814b02ea18d25d9c11109e60a1c2f18061076a4cbc666843d0d6e2eaea5d8f22876728fc1c589f6850f04442f080a9224a0a1a0bbc17724690d7e5d981fe850f044427985b70cfa0d7c84a8549085611445d5925f002a004c33980a90baa056c8ce814b00c201e403b81752aea07fc11d8287246a20dc20e824908410a1e143825307662d74ab44bab822217845d550698bc6189c8348060975716dca928baa9b43273c5378a71140a07b472b4bab86be425422886fd27a60d7c84a842b0a9216dc2ea80130222056c0a5817509e60184a8984510852005433e86730bae02a435b8da115a22bec3e08243083e47d45d59419195637aeaa18a289b434f4c2ea815b029605d403b84f300c2544c2eb843d04762eac6d082810842094c184929d293e37ac19c8353106136869e9951323ea2abc655d54b2a912eae0ad919d0b0d0d7e054912506bd1bfe3fe85bf212d19ae03987a0893b014454c881d14210d7e33e86730b6e0444279835f0de2408ca2680130a9210a467b85d502b60184a5d83650bc21272253cfd91b9d12769bf91c328ca2a7455289fb1fb23d5a1b2d10505422e7a1afc1110bc24f4c1b285b7022213cc05486b719f60d7c030814102ce23b41b787fd055a0abc2ea941f09a613441178da1168a01c49b3435f86ca19cc2db8111015232ac24e84a708a20d7c3ce866b0a2a16f42e094a08cd702a4088867306ca32ac228835f26fe19ac02d8cfb2a264f4c33e85b709e6175c35b8db328a250645d5932126ce051c37f8070a6cf036c8d6c00d26ce4bc2655c3650df92eae430885d235a2a941c594c286cb16dc05486ed10f216dc08884f30dde513422b85490baa056c03093d506ca044427986ef289a16dc22b85490baa056c33980610bae02a421e8cab23ea0a0493894b912ea44a45d54cab8ce6544c35b8cab12ea4f02a6ac9cd03da280aa5cc28124e2107c20d81a5069532aea8986730dde513408884f30b6e115c2a485d502b60184a5d93d30cfa02a435b941929aa32ac3b794f529722a647178a5ea9eb29d47ae882d14e952e6a5c8d8914a638bc52254b9a7562a82655d37f2a26044427985b70a9217540ad8061028e10a42eb94b929d2003c1108caaa9d314aca6454b98f9609f4a5c54d589e601842eb843d050249c420f81a51755388e2348e22a9a725f415082412661533e3c5887aa997190c34b435fa97608a42e084d10dfe425c1af8370a95f00e401a8584a943175437f9097055e507aa3ec28124e2094aa30c6e30dd6117a2dbc5f70b6d4fb69d08a9d13be2a949f68a14a7f72aa44048a8ca7bf49c41b845b7815244942db53cf9d3e27c29a9c81b1b1116de08885e10b6d4c8e4ac8a14a63719b44f4880f13dd16de2db81110b7210f435b8c5f085e50bc99795011e4516de2db86f127f54c4e2f793bea4bf1bb4379845e99fb28644e58a4d1402256451745b7822217842db4bb584d2497a5d9c26517691a96526859714bd16de989843d0d6e17ec2fb93d30d4a45ac2db9323279e38bc98d45b78d6e04442eb85f70bf64f4c352916b09e6178c030861d0b6e50bca899313015211446438bb32a96552413d929d083d1a9635293130bf6533a352c5b7285e044430d84f30bc6018413e87d304d24c4c2fd937f0bee4f4c30e95130bae02a435b867d08a2094c9a986a527be506467e83b2a6a7044427985e300c216dca17827d0c361f4c22887890bf617dc2dd80a90d6e425c1538c06a62716dc21781110b725404a174e05a7b2540c5324bab97562aba2dbc111015208e433585b707ee317a2dbc4f30b6e1adc22e8457295e1bbc15782ad22d64c4c03894608dff0ab41128374822304440098549085610bc70286ff0b95381643785d3200e1ffc1b088de8dff02a48928e05022210ac21788db26a61bfa9d9c0c71c014d4ea17842b0a9210f4a3e93b30dd61adc9a953b380ee4ecaa3ec4510bee4fee2f793faa8df144c3d1542f8bf217f40075415a85e28eaa04c1a513814fd6150839106824fd2702c111085610bc46d80a90dfe)) (q (ReplayFast.packedGroup 6 0x137e44a88c709bd17d60db8f128a3f0c9c19889a4812f1bbc9e986b70ce62ae48fa8a9d155e495c55289df14ae301c17083330fea29e42c88ef70ef21dec04b8fd9248a05bc651409794ae29e42c88a9d08d2256c4cf85b5112a01a446588ab0bea41a404b44df8926125426f851e9def362453c4c0794ae277c92b8aaf27a6301c50a906f063627042ce8830957319cc37793d30d6e2abc92b8ab927521adc92e87f495732a744ef925724b22aba3fac29f0a8637ec32886530cea349c61942878cf20a1a339c6ef273619cc5578a5714d24bd42cb88e1202519ce9e98aaf13be295ca0b93d514d112a69e986b706be19ec3398cfb0fea1d3463881411dee4e6c55c84a9276f49c45b24ef782820a84882948506e61c449db4ab986be1fd4638874f0e9a19cc55781410d6e2ae493892ff21024edc38884d109a64f7c1b990f9079e0ab477b53b796a2174c3fe854906e608c448e5081a53617443fe871106e51fd6339835f0cf61adc84093e5276e017427584f716a21fd4ac153b78ed244144be911900b6091419a93b6a7cb19cc9baccfb26e94ede58680c6a1032abc339939b19f64f4c8405345872609141b65081a98627ea55cd39b19f62ae2339c35f0cf61d0c37787590eae1d943e281410ce649c4840934516cb0a9c5b253458d6e17dc603508182824bfc2e785431db119ce0a086b70ce6420415091050b6e3aeca7683728ce71f1433982a112fa52140ae8632a1034e6c8fa93b6a0c3057c3194673a3ea19ca56cd51d14e914960a083ba899b10ec039445d88ba0d7c05486b70d0e14940ec8ad907ca0f8c1e983e7099a4d1458c44cd899a036a56cc0a90d0e14940ec81db054211749f2910507220b3c1af8ad906ea08d483093c309ca174a56cc149028e0d8c2668ad91caa4d6256cc6b70402036c3c6807304e2131c3e5908081b712748478fa901b635d44008ad8a7cb0a84a30836c8a4b02a4343845d06be2574abc81dd0a4a0774008895d2b0a0f941f183d306ba4f9414193550f1614043e95585835e0ab41ba8141028e19f4ac2800d0c1e533aac2c78d04fe09c2abcc95d06be09340eb8b0d15ea133489293e587ca0f4c1f39578899b13349f25579a7363ea46d280db0ad6423c6ba95038636540aab2c31b1061552e3078b26aa8742ac783552394aa11a453b445d81521a1ca91952525fe25741af8247049a075c5d4845d161a0f941f380daaa4702a434395232a4b076c97f552386be4e6ca914525855a0dcc1b6814107ca0f4c9ca806105061e2c29287d288bb11742dd8878aa4725742fd92ff048e09345868af51eb621e41f283d307ce2ea4847856b1b4a35d4a81c88117c10fde1fb8868a9630e7c483435f86be50f62f08868a7d30f841ef800c9937152c3ff4bdb855a0dd4138814700192c361578bda86bf02a435b835f287a193ca5894f7123a0abc2a5814927d22c34aba84cb19364e1c0c3927ca9ef1524a7a4c9b993644141b754b18c9e0ab46e082312962132c268871d03ae01843d28141270e565a64dcb0d2aea134c2e385c30b72132c67d95972b36326a9f4c2af0292513c58c85d5296e4e1c26584d100c24fa400554f589a610ec38d85112ae952c66e082310382134438e826d0f4950f61af8cfb24ae52c49e98aaf0d6e50f2a58d3d306be33ec5579257298627ec35b94b10ff219443298675123a2504416805f06124462a58d3d306be33ec5579257298627ec05486b70d0e076c0ec94b10df9530e35b882d064e277aa5cc5d710b952c6a5885490a86152ca3c54b1928252c4a1f882a92830a840a48941163152c62c492ff0b9e172c0a08061098e139401c803309655286238843aa93f4bfc2e5547d8a92173c2e58141098e0182a30c23527861ffaa28c4611b15513e0a48b19212e4bfaa20d2ff271550661c98e9926854e2e31984ad0c610d7e054835f0c9e32bc585927d2832193c6578b0b24fa051c9c5959728814e2e92b83d123ea4e2aa20c68708bb257422e81dca6cf4d9c4155439867e20caa0cc2a10d0e0764a0c53e983064fa2a0fc00b01b550665fb85490a9601c2a01d2ff25354fa60b280aca7ab165c5b553858a7249129b3c00d001e002c978859111f543d615390f496171e0c5854ea1a70e3a8297fc5df296148fe2d191dca2a3238c2c350b7801e465c85b4caf89a21e0438d435f8dde0d7c2f78aaf0bee3f6454e8a57195e29e2686c3cd1a1944a61e7935c97674bfc5d95095938241a61988830899b133403a5063899a003a830ce651cdd2ece08885869283175427491050b6f36441b9826704690d7e37786b70b6e2c644a091f517663b64298852b1c720504030906306bd25062db8b192a261bbc35b906920c23b64298852b1c720504030894120c7076c3fa5061a0d216dc58c86ef0d6e150c2e7814120c2418c1508ddf0fe9418e90488e30a86161c2bf80cf0b124e1453289db14a627dc4de83250076418a830c5a320c141a62db8b192a261bbc9e980a90d6e2ecc33982a1199a37d691f87ff0d0e15240ec8920999b20acaa59440990f04443ff4bb38b6e150c2e781470dde48244718b190b0e15fc08885a312ea03c25d5ca9b13ba2ab45208b8f865a2f8233ec24d077516de37780a90d6e177c2f180610b6e47d433e835f03b61fd45c7814915d50d7e8fa835f079a301a5c7d47d0d0e) (q (ReplayFast.packedGroup 6 0xfb2af4c4e90ba955ee50d94d5176e280a951cffd07024802923c77f0e863e9a047c0510d6e023a11dc65304753e9e32793871c7f1c7446c868685c70b8c34b4359812e17ec04b887906b2025c71f83e507ce3e9a8a6c9f70766453271fc359012e491c43c8cdf1c7d491e1ac80972546575453a8a650a724d5c7028a2915322a3c31d906914220a54abd8e3f10e6491c55095e5909a1fda923c267248e16e41c6557babb2025aa52cb01195d4a8e1ac8aad28fe28a454c8a8f0c76025c2fd95d526ae29d4532853910f2212483491ff95a62842834c3eb07d23e9eaa5941e86b30d64485809706b217ecaea80510d6e3e9c29993390b1247741a94df3854e4a8a1acc051012e1adc1ac95d523fe57946f98a5d146e29b49f58a909be741a404b835923fe579470295d5294a1adc37d957b0bae4ddc6f995e794ce163453b55af931656bc4bb5069812e5754a5280510d6e41a2af2cbff120e3fea951c3e3254648e2af1c00d001e23328ffd1ff06bd57861f1887886b3025c1ac85fb2bb31784aec55df91f646dc46655dd94be29648db8a44abb701e403d878b1c2523769c9800f11b9576643a87b910d1575e83184d686b3529404b947f279217ecaeb957b0bae0ac41ac95d3aa96574aabdc5330bf64e2cabd85ad2a9642ec02e81551c71575e04b95d51f4f51fc7d355d58bf6150c5ee95cb0c163074aa5878d0b3e42daae9c87510f21e348a8c3eb211d182e305818302fe175464d9150aba317ec2f195cf834618ca864d49121913e9e02886b71f4d236e32d84d311b532363fc8149191a2c321afc05106bd573638e87fb06e9572e3058874a9fb0f74308887a98cf152463354e181c200d2a52c0970efe4602a4ac2292706064657d891c82db05b40c8407d8c7601f2a1ec8f50bce23c4436407d969a01f4332538384522c328fcc5e510d142568fc91f687f70fec4e04e85846207026e6d49514812ba60ae815f05b10f2e74294a4812f0f2c04b86f69573177c296862c87972ae44858ab90796025ca708aaf27a61adc7a793ab2a5e20c255cc3cb012e538455793d313be4e0c35b85f90bfa49f413f8ab91e9e20c255cc3310636270450a81a507aa53f21e5d43d1216572c6e68a2d1562025c5498aaf079627ec1c0828f15d2277a1e5d43d25fe0a042ef929d14d2025ca708aaf27a61adc37d89df0a662ae41e581a521290f2e53483cb084537366e695cb94d250f404b94e1155e4f4c35b86fb13be4e2c29981a515724252ae4ca9d281332f44ef4dcda87a177c97f8a69050249c4a1e809729c22abc9e986fb13be14cc55c8dcd06120cc4a048422ab8f1d1ca2755c583be06d40d8959c957316242cd8ab8a87b4e0ca1e8c9f27054d0e1569342a70747d404b9382ab870ab41b9543d8bc250f4830c7c520c22b32ae0c5e11ff556fe133836eab77130cadd84f8ab7b093c87b4d078b96341c2e855bb8f721452574c1cf064e2ba2adcc621034a4a0aadbd271079e107aadac011018d56ce6a394d0ab63287414789eaab5f021c040897f08d21252ad6c2a7079a53d693894f4888f111c3f8806ea9e714c4a7955ab889231faad4c07509ad569e32e8caf2b4e0032663c1c3198d569e3c194e6ab4b069421155a38cb6134c5a455a18e922c04acfc14125fe4184840544f899637028e9c2af289e474c005559da3c6132c390559b8cb6134c6578b0b076956560a085d4a3c70a848f18060a96b1fe42de94baa8af14c4a5a4fa79f4e515c41555919a3a21b25d0c149055e513c5d083750c1a08bc0054b878cba0ab45c3558f9b823a3cac2c4cb24e14e7e157944e844f089c9cf54a18cb6134ca50557985424414a7a456b801615aaa8ecd1d10dd53d61b7836d0282530aa79c747015252d277fc333053e11d423893151dfe5372633c65b18cd53b603081a32881530e1148060a96b1d1c26594818bbe13e2a30c031005e1a5aa1bc5e10719339e1208ce6a7cb112c39f8664a757178494453a9834a15ba9cdc17526eb05540d3535f8a66167c31652f593a62ccc504507b81da11c401c412b825641ec4d7525da62a0c023faca190b2e286a254c32d065e268a1afc6b72059025e04b8aaf06be20641038aaa86bf025c4ab8aaf153a025c1438a4309522aac3fa864f0e960d7c3438e5724b91fd62548aab0d6e4bd49f68aaf27a629a440287f4a5eb290c2548aab155e4aa654e925da48627ea72bce5703b6241c65d4e57849a1d2c32781d91a3a132c90147f58d6e20b418487f51955306603c85fd1c712fbe4eb8a0d12b228ea254c097040f1d54a1e4097a4ba12a404b9257155e33ec9e986b7040e306432794f314f21adc5f74c1993be2abc67d9480840f277c5588aab153a1adc5529437275e1dc43388a4306661fd453c87711cae1ec41038c18a4bb025c9ba52598c9e134ca7a82c70baa056c638506f81be00d2834d3ab14e1349e14f868705b619443298d26a02719ec3a690f69def2764a538a969d1712ac18d89d90e52275a2facf130bea07d4a5a4c9b8b0e128c2c04c078a864d7c2c088e31197172c2ea85e32339025e2548287012e193c3a188cb0d0e076c0ec920309a64aa464d891c91972ac45578743050e232a55cd1dd1381232e4ef89fb145a0e04147864f0d0e0c9c74548c786320ba2455c64f1bf51dee94b8dbd119d19ce8268dbd1249) (ReplayFast.packedGroup 6 0x25c6fa8ec72a261adc11d93b9141a53644eb423b838e036c4409513012e37d476395d50d6e08ec51982e313fd08ee04b80db038e37d476386fb050e544caea805127921adc6208e5710ea1dbc3e087bf0f723b6497f823b235636841718a030a7249ea11dd29d03b608ea171c64300a2173429c858d10620c6c17189ca8b9b27342e68a449d8f574c4408ec699172a2452f8c8b14993b1e61e95ed10f2552c1f58d749caf14c42ef8ed885c711a417192449beb071c9e480db012e1adca4d8145187a544c1af8aed199a37d443f8a7714ce4f1c5094df580a229cc5078a6313b237ae2c69564999b289c43f8a2a95db2a7c43f8aa28a2b3564a7e435f952e21fc54d41c7a7922a840e3835e897b0c344fb41c793b6025caea8a7526ae2a643218aad14521adc53295130a7212f454781c70f1657c48ff41c78e5e190c4cb890d20d221ec50883bd052a07b417692b90cde2d3406c80d7038e2b6a25ec0972baa29d49ab8a990dde294c234954b2be233321afcaad15422a6451493c901b6025ca4b8c3d14220a545329513028a4f1453a4145a9f221d206dc0db06be2a9c0a28aa10a2a2ab43948a29109a2a6404b86b70dfa2bb42a18c9b097a232a576caa714ea2a8454c8a29109a2994a898aed26e1231e06a88c695db14e461e949c8a2b051406d902d012d051628a828706be28a454c80970c9e05143a589571da61a1c51f8e5713b62574572871d14221e5caf741458a2a193c14380db06be025c35b8aad028a1ff42a4854b124257dc3b787950f2e507c61889db154e28fca87867107d61c943438df5035e0bfc7e98306828b0d7c28a8287012e3b1c1638aed0b9e172c2658deb0f2e507c0a2813b2bf537ae04b8ec70b96132c2e78aed058e37ac1af85150c9e539c638813b2bfa507a763cdeb06be2ab428a864f050e28a406d80971d8e1e543cb941f0dfa276c61e95f3142253b434389f703860c345a94ec786be14546f580972bf257fc763941eabff025cafec3db10f557e6327948b25fd37ae28a828706be025cafc87950f2e507c6f582c70b9e172c0a2813b099657ee490806103ae3ec2afcc35f147e2ab428a864f1452025ca898deb058e2bb42e785cb09961c1c39294e69bd7544c1af8aad0bae37aa25ec4bd0e0957d606b82e6a9cf536ca73941eaab30f6c1ee941ea9434d5c1fbccdd14e90d7e06d809707ee0d7c8164d17944e271c68b8a16a84f28c44f28d0913554eee28684d6a727556454b4bef97de2a52816c5e110ea35649c9854b193e21e446f902d21714e4e2f083f0a05b14342e8466b8a9615249f1866a9f3b29bc3b88a729c1b01e4a13435f87ee036c37b874b0c9e0a1c3438e571aae0fdc06d86f712ae193c3a582870d0e395c1af4cab8bc24e2c43a87950f2e4e4c2e88c878e1221a2416c6b7288503ae64d882d01d6465a559c051156520b6a508035193520ae6ba83bf1f51128e50d805914390fde28a80db0dfa544c25180972bee356464383f7187a4eec02886b7105620b42c48353061247740d284af23190fde02886b707ee150c6554c87aa26014404b86b7205a1adc0288c3d1f390fde02886b71956167c1fb8c9b0796383464354f9a43a42e45ee51ad8a22143421d80749ab301e403b87a08947025cafb87970a2a193c06d86fd0946544c14386b729f246b46ac95f52be731c438485e32be557d62a4854b00e21e5c327868711b2075c39084cb00c2065ca204d598c9e01443ff95f50e9e3ec412081db15f635647ce51ad80a2003c00591aca9db193c34388d903b61c8426594ecabef21d404b44a38f2a1344a4592ff09453b4e3ca8ed2abeb4bfc05a85caabe704ec2e855d78d6e4dda90ec511243938360518e0d0baa13a42e754f98c9e150ca508c9b0ffe465c0be80eb006a17540d987090d0d19d63fd867505ad38fe3278e3ea9cf539ca7c8072aa93076403847058c861c12a45c4d1169108ee7d886870476094aa3cc1551a0d4eee9dd8878a2a321e41379150a7a3134477853bb84de150c3058c9b167a48748cb536780a255221dbc8f704860eda878d48b10ba21848cf873506f628f2868c00b001a43444664ec787ba21f246ec3db07ba423a28ac0db0ded128e29380790a2a4d5468384a327a1117602893ba87ef150c23a8ec686b3017427b8d0681b7025c2fd809706b223741fb845d26ce036c327877f0e8643c4acd871d283e08c4aeb48dd812e17ec46e5069a0d221da56cd4791531237622e8a99012e0d6414388dd1542190c3778a5313b64d9caf8849d1422575456c55f1abda57be43c83eb283d57b61f48878a8f31274aa85367aa96025a666d0a5142123763bf924710f511761ac809711ba0fdc2fd845c87ef1d541fb445d86b2237404b86ef0d6e544c9b38ccd01b7036c22e87b910e9036e04b95e10d6e194432991251caa575c1e9800b01b5333635b809706b21bbc46e951300a21e2ca3c887b07a63332a3cd5d5012d4d9e028864f0efe1d0c878959b0e3a32bc118947926ce575e1f3939f00e151e62a18b1d216d32be3278cae91bb025c2fd8359040e025c46e8878a72705d40aa939291bb025c1ac8287248e544caea80510dde1adcaf683dd07b623742a4854b250e51e246ec8dd1db2172c298852b2bad237697f85e30bbe1d641408ba911b957b6aea80510dde1adc66655eb82f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd486493ff138d432639a90c91106500465e89c8a9f7557c51353198ede503c98c83eb07d253ec5468a4b14da11a440d8d8b15161e54639937d2a93002c46654fb8ede53ecaa49565143a576686a8a18abab31fc5385565a192250caa6c883145d552653990d314a153ee52c881b2bb9432639a90c891df2a4c31d88eea8cf2aacab28a92a81728b454989df142a27ec1868eeaa317298c8c58a8ca7bb5754549535b80f253ea98cca9114aa434c53b525989ee1db278ccf1901d60c2492c52f384f609c292cd25913f54b665348a791a4a270296bca7314c634944dd5259956228b45498eeb13bd3b2ea518ecaa327503c548926d16993c660e386f901b616ac41e4ecbaa9a2ac272bc6531e31377e0ed8c33244e1a1a339c87910ea383485c466baaae2882313c771154908f65728a1281d708f406d80eb050e071c3358673224a21d485c8d590a0e14347068b6b2ba20d045e0929d00c2341c33a81db0c4e3b2c3434d4f91ce275a339c66b047a036c07586f1050e193c65b912510ea1e5c3ca848918ce19cc1f695f328ce1a1c2a595488ce70fe489c8c310ce6003400592f11e0e24b446888fa9a4f14e47344c07801a4fe2335c23d01b603ac0e38337053e301c5a5887519fe353c3358dde980f0a7c143864f202637ec693854b0a9207649ee423d980e071c35b823d27da2aaa11ec0db1cae03ac37881c7066e0a7c7f8823d1a9e076c8a180ed1fe20a7c19b854321861684a0592d725b20b6272bcc0701b603ac37881c71cad42de54f864329f1395e5558a7914ae239c5524dbd9c52450a603c0db01d61bc414381c7193636f43278543180e4964a3387ff0b52445c63e85869b7b036c0e380eb19361bc41438dbd18e2395c2534cab943a4d84655467393fe19cc834c3411fc30a8c6a74e57868616bc06281a125e538fe07b80ac9b7b193c34394f703b6076490184d11c7e4f0c6de80729c7f1e9471f4c9b8c9e0a1c19b829f1bf6404c2a585490d0e17d40ec803516b9182e2309192847b0cdc72b40eb847a326c075414590f2051443a860b225609bc85b4c9b8a86036c0e386f91667169464d88cba33615fa144d5051c0108e62248a5681d708f40e380db0d6e03ac861931881d71be42a180db0b4a15fc23884750796326c9ad90691e361ffc46580eb04025414389871904720fbc1388289048e092416e423d81b61adc11e8a9114ee18ec40d8ab110ea1dbc8698a550b5627745e18b33142508f60e3823d0ec602a47f0928381b6449443a8d5921722cf428386f9252a16ac94155d5a65e29a452b84491e453f860e3823d01b61adc37c9563263123ce2d58bc2847b036c11e8a2115264494a768875146e1e5c3ca95ab14122b944e940998e6a250c479893712ee291c5008a2f013209d47f055d39862003c006800b002e23ec4a1892cab570fac842919716b9559653494419286295a9cec0cf215d23be39a8a69190a295a11ed32f038e036c35b86f90b5655948928bc1178621d4996876f0f2e0fb40b58179271651042eb823d11de289c8cf939c91df18ec42494f90e6a559c42e888311de25cc4998a33013227faab3c9cd0ce228c2ab2c0db038e1be4ab1927b2ad1558e2d58bc0aab75264509553590f221d43ca88dca9f327645998a0ea9db21e443a83db07ba1e54763c00b2bc5331e3ca92009963558c51141c79962071c6048a9c9963036c37681c718122a4c31d8ab1101228b43798a5713be1adc53494f3196e514c6638cb113f5331e7ec933b14d22a4c31d89df24f6331c7634e478632391aa73c28f2acd53664e78a3313d60c7c1478d66a98b27344f48dad146152762d78c04a4f72f0c19b90690b5e152c2a4927b19fd331e1a0929d198d50ce4e68a0329aa27a4a6289aea78f1bcc0208345034a16bc0938635231a060ca9a53c58bc6032a9b8c58b0b2626ba991c1a50b5e049c8c681830839331e2248b4f198e156293dcf0523ff06bc01b51f9853e4c54a6e5069866e3c6c14f941b0ffe450c32d95049fa711a466a4ec7a646290a72bcff119fd071e06d86ed038e1bcc6fac6b7156237ae52b8a9314d233f6ad58aa4996f16846034b6b80f201742ef84c31a0d2c8e51589dd2ab629020e3c0db10ea1e343b7954b2baa21e437686f30d6e071c59183eb26fa31cc6d292f10016206caef4b238dda1dbc71b86f30d6e2c8c37a8b6a995750cc4fe4c8b852a28248db8a0096d74cbc71b8a9519162a6a591d32d0ede368237ad32d17f233f20e3cc3d07ba4cb46d292f1001a002c00788fb2366233206dc097038e036c60485e119561bd4236c74b10d1112e3ca95588477091c126841e81b7025c06d823b2936071c8818b6b2ab2449204cc2950c7614e4332844b08861a4c34a8e9108da07c4591809915a92dae04b80db038e08ec881949b224a17361ed83dd11ba0034005800f10fe005a11dc1c71812025a0e3c1c7012e08ec81642e38ebe47e211dc0972bb2071e04b80db038e37d476395d500a21adca89823b05c6275452f8a6f1bd6282a171d51305c622045b585cd14652dae5b589ff0b9b4ea42e64b6b8b9a4ea455e8a310b1a32da2e6cf4906a632da11dc1c701b61adc04b8df52baa3b1ca89823b05c72a6caf38a1329b2277211dc09701b6071c6fa8ec72baa014411d89d514be2934505957d06362daa11dc1c701b6) (ReplayFast.packedGroup 6 0x25645448a6f13e227544db95ef1e7a293421e85ab22f52566ae88897066e52441708cb712b2310e77489ef13a60a3c6fb495981b620e4ae88897066e524465b94d92ba2225c2d58589066e0cf49978cb70612036c40d955f134a279c6f689c2912f574465b830912b228849b08a1713fa225c1a189e3235635e44e34897943a288c06d89a9215628642d5889692b3574418489591472282c53783bf052a42f44db8343196125669968c43146e28244ac89d2a79b16bc9e64c439886322e06d8838912f14cc31a862d02c2069c03c8896988718ec424932d265e574465b80db18863184af686bd08923024aea4c43a65e16242d588490b5e474431d95ed06124cbc8928875077a1dbca198c43191550ce85e902b140132de52f94c5067646d41a08345140646ac40e9433196e2962a62ca1b01b620e452e85a10b5e46dc19b94c4abe326dc52689d52bdf0c9401455ed9fb22b4c50a555fa922557aaf1c4491e79557e147955eaba3036c41d50c1877e4302ab3c30b061e26aaaafcc8f23a326b481589b0a36f28c44d794eb14062964860c2952181467e5118a1b144228648cf85749cfb0dec73e4f05849a018257bc29f0a96152478291ff15ed40ae31d84490d7a46dc81586650ede4742aa2c09d02ae031aa7dc6bf1a1d4ffe1478e2ca72734944d4538b89ee13bc3eb52b38702359a94ac6cb13a52fe66928bf9135947364f889e9239a27ba8c5d18b152d4a0e9c98a26a3d34b5c4fa50b7939e3ef682a8a709e3327bc39389f29aff35fc009854b277617520e3c24f10d5036e06d81c70bc2327c17188690e962e74711c15902be38e42e885010c65377e07691429b13291440989e69a9f313c1718d1c838f036c0e385e1193e21a483082511a0e397c1d8876702b2057c2e8863309a24e2c29a4d07993e17847de890f166213c4a8f8d06920f277c82a8aa48ceb295c7ec8d22838f036c0a2c5e1193e21a468e84eb09e2547c1ac40eba75631241a08fbd074e2f7c4839295013f093c913809f05ad036e0758a9b1446071c54b80db0d6e353c33a89f107023624378814513aa29bc6ef9125077a21d43b7826f1c462a543948671147230f489c8a0b1c3a26da711c7951b4a30c451c8de19106358a6efc30d063e37845054d899a9e449443a826f0ede03ac54d81c7152e2a2439a867513e21adc4ea8671147230c46d290550f2a2a5233acd4f01b603ac54d81c7152e1adc6c482870de205144ea912510ea1dbc1378e23152a42e43948b6b0a0e19c451c83412272574494e80610cea377c959809f813e031a711c64f0f2a369424495f318ce1a1c0ec877a9b13353c0758a9b14be202c51181c7152e2a2439a91251b121d8c05492829b1321d413787951b4a0f746cb8a389a9f03ac54e4b53863242f2599c70714710dfe4e58d4f139d03ae0e380db16661bc41bf8145050e03ac35b88750ede3c649968b5314aa277453b8e2314252d4e0e380db16661bc41bf814501d60a1c78c932d2356449443a826f0ede519435b8b53279219cc3d08d59216e362489c850d0a0e574468385d728ba36848f4838127fd36869968da0a3d31adc6558d252ace26b2655ca45140647a45304b5381b61bc40a2912510ea09bc14387950912319c5a98a19240232ac0bc85af24692d4e89288750f2a53ec32791ab04de0ef437883812a8a0fb4af981790d0e48d40e185af16a6273c4e28e1d13452d4e5a9954d861a0c944d35545986244e4006800b2a8a3c1aa7dc9e3138627848ed8ae513c93c6661e80571e3228ac5548a6714aa277453b89f929f62904147881b06f2559a78ccc3d10ea1dbc89283bd0d6e3c64aaf95652bbe206caa689c7142e4bdc51255dfabbe273aaa6c6b71d0e0e041478d892bbe578cab3954c9b13272c4e78d8913ad578e1c0828f0d6e577cab38f79145d577e51992f714e1559e35b8df708d2362c4dc4e879d0e559aab2c9c313e64bdc4f2555f90ea44941f58b3d04de1e546638c6723be4df4951800b1e0e0a3caa2c92d1bee2322a7dc8750f2a4542663c87910ea44b41f58cc6a9ef465c005936c86ff0dfc06d8b330de232da1bfcab101d6036c59986f10082071c1bf94f70bea55a2a7bd1ab13f64ffca7b8a68a7ff32ac50c45f58b5e06941a2923500f246321bfc1c701d6036c59994650bea0dfa78ccf1913e90dfe5348aab14f227ec9ff8a2d0a72528c99d86f100820e04a7b8a5713be514c52185af067a11a418f8277080a0dfc2b445f581b627ec37880571e320cec99d82870d6e29a453c93ff29ee271c50c89a908d202f41928df71b160b041bb8a25038617d47d88c710346107421183d5050953de1c08e06a7ff0a3c5164f19944e298c4ec94e7137517d6327868729ee17d44ae87210e3a13443d283d52006551417f4d8591d627ea599c1c701b63c646c28543166605162a181449b0b03ac6c291ab1e32503c0e3932d27fe2aa454889dd142627e418681ed29f654d47a254fba0aa2a8a9ffd1ab2ac221249ff8a5d141229b429c8e43151653b433553ffaac24cb48d586b727fe1cd4a7d87350c764cb44248cdd13d632f44e754fb93d253e665e89cca7ff18ec68194f8a36746cc50c515f9092457a6c2cf1901d6503c0e38c3d224a0ef443a8d85152227744fc9151197a1e5480e4d85a7fe2a3451089d313de361451b53ffa9f6)) (q (ReplayFast.packedGroup 6 0x4ab28f4c2a32581109626e842486c30d84a955043854247c278ec175208515e62bc8f1c91cb10ac472404f84a2013a8cdc083010a10127f1c74b1fc5457e3ba8ad49a230fac9004cab887a342a1fbc28f07ed026606d80991956344462685e1028a327c4348e5f11ea05640af88390ba218cc2d584d10a6943f63fc85491685437e54e93ed0d8a277a84fd517141541ee4d790c11405409e8608a149d5713ac3b34e238b4a160483d857e9a23026467ac5e1028a327c43482511a0e397c71183b0995f2a4c35c93ec99570264a1b809912164eac2f08c9f10d2397c566815f02b218cc2958e38992328749c989e28133036c5b78098986b20741734237846e1b2c36189d8846f294436289ca8133036c11b8b7101312e9e275868091d7076487e467389e61a0204cc23701b62deca328237013246ac3398a9b14ce29dc509853911d62ac2339c0db128646ac64880db12864cb43398ba71446278c4fe89a9061e03544e38bf983da30425d3c9fb01b629a48d58381128628548e889c08ce719cc06d8943235644946188875107220ec1de83db081e16ac61a8ba70f2a476c78390a31f512e9e3b79435109242e4a2e85071a224cb496b8ba71a4a26dc4dc864317f12e9e6558a5e8ce7036c5d386729923296450e8a0513d626c41c08cf4974f250c3278743202e32bc34085ab0a66427c973467381b62e9c78b867314592e9e4a191ab224a30c4620883b2a96003400592a3001e0c248ed8f0721d624b2475d5352792390c551423781b608dc5338a770a7223ac53b8a9b22a63c0c6068b2394aa409c50948eb846e290451589f906f20a3c53380db11d63d9c4ee8df7137d23ae11b88d994ee2a6c40d8b22846f036c46c8f030132236411b95688ce74cec54e8aa50c8657b211bc0db224a21d4781826f0ce608dc1f648d98132036ca328c9111b23c5ca5190df1ece457c47589a91436285c4f1832107163aac3278349817a163c5d3834905753aae5138eab144923aea3288d901b6026486f8f6722be3244a51919b13f6193c7b38a6911d627028cdd465196d437e46c9568998f31645124cb7a94654c246ccc910132036c8928875107209bc2d5867307d630d446c8a39147a28cc5178d7508d21e5486f8a3a91b3026406d8c910ce620e42d5912510ea09bc1f58c350b5e1dbc65b88d914e64bc43ca95de996f21d43b78a27198e289497b89c691b30fac43a826f01b623643278795202a477c6398f0726fa24b400b888311d523663b790b90a0e143446c8cb72056175c8f48d252ac940ae31993750ba132de4dd89b925ee268a46cce8714c519ce06d88390b56449443a826f0ce60fb432795f30d021a0ca2688d89923519404c80db2056454c8cd8f67202e457c6488a2314be28e44f88cb7136d457e52c8a1d146627ac65b89b09923290c99d8a2d28ca324453450178c9e1d0c3408683289a405a648c53929223c5c8af8c9113f5457e4d2828f22bd466e06d919aa56716bc41c51d1861e43aa8cdc83b107245ee2d78346a2bf31644dc513b848e1f5a815c0db224a21d441c883b2a961e342d7834707d64df48ef8c7325463c1c6ba800b125a002482f5027a15626fa7f2c3791921246632787430d021a0ca2681db03b2480a475cf3d123223aa6bcc1c31a91322e0ec8b4298c3540446cc8d90e41310e1a1902691df07b410c434983863f9211bc87901b620ec43a878b0f1a302410183490ff21ff42a5854900e2076447f823703810d260bf94690b9e175427484d70ca21ffc164868481330d2404c8a7711de2ac25bec58b103640aa477c09915362a4406d88750ede20e42d58897a1aa2952335c543096f16841bec5812336470a04cc09906931684645409986fa4cbc06d8099096e2a241a48a6d149611a454686c3103623bc6c594ed15150d261a48a92896f026406d84b7144628b450e887506921dbcaec44b7896e297c04c866b149a112406d8897128716bc7bb489794de297c06d89b71e7a2dc44f8466b81b60d2454e44b78132036c5bd809906fa4cbc06d84b7233219ac421834527ee23bc892887507b64ca428395d28cd74664996863b1092036c2d793f72bda21d43b78b71235657748af894318c112de04c80db0b56210c1a0940b069316ac4218345239e44946368c3107b644ec99484b70a4e003c62f409986fa225c04c8a89151a29b433585ab14961b0c1a491d114110d262d789b5146e288414a8349062a4f32335ca21146e0dec54480db108619ac1708f031885026606d8099144628b450e88750ede43546bc409986fa4cbc8bd8b7d06fa02648cc91d186fa519c06d8f03224a4c6443a4f03866e20ea04cd32d16fa225c1be932f01b602642d78f0281334cb431d884927ee1ae4af6912510ea1dbc137809902d60fb28bdca971b3a28e2864c8490fed3c0e421834321924a0a65bc37b19230a3c82f4b7d8b56322a44bc37d265e286c52e8a631b3a28c21bed32f01b657441848cb7112e0cec8da8341068a2dbc8d5837d144227bc64889b486fb46ac4ac837d13c6271c4d495ef14310df61be89eb2566273a1bec63b188a4cb429c934d23a250cc9f28b7d1e0656bc82284ff20560f244e5837d13cd2566af889f0912f036c5b795d1196e036c44b8337067a256451089e3138e26a4af78d79a2a628624acd5d1112e4a4c19e8337196e) (q (ReplayFast.packedGroup 6 0x3ac54e4c298846098420e40eb81d64cbc73e933b1fb230a264dc34116f20a7c98a82ff0c42459c9ac4c299526285431d8ad2923316bc8c648ab813217ec51680990bf652a46578d4f153a02642fd85f90bfa326c3218aa5123255a419b88aa92332a9433086ed1852246264dc0990bf6562c5348a79267617bc677833718ca4efa455cc9b11563d9c57b4c658b563192677ce7d19de2852657c0990bf62a74a5480990bf617bc67e93ab0bc247dc55593bf11e632ba67ec0990bf633f473ec849156133f604c85fb19fa528c9978aab14862ac473e8a9299fb533404c85fb1f163c0c35b86f324f62ac45498cfd14ad533604c85fb14d152a604c85fb13f5231e0f688c6889721e42258874a037193c80d40eb92ae03aa8dec28b237a46aa864c9b5161e282283ac3050cdb0bfc15580f2847b290411e89dc826304c433685fb0bde2a74534863b14f22a4c823893d14ad30a693e8a93154a1d0c614466d826217ec54e81310bf619b45164cdd927a2862336c1310bf64cec14790c90bc221a443694a912ae3134485890f0cda4f5c2788a6920ea33745238a7314da37c453850758b5641d2a54c5e110da0ddc534828f14864c444ef8057295153163618adea19304c42fd90c8a8d316ac29991cf2311037e0d283450b5e3e9c020918d0252049c06f9197019609fc1ea84fca1930acca328a69219229e29f2ca4327ab36b44ef53119486417c4e050c98a720a3c99d90c9156130a637985331851453e51b905f1369438653892f120970f6c8704fa7868a16c48a74f3387b6337a683c00b001e341a769c00b001e003447d4d07801a24b25bec37920bd1c063278743270d11b61bc94d887ef0de4147905f1b5a268a161c6f30b6220e2098c5b501b6026454c8a29051e0b0c09886390c76190c5478aa120962ab41c083f70e0233ec61e8a1108da06945be86310c660b1c2d693110d021d3429a8bf18a0e21d2380c09915320b0c09885b50c762a3c321904b155a2a8431c8aaf14520e0453288130e012df62f192ff18e23b4caac823b0d0511b653291d113790fde31d864315422a3c51485b520962ab41c0828f14ca0acc23693a9202d04c6161809902622a3c4ab83f68e0328a4424885f0e4a3b4caac887882630b0c04c8a2901b604c4176cd07189104c6330828f14ea299429c8813153225549ab8997121a2ab442483810e022a9c5578ab70e6a4f9439c866510c630f42ee854f1422223c03e84ff0792035c17681f117e204c456a470194ca29d45be8a53275211b64de8df713b50b0e04c8a9905861784380863b0c8611b454747018586178404c8a29051e29d4532853910264d5c3808a8f1e6611b62368aa09e67579451447018586178404c8a29147e0de41478a7514ca2a6406d8fa7154e1c045508aaf23021dbc3cb87951e66507c529930d20be26f2986c5ad033618c2380c701205a2aba7d3c5e106f20a3c5be8a530a66417c31685ad13790b0e04c8a9901b60fdc31c863b0c862a3c55082c323ea3e9ca4d42c381322a641fb863b0c8e19145148aad109228fc5328813261a2a9c705808b155a212416185db1b1d0b0e1bc828f12aa265c48682c2a61b026454c83f70c862a8431d8a8f0c72036c7d38aae8587204c44d804d1116226405b82bf05860c7c0e94fa78e861dfc43d87cd0e363e9c299944c87ef0264532881326ae28a4556884907ed1ce639c81d11699006635f8018a167191c8595267a32e4c32854c32d21512bde2a18af69bbf00446ef5265855e499a74ec88324c91fa61f487e890cf219c74e5225874a48928c8c6c52891461602893d4a2fb201c8c850d387364612680c78f2b9619548be8bcb10ea18548694bff97fe2c1494449179a02245aa33c78f10ea17ec32a860510ee061c869cbc50d6a357c1338723270e13ac0964f338d9e434a00ccf33003142ce40f90b28693204c1a4407d902201f2918c59f2461444e028911296fb203c5be545d903e57d28e9c14923a550dea9694cc9feb01447fa4f3580b6567a5c4cf3517110ac679a82b0a61b2f5c9865435862634baa19c3251a1144d602891349bbf0aac6ef542d8c4656e28fcc33323f14f1e9e38942a0c3013c83052678ff6499a932c84524c916de15085b6a8330ab4a0c539180a24e4298bc0512a814b560289316983f014460f47e98f361fa2934c23124d14a960b292d490cf219c95248a38e22228a91ec05f2479489602d92249fbb20447ee50938542424a564c051159137160288dc4a0bf204c82f50d1801e4342a05c5fd2be54fd613795aa8b9b173490d53ed879e4fd29c2c81b27094f9640493e4a7d7017ca6953e1830e50b29e6c05127d54ce60289338a72f1524a9d5375855a4e5a95cc643257146462ce9190a53f0cd494f4db78d9a36da852c81d2149485600a9214839b00340e6524b8dd2492a922c05124892c1e0288b06a2c701448b14c0f80a2303a75ec0511d7935560288d5487971ff41e54bb38ff22eca98cc75d20cd2fc64248bf097eb01445fa4cd38cb2334a8f2c64d23c940ee35d903a9cf7180473d4e2f80a238ba8c2c29f23092596028896492db01444b64be383f62f8a694c0511a512bf60288afca5af01445aa52c180a220c2417c051105d2cfe0288b3e95970144565466b8bee19aa562c2b315894ab63fc9514a5470ccc9f051f18c02) (ReplayFast.packedGroup 6 0x14dc3fe88d72992551494b834123d14a5e9bf946523772a747abcaa51eae27ea47dd36915be291246bc5490a6e4a5c826892d11f624c446b84690b1646ea6cfcb191a7a1ffc2e785cb284a0804150814702820dac6cf80612b524bcc8314d9f80be13ac47c4cfd96320a9c19d8eb319fa534c5d6854900e206dc984408d991a4b340468d9f0bbe4bfc93893832a860f441e7927d27a21fe432e9628a7a358ac9e85543a5fe4e0c74786ff2c51367e0468c8d16320b1c48e8d9f07a20f3c93e84d12c562d026cfcb19058e367c48e51d1851a4742046cc8d2b1255dc26886912b7201042fa808d0a6e1ff4a7a83d1079e4bc47d48ed32a863692abbc2c71632193cabb95cb0ba15626348864f0bc64bfc6388229296e52ec2e093dea9bb076c1b24c8dac3a4b34a6e958927ba32343fc87fd0a92152c48e82311b3e2ec41fa872324d21724aca4d9fac562e1a646cab1201258a41578b190ffe175c6cf8c8cac53247432d84d3058e177c22f8ef118ce46b42445589a59a5374ac493dcabdb0dd4183962929a5562615392cd29ba3084ac187f90a96247411895892bda1344391962b8ede2a7453c8a5721aa2a4aac4c54b123a1fe4acb8e8f02821724abb95dd066e2bdc37c8f66ab070a9c6109009123a05249cf85d509a257b2a63d5fd298d5376b1592cd2bfa560aa64c5d1212e0dd4a26822b0362003482984c30ed133f62a484870ffa2c6467e81410b925624a6e94c90a46018422b822503ae0db41289052a9bb1ff4a6e94ef2c530cf46b755898a924f8cb144cfd8ffa2c642e8909706ea562411581b7001a33f4a69850101e6043c319562d8b5e18b2759cd3d054e33dc32881111d6558ae327962b0bc64bfc63894b5297608a4a5b8d3d09a2170426995cd273e01cc3d2562b8c9e2c64163808d2c5605042e48c712aed58ae04687fd0d220b1c22b8b190c9e58742e884d10a6a58acb1683f5270e5654638815f0c5e16bc253562d8c9e565cabc909706ea1c4447c562bac564fa448e562bab2e58a601a94ee811b0b1c58c864f266a173c94d8d3d17ee0dac3a7808cac4f013c1b956258d0a093c34053dd953a4f748cc8a929b3f0ddc6cf503f82f201e49c0903f0c5d367e5218aab1b3e2a4ab11c2af17ed2c8e53b8b231535588673e8147273e565c0384e7d80ee01e473e561da59a586cb0e84a6ac3f051ca9685cf183251343fc8ba6ac3b16bc03c819b2469586e0a38077054e0f8467e8375212e4e7c1b780e325fe51f4a948071195e06dc60c8979262b01741dd52cd8bc2327c98a8397074249ac2788b310c6618b4a9685af034d426654e89df213227ea6a3ce010ffe351c966561980ba016c3b6561784da1c8a08cc2af0292002c056959502c6046244ec905129a263c44e561591fa25144c3889cac2713dc3b45611807200d42c3560f8b4a150c2bf858108ea11c48048543295e54145d083cf23a558364338396847b08f451555fb95362a4431d95faab7f0a845cf81412b2934f63298d3cab2b56fc1b94b458b0215fc0708471022234f45a2553b8fae1f341318282a8b310e421a94589bbf54ec38f46098a860a843ff8609066e377c67f81b52baa1944a0d8ce72a8a5652810c28d2041582e53389bf13f22a444ee95ef14a958265338a9114aa11249a556078e5e27cab02c0ef232d51662a194590ba940261569008abf71af45a755f38a8615fc2c095f308ea57eab01c5430afe160447195f09c5b0a347164c0b8686302a703c3791c0d58065ae8bc5174957fe65e89c6abfb08dc54b89d50dba2932afdc463235317548d485ce920f241c54955f9a0aa2752afbc30b0626270a483c9fb120e2aaa78ccf1913e932fe1858cbeabeb058c06655f38a8615fc2c084312be3118c2ea55ed87be0f8493e55e5849a078aaefc5430afe238c2e555dd84a20eeaaecc251166d3fc61268ea08c130a9c7f880e7067a3e3430493e9228550f6a1e9314abab00d401b8302aba716a42a18ff101ce25d43048af10b055746673836cab8f13449f185d29eeb27ec50a89df051a3dd2348d5c70d21572e0a08c708d23193c3a684cb0d224f8caba55c78e9a513aadcc64f079a0a9c19d8c21202a2eb417f80351d32563c1ca8c70ab573954aa594b125e1567e8c88a8a88171b14205552baa562a72acac2d506e54c2e150865d046255249858781001a051c1b995c7220955960a487f9191a54ec2ea555f87c203a45d255498f0608bc985554199ce077c1268b0caa77132c8824b378eda496459b4f658eae39d2467c6530ca23d9400b891b119246444674f3180ba3cc2a9ac6830d0a13d41b28f3180b61da23bdc54b0a92005c48d904d119246443bd49418c9e0a840ec8e8485a30a844a081491e6216dc16880acaa63016c0ed88feaa572aac5528a152322277a6c9c34322311a46327874d09965404aba8d930d223e942ea81492aed4466150910522320b640ed80c500c1545e3a691e2aa2b1a1c0548682a1eb552c8474e2797ae003c8cb8fa921ea389aa76d097046953661a3883aa9a70a9c17f54cd8dda406aa58c611294b0f9c43c42e3989e0b8c93553bf806200b4857531590d252c4435516787ca4e541f3800f2a913e2e1f283e71ae939f626983b499fb0a9c8b683069843196c6104cef89a25654a524caf89a608c403840eb813217f42fc8c9b0bf6)))) (q (q (ReplayFast.packedGroup 6 0xd7402784eb0ba137aeaa4930b29e6196c8828b0d00e5117e75387cf220a478c586805b24f509c603d84890cea441429882710bde129c35b845f1a8737ac9d344a7981a129a33ac2a11b220db40a0814919ce2e7a266d295151110e6481808d206e015421c826904de09b49cb94d88873240c046903700aa19d421c890300f61224046903700aa133430f883908be536402a8e37120601dc03d82a700ae531cad98f15060e079454e8a7914ae429c4ef44cd8872240c03d8489011a40dc02a84cd08be536403b807b206e0a9c02b94c72b663c54183826504be0db41ba8d430fa5117e11794f308be497cae68149210113363ea87cd04ba09f422f90b10ed6577427584f506da2c343fd87fd055a133222fc7471602117c0a0905921014e5e15395ec9a8f35bc1ba44399206023481b8055087219d61ef94d88873351c481807b0912023481b8055273e09c49d8908129b201549cf890300ee01ec153805701e64e5c1838cf703ea197c21c85cb0bae29a4a22867484e301dc75792ff044209f43e98271009e3a641b682a70401351e481808d206e01546a394d8a393189441c5081970e319c0394d4780ee40dc153805707be4e7c079830704ca097c1b683750f9e350e0a095dc920701540468d43210247241508af712061efc6a383f5273e3abc2ef85e3220a57441b24d478f7202a43df8079299212243d38179261653cc6338633220a01c49c192fe9207023402a91c915ee350c84089030a6214ac3e2927d220a0a840a395b906e6178c97f8ce7045236cc5cf49038542351c48183f5273e534c75787d30bbe178c97f927b849e0d92481c2a100f2240c0bc86330c6a177c2f192ff0b5e20dc6d9836503aa4eca481c1470542534c6c8909706ea1f4c1cd92ff120654b26a3d30b29e6568488295790fa6566c1fa8283270601c257bc2a100ae49ec19b8af719fe33dc0da8d46a39302346a19081239256a43df87b92b7e0fd403c81790f4e18cc31a8e7d0bc64bfc2d780cd296a40248e98070ab7f023481b80551a864204ad487bf00ae586caa1850d2056175c2f181a70c6a162453486758cea2a4aad4c08d206e01546a195a929b156e60a38b192a5a30642e78caf0ff21c72ad4d037054e015cb0d95430a5656e43e982830492016c11f95a8ab7314ac81b961b00ae0a9cad090b128ae5774ad4c1a706e618cc2e085bf29d233dc21a8486a393023481b80551a8642049cf91c90f7e532475792ff0dfe5364153805719ee03cc18381bb03fd4726046903700aa350c8e494d9ac1229a45218a93142a27ec4ef838b2bee0a346b34eafac5a3abaa2bceb51206005400693e1890e53a28e4d037273e0a9c02b961b29a6550c079852b060e3abc3e981ff009e3a626a1c5ef0bf217f46a1508180aa023481b94d91e0656a41fa8079028e42043d38e7d2616116c9f0807128ae4bfc8829382a1030a8497e8531220a0dcc8e4824525fe42043b555a9811a53646068f030542015481b939f29a656a4a6488d10a563b3c3c08eaf21624bfc06393eaab530a8475387cf220a55e43b590b1049e2e7aa6cd2b329b2023481b80552566586caa1852b2c564bf2ac4ca39146628bc86a8a36aaef29dc54d88971521550e783856b1d8e3b4c68395ef1ff9534e141823f04920db2a64c0792c421e9a846d2ff28f941a629886251831367e53c8a1520d227ea613c0d51ba1015604686ed1b3e01542fc85fd211a2344a648c27176209841338bd90f9e1d648f14c27a9a60504aa2876527d601842988c2717b1534e1508d9106ea441412e8bd8a62709843ea508da6260232759c0151f21350e9788ed31a0e162c6a14def94d229e450a908d138101566cf808d0dda37bc02a807b0a560fd49cf93131d5e177c2f192ff29ba5362757c6332736069c2e7815f1d5d01560468def1d66367c98994d311a201542ef85e325fe36cca6e405596320154adf81d903b651f40394055a20a0e6c298805491a34bc47698d071b4a3ea44688f06a9a74c4ca64c6ed29b14c4e37692b29d6753343a1944d2b3631a422b85310c5a16bc8154def8dda01e403b88391bde587c3d385e30c4a1d943e64defa99a39f4b10944d18d24e026cfc08d0dda40dc02b8f03107220ec80b8589262617bc2fc85fd0c32350c1ef94c71d66367c6f78118a98f15e49cb4d9f854e33dc75986510292367c5a84d439a86341a989c08d00ae1bb481b961b262601ec29592fd0a1a40ac2ef85e325fe1d943eb82471c9623fc217c42f08ad4c4e04690372c36015c98983df24f94c4e9cf8eb301e64e5a6a1d2f11da6350c6d2408d811a4c4aa35c0eb14594c4e9898098a84b09ecadb518d868a06942d78041231924661a281a512314f760ae8422a7a3068c0b45323868a4c8a9accb79079a0cec310842129a6097c9ac53158c9e08a46388720a5e716bc94bc6f9107125664ac8a88a0d338744e04d9f89ae425c98a408da626023246bc1a50b5e18c2046d2cd11ae02349ee4cfdac4a1a042758060991b0d140d285af0245235e0468c8d11ae0f34a6348d791ae4bfc2f185df259a02349cf86ff29ba3acc7ec929691af3234afe8041011a4b3458c8cfd07a20f341e785f51b3e14dc46b9069252d367e58c8d3d0b96418ca354cfd96323234046879d259a33f49798d3d1b3e194448e52f3963201042fa80f51cfe) (ReplayFast.packedGroup 6 0x1cd481a41bf80aa17ec04c88750ede44941f383e50cd606fc143954b2b563b4c76390d51b490a1e02a85fb01324b340df932f10ea1dbc89283e707c6435c33592f3050e0b443ca850d0a0e38dc80e902b0bbe178c6bf8365038610e4333842e85a30f9c1f28ed31d8e369486a92f0850f17ec43a876f07ce0a1c3ca850d0a0e407481595892aee175c8e6918b110636c20dfc0550bf60264892866b05a206fcaa586ed25660a1a168c0550bf6026489283e707c60f9486b88750cd65274468850d0a0e40ac16885df0bc64bfc2a594dc837f01542fd8099259a44941f390d710ea19ac0df85af050e1e54286850720564bfc16887fd0a924f8c2df8c6903ae0894829845f06e50b462ea814906ce129c3ff428787ce0f941de8ffd295a389a0dfc5fb0cd644941f1932d07ca435c43a8839050e080c0df85070c5a4bfc16887f927c6075c9a142d18a1a34f42ea8149094e46b20dfc3e707ca0ef47fe8f8b1c4e36946a0856a8323140c31a41319526277caf789c08223162c72640eb80be177c94d405580aa17dc2d0809901d63e8c5bc96032c1e57ca075c0550bee02642a191c3022203ac15087ff086a1824a9582a10ffe3c6cab2891c822317dc2a185a10b02470c7248839107a577c47186ed25fe175423d81112c06043c31a852b0f8a1f2c57893db0ffd04462fb85432386392447185d50b4225d4ae98af1273614ac31a40eb80aa17dc04c92cd0a8616842c091c301d627ec088847508e204c43ce95b300720ab43ff81bf03764c248cb819107be54aa0c8c2ad17b60db41ba82490a4904c606785432012560c48e93a1142a2e840709567051a36d2088c0550bee0264966946501d6528c2d095df0bae04449bf901d10ba2ac2088c0550bee02642a191c311c617540a485a12bbe4bfc23d80eb08c24024ac1891d27425164391876f153a295c8d88a9281d7150c2fb91c30b4234f40758b4508e2388caf99623007103ae2a185f7238616842c095df11c6178c97f93150baa052408889752a550156410805501d604c445594a906823194a3540eb80aa0b440758fa70de651a42fc9047236903ae168805501d60a84773839106824fb49638c6508460b6467381a52a8a0dca075c2d100aa16ac07583d1079e49f42fc852728d903ae16880550b5658343e480eb203a1dec41c40eb85a20154b0687c901d6233c2fc927d045e064439291530ef71adc3bd4191811a563c0c848cf80aa0b448a986b70b5658343e4939f157249c4a7a8e8f123a36ac392877ba692464c54d42d180aa16ac5dd82d08d232ec498983f485a3240c58682d12a5650f4348877b119e44143b6805b270649ea467c5df099654b45a88bb107ea2d04133891d0cb61c8a3bdc2a10ef6197432d891d029255942fc85fd24fa2ec41338ddf2b291a4632786910ef61d3c97f91e3045e1c44a9683f48ef74e1ca5b8af72b3a0fd497f854b195e54b2168c90305420b4433a8377073a4414a518ab1265e3e5c2ef94a309962d443bd87251556290c54989df1ce61dbc5c38c2112391dee2658b51289e236c48e42d1961a240c02a8bd90de20a846218c650ef600442a58149212e0b423bdc2e30542233c3ff877b03b254d25ecc6912af12c3648188f300a92bde9c394b707ea4bfc2fe929a95d7565458682ad00e5240e3e489030f92178443487252131240e9a48ab08f93411c02a462babea5652253c6510ca601d222fcf312bb903ae2fe9620811b0abc5f240559042023402a8131013222aca5485ef1c3e03ac064ca1d1446337450d4055811a015406482a11dce0e441a082d908be0f3470f84a709fb5514266cce706e5129e020932288bf0e44575841d034a5512064c055011a03241e883cd079e117c21c84a688bf1bb48c6845f0a5617e420b82711d9e1d643b292ff034645d222fc0df1a0d105e29585f90faa0a0420892ff0c65037e78392f11da63ff47d4856b01aa163c05e830f029d032604680550192105cb1580de887331142668a4a81bf023402a80c9082e01ec03b80df08be10e435b84a7953a29e47e98a5688bf0cec9ac8bad273e03ca21cc27f1d4e1f54adb862b1071105e13f86ed17b256dc0d187651d5220e2064c08d0192015420b962a885f29b45258a89141250844e944178dda405c3d3852b0bf209c45ec8ecf24e23a8c3b2427185024bfc319841710750326046903700aa032402082710d6e10e422f84a702324e7c07a8e7f2a8613f48589457085e49c41b682ad00ea418ca74846119a910be02f85df085d13f6295906701524bfca3e8633090e068cadd8060894f4f1c2fe891888bf0104a79927129ea4c8c3fd87fd023233bcb10954288730a9c19d8057175a0bfc6b7916c84e3032481b894316f604649cf827101ea39fcaa1852b0faa1f3414092ff0ed610bea3e84c327c109c608c96212a8614acad087cc823317e42fe954281933fdc3768943202e0324298927104e21f3c08c828112ba0774156836c84e314c493887590eca1f2497f81a3028213f40b441198dda392c217868281931f543e682810eae1d9497f9271034605040b486330c6e107460c80c924323bcc2fc811880ab023481b8055120601dc21c82a115ee09c43c1826904de0db488285310bbe3abc2f784a70d6e350a138c08d206e240c21c805515ee09c4133826108be37ac6fa4f15a20a)) (q (ReplayFast.packedGroup 6 0x2a432a86590cae1fe4110827197b22472110d2cd00aa02a432a864d0cb2195c3fc807900f601d40a4939f0baa0fd4286850904421a7c9078c4284431acc179883a8153015411080a90dce1e1c29583670faa1f3412592ff0c6618b42e885af04e24e6a054c05504420ed403c92cd015200544ba8543094e101c37186eb185e1d8c020845b079a24642df84c302623b9c0d881d523c516fe15685df25fe16fc9388bda88b7116c2619271174d116e37f92fe880f0ab400a805506ca20ec41c81af036e16ac87e845b0ec619d4203840d04a60dcc97f81410986018233ac365035e0d9ca0c92ff11a1129e4ba80a9055a005402a8221076a01ec03c92cd094e1b8c61787631676319c26191050cea0fd45f283370ba20b5c16c81d50f3d130e2618c0098cf015411084a70dc60ed49668c4395622a4c4fd901d1556290c84889de974f0ab41b6836f044a05042e48c0100c12cee15692ff0b7e089437f837307ea09340fc9342894f02a400a801100aa08841da807b00f24b341b281f9035e0fd474c8b3b094e117c3414b3b86ee2cba4bacc430151240e24091c2807b149c01e40a980aa08849f183b5259a25d437187630152240c93287fe92eb015411093e300f60d9467b81fc8f3b4d3468545bd998229621dacc2109a21e44a4593e3293d088602a82210dce16f41da8015055a31d400681472352150c41d88390b5616bc83484830d6233140db837306ea101c0bc83470c66177c88243b580aa088437385bd17422f6401b908d12ea2cec1da84310f392cee373827d239231723cec05504421b9c5d086ad0d621e24354c7ff054e33a22dec6e70efa11341b59403211a150c59d436b84521d2438e422180aa16f4110801506d6150c3548ba70dc61bac2418c67001a508c9f695e50f39319e1568015002201dc1e887a30c112e9e3e58b3b907216ac24146a986d6150c11082ad002a16f402a86a90dd6120c59d879d284601dc0a387a32afe0dca3cec2ad035e06c43ce86b496770ddc02a86a9259a16f43718b2fa03a4cbca51937f10be2ac2354c221055a16f402a86a9165e508c03b81470f460dcc0db86ae965f0ab40d781b10d5e1e7657b836c8d530dac02a8543044200542de87cb090616ac41f8011259a1aa4997879d220a0e6c16790d90bbe14b4a1194371c6212ea3ced01d06ee0c24a5182ad26fe5794a1180770f461dec1de885f1a791aa62d5801500224b3402a84a708be1a0c34081d70cfa126497f815f0c5d0dae62182218b7a01545d392cd0b7a015459d86e30ec6376c5ec81e116720dac846805f26560e4ca2f8147276e08821b5d2cd294601542de8bd916722cec3718ddb03c21d8c80e932f26fe1aa43ff82a7156208840a3836b28be52e4a3e85cb04a610c492a422197b22ce43718ddb03c24b343b185d50b9e10c497f879d044252f41b846a9a59a528c02a85bd0dc64cbc9bf83770ffe2cbc2eb86a8967716f4966805517421f2c5ec803912ea10a421885d725fe0ed42ea8b3b2c4a4b343b180550d5e098c97f82211742376c63381e104a5319e03b83610ffd2cee1108ddb28ca4dfc12f8f910ec60784129932b06ee528c354c861156116f602a86a9002200542de86eb2666150c2418b3b001a1e4ca844b3b80aa1aa42de93330a861bac3718c8d27d208c41568011028e0dcc93486a319de070478a83992b8916f602a92cd0d52323411882ad1676150c5a283e107a2051c1b9837719ba16f46338f15289e4412633d4a300aa2d141de801119de16ac41f83091a7a319c4fd4d3d955227746b18a4099df05e40c183bd0082367c2d7903f278a04822dec055191a2d140bc8543002a00440df940b0b56370434186810b7a06bc31784990d61337611882ad191a2d140a3837302f2150c00a8b410d5a1abc93485bd090606bc62885ab195f12643174c8dac421f2259dcc430d53482c02a86a90dd61b8c35b92cd01d6500c6ed805b195e33bc0658b3b19ba1e4c9828c8d2a8533be58c93830016013c8c14cdd96761dbc3c9908f1aea003c2b590d10ce2005a59dcb3b09a63bc2354d2cd00aa2e84075940319ba2d149cf86a9006e1d3c269800f0f263bc266ec055174232be73e94d100e1319e5558a4313be2a4c39a8d6497b305245ec8b18988b01747724c2189a23082621c2ad16560152610c79116812f96286850919a52f6e112837297b357a46d94ba78a92152c59c4ba18a92152c01b4b458a4a2f1459e86ae961b56548e94af784de1e8a56ec54b29a12ae65348a5713be2a4c2248c551e4500de01b80390d6125d62e585cf028e14942188038807b11dc01e490388fa2b72468c3651d3249c427c85070a061ab2467c00f001a5842455c9ef051a2822098ca6914ae04c44fd46a9a73e58848c1800f001a00e435447cb8d621ab413687a28f932e1c3c9800c8d531aa4a8447c588e648523cec7a322951dee35781f7036e54cc92646098d6a54240db95328a4b1ac484286ac894f1b8c326953503b22ce223dc47308a2319a0dfc64d090606fc5a143678a1a142435643658d5e144435842d188aa49aa0dfd1ff0d6102662e88e3909ce2e9a02ac0550bf6026489283e710ea2cf43b790d7259a06fc2d58839107a1bc437982870a4e1e5431686350ec6178c05481a7023612ca143c3e707ca4e547c5800f1d8e002c847856b002e) (q (ReplayFast.packedGroup 6 0x203c592505d943237c45105059866e0a7c95f503f86ee35226a1c86d1a8621a26cfcd9f149a1b6454b503594b2298c52290e514bd405e0c1887c9bd737ac2ea5009a092510a7e9c7850dd21aca0fac3e903ea0aa41834fb792ce413c4b14f978daa2762791c9dd0e6a276278dc04f24753c565488bd3153530b653b89bf13f2284c1948c2c9de72b1455d89f69de353fc8f089a49dcb2b9c6d24deb8a1210c48d444c79ab237aa0a5c05d098e01c40a54eaf83b2414a754caa913ea0e045134ea388623cb274ecaa30c7a2a4273fc9f50d9a27ba73ed1cf096938fe40186cd26ed38c632b865900e5388e2c4940c9beb0f6c8774deb82fe21f26efca5514ee2f445484db5858e172c2e784cb02762c04a6d4db383b63ec26d8c335060136ae9768a389b3f1b043638a509aff2b9c54f41d78ca6075c3414d6f8d761b1c5254d5f973a0184437824d0d05350e735905c9a8319341b38e310d023cc467e4d3da51e20ba686c6d91495342e7ae882e99df1b3c5474cdd95521b345484cc18cae19640384c8d93a60c6c50440a98cae02a263acaa1151e1cbc5564c678da61b544e54999839e2662621c473096130be2188f109857120c3564c018cae1ffa5f2c3e924ed2f666b78306974f0c7c4d14b2985522ca25a8c38b10c12cee4068e9c967302bc8b04b2f8c864292575c3c715b642ba56ec77121e525d6005800f002d20ae415920092631d3c341491d947228cc51789c9284227fa307c60f17912346a1084690fe239a2253c6e7094d1f263088c308ef7120c29246ff96863e440ee805f08ad1a7e50c8a270dba271a348c36708621492315ca1b1432288451285c788923c7a2e2ca1d14364d844fe8e171351133639286812039130e3c98722806f0234a58808d00aa00dc3738e552a96129e3c2924c806f00dc893808c81ef0f9493b40a98f3211f43564037811a0154a3385fb224a21d45e492cd07ca1dbc9ca8f8b211e003c005891b002e1ca444180370dc602a201bc08d224a01542fd8bc91f160f94966908f11064e5400794670016246c39488750ede00dc32680a9a2ce39cc2b5408d80aa00f405486570cb219540468147030e129a046c08d00aa03dc37380a90c9a195c01e85f70bf23d9c78191530232120c3c481fb0d65023602a80f70dce02a4326803d107216ac2d7808d16e2133408c408d80aa00f407b86e7080e17e434884c30016023412e8c5c898701542e280a881ef171c02a80a90c9a19643fd87f9007a17bc2fb85f926b2130c3758041123203dc34f81492a82002c0568ee70c551a7e32c86571f6e44f4498460987ea17d22e3c03d0bf2015405487fb0b8a0524005959500aa02a4326865506ee2cbc2f0926b16622d422e2c6590cae2472261c0550152195432c8657007a17dc2fc91530906130c5e28af70d65130e261924d0d6601cc132808c898751bc134808d00e502a601e85fd0151129e03b8071055e17d2054c055007a129c37384c3015116fe63a800c89870d84266800d098513363c4827f18ba3a9c31195b6894f00f42fe80a9007a129c2e385c50a86152c2a487fd00aa17e42df93590d3e1b8c37593c300662464aa18ee7072213322e3c0a9094e00f402a8ddb189a17dc2fc85bf0dc61bac2e3804117ae465caa18d0d123116fe2fc8b450a4a1f242fc85bf0985129e01e8055094e1ff42a4854b0a86171459c85f90d3d129e0548055007a17dc6ed84a70dc61bac02087ff054e246409844a7807a01541b0945f168a088425387fd297d129e02a933300aa00f41b08b4528be0884046845b0a4a02a401c8431094e107c3108838894f02a493885df230e174a054c03d00aa02a43738361094e31d42fe800c894f0154054803d0bfa1b9c1b08b45094e00dc00582210119129e3738361001e1e2422d84070fa90d8628785130d5902a601e805501522b741b08015055a2cac74085c50d3e01dc0c395970f461dec86d860886c301542538add06c21524a1e8b3886c3129c01e85fd06c11aa65558a930d9e295a1b0d43d00aa2b743ff8b390bc2327c93583610c3f131c2e944a7815200f402a84a70ffa15242a185c50c3e1a7c03b818706ea565c0db87a321b91a7e006822b06ea2d1413786eb0ceb120c6e4461f894e02a401e805527862e8435b86e30ce9129e02a933300aa129c37186b7015200f430f86750b8f460c3c9822f0e46171c26995d915d519d62fe942f001635d46af908f0ad6005c3b790d10ce1187e02a84a70dc6376c62145f5a9da0dd2253c0551bb602a401e85fd0a4a2d1426185bf0442129c046803908523e422dfc793045e1c8c04684d30071130e2fe942f001600da253c055015200f42fe8b450a4a376ca32945f0442023401c84290862116c0f08763203a4dfc01e94a3156221749de85d706ee174c129814100c2101c27c445b84c6097c35744078c3e20e21daca9304e337c452b422184ca09a435740cd8c3220e2054c03d00aa01eca5586a900f601e43fe93e30b8a07e4615403d80aa02a43fc86570cb21954326803d0dce20e42d585af019a2dc41108bd900e601c4aa1422180ea1e1c20b939e819b195432c86570ff209c4373807b0f0e14ac97e403d80aa02a432a864d0cb2195c3fd87f9044209c402a8079120601d40a4939f163255041e685e318be3b9c01e80410bea033471f422180aa) (ReplayFast.packedGroup 6 0x25d693492c088c7081c9c6892904ae12ac42893c90c1e25d460e85fb187a016423185d71d162172231c5fb08c621d260ec5fb187a280c5319123139925d62fd8c3d14be282c2c690ef105d12ae49485fb04ae081c9c688752a96525c23185d71711118e283850d00f217ec9aa94790c65095e93c85fb04ae150c5ee8deb119d095e103927904ae29c448d861122362834530858d08c5095e93c8257157a12ac4ba92f114de2814519864329fa1dbc4e78c1b8d923efa4bac9290bf612ac93c8257157a081c9c68974829717ec007800d029525d6428887510f210043b787a1077a163460d8c1d223648046d28fa9052a25d485e92c11e0e1b1c9d48ed2983b0ef46d58d75142e27fc0bc829518e620a49479353183931ce85e92c113561b1c60ec56f145d306e43c8c1b223636947d494a70ad5306e6ba8a3902f20164947856f1c5e1b1c51744aba4f2095c55e84ab15752af62fd8c3d0c2235d255dd2f1223628ca255d279080217ec43c820710a221d43c285cd271a1634255911b1f5220bc4bac31b0ad512ae2c689ff157a20ba200cd07223628c212bc20712524e3493c85fb110212ac12b86111a0e003c5eb9197001a4bc40a587fd06060c2402c42578bf625d412b8a59143a28141bd83bf062e22042008afd0aba062c4d885970ade291a12bc5fb10f217ec42883f9110225d412b80db218e0b8c4fe8abb18361fe482687070e4a4a6c7a34c1b910217ec6d485ce84af341c85382570b22066c2b78a4492eb1e8443a44ab840e2204494938d0bf621d43c284ab243e2872255d279040e24a44ba85fb10f221d43c288810b1a12ac3088c7326fa50340a583090ffa46b2255c58d11024e342ae84aa92eb17ec43a878522da298c5018c1b0db62732494d2790bf652c4af089290a862f7443a88cf167a30742868b7f0b4657c2494c5fb21ae49e410390b112ea24a4aa5949692eb52c48938d74925342c493c8207271a25d42fd89292a96435c51e4929a4f2081c49494b11b4a4bc4683858d21a142c693c8207271a25d42fd95e1296242c4aa58a6314e60b8c50750b1a5e2341c1718e26a0cb1cc4399804c92eb24a42fd95e112ea435c43f87a9235228cc815d599147125d62fd89292bc20fe443f87a923523fec18b8a050b1a25d27fdc059250924a6a5885fb0c1e21e49788d071c4e003c005800d07a616342ae89289237003c005800d12353e2e4e4833113552fee19689d892eb2b9c50548df94c21634538451586125032231c55d14750b8e2c6855c840f49e42fd82070a862f7443a8deb119e2cf42868c1d243a2dfc2ea85a307c6118a103c20715460b8c54d88df12ea4f2428a954b0bf628ac5338a770a72544ca4d8c3d2ab514561038975145649e4a8982e30bf6237c54d8a772bce423c3088a130a2a2fec71cd11b14812fee18b90c1258226fc363819b0ade295228ac515293525d646f820724f252c4847954b0bf6435ca4d48dfa4f2081c17188df0c2243d422e48df94ee478453342e394ee299c2fd860f10ea21e48a8878511ba17348584207a4f217ec8c085e110f2306459e820716fe48242869196840f306493c85fb05c6237c4ba902d2202081c9d58da51a0e4bc4007800d1c0a3b1c7fe858d02961aec3fe9267258125d62f0918106ba3fec3d048df983217ec3078b8b0016003c0068017110a35d486b82ec85c7306493c85fb11be0b8c8169101040e36945fd8d0685c7237c60c927905c625d41ae8da517f74bc4763858d19c90d762fd88790bc24604286935506ba327a4bac5fb21ae30642f0918114b22984ae08d0714be298c5fd850d0a0e291481585ad0c59237e60c85e124f217ec30789750016327c46f85d1166238e260cc5fb10f217840bf9381166230624bac5fb1716183c43c92792962435c1718f8b12ea389c8328ec688bb2aa454d86c108b94a6e0ec8682a52b0cb4607527ba93228a293cc5fb230209bc43c44bf897e2f72934c6c913b1482e9058a62a4cb1e6c43a525fabce2b9a92aca63147a2bf44dd523b94062afc60d51178c9a445a910c0510d2548563838a28895727f42558706906b163441a51a9940628c455f8b209c8b1b2496046118c22391285ac78d1f9d21369b58a27153e2a3442690b4a0d341a45394e879d0e299a5cfd485173d468621884828297002c8d491a10016052c26b51b7a17a28ca7a9d1b7143504767a9811ca41f1d643e8520b93762fd44fa51e78c9a1b843564deb8a86060c0bf8deb16fd233e00588cea2971ddc8a551e3836e07f28f0ca1300b2474e18d89dca3631a04b129612a35b0fac639800b2ba9464e1f58db0a31b1964700516d979245b443c518b83b22e828c3ca6310f22c9c8b6c3eb1a0d45869218a6e8483090411a4abb957601628a5c1f1131144f61f5937d18e64fe21e0c3c11ef136c614f80e31b613b46018802d1da224fa87ec6d90db6272a4bac3e7272a25d2832c31715953e5e7878aa71f2e2a32787cf0f20ca276a686ca8d0da62942677cd0d19de294a872c01321c943ce32691e6a1df0c6c4ea4d0d8d9a3432872c471244142c650990b114812b0618b8ac0a1bb193493c50db8dc6193429250d1967e1b242b550b1862e0162857c31100b138ae0168e2aa14f28c4533855d140542666b78a4d21231b4c544446d88da27aa840cdad13b141a640f8a0ea0c7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c39a86650cd21fc4320863f03a22be42ac4bed94d22a4c6f88aa5091a036c40880ff14863dac5f680571ff62852803ca690b32270424694531526401c7d18f6b1485401e40880571f4628545218ffba32a277a7b5ca9314d20ddc1c58379156228b462a8aab1be22a941cf8efb90da3ade3a98b049d5b0acc36985972a5e4b5a62acead091a29a454989df063e073c62a8eb7169d2fb64e09311017a16645f64ee594d218ec35e8b4f039e277a756c38b06f22ac481b8a2c9d17039c9b64e87942a2a749d08bf89d07076c0304e758dd61bc454e9033152537ae18886d31fe90e7e4358869073e2c126f0c36709ad36a64b09616977b2ef453444b588e6114425a4d7f80c22e7473a4d418ff61ff421d4d178c2615fa280d3b10876139428084d89a0f2a9c54c8aff1541321e94e82d6812f026404b4c858a7614e4535452188ee148425a4c1d802603e260cc64d0dca1a02603ca9314d2036c8f94b7f90d213c431b4abd8a0e144c31a4abb88b61f42494c7f12841233e29d8a86915321ac43485e91a3921362ec8d948f931934371836521b912de3fe8601096d19ae1c58de08c1f176469245fb88c239a22e6c1b90ffa1fec1b286af0f261c24803800c88971e543c784848473193c638868703b6076490184e900c1052e32687fe80a7026455780991556014c04c8cfb2602255c2f08bdf15263d3ca0b89fb0d9a4b5a029c23902960264029423981322ac40a585e117be0264741414b81322abc04c814b100a29a2103ca330b1a28c20a5c099142a290c7a788a881b729a411c8a92813317ec06d8055006e519c8928cf5171649943078875089602648a88abd110644f204cc14b01b6015430785fb24ca2e2c01b946719ea449486382070dc60262103c5fb01b601545c5814b0896081c2e6866b006e519c67a84630f9241a4507829510991f2606d80370bf60154a338cf5265e2e2c0a5844b040e19ac9e584632792220c51d8a3313fe28dc308c81f052a3daa2e6ca311106298a103c0db224a17ec02a9265029600dc863946719ea2e2c30782070132036c01b85fb00aa519c67a8b8b0296112c2318a13052a19ac53b881f14ce14e49e4932f1d3a1fda231ca2b144e220c50b444b8296036c2fd887500aa183c9328b8b006e519c67a9125089618448a88abd227a45b448d92010e52202c383414b81b617ec43a80550c1e4994a3380370f9231b40a590850016003486d87f90ffa1ac489c86eb2a860d04967444b81b6015430785fb24ca2e2c01b946719ea449486385cd0132173406d9125006e17ec02a9265218e112c23183bd28ce33d45c5866b265e407441d8839061216bc383883593fe26ac14a91b68b9b036c02a9467006e17ec67a8b8b10ea1dbc8929265218e112c23186b70dc64cbc255901d0dd61a2c3838a3b1f3e171c51744ab9d0e298a231c0db0bf621d43b780550c1e2e2c01b946719ea2894513872908c6026406d8055006e17ec5c588750ede286ca338a25144e1ca423188390b564172231c6b71a2d112e06d91250bf601549328037218e21d43b7860f28ce33d45c58a41040e112c04ccb770c9a350404c85ab0baa177c97f854908ae5892225caa9203a2a4473989dc840f299c35b86e30dd64cbc80e8e9d1522321452a40db8bf6036c88182070bf6036c6ff844b10ea21e43cb941f07ce0faca87420781b617ec88185fb01b6081c2e684ab01b617ec2318c09293512ae06d82070bf612ac2e6cc090bf637d488d84428957036c10385cd08c6544c25545cd8bf644b430888750efe110a255c5fb1bfe12ac60485cc8e931d2477d87ce8b9b298c5398a97106a283a103c5fb01b6118c3d482070b9a21e220bc24b04a2107a103c0db08c6544c103440183b61a0a103c5fb0f5237fc23184ab082e233c103904b1576446c200858d1dc9233e8968abc895717ec2a18bdd097e233c0c1817f0955105e231888507f217ec6ff87a9040e44b430884171b4912ae5df8b7f0baa167c47144638bf6302493c887908c6110c25580ff1ae912ae2fd9181212a49e43c7887908c63ff49218da488c717848c08c872701110e0078c06882f105c2fd835d159e0c8c197844325e227ac8c989b088871b0471744178bf60d7468383eb159e0c8c19789e91b6226ba1aec79725b9081e103835d140a282cacc8a0286bb0d74519902b14610d7691d83171ff5081e92f8a9a81b7081c06d835d2a962a9a1aec0db1542081c3d4835d155a1ca4a8985fb082e30f4af08a3f292e485220bc0db1422036c55082070c1e105c54c435d8c1e17ec1ae902c882f46444ed425788863c7a103c0db24f217eca0f82071bd62f72103c0db24f2507ca588a290c22284414a8c1927924c745328a750a72544c550820718b22a62103c0db24f2507ca588a2918324f245569513154217ec43a911b0f0a28fc55394972589036e2fd892904ae036c90e887481b724a42fd82570c1e036c103938d08c629845388a950956105c2c6885115da35fa231c9290bf6095c30780db183a105c23185fb183a30f450282570c1e29bc103938d14e621fc89189ce983b095c2318929143a081c9c68a3311020decaa58ead14e5118e49485fb04ae183c06d84ab08c6105e3c5841710f5118e2fd84ab187a095c307820710a24e34231887f06be283c60e8c738636276260eca630b1a) (ReplayFast.packedGroup 6 0x25a4466892d094e35d46f28fa90ad60c4c5e888b901320154046840711763ff48d58d7297a30034007800b0ad62f444899037117637cc5ff8ffc9be737947d48295094e35d4189800f001a002c4b488cd1ae624b25e8c00d001e002c496853b12d223344078449124217642a94969801a003c005848d1bca3ea401c89690dda36942b58bd1299a246c32194211be542863b78fbe97a30034007800b125a00e44b48055130a129c5e88ffd2142423c2ec880b0a7624846a250a18dda1d54850845709da017ca9d50a18d1220ec167886a97a30034007800b007225a402a8985125a2f442eb85d920da244a5e8c00d001e002c496803912d201544c2853b1bca3ea437684a71aea24845e88913207f1d544098553087a1a240e1903f10d52f46006800f001624b437684a71aea0e2c6f28fa9051a417c41c85af1e0d129e5e884a71be72dbc97844a7801a003c00580390066129c6f98ed2894f49f45e88de51f52129c6d2856b11a2250c7834bd1801e0034005856b1bca3ea493e84a71b4a07b440e86b70de61bb476988cd21422f4497850a1a4fa003c006800b0dda23343798ed301322614490856d211e24b4997853b0bb234527fbc00d001e002c01c80331be537968cb800f001a2f5c0058b5d1ffa37947fb88cd16f61adc37986e70ad63b4c6d281cf0c762d3c4964de5801a003c005892d1bca49f26f9c5ab214137968cb8bd716ba3ff46ba80571e0e003c006800b1be600245be88ba9b07415448d4921a3f21624006800f001600cc4968de525e2163c7838921293a53da490c00d0016003c01980390b1247e44968de525e2162c76990a1002e163c783892106120d1419e83431aea3ea47fe856b04ee487437886eb119a36940e78d8285831544160521da3f20034007800b125a37949788033007216242c58ed3208e422a850c6f3214148560e782149bcb003c2c4800b001a3792909c309159547e6a0f8589001a003c005892d0b1a4bc46f2d1f1295d2c4e4409442924324846d2800d001e002c58980170d8a2322589cb131da61624006800f001600e435b803321412c4e4908da5001e003400586cb1191248635b8589001a003c0058b1310722482589c00b17ae00348cb800f0072162435b8de516261ac2694d40d1a52484c6ba4d29801e003400588c9001e00340058d2906363ff48fc8924a4275034196856aa3e7016c11492229773167c5dc51e193f221fc4fa51b782ce17b27a2cf4514560a5450940e181ca03842df80348afb15f40c28524a35b0d8429281850b0546a614f834112f22e4c0fc902c933b4b1c20c4737853e0a8c63e899d0e6d464e3268f712313484c3584fe99f923fa40729302a303285c4428881144e2ffc5155149874e36ea89eca1514f229a470b89c09ea3462403c8f51224f18b431a912582c2069a87ac31b066228544e090ef853e50e2215c04f02ce196c34384f3085601841218720a1db1b5496050d191b64922867c9830132267a858c847142a026450350a7806e2a1a84ac1af205930ae6178cc106ce30aa660c659198238c403a924ca05b380404d92cea057195c21490ec9f830a544a94e7994da203c52c440797fe101a304ca6d139e291c7e08e78880f1b9c7818609002a195c8768431080e1df435781fd04421c8a203c6e71e06182400a8657080e20e42d58b5b1571101e37387850d5e07f41358bdb080e21ea7eccfd91dcb02646424c3b889230ea689c9ff2292284a304c6e716b63c0c5b88b6f107216ac69386091dca1e145ff8d12a00f0dcc1b6817f17613fee1de836d1fad3b9635686b30cb207f44b8825f049e1f3a693c483255601ec69346098dce20e42d585891e062dbc6068b5b16e211347fd90ed0ff21fec5ff932f200e00dc642902b205a1e1c3c48ee50bea18240c18071015a02bc534904d9ed63ab67f38eac9dcb55149cd82dd1dca013c8ba81810c2d40b635981fd04be09ac1328ea7266140ae37387851caa07f435950078dce3c0c5ff8b711a261e1443a88770d66181c13583ec9a272d6c37388390b56113455c4c859a26321452c4ffb8dce20ec1848f0316de30345b886590d5a1ac43c28787210a07947fd85fd007a3f5c738900714293d1e7a38a12a00f2edca3b82ea9ff71b9c00882a316de15345954f279e4e2ac27f3ca7b150a1cbc53f4f019e0229aa7b5cdd90ab229542248a909d5b29ec52d89d114fe3ab45244ee585ba25f41cc85312a753ab631e8e7988921b5c8f94ab9a65e2ae25adc6e70c9a2d6c00a81d9107216ac5a14d278f0e4bf25f6ca1317da29da689cc851cf12be62398af896b719345ad86e71e062be4219883b0852314416487fe98ab29042ec8a3097db29544df8d2714cd2d6e32686e716b63c0c41c8af90b564aac2418bdb03fa0d925edc45b18b92be632690cf23cd25a68f3878721b52356300862c910f149c3164737830a15fa223c2ad17b50ae64428aca83a32a4c40882b3091a267c4ad891514d2036c0e88aaf0da6165c9609417065227044438559088e0ae405f80b717023584689873712d1221e5348fd90a76238454344478b2e204436992c11d5a0fe49bb895b122a15642a982b9016e2e046b08fe710aa235444341d183a2123454982b318aa3b945218a9d0dce250c09841d1a00e123406d8a69152620444cf895b122a2aac3548bed1562)) (q (ReplayFast.packedGroup 6 0x34bc762849290870d04421492d8c9e1d2c492c8690d0224862798c12923707345af891306ee03fc82f91d113fd24661f5800a922721b42f58c6a87ef0fdc48c89c887ef0acc98d8379057a244c1fb8ecc92330acc51b81cf284d244e8a78a5c91e31efc8e448cd871a2c143a2886b048617843bf9101119321a438e871f0bd2196c26a48bba19229b245cce0d10ee144c43c48a7889226b227ec33714290e1e27e82d8841f083c01b8386841f0e74435886d09ee1ed41508011041e31ac0309093013a48f2107c05b02ca083a1c3c39d10d621b427b87b505420e1c1228061173e05940d8820e90570a841ce9273228d1ed6150839d10d621b45ba8b9d0ec2056ca4281d90b6d1eb67b984330d611a364da8e15135d15ae5068df114110e2652389ad148a385c50043079782245c64c4215a09644ac7e381aa8087180425f40179d362972005c00b001a003c004941f24fa110c2b58017008635d444282148087010c763800d001e002c0198917122500ce007800b001a15ac00b8009283e24840194043a4fa0034005800f0ad6005c02184430012507c490868c80730034007800b0072129c6d28bd724fa0b1404c9197077a0c1c1c4882a8ad749f4006800f001600e42538da517ae110c2b58009283e24847e987851da6479c36f88cd0d1b200c96045198daa40ba253c17324f9110e2b58009283e465c007800d17ae002c19684431ae905ce2b58009283e1b24490800f001a002c0b98b3f12590f0e3a5864f203105ce2b58009283e1b244909197001e00345eb800b078635d40b992c108870c2418d8bd112490f0e2b58009283e24841fc832d07864b5c7fe43c39aea0024a0f800f001a002c440888512262ffc22141cd839a0e7a1c4c00f001a002c7fe90430bea053402d839b1d2d0856006800f00160024a0f892122de20ba0dec31d258105ce004941f001e00340058801100e244c1c48ffc80870024a0f800d001e002c01c8bd70d6e1b343608ec71b4a1934358403390fe34a2004d27d008625a4006800b001e129c00b919717ae026400481ab1ffa00cc4928d731aea220c48988390b5616bc637854d02e500ce170800912d24bc406f8da5056620e441d856b22f60d1478388d10b563b4a004c96925e2037c6d2881b00860034005800f094e005c8cb8bd70d6e06ac7fe80091ae63ea40198ed30de215ac46681ed061a073c10a87ad131100ce5eb9197001235cc7d4896925e202644c2853f01be3694006800b001e00cc234891911710026007800d0016026406f8043094e005c6ba8883122631bc00482e100ae389c78381bd1da60f0c37c874b0c9e21a4630920318d23ec21e1c96925e202644c2853f01be369425387a122ca41fa0dec00f0016003400482e11c4e22ec6ba81ab1ffa411c7c3856a80130034007800b0086129c00b8d751106244c06f81ab1ffa00244b492f10132261429f8da51f5206f41cf892d102607348bc891a839b23c477d41bd9aea3ea4006800f0016037c6d288bb15ca15aa0d5c09901be010c006800b001e129c00b9197056658040d58d751106244c45481cd1d6a1e8443b83ed1bd2410c1c3886c8357465cb008fa912d24bc404c89850a7e037c6d2881b12422f0489c85ab1e0e309c76940df801e0034005927d01be20e42d5892d19663b4a06fd27d001a003c00584a7002e00e45eb82c51236436c46686eb1b05010e93e896925e2003c006800b0132261402185af0b5624b42a68f0701be0acc307891318de05ce769896925e20034005800f094e005c01c856b2a861b7486d8da5103611a46c5891b0c9e2dd43a587ff037a1c8206fc0430b563b4c2d78f07001a003c005892d12d24bc425380170072465c5eb8ffd2c023ea42b588d11b4a0b1486d891b1be22332021c00f001a002c464896925e202644c2853f01be35d4006800b001e129c00b88a70086465c5eb8de51b4a206c0d589251c4e2d7445d8ffd109e0a3c18f8dad1d8e411c02b8ed31e0e00ec575851920e21fda099c133031a0f0c2f980d302e5146618f83790d8a09dc3ee86450d1a146405881e90be63d6228cc5190f692bae3628d2e83570034005800f094e005c6f28da50d8a25a4978881b01be35d4453804303da06ac06a80d701b23c1c6028ffd05ca0ef41e288770ede0a6456d86471f7d0a6640d8698835737946d280df1aea0034005800f094e005c362896925e209dc04c89850a7e2484453804303da0c4c40d821505d20bac0d58299078a2baa6f2c00d0016003c253801700722f5c16290db123623347b68d839da637c449640df81be49f45e08ffd1b0620e44b492f11b4a37943788b7922723b4c2b58fa911a23c1a6f2cda517823ff4006800b001e129c00b88cd0ad6073c7089055122603fc48d40dfa4fa037c41b896925e20034007800b125a14e42d58ed30b5e3c1c8cb8bd717a23ea440f8de5215636926f2c099130a0034007800b125a00e45eb82c521b6246c4669543259e0a2c4a940df801a003c005892d0b5616bc8cb8bd724fa35cc4b48b7101bd32ce006800b001e129c00b803917ae0b1486d86b11236233431c8cb29b0715ac007800d001600e486d88cd094e005c5eb82c51b0525a62d089689ae70cec5e8c3d9060925a6006800f001600e48cb85850c0249f2253c4a71fee3b4a45cce691e0d129e007800d0016) (ReplayFast.packedGroup 6 0xa12985c4ed0ea24c6c68e89128ea3193c3a58b7510d2059c030824d0856408a276c4ed26164c6c1e1c75110d22cc427983c2a6174c2c276451d802a10dc90144eda65e1d3432784ed08aa1bc434044eda65e5194327874d0a3a1a1c27684f309ce0174534949d17ae540438d817b21761e543198f738c0e002a28ed32f28ca0764522864f0e9a273428e8a5f0fba3dcc3b78f130e36132403882a50ffe4a3c0538a5916ba11a4988d0a514053dce997946503b2147452f864f0e9a273452286cb0fba4c442648071054a3dcc3ff531183b2297c32789cd0d961f746308ddb1ee74a3c56f8a588a3b19549889465265e1d3437186810d061154273845303b201c47368c612a0214743c8800b1ee6557c69453138dc62dc2988c6550ea24c4437186810d06139c390930b12b94c4698d930b8ea222a2157c2af00e14c0e287818500154c067ec87f695c7290c3928743288e2b8a759c3650d623dcca028eb2a5e3005400891ff0d461a0a3c1c7810f06002a820c55f2082411c5528a5725ba1adc37686e315564cec9938a9ca5bb157c96dcb7116f6250c4fd89c1017a55b20a5d28f02954b4e2d2928f0b011ee6150837287df1dfc3be87450e861e0c3c0800b25a64b6c9d0817902fe1ef43dc870b077a2a7450a83ef06124b7451682951622277a96ec7430f061c2c3be877f0f02002c0bf92d3153a2a4c392837305424b721f7ca9308460fbc1b982a1107627ec8fa8aaf1e76277a976d5ff13c54b6e9768a9d25b62a4a976c3e114594b6e39287b907ae2ac496d8a4325ba3c0c8fa8706a5bb50244fd52dba8fe3c0ca0752d382f2061c0279174a59f1fe4966c71d0a1a1c82962c7f90a8a150c94dc71d0e4613ac26a438785423b9c1c88341070d4a3e2a3854500e1456e1ef915a87e701e403d83f2a50b2a345258a8911ce2a2a603caab15262a943938c06a4f322a42d78c3d10ea21e49fa87950a0e39ac85d8633009e01ce2f48072a29720748a5451d855e1472939c1d114ad499e1b9836d02fe0fd292fcdd31655494e735886aa49b2f2c91d924987ce0f94005523b979621e493b86158c2a002a911c57518c5487e1b7934502b6018258cc2c7163201c28d6c591267145de1c58208a2df0174622917706dd34ce19b88eb22120a7c8a18d3317d1442614f8337228601dc0c181ff12f143ee3268c510d0613d487b406f901614ec2cc8dd90aa601bc05d80b321f52e362a48b8ca02f08c4ae144a787ba0f6c2534d058cb207dc79f86ae8e6f195c23f857da35a15fa063c5830afa15fa04dc58906a645bc095809b0ff21ff42a2854700e21cdc80b86e503b23f848008cc518a21a0c1a691cf0ede11543928d05289612e406385170f763cc48e4910919f61ebc36d89a30b36273280bc58906a645bc095809b0e6e405c1fd51c99376166c531508b99f6510a80bc12b0b1245bc1a9809b0ff215142a380712116180480b8bb88e6f151c2a280710ff21cdc5dc8aaf2392422c80bd01724a61ad280bc1f90d46405c07851c98dca3f848008cc5069a446c95d5197960a18b48fb886909e21d9a682c3a717be21ac96d8f1b16091cde2a3854500e21ff43fc85ff0c06002c2928e8d2a121adc3748e05151e1e4c79f8aa71542070c682409b82560d4c8b785890b0615fc0c28e8d1c0a17fc300809b00164b4c078873719de401435b86e90f262bdcab9830906662abc980944281372abc09591cf0b1245bc1a9857f0b060614009919701363a348e48cfb26020e9c4388c5f98be186c25951c9825647241a9858922de160c0768f490d6e15fc0c28e8d1c0a510a90ed3050e36460c262800aa39316248b78353025615fc2c1818500263a3484551979d1a1ba4845d1cf2115026e1a9858922de160c095857f030a026c746c64d0dca33ba04dc09b06a616248b78e8d0b0545e60278b7f1a393a3607682a500220d34816409b802600441a9858922de160c2bf81850256473c8bc86e522f6026c27a8e8c8137026c152944aa2f7093c0ef517999de19348454cef86c2149239bc73719dd35463fe8d50a2df0d4c23c812b825626f4532859914a501fe32a807b0f2201fa864c65509d604b486451659562562c42e514fa29e2994a2a920914b1453e8a794550b2e4824523514f94a6162c9048a74a24b3bf442f510387a20db286dc7910f26002a686c3d1001533be3fe82a32839027e2a5854900e101d603a8ab280e739ac04f876680e301c4039407599de3432039c07500e6002a864c7090d5941e60bf8418a0e304ec2e950438bb2363a80cca791ffb01645344ff793823e6c5344fd3a4e20f4420f4fc794f23ec62c692c09f53165c9604f878b5e2d627acca650bb22a0a783c7890f0e002a77dc6330c6214cc2d94ed388ee3cda766c65520f13b1e31e863b1372519c4db48bb917626d42c78a6c9d8b288c51c8a0b1d3743044db4e979362273c5238a592bde29b2713c23f0509385e19b88ba9c23287414a8a049be70cd47c64de99002510a6f2c6df2885369651c86c91391360e00585ff224d35d6892862c9ae716549604d29835e07f2369c6d3258132ce30a8613094d3266016802f182224aa613c33f074e10725ebd11b20962e7e005860522052bae05e8dd8860f0c1c5b844bf930a2f7430084bf122e38344c4d5eb246926161cf8b9d0bd60e8443649698dba))) (q (q (ReplayFast.packedGroup 6 0x5c405916d181629542a68a770fb2322c3ef8f03181a56348c985fb137d302e00b880b22da153453b87d914aa1f7454d8f032b1a50844ee454d8fb245b400b880b14aa430c520854d13ba0ec400b880b15361b0c6058d2e8a9b005c8b6880b13ba005c405916d218629043ec8c0b137e29541d886dd0c9a322c8668337232611fc2a68b428fb345b400b880b14aa52743ec90c3002e202c8b689dd0dc62a6c35b8a411a5f005c40589bf065600ec1d889811a5e070c0f281ed261656323ecc01722da202c52a949d137e16644ee86e315361f7c3ee87d914ee5084234958d066e36f614f8fe11b793c3623f9116991700543298c8a9c971a04724c45300c10ec600b880f1016204c1d889f5151a45b455444ed941e2c3c53943b1876213b2632c3a7159a1d743e393dd1e1913b69978bff26350ec600b880b100a0ec4556946516b61bb42768e4918ca14cc2d58c0d068243647a844ed802e202c52a9465100a2ab45ad8a9b0dda1f74276958d13ba50845b78a7687632ffc00b8805102627dc8238017102620144fb86ed0eaa21a443583b1121e0ea42798e4b0d02194c0ee43b18eaa21ac81b875510d2059c3768e5f0762304c126865118d2392a987c2470505372e3268dcaa3af0a8c15280709c0b38148b6d1d71ce508e606282389aaf2c14a9d88710a6234723dacb0510d108e619a82d8800b1ed43a591f716ea00140b38238802f005c4108e05287e355c8b691d7875a0ebc5828b9d10d145b600b88211c0a50fc739c86b10da1d8458248f1818601c23f0c7610801147624c930e802f299428e801714c61f84a328b5b265d1f86532851d002e298c37387e116e24c6c32686e70eaa1a0c5bd8b7123ae2dbc85f87891a523aca3f0ca650a3a005c53184072636193437387550d061a047c390bf16de101c66883471d6607e437f81dd0852093412391e710e223c43eb40178a3a29943f08a3114d2005c4418a6720f639cc1078985263541ee5f2916d1ee718147b94e738f521f845328a1b1ce616bc28e8a6913123d4a739ca650a3a1ea43f08a691462262452c8b77263652745e1907a931342fc5ee85a10c02010c9268bcb1eee262200bca65002e2dbc73994652636261498853438c9a3e4441d83471f76464c37f847d28094c4650d87e11ce629a400b851d263619349888be522da0d847b95311946227a4532851d10764c6c32687d914060d1ca7582e51f7607947594e73802e1f845328839293a16847818e73265e083c7a94e7394ca005ca4e88391e0616843f08f530a3a1934532801714d220e42d08a59293a26bc7818a030b56291404c87df1bb6374c2fd9192802f147453286eb0dc6291498d80170ede2994534887710ea061c2f787df293a4ad430089af001629641f49371046f2c3c501401794ca08dc28e86e314ba1f8451889cd002e39ca985c337287537e61a185af1bf11f863d487e09ef31b8c5b747e194ca08dc039851d0b7a2992039d32f263652741a083a717be01cc5ab45bd8dc62dc448b94648a3b29943f08a5f139a147453186c5046e29842de8b791ef11f86532851d14c6273452f823714c21f847bcd19114051f865328a3114d2147453187e11106299c7bb8f7920a7015c19b8f03115223cc67f867b0df13de64e68a5f0a3a298c362823714c24c6c82390349eef2f742d0860107d620f443a82f5172f2cf42c247e194be273428e8a63046e298456e8057135e297c4e6851d14c608dc53087df0e4a1ca400b8a67130a22a450d89e9208e29143f085ef0c0241fc52c47e194c621e41de8f788b7b16ac2d090348a3b14742de9187265d16f628e930b172e2f0428e930b172e297ca6a8a0320a627343f087d9263627a4376830d1eee16f2985cbc326152e5e28e8b9726174c6c8c3c6ed10712e5e51889cd14060c4c52f94d50fc21f641078b971435414e28e88390dda4cbc701c56d14d114762d0851c9a7f0ef443b451d8b5629144e68a5f0fba2964234931105970b2c53444eda8ca4cbc3768f0285971ea488090b50016181c8c34237a6862914276930b28ca08dc94e932f0c9e273428e86e316b60b2c69f958d066e43ec0e18a6314622c547b389ae9a7f4c2ca3284ed046e4a74533932f0a3a2d6c53189cd1462441466b8a1a85971b8c14f82cb054631445a18429232514764e6930b28ca13b411b929d1462441450d8a5f0a3a0a7c701451d94be2734985932f0c9e14743ff9343261651942768237253a28c48828a1b265e34fc94781d920a643dc57283372b1914764e68a5f00aa4c2ca3284ed046e4a74518910514364cbc3278ae52b1a0cdc6fd8dd322864424053949d01e508de28e8237268716ac9858f7b265d1476985949d28c90b2674182d6846f4c2ca3289af0592147414f823728ce29a211bca0314c62914a3287dd14be08dca6a89cd00765084a1a8a59218628c228ec2c914c6291428e8a6926165194997864f1bb627343ee946717ae297c518934305ae0b7419b95451406405ca10928f14b14d0e4d789cd1efb1b742a6c1c3130114769859465265e27343278a1b14d20264a338bd70ffe297c5188ae52b1a0cdc7818bc319fe0b6433d85a103b6028428e854c85934c2c997946509da53343768f7d08ae20ec21682c917ed4cce9478dda9efb193c3a18f7ca6631dbc56f532b82ba4c8e20e842304c2) (ReplayFast.packedGroup 6 0x26445cbc3471d4926462a3928f22362f742d0860124fe26445cb482799621d845ce875f01922c14436815f104e18c2658c7f90a8a21a443585e9160a093481143ab802e298452f8e431405001600283c28597206c3fb40c9875603241654c6593e2206c4f54b09902238ca3e3cdad14750eae06483ab0dce1f1c52f482ba84229e23e3c0c907561bcc4158a5d148a2734501863b2842380c52c456da84227aa064d379254e0eac373882b002e03242b687c727422c2481b80ff235638dc8e54b09875603244158c648f8f032419d83ab0f8e21ac43485e9121d1f1e3ad87c7121e2c24211456d81923ccc70b911b0193485c98590370ada2ffc064456da42e42d42b68879164e24622b6d217216a3dca064c56d07561b9c35b882b019217bc43a8c090ede38dc9298adf19614c2e81b83ab0de620ac985521787561bcc90b882b206e4c2e5ff930aa70315c43ff521797fe0eac3738a9d10562a4c224882b242d4de69538c850ada233a632c341074e3194435536d94f614ec52e536b93a214ec4e65359946628144e78a6f15ca28729aac7f10a7e29244e88a07284229f2236ca050a7e281a064c82b07561b9c0649037196103261d580c90ada1bcc41580db242d032681b83ab0dce1bcc41580c925124c2c9aa8cb1127a11b4519535594424d26aab8a88a4a7494c536530ba616292a944d28914b94a9e1d586e700a9368e5368a09136a368c53d528993d228c495389cca3b327b429d89e89d2f3a5c4f5402993c6286c51089c7005228621d5c0070755445603c80770f4d0eae41c883b222a2b348ec886d07564a242d79348a69b2a4c9f28a2ca69320ac1a381312623440466f90b512314c2e4f38a19139636b451752a79b5a286a93cc9c7051e270a937c9a3139a273caf189c2a4a727ac4e78a1d1b5a28ca056c0ad00e1487e40887f699bf337c8efcf7310f120d641a8a16a3b344543ae874510562bba8e5d1490fed464e43b818710e90fde4f78a21051e0fda8c4c3dd083d45ee5118a190aea286a074ca2d051e27ea01ac0e9006945269468a25109e29fa467c8cf14d135ee00b87f6962346ac6588d7b1622270ca8389d29af727845048d7b13894456434886b02ce20e42f48061049218943eb482b8dda1d54415883b10d221ac0b3824908260184277953a92432484434482b8eaa1bb43eb88390c4a21a212fc26d04be1f3a0abc2a1073a44541b9809d02ae20aa350c60110ea1a842c2511793b227344e889dd22e2275a831d23500ba05848e54d0193be168441c8b7713a634044eb86eb0d6e418a866c87907ba002a831c9cb139a112483189d89ecb1bbc7b247d393be1f4c25489c91e9221c418483d92006276443f89dd074e204c20d5003853e0f6417f90031ee64ba40ff81af19fd400e1ec8bd5053e09fc62088a72006106c311815f291a1d948bd8c5a905342d425f47d390e21f4c4e48881110a27745ff89d88fa7277c43881a510520c243e989d910fe27741d38eb797be21ac2118daf84962c123e9c1a51ea23dcc6d783dd001614ac3c586331d6e1f4c02784229d6f102475b4daf834a3d447b9856f139610846d7887b25d2275c3b787c313aa190c8ee8adf0b46273a7a8c27f07b6108275bc1a5083a39e61ed83dd1c2f44040054e05a29248945664ce599ca27526c4c9d70e5e274a697c4f7009e487a605d2a705fd0ea61d48b0490e3270c19489a31eba3d6c184887113bd0ea61d491d8914f09fc9374871834a0f644098420897f30f488d84be90270f6461e911b10ee1814407c26300151f7e0d2833f074e108c9128281159a2c1403947d9834a16b431b45fb914e26ba1ffd1890d590d766fd835d251e537a1d8c7711f7d01ce1d38870802f005c402881300e627dc7029512842b09dc19583fe811322a402791f680e7022400b880f042a28dc0398a4b26364cbc4e9820f144223cc85f8a0915ca2a221d7c3af24a508560448017101e4c6c0399563149501ce044932f002e203c10a8a3707621ea4039421581124c6c99788a9042a3adc8fb42158112005c40783b1042a39e424687a9250a022400b880f15264cbc2fd85ef10ea21e410a8e79263652744da820f14422f249fa90c1141101ce07f80728bf7022498d949d265e005c10a8e790b1612341d887a9101e1f7c70b883d10761be445d8be50a9b3dcc93c44bf8c0a002a10ac089002e203c5498089002e203c10a8f771411085604483b1265e4c6c10a854d097e083c3d482e10b7b22e45ee8601217221d22a6c7a9131112fe0448017101e4c6c997855f07621ea463188a90c02465c1288912842b022498d83b10f520854039408987621ea42a694650112079c2fd42f193e646444f841e796de16847bb86f1097d06e60f3888c8113005c409854d037251941d887a9078617ec48b80890bde21d443c82f10dc61bc49bc42f1802e204c1d887a9107620e41a385ab23be1e649bc40898a9a005c40989eb037226942c787df161e27842de883b107216ac74f89f10c9a3acc0fc82f10dfe02247c845bd802e204c2a689eb037226942c787df0b7917ee2a68017102627ea2dec6e30de24f3a0dcc54d002e204c4e18017102615340dc805713c10f0e1e187508373005c409854d05c23f6c6c489fb013217ec4f8864d0dc63acc2de93430372497a2fdc81313d61f74a10454da08e)) (q (ReplayFast.packedGroup 6 0x17e479f8674837f032402a87a309d60264046814512ae312473584590ffe1524038886d121e13c45ef95e51a0a06fca8f800a837f01e41b08358828b01543d184eb013202340a286e3037e2e7422c8d5f10de1a0c3ff918b1cbd06fe02a81450dc61e8c04c808d037e0d8467a41bf80aa13ac0a28827002a01543719209217e06fa413c6e30f462e842e98159189d05160648099011a05146a147a38cae196403841458192051402e8e6b2a39051627580550132023422c814500e21524600414580aa13ac04c808d08b22cac32c8e812a5214dc0a285ef0bf217f4b00913c89d721a40648055013213ac3d186e30ece094443647a38f4630bc6608de08f4714343d193bb00ee38c4348466b8cd6026401b93d68cd745243358af5104e2e5c5da92771ee52ed68a4866b15ea209c5718b9790f22f249328b6d87ce002a57acf2b242e2a8a413d149130a209c3358a95019245240518a0d10ce28ec10789f324a62a2c4eb827703da1b141859214904f4524335884b0192028c5038a7d104e494a433c39707a6219a571c3e51ee525661b995950469028e15383e32bc221dc2898d590f4248e41348af506ea0e84051814c904f212c33ed19113a119ae552884b150d117e40e82e10192005c22f88390df226141dc445f903a0b8406495fd0fe60a34730956e87731fdc3218bef144908ae135820283a349cc4fd41c7838e3e8c11581d10192117c55541d183a20ee440e822b0cd627d451e89d9051a0c2c0f68aab1b0e2f72335c68b038e16a45b786ed107a19ac4ef868b0cd627ec345866b104e19f43c187bf03362db233ec68b0cd6209c2a2867d090a472c07286030b0919f62ff867c904f1a2c9d196088cfb1a2c2a185450cfa1614242850300f6144431a862d034217b402f84f72b0119f60f68309103a033c608466b8a8a44043008043090a15de00580e50b090ee6115844b038e16a407d83b913fe28044f08a0f138a46945018a1307162dbc35b86ed107a3ba422481cf1fb9112e0e380410aed0ee60648057141d08ae0e3822b008215dc4e283b908be28521dcc9ff13c20c7c509866b077a2f7450a422b84560b843d481d10d16071c2d4845f21be20e41e186f8845707443d4868b038e16a42a2883d0456180443c8875089642e455e85110771112e300912b089648d41dcc10f0b0908ae34589fb0a86481c17087a9251e2ac4521952b2ad224e41188a9315c645bc96786031d31074611583b903a2117e5b780c91312079c37c41d188be2dbc54e8a570dc6074222fc0c913e226244fd43b9838e08ac2d4845f13e23e1c1dc89fa88bf071c22f89d51f0e340222fc1c7008215dc2a185470a8a4a3c3fe87f912b2209c5cb89ff140e284c505831f108e24e422f866b14120ef47eb86e3176a2d0c33e81b102b20dd25cbc1c712b22e5c4134bb58dc62d0c8ff81b1200e378a5cbc30d0a862e5c22f94a3240e29a45438a4320862ac25cbca3915362a74335860122e525665b78f870d6e1bb452f8a4d151211240e7938f153a390471b4827952e117c55545778b52151c19e8e8a88bf3e1c2d483b9907218045a586a11796043c91a422b9f46071a10fc95914bd071e6588b6f2616117c2d0883d16f22dbc2a3822b122e1be40e3821f0bfe380a10fc3b9251e1ff43fc800b03ee07045da821f0aee2c1491a841510d9071e0f195e5038d08ae2d0845f077220f45b78b79196208ac3718130877301e40ce8603246908ae37c85430612151c2a287fd0ff203c41158585090a140c99486350c5a10540d18f1d18d217b41b784f70d0e070c413422b8a86151c94787fd0a6e1fe42ff800b045646ac1dc91cb1e7e070c53489c11a1227ea413d1ab104e29a45c2c9c113f63e6c5164827937e27e4533943313b90ee6903801723750bde1dc8415236e0bda115c22b079e0dd4920836c88bf2dbc658930b1d9617fc30185a1170a1be4413845e970b3b2c2ff86030af215dc2a38545251e1fe4a848fef1cb22e5a22fccb1001615e42a185470a8a4a3c3fe87f90df22e1474c845f068e4fa4a774e998a86151c94791cb1fde565c9208e8e88bf2e1411590230382117c9cc8e98a04747fc181952a88bf311422f90229d9716842bd91569c0701e4701457b8b4232c49478ecb16de15ec9c693e9090249fa2bdc6e7251e168472c857b01de334c9cbd2c51aeb2af42838d74a71b1b9c2d083f327074b149bcc17924694a9e4fa89c32aa627ba8b7c5430a8e151494787fd0ff208c46e0871d259e238c26a87a504de45bc2c24b85970a2e9e95389ab174e2692953d2a7064a0c844e452a793ca0cac4e14ecb9962168441c8545254e1614077927f1d964b14985c6ed02614b1691a9063034d3b2e2d0883d061232c42a187fd258a18b4318852b27364be4436836f170b2ac45c28ecb14d217644d985d913da4ffc50f52c58b4220e465885430ffa4b140d386350a5613bc37c88270bd94b162eb85eb02c2056c0b3863506de14ac765c0171d954a9e242850300f2449a658c545251e26446588bdd0b4218040218875254e4df4288927ea54f180491791a31c1a553a93fc58505ea20f2929ca8110962a7a91dc9ad1c2a26d290bc84b15092e1651889ab170a27928e5d28f25024b1285ac7950f2e002a658ccb12475385e9be848119a5380e24080f10b0932c69478bcb26fa) (q (ReplayFast.packedGroup 6 0x23ac8849143014e34cc0388d93086e030c1f48da906b9030e11981ab0f2a1c8a01ccc710e9a0b1c15091051b2600e419b901305b2030c69940398ad6193c16382a10e9a364c8e79105056600343a78c710e224ccc642877b077a3fec6c8822f0f3e04e401c897d0cfe19ec6e785ab1b7d1dee9d08a9d142a290c4ef89c114f203540f68f0b05d51c46150864f04620764747939924cd15ae16382a10e9a4414638874306823b9c57480de858f0b1c14f95690e9a4a741a0874f18e21d0c5b8867b26560b7a163c2c7202620ea163c341066e55a20fbd2fb14bd037e211856b0839003606f80990e961d0c67d803d0e9e1d3439282c7001a2aa45538a27280e2764196831b066228f450790ef1375003606f8099155e07dc06f8099001a4f4c3a5874319f61c4452f8a6f0b1a4b449a84711813233ec36080990b9b29a42a5ce2f14f10b1e3a182c70a9507de3a792ff18e2150c90485f703ee173c269813f827e01c22a5c09915550b1e00b82c7013200343a580df15321d0c67d847b981e2752163c7430e96026406f822d802e33ec11642a591d623c416c422d959e2aba0fbc0df007a1d2c3a187250a86026467d8e57156202d66c28a2c801b1d2c3a1809901be33ec32782a5002e08b42688709016a00340fb82c70a86395c35786b720164f02163c00d03ee11ea05ac22d0e12134415280150e9e4bfc638874d0e86193c0cb85fd016a150c86e81af058e2d0c62886ad0932126c31742c78dca50a2116c017054a1d2c3a1809901be33ec3a792ff007a193c904822d058e1c8c4b0847b00f21abc08186b7155e453c9bb447b802a4372163c2a50f22502c006422d845a130a152c0df0e9e4bfc1528071058e134ca17847b229e193c26984c301321d2c3a18cfb155e088400b95d6854b1d3c63880df0e961d0c327813f25fe152c2e785f70132152c67d90150ffe0a9461740df8e9e4bfc638864f01be004c2a5813f0b9e4cd42fb85fd00aa1b8c85f877a81bf1d3c97f864f01be01c416384d3285e015437182210985037e388874f25fe00f4638864f0276015437185cd0ffe172406f879125320d92388c74f25fe31c432787c90a8601543718bab0ba213443848c2b1bc63dc438885ab035e00346288197195d2eae2fe85f90b86037e06f928109851f263a792ff0ba6173c99a80b50e1217dc00580550e2300540fb87c8807b00dc01e871118e2050404c874f0e961d0c67d85f725fe17f42fc800b1756134c157915b185f2abc53c94171ff92eae58693c30ba52c36acb8fef168112b61578bf6807b31c40a08b0d2b2e405c0b385d109a24fa438480990e961d0c01e874d24e2057c67d80170e221c943278f350c6214d424f8589095a16b4356948f175630bc5578e6313f530bea06914c961b31c40a08b8d055e1d3c58c8c2f00e2013c0b2854b16191c4663881410e9e1d348828c49202e1c4462185d5171a152c0384c4398e205043a69105202e0a84aca8ebb1886002a624c64f2a2e5672621c2a127c62fda617cb1927c613442ea815b029201847d28070855f0ab41574c2588a2310a605c00b0f2230da600c59f18492ed65da83a318152ed617f92e308352e8627b841d0836058412580609707014436a8b8283771fec18181bb228519d606292a28ad70984963437d8b5e20e42b58a5106fa29cc33a8a9708d2206c55586b7293a44e44fa8ba11ede283a5d0ca3d13b22a5c0f682e51b021a621becaab0ad6527430081c706f9209e31886370c0a14d22d8caa9108e2aac04c8a808ad716c47b089d9104e283c555856b1fb62a3433a8a970d7e18ec1de90a110ed15ae4ec8675152e209c50781ed147a15aca4e82e513e9209e413833d15562cae69083e310f221dc30386052109209e02b856b0cea4a0a3d1c1cf1022352233ac0570f46283c5958a3d104e2a345a58309068627644fa828d1022073c84d8aa91f76311c33a8811073e07343928dd5153d2cae1a28c8314c62a346018a510b5e2f044fa89d900820c3489f80af225d255e89c87a312ae2aa45928017151a28f44ec8b2b0e4a21ac1bb8057141e4654a4e89f496571e8c7dd8b25002e2a3452889d928ce2a7c31e91c114c52c963718f67104d255e3d18a7301322a0429f8851108e015c89c88270b5e519c54693fb180a2a7c4fa863d20d235ac507484187a61072413c6e30c9a3f6c60693431f023aca3d1c7a313b21b8c54685a9155649346028a271f4655723d1c5a910711aa61d284188b4b061c5a2456b8b4a2a5c40d856b14e519d66d68a268b4b014455385ab00a23db4553456b80a22a9c2d288390de227645468a6300a22a9c2b58a7320d2206c54b86eb1e0627d464089bb067a21022b5c051154e16947e18a97103a20f45078337067a41444fa44eb955627ec73a89de88b33c1c35941198b562d62046c5e10192015404c808d023216bc5bb883d180a0d146a143f19556005c3548a9301b62c921daca0f0ad628021acca69028b2a941da8aaa8233051408c805506b21b8c3268d4f107640541a343598192026408c8145011a350c2a5886910da094475594d728360fc42f792091bdd051602a809912ae2f7c0a242eda0ba289a0dfcdf11431051685f81308233032402a8099011a13ac3d1814512ae3124735886d17be1164af287ff0a9201c40df86eb0ffe152474082ed0232) (ReplayFast.packedGroup 6 0x35d485f8a190d9e18aa6bac099143e286c29d8017144a518c3a8cb350ea235966ba9148966b28ac9c480991df91d466b280ff145a23346b88a2713fa378c514886928ce37542f48a230ede1d445108b35138d378e516809901fe35946f18b050bd237bc510864f16ea3754121824d0f2a1c8421584d49bdf28b407f88cd144e285c8fd89e31ae227f418582b89bc721a46b2c0ff142e1d2c5108745144e1c9448991fb06ee35926eac0991dfa28ac4668a1711921c943a580991dfa28ac510891306ee289c8fd8d6593c635944e348c9922602643da8243256a23226e4c58d143936a600b882f159e36a45114dbf8daa4dda6d4ca1b0b3626a42c48d931b522b845dc928f01ce36fc9008527145a477495d8e129b7f11e46e4879b145936a63008a2c9b27180c0728bb89b0f2ffc98891ab13c6026450f8917143628846c9928d1b0d364e07f8a249b0f14ec6c0c63d2225331e50d83f923024c448d589e32622331c2f786010b89331e04c8a1f0a76201c0288b8b10ea288c3bf9149198d35d604c93d69ae3030c89691de95e3195c32c95048d3b1a745784d5f83b61154a1c4d53802e155c4318a6687ef2e9c1fb462b802e18aa6a7c8111c69028e04c80a29a6720249a74d2b8fe642ca2a3d5fd0a8d065e2af8196931303244c44af9802a2be2689c09921a130b60288c2c9a0b0264a4a4075904201d25dec0171779340640090ec99eb005481544c78302131a660c881183d32ce4418e0a99630a34a2e4289a3ae0a22657c0992ae9079e06481e698ab151487247398d721ce20b9c2a302e508e614f82388e6f151439b4c4f8d72452a626c0991e9d3126153915a93030a7c6f948198f1e354a155c09910310aa604c8f68827b313404640cb8552032a038c13d00e104de09b80708287050c03840ed81da01c2060c0c100e105260a48070815702ac03840a5814a01c2050c0a100e1027604e807081970aac0384091812201c2009c01301950536009814c81eb004c07a401180220532078c01101e103ce00880f281f3004407c454793aa26dc5268a97130228e20fac601053e07d42a3830101de4b82615cea50255151e1f58bc483eb01ec2258fe1053e07d42a382fd1f2607fa40bc9d10bb227322b8cc551469151e22580791fc20a7c0fa92df2285112e14f81f51be6039c68c83eb07d2205c96f8e5703fd07d63fc87fd0a8e4a3c2a2857106060c040fa91ff26fa205c2258d510af23a94615457988ea169c2c2444ba51e1ff42b8830306024df422585470a8a47fc94787f9220215e2621c017105d30be63892ce98572d0c72892748af3300493a8b42889735c4225457181de039c2bc857110f24a3c1ec8b9f26f92eae90d9442973f35d443a4b858646297c00b8a6316a3221456748dd959e49a4a21445d80721d2c3a18aa9155a2a6c360845d2436290400b9443065a2772035c05100d511763a5845d15622f7489588dc9653005c96048ed8bde159a22ec74b00722ab43a1845d2bce23b45098ab1225a12fa476c01715522a6c36091d32581117690d845c85ef0df44dd40a7815e376201cc2f70e9600340539207007231c43a7874d0e861c9455889fb150e203453485d910ba277c4fd8ab1288e015c19d81a313824c8c192927117090bde17b80a7274200e47ba8a9c8a0b02f42cc8dd885ef029c59482f716de411c96d8a6885ef2e7c82383bd1652029c01c800d0e9e31c43a6874b0e860bdc93881a3083e0a1412e932311da20dc5a842f7877a29a417b81a326460c245c28ab085ef46dc0af8bab084220dc17b86370a0a18c25d5c28500f601dc29a86370c66168430b4b9fa08e01041de8b2918e2067c1a2841d02c644fa5a8c1a320ad2c7ea518b1e96531d0c053874b294600e40068b1f9562481c00b89fb150e290c53485d916a11f2637f842d1f21002665994a500111e7e825887510f21e541ee80088ef7374c59444ed95ca28d2163cb1f01e9065e996909f2a32159c65180d51359029e21b80a7018744b41f58b9e814f057421b8bd7001a31c43a687430c9e22e405381a10b5e3f6c0209063104e18047b9860710e6059413387230242307426a40a78072057421b8bd7001a31c43a6874b0e861c948ab85a10ef618840cb88750f2e0fb201cc00d18e21d343a587430e4a00e4053829f05422f5ca4e8437096e3f64061819707da1e5c43a85ef0c423dec163838926b24dc427640c391723f643bd88390de214d483182c70bde0e24061937126b11dee7ec88b90b1216ac29a82c701872c8c77e801709da17bc31985d710c6030c1bd846289db2c8c1c4877b110613b44dd477b802e449406187071a2607dc4d489c711a2287233dcf0b1356272418c89fe8ad709dc7a640a78072057405341ab8c9e07644a08b872732080a0aec43707ce0f945cf40a7807231c43a68743014e1bc433d9013106e5214413815f02ba0b720b9c1d90381029e8a9883b06825274053864f00721ffc006874f18e21d343a587430e4a2dbc45c8535002e322c695843723fa06ac39185d703ee1e5c4398633032e05ca21bc87910ee0d763cb8f7283570d043ff853723fa0b1c59187230ede3bf40d542c7947228cc4d589ff215628ba0d5d5fd03560b1c5118a1d143242ac4fe42c786f6218a0d5c9bb0ce2268a061cefd10b9029e32780390ffe1d3c3a683372026))))) (q (q (q (ReplayFast.packedGroup 6 0x28844e39055144a519c5164029875a1ae441c85af0052285c5bd89e3135202f450c858b13fa03544f1830f1432053c4e34029907216bc4d486b90cda28ac4f1832107f200a41e18115145919b64d4866d01111ae685f80888cdb278c79e8bcd087a070c62891a68b8b11e4a9343ad96de2872044c089208e015450f8a1b011219b42e283ad145a35c402b8115135228ac23185d90dda2dbc781868f8d1e28722b1d2b908bd0eb602a8a1f143602242b185d9145645b41d6456380aa287c50d80890f92158c1bb820922da28aa2b1c5c50f921ae4513866d142e28642b181c3138e2c54a4e89a88f931d443368a170112278c1d68d8f14551ae62e28055143e286c04480c90dda28ac2ec8b6f1ece3c0c648468f9a4a278a2e2c68f293a1ae450e8a2313fa271c50c8d39144a278c3368a17138e288c0f6881d0b8a28b235cc9fd0ea2286c02a8a1f0a76005c0448a230d72071c8d58e43145a289425b8bf68d735274347ca2313fa19b450b8a19011226a418a868f0b42461c51386c3138e00ec698468f93fa26a450c8a1b0b32288c40e8055143e14ec50e94771ba119b6347913913fa288c50c866d143a11a450d8055143e14ec73489a88d1f288c50c866d143a286c49e8a2d0bde30f2336ca231432286c02a8a1f0a76005c0448751218616847d189e3038e2de44e389a9064a02f44fe91ab00761664a1981051c86070c0678a252586160c2c0803920ee1a1a2e2c2e5077a10da22fc59308d214fc40d856916d2034c26f4089945a117c0448a2b0b8a16ac5e08bbb2ac1171602a8a1f1436022451585d9166a117c00b800708c643c2044ca21060e03fc6b88913142e27f41bb89c70f4602244f1445f80aa287c50d8a211432117c2e2919f145619b44d4868f0bae21a41838d711fda246c4f1468f999e286a336c45f25e5171650c858b143a1be45b7445f9432286c510845f0b8a16242cc89a9019228ac41e830906860cf44e389e32a4246ac6b345c580aa287c50d80c9145617646678a1888bf015450f8a1b019228ac2ec8a211432112429d8017227235a44d443b1903a1fcc34782e8875b28b41e18307944a045448b8a210c7a117c5138727075a3ed451186b9076228a44e383071a9e278a1d8c11508be289c48b8a21075a3ed4511804307b601dc03d8a250e4e17141d889fd10263f3c84287af0f92187443684150cda2f423e4cbaf25d91ebe0d2833908410ec608a83ad1f6a288c0218a1d08be289c48b8a210d720f6c51287270c7a0ec22e2c115122e28841d68fb51446010c50e845f144e1ae41ed8a250e4e18f461e89fd07632f940d28c2713c6353c4e343ad822a245c512845f144e12fc7b989fd0762288c1d687710b8a28a43e48a1d17ba1ebc43a47c9944a288c22f8a270ee2207448b8a210e4e1f244d48ac50b5a46ca562c91714424774293917a8f5f288403c89fd144a2cf428387af143a2b148ee8be593521f262ca87c8958b288451287270b121f244d485ad22f51f26510880314461ae40de47af8c56167c50c8df1143518ae8ee922c8b8b245c510913910f226a463683bd0b8a28742d089911a2d171686a8e1d1432558c4f1445f8192361c51443b19ee62f241d6d11b240104564e380cd1452285c0f38115143a0eb45138885065a0ec48b689e3100e303a1d8ca17144e28a4196888500a24ff21d6ca29142e2ffc988853313c62b141d68f730f1a0ec451089c71706163450d43b18dde3e3a1d6cbff13c6201c98889fd0a66026450f853f1716286c511858d215e331c960903b0b5a1adc510862d0bae40fa08ac1e70c022f74021859f022a4c44299947307d90a2e2cd8ac8822b289c0668a29142e22140f38a25022a278c1918da8822b180443a876f0b3e2ffc8c0916d0796289c8cb8a2117fa0eb491e86cd0e4e286c12782d706122b243d7859b0a2e04544d441e7819a28a40288a1703ce0a2c5ff918122da0ec44fe831727f90ec65148051142e39ec4d4832f27f90a2e50c8a1713c6201c191828b144e2214176c6d928850a2e50b89e3064618045c58a230d8e3fd450d41e7943203345148a1b03ce2ffc8c08dc5144d079e00b8a19143a164450b89e30646079c14588b905da289c66f8b8b0f0a181c4e38bc5170643cc51042ed86461644442882e85172f947b98bc91a2221e20f3ca1b1432288c0bdc6c71fe9033650b8099143e03240668a2122da079c50e90470a7e28640bd886910da2e743af837702be209c2d789a90516288c83f85ef10ea21e4319850721710a2e4f189a91436417c371864d01320a2c5af87ff0ef61f220bdc0cd144245b44f190470132287c0f38a1d0a7e175c50d93930ea2015c59285af13fa117c51140cd8192289c512863d02f621dc43a8f7307d227f417680cd14361adc0df90bf14460ec44e342ed82f621dc43a8f7307d218042f786610192350ca4e85c482f70324330876f1aea39ac1768d4310da3474a4e84f102f616ac2d090bb1432287431990d51ee621cc93b8a2285db35d43b78a250c7a19840648a2715de013c1278a1b0c56278c2b189fd138e1b4417690bf1f7e288a176c66101920bb2315c0c9144e28943938661056637544fe91ab0c55375650d85d71ba935d643488a90bae278c50d8d7513fa375602b8f771352349450e4d759152278c0648a27144a1c9c330828d0c57) (ReplayFast.packedGroup 6 0x2a5442b8a271e06210c8618f470b562da4855862290af0a5c58a885110ae3c248e88f47067645a431195ef1b110b0e7848851120621445928c75058600a478486e70e4a1f342038533162a00dc51386231fce2f44282886497a321445928c751f0e3c22161cf0910a22c941618c74979b39545ddcf7310e92c964288b2517751f0e0ce87c30a623f4a5ddcbcd10a23c2439287cd1b1203cc2998bba92d3181c4b44bcd90a23c243748d8901e62eee3119185162928962c892c08e7f28943978a208e631cfc3988a8a975f176467c42fd99a603b417e86570d692d3e130800a96972f143594b259e12240e3c28f268f4f35bc848455b8f9e3b3c3d3434395121cbc54a42c3880e3e1c5138b15164a219214bcf09052e1b9c48142979e12214407d8865002e2c5402a8fe726da176414b8a27017a37642ad85891e4a10f429991cf21590a5e02a936d10a203ec4328a891e12430c1a08b6922d2188c2348e691e8e214407d8f2706762c544328f09052e2cac5138b2500510a5e199900280df1fdc14b806e81f7208402b8d8910a231d45448f091e8e07b41618a8901f6214463a8b4b1dd220745448e3701f60d1419e8ee9068628dc21c92f5144e1dbc5498d3f05c92d2e4288b4b18e9246e78391211235240e481894310ca2c547848407144e2da44288b250ab200dc3078fe6964b539c6c449039e121c94481848112362c944288f091e4e25a61ee92e8920725a43928f09164a240c2c34b258bfe180c48d49699e12214459249039e121c944b48902964b4a3c9438f2692d306142ff891a92073c2439289030f0e4482481cf090e4a240c48dcf07006609fc3e749039e1221440c192e91e4d110e2cb8b14840b165ca0640e188fe1204070410b82162a2c3a0889c82171ccc397961481e703cc1028d89169e31d418d8f4712062c9414f83091afa407479383d917aa0bfc48d83a312e2042c45389690885042e5ea810b2925246e20e841b02160a0448d4b898b5a42725b4ca710e5e29b25a7cb25293a03ca592c20501e6240c6c48a27064e44e463a41118e5e11240888a70962b29843978a5c8c47293c3978a4a840b240c079901d1d3a2a444ee820513f249b41938c751f4e295436b8b4f14cd08164ee890301e640743118f47063631d47d384070872299c6bb932d04092b160d288a687ab0f541eb800a943b0a7c92e46239e4e407418480f312060a7c39283d91afa0bfc311807b12d31e2c34f4623a10a423c43d8f510c46523248dc97105bd081654d8a551bbe0814afd490381e6240c4ee8a41065a0c7c63a949d13f1240e0798d891236240c51b491b9b1203cc3978a3b12070cb418f8c75293a289a079c9691b122194195932512363d1c4b488651b120c94513833118ea0c2480e8cd101e628744814a27ac0e27ba079c3d719a203cc5bc496992363d1c184901d13ba26fc192832b066227e45208c75080e2f0c4b483d701e7287467f829f03be25c40da8b5d270203ca50ec407053e017c9b281d5205a450a4b4c9bf13ba0cac520901d064a27e4184896907463f424b4c91b1e8e27744df833118ea0c944fc901d0612101c481491b9236277418c89be9237362418c8864920725e44b88cfe90cb26e439789b48f934a7420e841b03461ae614080608d3f3dcc43d469d86362e0a347c7851939097e3c286e11f5a43cc12f8d288cdb19b40be80108cdb54e40be814c88c706748c441e7a3ba52347b941bfa1120bfa08ac58d25ad022614084170fad00a635c8a2d005227f42ac8a271436005c08a808928ce28941838a2b037e28843718b7b08c62e2209ec6011d4a3e4c17a8b90819b022451680cd144218f4a338a24819b00a44fe80890dc62dec09e8b25005227f404486e3145a2dec09e8a1d1e06278c04c8a1f143626a43079467019a28aa09ecf79011100a60f38559144e022401489c7027a285c13b831314361bac50c86e31442112417080170cda3f5c7fc8a250d1e28ac43289128d1f04f43a881e70ab2022401486e3002e0454878466d9436022401486eb14321b8c51084490d6e15645139467144a0c1c31e8edf1455079e09e808900521bac2ac81e708c504f601480890dd6286450d813d0cda16642c589a91f46287209eca1b01121bac50c86e31442112435b8559144e1fc429d8edf143e04f4515466d9436022401486eb14321b8c5108449002e04542a940298cda2dc40148a1a8cdb156433684631456005c08a8089145a519c5c4466d907216ac0f3c1e7145915662ac8b59011115662d78a1b022a02244d484070b421a3a0f3c08928ce079a0c6c3c7031a100a28dc337053e07e428d4115822a286a28dc2ff16ba060c0794153835e077208ac089217e04542eb81530a362f7c515451b8bb2287c04c8a2c82a728640448115080e289c50b89c702a628843718df9135216641d64153811204540a985a11432005c2eb844916de146c51585d9143e150c2fb89030afe11fc34e91d71d01146e04489c7080e289c8fb8ff914490f0e8eb87fe82a7286450e858b142e022408a8407144e271c34f81530dc637e44d483ad865600ec32689691f0a2c520a9ca171442271c08a8a1d26c2162c2248089293a26a40a78407144e25bc49783ad02a600ec58a8cdb1f5e146c00f43ad802e15620a7c0170166156208ac08913c600a437386e3144e)) (q (ReplayFast.packedGroup 6 0x10e41658029058610dc2d08fd90b5616bc2c48a9b149a297c4db887710f217bc7b9861904da21b443483770e4a2c3c50589790c4616a433b8a888b5327c414785af136e16a452f462393e20a3c2d789b714be38dc2d4c91720be28e21a1cc8b07fd0b2e165834308722a5a2b5ca810bb2294461d8a8c8ac73aa443145598bde24f21a1c437153e190c16185ab0b423f642c48a510d16328c2f7887b0ede57f456f42cb80520b0c21b85ab0b5e03245cd82cb15462a545278a6113720d0c376883b06123e6c4f98f0313ae110e4688a0c868716a454542cb85962e6c2d782c30052026453e844313e203240fb8a9b086e19ac00b855914720dec1a186ed1e063b121a1c34310c5156652f85ab149a032454d8b711c3e1adc71b8a8906863852221c0c91536297c30789b6859700a416184370cd616847ec85ab0b5e026434585590ac615ac19b8443051e005c32182ca8887206c493896713da269422189e68ad71a2c16185a10b5e16ac21b866b0ab2158c0648fd90b12026441d86b70dda15ac3118979053e2e9484a8cfe8c47582c4f489e713de16a607d85748ad74efc40d868b0566582c81795af14f626d40888a4a8ac7032416185af0132158c06489dd139a268c40b8d25138620ec67f8979053e2e9437690948ac70cdc4e189dd13a2273430789a28ab3190c40d8fd9002e15643fb8029052a27122acc643103600a47ec801701322b4c40d8a01134e25ac4958a0708871b2c08842c3886e16842d585af148e29644d8843914de110c03782c314e61bb441d830908be00a47cd89eb1c3e3c0c4e78a33265a2814282c1ed1ca5117e72a91de8587168421b8a59088610e45378a710b5e26c42c4877108be27ac16191de88bf02645758a6a888710dc2d08a71087229bc32185af136229642d58a4714ee032443c8a731f3a3dcc30c86c3058621b443489eb06ee1c948e88a05014656c470a8c63122e417c5194439a4ee477a217c5a114b2026453585ab148e005c2c485d9085e30ec631442f81ee00a42d785a1136229642d58a470b12320c37183091f3627ac203834114e6273c1d68a32858710dc2d08a590b56291c1618a730192101c53b8a6f139e1b2c03786ed1e063682037c06f24450b0e93b84370b4229c452c85ab148e29bc1618a7722da37c463142c38b4216ac52386c3086e29c439489cf05864fb43388a32858716842d58a471fb210dc5388729139e1b0c335801700ee01ec3388a33058625e464d826d10f50b0e7088e4314090a5e8ec91ae84b727d41ed83e913ca50042b589e081ef2e5c07b8f7283d72db443c41118076158a07dc851022231d478480fb000e188a088c10d264a0b0c4288801110210ba069c53f0be6034c2b3410b8c0641f207dc85100de31d42218851091a0b0c0378c750f4e04349928881267102e634b825b0d25002672a8e51001101be428810b1fce2c542ec834302223d1c40e866b182a005c29d80b910ca1cfc4c382c31c6e2514545873300dd02e605c8b690b5203ec6028a2681f70b0c07d885102223d1c086932503d6198c6a541eb86860b0c07d86bd1c6e4e3c0e78d888223044405c85a116d104467b78bc3144e21440858fe710ca141458a410b8586015205cc0b9144e0a5c1a18469103612340869325058638dc3988851293a21946c480f3087200ec58a80551fce063c08885f10be6042c0f58696822324f41a140b9868612341618f090f5221446c484390ab200bc0f5811110ca00ec05c89871e4e026422f8fe6817304349928c150e5e073c4c780b882230b0c2af80fb0586214458a8055190a04442ec8fe68ab30b0c2468439068611a440d8e370d2d0a5e2c58b14821b21443378c75021a0d0458a829706863c24861916916d224f4311410d962a21443378c75058601547f385d9021a3c245138f270df632a42ac46fb9caa3dcc86b429790a23c9c78488510cde31d42f786fb10ca02647f38b150bb214ec14b91b50c461cfe2cc8d228df7214404c8fe70cde31d478482c31f4e03ec00b8b150c46176448146158c261852337c801021a0b0c428842f81e640221a1c2c306850436161885110aa31d40868a2701e64124337885110aa31d47938f09085e09fc7b982c32092043451393a910a510be428885518ea0b0c824810d144e3c9c7848725175210bc7b98033033a1cfc3eb86fb0ade214e4328d5516291cfe428885518ea3c24161904901e6043451385330cdf188c7fa8b14885f52343c685330df61f3a086cd8910a23c9c7848725085e3d1c1ec8333053e2f543e4900305fe017c29887af12e2079c0869536885f214442a8c750586412479388531c6e3c24392866f17a20a5439f83d317ba2a24170842f1f7e14cc3b7948d0d3d2f461618a8903da412442880f300a238dc5e88b6905d21a5c2b092c097a307b479483bd1f7e1dbc09a466f90a2215463a8f2710a62f44161872f152a07b4824885101e6014471b82e91c123efc33792c1077a1dbc2b0813516d12f46161872f152a214442a8c7501e63c9c14a873f07a62f745b48b15164b163481d48578b2a40ea42ac85510a60b0c7848851162a01547f388571f4e03ec311890388923e9c1a2853b0082353489f4857962a0b0c784886512061bcc3118d8910ae289c14b90c30e5e2da46f68a9492072c5442882c300aa3f9c29d82970e5e) (q (ReplayFast.packedGroup 6 0x2f2400541e9805616842178a768223044416180a5077a16842d585af042a07a45028a0314022784af18a0883d346ac0f442158b423f6400b85ab0b5e162404c89b3135e26d42fd81b90aa626ec2ec80c9137d07a60f48319061e270a0f4d0bd1d2d06e601594670b5616bc4d689b51d8e26e436787270d19044601580a50b4216ac2d78c83068e193437183db08dd01be63d85348057168401582c300de16bc4d880a5077a281472389ce80df16840158a6f0b5e26c452c85ab148e0b0c01480a507b235c45198a7102223c0c0dc86b714ee01bc37689cf14e63e7497b41b98b4202941618029005629642d789b107b228cc08880c920a504464f595b116f900ae052802b07d23dcc08888750ede03246b883d9058600a400b85ab0b5e162482995fd032e06e40f489ad145e3f944f341e9974e2b7c3f986430c8a25344c789051372275c4f98a3b00760de40588f3d031e34942708ff3286506e62d582c3005200ac05281110192414c1ec85af1472087c4f883790b51065e47d8a5e8223029401583e907d6002c7b98d7107b20b0c1de85a10b5616bc2c48b2700523f6404c93472bfa56bca0a837b01a2220c08889b7042a2752088c8831036095c7818337053e1be47f09143019e15a423489cb149e1ca456e40d1abfa2a5c54089bb12a2294454f89d910360442015c2c3014a0ef42d08fd90b5616bc2c4932d0056065c2f780d11fb206e44e589a3215627520dcc029052a4cb47ec8e5b061219ec18c856710761e7c70f89b705ee26b435b862281a3065c2f780991406280450389a712d623a450584690be617c42b480d1138a1b2c01d8493087e07a4681869882df176470d402b8b423f642d585af0056292c5448a09215626d2015c5a1058600a405283bd0b5616bc2c48355088203243d48fd90132065c2f78c09091200ac4d68a01052a42f418c89ca80574cb482281970c76005c23486bd0ad202e4ad784ff1e0205bc45284df112600ac50181b9142500ae2348b2f1cd200aa220c0c91fb2005c04c8a4d14be07dc68a43558b424cb41618029014a0ef42d78355136e282c06a829505ce0c644ea4355858600a404c85890b4216bc2d58fd9265a005c1aa919908820a540cb85ef0c7612448718a488923340c86a44418c76280c500844908d2124486a87ab1c290b0e05285a11fb216ac2d780f707ca0f9c1f18f73001621d43c5835502ba03dc3108e37058602941f383e500163dcc43a878b0ede0f8c1de85ab0b5e026422092850cde083c1cf8725239a19dc52f94c5148919de33b89ad1c3a2802337c8971535188616180a507c603dc2d08fd90b5616bc4c28b22888316849968a6b14b229c45028a77041e26144f58c63051a254a1aac35514e50b0e05283e707ca002c7b988750f160f8c07b85ab0b5e16849fb85ab01ee168405283e707ca002c7b988750f1605743b783e30c4211041618a468c43297c5308a450d8640d2220c5ab01ee168405283d307ce0f940058f7310ea1e2c0ae9415013216bc7ec83e30ede005c33784410c42122454a466f8b5603dc2d080a507a60f9c1f2800b1ee621d43c5815d282a220c33580170132293c7e58a4885870b0c537462191063222220c85103ee17643618a6b26a629fa161c6c31b4102962d08fd90b5616bc2c484370586029407b887708be21e46ac85ef1ee6181413480b3032d0b2e7ec819681670a9c6a39238814b0b0c21b85a11fb216ac2d78589013200a416580a5016610e4220825713e226dc19289d484af4c7c40d862110a219ac1c08257149e29144d687290bb202f46a94257903619e42348d8b04ad188652486790c41110622086790cde206c23486fb1b16298237dd31f1b163e6c4dc46798f5257f2337c9f118ae297a311d3270911188653e932714fd186699389ca8acf55344d2831913c111be7c18eb28883279c5228f9b13590c168df869e84af29844dc89f329ce275a059c43901660c1416587a90b5616bc2d0932d12f20cdc14f8ba518b6070c0d7910903fe01ec136887b1936151a059c5890b5e16847ec82c308de0c1405282cb0052005c04c82570166269c4db89b3135e17644d18cd7187626ac98989b48167095c2c485af0b423f64161846f060a16ac21c80b28373176461d4171833a107421083a3050902ce82280291202262c52f8a0b032e0a5406a8e690882275401d8319020a42f41748259016606e40b8446f92f20cdc14f8ba5019e316c2b381af0bde40b443d8c8322b9095e18280a5059600a416184370b423f6400b85ab0b5e162404c8a4f148a292452689ad0e52034c12b8a0120b225e478186a30d3d095e52689cb12ee411414a80d521820c642b48025145e09641a08b71112a320c35b88bf1496095c237430585960b0c21b85a11fb216ac2d783050912239c50091911395122652789b921562832182c2c310361a2c2d08fd90b5e16244bc8337053e2e940678c5b035e07fc13688ed10f5029616587a9086e16842d58439268e0b0c3118439059610dc2d08fd90b5616bc2c4887710f217bc7b986050c321884131826d032e21b44348251091221e42f787a910ee35643b7881b1fb2162404c89791b36350c72f877b09b257f40ee80a5106e3a7c1828fdf24710c163fd8685087a0c144dc935313590c1679e907f1489029641d82ff060a19e46a080a48c47) (ReplayFast.packedGroup 6 0xa414b956a876b2b944e142c390f638349c142978012096c015883d061220e409e82c300da0cf404c86f901920ed414b8601038e04d45c88c09077a033c11e80fb197a30d44e243b581320cf401483b5005620f418487e70a7614fca8d8135077a55ea1daca0709da274214bc63b0df2032446c8efd265a487a12dc13d058601b443a8601265a096c3358e37002e4c0212dc02b107a04f412d887723264ad400583db068e01b443a8601265a099c1de830910721adc161833d0052002404c891311921c9447a804f0342058c31b84af0242033c60e8c6f0e4618e414b83b51a9e27c21daccbd13c214144f2429785ce271212dc02b10721bcc41e83090d6e04f4036833d0052002404c940f052e10dc43a8bd71ee60d1c1be825b076a27544ee8f230c763bf41fb43b597ae0cf404c83b5085e3bf449c8cbd147110be65e8a9a876b21d4300932d17ae0cf40148735153629042828a1284b727e412d89c2852f503c01588390de61adc09e82c300da002404c866b1c6e407410a83b51c6a27c414b89e0876b33844e742158cd6503c01588390de6002404c83b5042a157c9968e37281e38ea1dac9f113da278429f91ae8617407471b940f076a0c2c4fc4215842a27421dac3b507ee57e454a43f78cce32f4936893913910ed68408a3c871328e46d689d485870b0c19ec87715c621d2185c9e51cc24a9a036c0f700da0b0e09e91aa80db01b409ed2b523263f3c005406d805601b45ac8009027a519c4f08a0d20aa283a09ed0bf1396271402b82c3139e12dc0e3813c8587157c937406d801201b44e1946713ae18f404c89d10cd6204467089cf103e38ea036c00900da0b0ca33802b16b2338412b42c399c227aa036c2e100da57dc2b3830d22722792036c81f28ce002404c806d13e627b44a989e880db0b8407b802928ce0024015806d019221d441e8f731f6a0d1c4ab90550f8d01b607b802928ce0024015883916b21adc03642579f7a29ca10aca8120aa29fa036d01d1a9e3bac74e40098056026453d800913de01b410a825710f617bc3008a6d107a44e45bc853f061226d450489d301aa207c16190bf1e5e292a161cbf91511095e3b78215086e01b4015883916f21adc50489d308722a2471b8fbe842b01b400489ef00560ef41e983db07b20f748d58f731412002c10a8abd0a22141c0d2862b136a428c536421580da06e61ed8bba82230f6c1ee800b1ee600ac295946c80db01b40158f6f00da02cc00483f681670f8c59595e110ee2f7419e86071ee6181413480b280db01b4088845f179a1e2c8b34111805201b4015821480db005c04c8a7b00da024e335884f02ba1d42036c1b914120024455806d01ee05745448e371c9d01b60498a91037200244f78a3714120c2c45588fd128a261c0148379057e0af44e995571512519c85f89891516350c5258a6d0bae207c52e80b7017e14f42c5806d1fe5024e5468009146e026453d8847274a496c441809328ce4ef2049ca8d11060444014800924b627bc504830b1966026453d884711562514544881d15ca06e472782bf057a33640498888837302649b641118012496c04c8a7b108e05749de400980562f0c50489d300122a3408880f702ba567c544411182222a440158bc1146e002454689d31786282466b8028801306e41de802b107a274c1848bc3141252744da8b59000e2a2452581ed11a229b40048fd5005106e60dc8878842b2d649a441e9a18200a20dcc02b178628243008a6d103e10dc41c86b710ee10e43b78a891c6e4bd2088c02b1786527404c936d14ba06e45ee811110f106e6a4e8a5d01324db40158bc3014a09bc0218875022317bc45d40a5841e00ac5e08bc3117222a4064949d1ee621d49c19197217e1d4c3d0402b8b5e02941de82c30052095c01581b918c628244da821513a500ae0f482570056044420380a507d20cdc2a641b98b4216bc05283bd058600a401594670222095c0f4823711521c9420380170b560d0c0dc82f686870c3c5238a711be229ca187cc47076a0a54187863d16a6275a187d0bd0cca0c6422489ca846f41ec52c89af1406273410ac29516a507a601580a503d20f6c7b983dd042907a60158111080e16ac12b94670b423f6400b85af0b1202640f48337053e146c8168e0116ba02bc0f28237145e28c451b8571187508de7568c47002e3dac52289af14c626844e641e984ae00aca338111080e40740f485ab188e0b0c05283bd0b423f6400b85af0b120264706842f08c20c3c3fc87fb0cb2195c11b834310ea49943b790c7234612ac05680af20990d0e3038873169508de31c8fd90b12026434d88750bde368c1c48e15046e1a32187c0990b1216842d785ab014a0ef4161802b28ce04442038257085e1184706830f087e181c1a1443f9c1a0fb45e2879b0d6910be33d8017106a00a47a98bed06f615ac4418d63222d0d0e0528179106e095c015811128ce16ac2d785a1013210bc1a18354885f1ff48eb85010c66521c7f5843a86ab1ffc7008d5101424b2c89b43438546497a187c3bd0cf620d47068099168a01dc18786b107fe33a492f430fa03a00a400b84611ea62fb46cb856a84af00ac088840728ce0b0c05285ab0b42320c371864d22da0cdc1a083431c1a2d142d2806f280a05e48d88632822300ac0528111043f0fa41f58f73042b)))) (q (q (ReplayFast.packedGroup 6 0x1c8c38b7710721adc378846901990346394840a819b206c6c5899301a101b6003802b10721bc452789b911a2283401588390d6e4cc409e4003800e00ac41c86f1107a2ddc3f980030c8601b44eb8a3b13720cdc05989f3005202949b4400380061fcc015800716ee2a6c4db8a3913aa26148b6802913e2297c052c3791bed000e0158007107a20e437886b716ee461c04c8003019a02cc19e876f00da2a5454b8a3925ee2752036c643141a293c4eb8a7111a226e2001c7f30fba19ac184806d066e524405286430c8a191c4a6898f120a29fc54f89d714e228ec4dc89f3016204cc4468003116e0444338873b0e7a04bc10e41118eee457a052d4910fba29bc4a48901131629f454a8a9713e226dc51c89d5016219243258729110604cc338888d07821dcc56a406d86a219ac3f987f10fca1f741dc8ec52a35001e003806d005602943c2879b0f3210e407ecf73001602ae03c9378814b01b40158839014a21e413780ab0f161efca39800a815700ac41c80070df10296003806d1ee61e34015929680130534157400782ee01b4004802b0132001c2f78f730f2e1e343cd866b1c6e029441c883d0d6e0c2405580fd005204444f689e513e2270c78c8c6513d60c2c29f8d430c36005c94485050cca2784776843d2526163c8e284b2822303f4014802b107a0c2441c86b7014a01b40038f730f2e1e6c71b878d0c0a181c0bb876f00120264a4e8bc321b24cb4088948311520ebc00b8725034e45e44368b050bd2136408d91371e361fec3fe8665087a36849418bef0876514476240fd805620f4052806d000e3dcc134879b10e618143038177013203f4a4e90d905420db41ba910507364be40a6852d0c6e046e2458c5e81fb05dc03680071ee61e6c059932d015600ac41c86b70f2e38dc3b7956f13e102ae0048811056600ac41e830910721adc03680071ee61e5c3cd8e370cd61e340bb809901fa073c4ea89cf13a2206c29f80ab0fee02cc93c40fd9022199c392901d073e21ac7af802881571fdc99e828d141902960158bc100da001c7b987970f3638dc335826d10e605dc5bc932d014a219c77291bd1af502960bb806d000e3dcc3cd802b16f24cb441e88390d6e44e45e087970cd609a4131826d0f1a21cc303876f0012026480e8763014a46f410a40a5a39e02941579475015601740d195b68157503c0a6932106e214b42278377082a18dc25985d708c2218c78a40a586da0dd41ca814d002202ac07e400780da00ac052879f107a001c7b6811b10f1085610a89eb04ae273a08dd3290a4e42e2052c06d10f209bc1de823702ee00ac41c883d000e3db41848287014a046c14b8d7112260fb4996834706ee05e431a84af024202bc5884297805642e46ac8e0d00ae2e7a08dc87900da09bc14380a5005620e435b8f6d000e20f4004815d07c60f9c1cf90b91c6e0d1c59e8725002e149c55e811b1c3212ca143c02b10721adc7b68007107a21e4036876f00120a5c0ae828707ce38dc2938abd0a22449c08d949d096610f4699934a852f00ac41e830910721adc7b6800700da21e40bb800900520a6c6b88296853700a433590b906162f0c70642978222520a11bc06d046e21e412ac26f223908de036802b00f2149c55e9127021e20f20bbc06d0056180441e8177046e01e423a852718022af42bf810f1322449a11bc1770c022dbc11b8b9125a621e44c8939526fa48c211bc17716de1bac015806d01a608dc021800a846f35640c1843682ef00ac0368b6f01a6180411b879b0f321a840bb800a846f00ac0368b6f0df2034e300878d0f161efc0058635012705e45ee406d99c2024c036802b1786527400480d3046e284c5018809140a280404c8a07089217643ce4237805601b45e180d3140a52744d38093067a00a400480c9115221dc8fd8725077a005c1878a0281a7024c036802b107a0c245e1949d17820cf401480090132034c12a9467046e28d45198a3b0a7e18f400b8cc8846f002419e802b00da2f04a4e8bc3107a024c18480d304aa519c2038029077e0a5c4d88a7314e21c9c00b8343046d0a5e036949d05363b9419e8029077e00ac5e180931782002441c883d0612034c12a8407058617bc35b829d11521c9411b82971d8e48ea14eca551e5e26fa14dc02b067a01b45e1809317825274004883d0612034c12a840700520a6c4e78d6d14e50a6e14b89a319ae0bda14bc3bf228909560148a6f1d3628e2069c029052a1a2c31d891d077e10fc1df868b0711024e43b833d005601b45e08bc310721baca4e8297265a002443a8f7304aa17bc0148099085e282c503896b11d2269c502846d0c76024c00b8a030b1e38943fb829d0536034c56d442f80da0cf40158bc1178620e441e86eb293a0a5c18483bd00520a54217843f934642f44e7442f80520e2614a8e5a852f0cf4918411181323bf4404802902220ef4aaa950d086e096c1df888326dd096e51a89ff146628ec29f949882234cb408889c9147240c44ff4111a65a043450789d90a0a2a5a086c8091b3901b6036833d0052002408689f1071201b4086813d141627c40049139136e27548108a5e821b096c0158839027a01b419e80290012026431d82970df203240888437026a19ac1fb932d085e273c53b810d197910be31d935516110fde4f089e70ada270a14bc13d067a) (ReplayFast.packedGroup 6 0x1f6410ed1f1030e149c30b41f795562a940f48a9d28822a4a0f4ca930dd609c20e5c055006e00a41c081cb13f5008e09985d910b22a1c02a803700461b8c6418b7b12862dc418491ab138243ac4fd40238bb22a1c02a90bf004507465528aab0e52214400b866b10ba17645438055006e32dc9d781cb83962dc20e2c66b043a001c55281e910a21ca40e2815d002e29a414e9164838b095c00381c505c22a940e881f70ede2dc414d9047120d0a6e1f8864d1ee21abc14b846f00f650120e2c00703ee28545bd8007142a07a455281d1043a07dc521829b13f63d9c5f489c10b1216ac52b89df0dba0eb40e2429d996e1764853429b800e2cec52141e984ae001c53c81d103ee1dbc55892b3217e083c0f48a151e0604c43268f711d660a5c0fc84290dfd083e5348b71208204c20f4c007156207dc95989c104ae29e4521829b041e07a214dc007148607dc0e88ab12566270441d8309217e29a455289fb051a43ac1f88379130a00a2046c099011a2ac214bc685035e3e42143c7f9251e1ab4357848127e5096e6238e1484af07dc5b7421581da160a0fbc215000e074437181f707e108de6a789fa83a308740e880070c4d07de0fb821d800e2aaa0fbc1f7042b001c55241f78dd61dc40e8c0071539072e37186eb0d6e07165528a930c7a301a011c099004506ae861806c8047023401141a7956a4cdc410908a832f065caca85cf0ba6142c0054197828e2c6a0c8c3d9067206943d7841d04920a148838fce81bf0e9c06f82d6831f1b7c19892c082ef3ed48ef415da93604ce42880072945046e11091c70fa104465128a32821f18048f5410d80be1d7c47c40d19f92169c0728e8d0afd000e00b89c3000627dc06889f113c22794afb86c9134a27a4085c59b258103464d289e513c203444f590c113c603dc4fd40fd9ee607aa068c00313ee0d1c4e180d113ea27ec4f288850db62f743008bcb10ea09545dc801718564dda068cce313f5000e00189fa819b1a1434486530ca21d943ac839500e22562059cd8f13f501b60368aaa805735dc01540b18542193c5fb928f03b208c40d58f3f185e1e92036c06d156100ae015800703a102960038055240d01b6521810d152500ae5b786e30b4201040e380071f46015c0158bbf0b02160c96185ff11c62fac242801500da02c40d080b311f20294ab440b3973a2c7a058c1210c6e059400940a5a97654aa036c53509e2017c47c402b800e27ec00385a10dc6015c067883d06123a1c4ef40078056001c8c38839107a1bc4001949d014a071c5c8810f00d90296003800300ae00ac8c3837d293a20f41a288390de201041848b77265a029405980cd005246ac05880d113aa282caaa89f104ee005c1bc82bf19422ce41fe40d18d6e1dc432186f48163033401480b10cd6001c0018057005620f41a288390cc202647cf801704b5033605980a5000e000c02b802b107a0d1441c86f10cc203347cf8a2f139234e44ff40cd867a1dbc0038985016600ac8c3800306fa20e435b8b77019a275497b8a9a819b001c05980a50006015c0158b77265a461c1be88390de21adc30c80b30056001c8c38b7701622614001837d10721bc4068934681670294003800300ae00ac5bb932d016220f41a288390de21adc52789d7152a283423481ed0166551c19e40b3941a28ec5728028814b02c40528a708163001c0018057005620f41a288390de22ddc8c3815d086e00e432788b9270e03f2052c0070006015c502802b139e2ddc537918723220df2036c6010afe064491a4003800600ac41e8099223603347b980b307ca3274134806d034610541b6800906e101b600180cd1ee602cc64e826307ca00ac0038b7916ee18045e0918710721bc474a891717ae4d1c302911b0cd6107c1bb80a5016201b40158003019a001c48b8bd716ee18045bc88390de2461c2f79347013250c42ec8a6b14924dc416540a58056000c5e0800716ee461c5bc88390c021bc474a891717ae4d1c335809903ee0292066cbd70056001c41e8b77230e21d443c90b9081e2af2059c02b000e000c5bc8bc122362f5c48b883d10721bc435b8b77230e02642f786011ee618149a383db10ee1dbc0598a6f149a26dc50593551e5d02ce8d5866b07f20264058864307ee20346d0864326aa2b7c7218f888163293c4eb89b908864382036c6430e5201b41fb40a5952a27c4394806d901a218a001c007005620e43788b77230e000c0ae84371ae200e43278e0d270e3dcc9c14003800e00ac41c86f116ee461c001860100da02941618d59272d02963008007005620e4378883d230e0cdc2bd810b23864b14281912680db00ac059922e800700ac00388390de21adc5bb91870132000c5378a7d152a2a5c51c89d50a7e09dc036915722da2c8c4418ec5067a1dbc3d8406d800e00ac41c8b7713aa28e48c389b70de2293441e8309066e02cc4f880290a8e072c0e283790b2600ec4c589011292005c52f80b11e7a063c2224003800e00ac41c86f116ee461ca0a8007005620e4378918700060dfc4ec4003800e00ac41c86b716ee461c0018a7114e63e7413b81111362001c53b898522da00a4ad889eb014a2962001c003000e00ac41c86f10d6e2ddc8c3806d019a26b4528877126e629544c2916d0052279c0cb828f0149044644187b0819b000c03680990056)) (q (ReplayFast.packedGroup 6 0x86c5578a43028a17840118ab123ea29a44fd91631382277c10e8a570b5a171411bc05914f108762cb8c168437026400240138026008e32685d701324bfc2f085e303b62ac400b95150e4a00343b2937f00463b82009c09900261b840028aaf14d2060c4ef40138132004c4e089fb155602640d5809914d20aac5fa41838132051497f82810eb21f5c2998131a30a295a009c09913f60014557880713be004c55586db05564f02009c099000a1934098890b15624bfc2f181a52c4a0a043ac88ff04761f5c48d81830a6618940208c69002604820a2c099028a27ec0e3c00513be0c9c557414586120514a928c3305be013ca8a4145813205140d5c005155d0516a9281650612175c04c814505ae1feca8a800d173a1d945528ab1029f253c55541459042026402795150c9a1944329809701821a244e084f3065e4a745214133942a0c6c4ef41318dc2025a05ac147162d02ce1e79501099653d2058c6812c4a1da2052c6e5012d023604f816702c641c426980ac80db55cca60830080af0f548d4403b8a5a115425d403998920f840054037855e1ffa015c47307fd007e14f87c523ad00160028aab00562d6400f89fb000a2aac54e802b002e086c4ef91871526036c707401f94d2001455580c91562015454385d9119e00ac00b821b14ae007c6bb91871382036c6b4401f800a2aac0158bc30436295c4ef8a9d0d9629e400f8469138230343768cd4805729a40028aab01922ac410d8a5713be16242d085af14f23f644e0802b153a015400f8a870bb200dc4fd8f030dda2a4c06d8e4c806f2aac064860f156100ae10d85af13821684534800515561b9c20381310c9a29e44fd8eb31e7a10f414b401f942a29e44948036800b1ea4011801f152600145588a6900ae16845bb8055014a2a1c2ec802b16f22f0c52194a3016500ae00f8a9300ae16845bb883d06121ea401180390436295c534802b138216644ef803b000a2ac43278a1500da430c4fd81c7051a02f47cd9433020a00a40e180cf095a3d54343406d96ee1ea4011864f22ae55a499980b107361c4202bc21b14ae29a401589c10b321ea4011801f152600144ef8fd900ae290ca51806d011a373a036ca5714d227042cc89df00da023637183ac80db27044ef8a5714d22ac402a9207150e17646c789fb066e3df467f40579fb229e410d8a5714d200ac4e085990f52008c00f8a93000a2ac402b8b7b06761b8c54e933b00aa11a4543860f1b7a27ea02bcfd914f2086c52b8a690056270400f8a93006e2a7437192dc806f29e48558a1480571ea400f8a93043616bc015805716ee3d8452b8a79153a11a450a89df0dba267c48a895b148642943f9831303da34ac70483c7078a22943ba8298803f1ea401189df003e2ac40e680ff23f600a45218dad13f5007e4ef87a9003e04cc01b90c313f6073c39a821b14ae1b746b08a68806f1ea400f81330cc2086c0208037068a036ca29913f015e2ef201bc7a9003e04cc3308037070e086c3308130806f27044ef8029006e50444fd40378cc21ea410d8a5713be00dc54e86f90c763c0c4158a14806f1ea400f81330436295c4e089df0e6a202433080230caa02345348fd9035629e42c986dd133e24544ad8a151ce20a5418c80d50cca053c173863f0c8222341e484650ad1007e10d8a5713be1b7439a8145101219844cf895b006e29a406d80b51fb2514c6ca85dd0bb601b44e08665029e18fc00f866883570cdc14f851b06a901b63d4866110a200dc014913900d902d601488510f5206ac05a4037828a29a401b884d150d05164288144843716ac10e89fb1782454c3799047043a27ec01191fb217e2a4c55594a300aa29a45588735240e086c543421da17e2a7482391530de6087411b8023039a4d3211bc9df15562a4c8198ab0843b0acc8a986f3004603fc2758ab0828b051478b421b8bb24592107c71d0e42143426a41f78d6206dc1ff41e986da401c933826b0d5d07461b683e107be002a0e5c05f09ee54ea0a2c037240d02365e085ab01b5008e5348aab0046023455888cf0396290c0a286b703ee261437186f113be54ac52b827700ae27040f481d1005107de5528a9307e22aac0fb89fb154a1c9c37595c883ef2a946f88a570dd623cc86f41e9866e33fc0e1821a83a327ec0748e06828b233c8a98145130a00a40e58b6f14f2290c41d92b3138207448138f031c0e27ea0e8c029052a13f407441cb954a2aac0e5894316de29e48208a930e4e07a410741cb8d6e072c5528a930c7a2aac39389df06b2353c2d58bc113f5072e00b90410dc629e411b8a9c8047005c5528aab038a19ac39481d10266008c43181cb03ee1adc37186f1153a277c10e8a56846f19ac8618d8d1ead087632193531f7e29e46c68a1483ef2dbc4a192d916e227ea0e5c133154a2aac3948a93039609c40f4c63d0b56277c42186d1046d072e09981cb119e005c5528aab0cd607a454e81f706760d047ab41f782660ddc0e588cf03ee16ac5558aa503d22a74428801704ae473c10e827b08362f0433589fb1eae0e041e6802884f716ac5558aa5026607a454e86b71526071413d829b218613aa14dd33b18fe10f430584b284f7068c0ce852d0a4e018413d800a843b108c20e932304c2017c02d85ed0c62087431b4257834a108c20e932304c2017c02d85ed11ae) (q (ReplayFast.packedGroup 6 0x6544fd895d05ee1adc3418f42832b0c3c32a80b50efa1c7476480eb032a3ee4111809f001617f46da4195861e195405a877d0e3a03ac46d80b3000a2abc5b98961032a0aac47886b71e8606c434141958efa19545b9871b09964a7446d91d70276569c04f813f05b2173c056833f066648dc35a413b80c24a7409d819502d10aae00282ab155d0c3e0028aaf13be2a7436482ab90020aac9bb430b8c9e100217bc80127e10bd614f917e81d7004c5498005155e03ac7a0885105564ce2173c65522210b0e19f95a4855729a40028aaf189a165c2cd8a5727522702075c013152600145578aab1d7a2c1c2c48a69189a163415540b5816a001455788010e4a52e407542ab8b3629e44e08fff026503ae39280b3145a36140068a93000a2abc7a0829d01d62c040068a93000a2abc7a0885105561c2426882c324fa0cec6da42c3874a0014557880104fe510c1848ed6855700345498005155e3d04428833b0b9503ae0068a93155603ac16182ab0ba6134c38683c2855700141558aae85870014557800d15262aac366885105861db426592090b990b0e05980eb000a2abc0068a931556484c12583a3244e4dec0ce907885571b3414ec5430b9903ae0028aaf001a2a4c55586cd100227eca2193c10652270447085cc816702d40028aaf01661c940068a9301d61ff415382a1055e505c269829d0bae174c0a08b0115962aaa14ec00519da2aba075c0b301d61fe432d865d0e1a1c3c0a496270ba503ae0598725016a0014557880101d608bc1e78e9306d903ae05980eb013e0a7469794f51632132c2e9942f02910a76075809f01661c9405a885107a249f4268829d0e460d6c1b481970bae459214ec4d107a2027c0598005155e20041f794710baa500c19b814881d702cc0068a93000a2abc400823101d62d0414e927d0f0630845558a9d0c760aac1e69132855702cc0068a93016a00145578d2f06da48241c889fb058636da14ec3d12a6503ae38484d11a1a2e1a059c0eb055a1974ac78dc101660f44268927c81d70bdc04f82e725fe0abc0a482ab2b0a065a05ac8511e2e4cfc903829d01d60b9c15780b51b820aac17b92fe81d7214478b933f053a481c17a8a690fd600145578801001a2c045498aab0d9a03ac18585430a950c2e0028aaf001a2a4c5808aab0d9a0c2c74783cd079e285493e8c21061d0c2e118865d0e4a013c47b9335210a48149ba40eb800a2abc4289207267e00345498f17053a2c0455586cd241a0c2c93880eb0677313499c430b90a248340028aaf240e4cfc0068a931e2e0a745808aab0d9a0bd4400830b06760a9c15093c086770cdca01942f045e0f3c1b6433795560014557805f2b464d14ad683cf142a49f43c8830f953a448c4ef430b855e05241b98245166d0a7690385e302820e5480b920d05390bde1c98d0485eb17f41e8962085cf196c26988db29764bfa05ac4cb05ce49c403080b3016a3b7468242e78cb619740a487fb0e32132c938837285972bf44e042c394d20014557880114f23f6402887f7056a0162155cdc11a250a762e9819709a60aba0c7c59d031d047e08f81230b5a0102019d04b00650a663008df5053105de0bb81b90f32556214dc78f037100ce0dc911b0f2a00ca14cd12b2236002a13dcf511ee509c6620878b22ea0674019426b90f6573c2958b4484af2a0c4408a34837306e443b423b9542220451d422d92d2246a10dc64f0efe1c72102c3610b49060e003899e82f709fc0d295a50842013c2b9414f80be016c2f64145a51e3f3202ac9df0d923ec201cc29f1a323ecc7c640138132001400940238b365032009c0990bc2495c55885d70bc6004c392800d0eca4dfc7704013813229a44ef8aaf00aa178455885d700724e240098023028a060c67d414580aa02642f08ab1028a08146f486db1555008e04c822d13f5004e04c85e10bbe4bfc5578ab10026051401181db153a4d94364823a8073026497f8aaf00aa178400981450bae00e4552817b029e2a74364821a82f7004c153809914d2177c97f8aaf00aa175c1e683df07c249f40bd89fb03b60e6416b897d0d120cd417a80af228230046ee8a7882f7178404c8aaf156205140bd82570d922a7201cc2a70bc64bfc98a82290b82134401c837484372ac42eb8aa50436095c14083cd072641aa12bcaaf047733c46f4417b81324bfc02a85e11562004c0a285d702f62a949bf814f079a08b65218cf11b1d053e32682a701322abc5589097028e053c93e91bf1e0e2aac67d86db1bd1053e326809906ca07e40a4847d0d5a1e1c0a7417b8bc64bfc7649183262a002c2dc83e12c41015604c85e1028a05ec37186e1155e495c5558cfb181e277a009c099002605ec02a85e1156105ee04c8005012d01560098055013205ec3278aa50ca6194400981450bae2abc10d822d281a162404c8a6900b2166c53c89c129c22efa116c0991e964bfc2ef82810eb21f3c3eb855b0a6618a4137845704761a2210dc85124ae2aac67d8c8882f705ec04c8013153a015404c8aab10a20514116417b813205ec4fd953125fd05ee04c801300aa2abc54e814504364bfc140875914d21f5c299817b14ad08160a2809925fe0a043ac8a690fae14cc1028a56843702640098055155e33c410d421d8d92277a10dc09900262a7450a89df0d920bba009c0990026) (ReplayFast.packedGroup 6 0x257c09dc13b016a25fc94f8976825b2084023806700920194022806302ba069c05a8977025a266c0db89652c2906de326809b0dca03143f08d7e825b02d44bb81a7027625fc2c480eb100206dc4bd85c51b26260c2ec812d20023c1c6078992825b20040238067009201940228063113a211409641b79042026a0d3c13b12fe069c4cd887f133e338c4c941a79042078c4b983a7034e0b5a0aec15d036e266c16e83a712e6078e4428bff132506de410888112e60b6c0d3c33f01350576410808502ba1adc36d86d50dbe264c4c389770c9a026c87d86831eca0cfc19a875512fa25cc4b5899b1e9a25ba0aecde9027f266c16e8377074e466c4b9412d81f62172075c223133603ac096813f02ba06dc5b8899710024ddc4cb81a70b12265c32a897b013616344bf8479178e364c67793050b0906de0ae812d01d606dc5b88996836f05740758223025a04fc4cd86550db61b5436f8993130e25dc3a1801f1eca0b9c185943912fe37f44af415d844604b409f899b12e6060c4cb8801065a303c4c994430dbe25dc173897f00b225ea09fc99b027e25cc0ae8881080e265a096c22313360214033806500c601240228087008e084c4c9812d2c2a1cd436887b7027e0572096c21303c6088c4cd8967101a03ac32a812d06ee08cc34181b704861c940068c710d5e25844c18395108e057442f412d825a08ce119878f133d08ce0f180eb0caa1a0c00690c90e4504b610989670446266c0758655010a020c0db86af025a25cc0ae838b063e10120dbc1e301d61954761412d8caa03ac11081e3036e07f4119822916ca04b43c8870b210a1a240a181391c9104b632a86ad025a31c4038813908fa002a096c6890e3610a42738149025908ce0db89310465084e0f1896700ce01940318049008a011c7d5961501d607ec0f28ecc83f7073c04280810426085c18f8327064a1b5c4b9899712be3e9c4bb41e38caa019c032806300920114023895d052e58540f081e3035e093c0fd829d132507ee111899b01d6195404280870e6a1b440fd86ae85ef1d0c17b429792ba259c075833b052e406c4c9429792ce257419d8223133603ac32a8337132e0a5c357878f00090cee33f822313360bdc4c98337132e1954390904728990cde4068327061f21fc60742f78caa0a763be871c844703ac111892d130d088e1118993053a03fc4b988850557060c4cb429d81d60a744cb82ab061220ea155d1fb0446264c36886611f6d0a7611189930da2200c14e897328860cc418d832712be25ac4b38675074e31aa14ec2231326094e19682b8844703ac32a877d0e8a1c7438d87cf0f9a1d2412e84e50506243c76a417392ce0c9c82740eb81d606544cb832d02e50656003800481d7011c024806300ca019c02280eb2c2a1adc0428087032a265c37389930446162412991fb13361cd45e0800729461eda129c0eb0d6e3eda113c2431609088e35b808501023d8c0ca89970dd61b9c4c980470092018c0328067008a03acb0a86b71f8a25dc32a80850102021c83984950cc6118435a81fb8ede1eca0cac0470092018c0328067008a03acb0a88030d6e4b040ca89930dd2069e05a8976832b0ae40b9c973027f0a6c4cf413b8b1a25ea075c6e50dc6265c35b80eb12ce0c9c96b8977016a265a075c6e3132e1b944bb86b701d602d409d40eb8dc6265c19880eb12bd04ee594899681d703ac371899706120cb418d897312d60a7c8098d7d027e1a8c0fc81fb0276002c16d82d903b60e4494e8233098a1c7a09fc6550d6a4c14181413b8caa1a8c0fc81fb0182002c267871a81d7118437289770dc6265c35b80b50102021c24a40b58b2e25ea03fc7ff251e10cc2418509169201fa059c0b501d6236c0598851000a2abc4ef819515561b6c17b89fb0276025c09f81730e361c7426584d104463ee415590f5034d088e94e809f044505ce46d91d7000a21445558aaf0c721fe4327865d266a2a4c19b927d02e6535c47884cb00c24a749f7817f838636da0b9ce010612069a09fc13b153a001455780b313be065455586db05ee27ec07580b510024d6c0bf87a5210a0c3c09f864f0cba1c4c89194d72826285209fc13b032a02cc05a80eb000a2abc4ef8aab0db60bdc4fd935b02fe1e94131826911b6475c65784cb253a05cc1298f3f027d05ce0028aaf0166277c0ca8aab0db60bdc4fd813b016a03ac9ad817f195e132c94e87a504c609a41379085012e236c0b9822715260c2c09f4227838604ec0ca8005155e2aac14e8a9c82e74a740028aaf02e6089c54980610346484c354430f84d2001455787f9013e4ab40b981c315260a7631d8db682ff236c8eb84d1266a17e42e887f916d64dec630944a827702d407589df032a2aac764813b0f26002c2fe829d0b9e05f40bf8005155e2aac36d82f713f620045c98ceb14290a760028aaf0db60a7209dc0b5000a2abc4ef819515561b6c17b89fb01d604ec1874223866e49f4111813e866f53c42fe85ce8277195438d84cb0e3a3b2446d91d70ffe027c2e18fb9250206c40db80610276545477c86b5254a128442d430f800a2abc4ef819515561b6c17b89fb0caa02d438d84cb253a1c7407588db23ae0aac5498ce724260b5a155c71b09964a7438e88db0d060c2c0d8813f80c223c409f93d0832b277c05a8005155e0c3c32a877d0e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ed202bc08312ce021c4b9808f00ae069c05a40578106259c0438973011e015c05ac99b071622048cd40578106015c0d980b50dc21fec7c8867f124102d6041896700ae011c033804900ca011403180eb02122272043c08312ce015c023806700920194022806301d622740438997016a264c0648109ac2a14644cd81e303660782064c0b51326020c043899700ae1fec37080c90dbe25dc08481b31f22077433f8451048e032c1ff84990fad04260418967034e09ac4cd40c9816a264c0418967010e265c403808f01921d544cd81732885032605a89930dc2020c4b38087132e201c04780570ff63eb40d981dd2886017c0b98c13133502d60418967010e265c403808f0db6413c0ae8c0e810f015c3fd804700ce0124032804500c603ac44e80c90212264c0e28085010e02d2064c0c90213023c041810912cd03264c986dd217e25da041c12d010652744cb40b5816a1eca041c057053e25ac150896f011e021404180c912e606dc0fd40c9825a03ac064817313360e9c09d886a82e721fc0b9899282770cfc1d38bdf1c0a13dc4c9815d0ece092cad240c9825a032409d899b010a021c1d3886b0e4a38143db899283f70efc201412d825a265c064808f002e026c9604173933e04fe3c281b882772004064808f2885032602b86b70dbe0322096c12d00ae1fec023806700920194022806301d6227404280870f52071405a87b30d6e1b74064c01f12ed02d639287270e52261c4cd86e31249023e02b808f132e0c24023806700920194022806301d6227441d8c8319a258544c981c50e4e04fa047c3270636259c14f896a80af011c033804900ca011403180eb113a023c0e180b52c2a18f402b89970192264c3938af28193011c024806300ca019c02280b52c2a015c4cb86d5019205ca08cc59b12f50326064899b008e0124031806500ce011405a961500ae265c36a808f038604647e281b712e60cc43ef895e8233011c024806300ca019c02296150daa200ca21831b065a0cc44b5897312be04ec9bb40c9808e0124031806500ce011405a961500ae265c36a808f038603ac687889c80af011c024806300ca019c02280b52c2a023c0e180571f8a1b4436b8993023225da02bc04700ce0124032804500c603ac44e80b52c2a021404380570d6e1b9c4c981c50e4e1eca02bc0470092018c0328067008a02d4b0a80570da2082c4c981fb080e259a02bc309016a023c0e180850102085c0f280570cb2195c0f08e01051203045ae895f063225aa02bc309107e162405a8081010e1ac41b28461092a25dc601895f064a0c64195896712d6015c4b940b5811e070c05a89770426265c06489930dba08647e240c98426265c371864d01922d6c4cd8967043204247c38b6f12e6257c4bd897f07160d2210cc3091905084e10c815d0426264a10cc0b512ee1b7c10c8233802e510a10cc99f06120c6c196833112d625cc4af92bf07b235f42a0800a842702d44bb86df011e070c7e286e1011e1934193831b065a0cc44b3896b12e6257c0ed8d7d28723c1c63d87570f9902d605a808f0426193479b8785133d084e0e18213208e265a109c9930dca193436d808501021ac40f28216816b11dc05a8993208e265c04781c30db6084a0aec87f110a05744cd4213810a02047e2821706120c6c19681e512d625cc1ea82fe816b02d408c8996816b11cc326808f1eca1b944bd80b513361d54340851d0936084c89d80608427016ca9d81a3160a427205ac47912fe19340478f6508e61b94119896703b6076403088f1016a086402c40b586120cb416c83a512e5023e023806700920194022806301d6227404789670306265c109899b0a3202d44c3426b92f608ce023806700920194022806301d6227428c8987064e201c1878993046646144bb40b58306265c0478967064e201c109899b061e264c3708c51016a1b7c4bb897b04671b84326821917ea01644af897f0447364c7839000843314cc440899f12e61e144b48bdb186d02d621e864d0306265c0478967064e201c109899b061e264c04280810432079405a8977132a267a05ac081010e02d424b4213811e259c0c18997034f069c4c981e3864e011c033804900ca011403190112c2a073c36a8fc4834f201c19386db209e303c442815d922e25ca09fc085010e1adc3d941098dce020404189430232257c4bb897b017a1664084408f811e0aaa096c4071325023e023806700920194022806301d62274096813f015e069c4cd808f2c2a03ec36a863d03c606dc43f8973133e264c109895f067e321c0ae897b1c2a25da109c08101060cc408441e3808e0124031806500ce01140479615034e266c400812d1b7d023e0d3899b025a078c047851521f5078e32681b710fe25cc4cf89930f0a1b8447f89690d5a1a14a42826b085214745ed8f72834f04fc057812d0102020c0d381e3036e25cc1d382d7067e04244af41e3834e04b462141a786120cb416b83a712e504fe0d3895f0662078c09f81e3034e257c198812d2819078e0db897303c6442c4cd41e3836e25cc0d3895f066204b4023806700920194022806310fe267c4c989691e0e512ca9b8ea70dc22e0cb0a41a7834e25cc19681b705ba0ddc8cd41b79102078c4cd41a7867e0b6a0aec1a50b5a14b43ec863502f63dca096c12d06360cb4198896b12e6) (ReplayFast.packedGroup 6 0x94c40081a51ee60f6c20e8377253a14b465287d8841706941054253834a21fc50a8a0f041709ec9d440df80e60c6c2d68a15034a475c19f820b0372048c55e82cd01bd045e0d28eb680e71f4c03991d705421ff419f81a50b5a273408b8377253a0e941d382cd13ba048c8ce820913a2177c30f420ba10e446c60e4117822e0694150833f0432084c105886b0467108c1259322842716b40d2909d23ba05ec20e80a51ee651ec0c386168417069419f87d9029e4c8a08bc1a5067e14b4293929d13be037e88d8423169e1072039c9cd00e616242c689cf034a037c08b89de838b069419f8631038a1f642ff852d00164a7461441178c0218c206fc0730b12273402b81a50b1a273c19f80a513be02645b080a7829e14b494e9322814b14cc8ee817b23e1015e0d2833f00ae037a039c7d3139a029408b820b014e277459f833f05ae07549128061187202bc4e986cd13b21d6c4858072814f082c08b89d30fa602941098ab30d9a276410c89d10cb2029c0d7899513bd029e4e6833f014e0b7a10cc09913bd084e67289d28417045c3e980a5067e0b5c0ef8247058501ce9b589d1139a005c6ec855713ba175c03941178fa6029419f82d705b207640ed80c1287219447b289d9139a005c59f8ae70d6e275463d84b5022e3092015c6510dca00aa052c20b253a0e9c4ee8391138e21241bb882108aa005c42f88610e4a175c40b8c19014a069429685ad290218bc25885f71d45082e1d389dd253a0ddc4e6820b13ae084c59f4217834a2e22109c9d30d6e1b3482489d90efa14bc3a387cc841724d44e941e395e246320f0d21918fa0b720dbcc410015069e8eb82a4805b00b44ad4183a5e21ac20b9cd7d00d73c1c96440318c9a007c7b29531287100b649d81b712aa248c0b9892b063601ac018893f005a25243008bb917ba2f2c12a887482e700c449f802d129205cc0f0893682e700c449f892302e6249c0d381831275069e0db8955034e0cb41ec893283c318045708bb9255e4a3c0778eda830706dc8c2895482e7248c018893f036e2554028802d12920acc1938b99193101ae8c28936806324ec0db895500a205ca017c0b5032100b60db801712aa060c49f895b006200b40f1894d0c86248c02886c928c100b649981e1123e25540188183127e256c017802d1cf6018c495892f077e01aa0f0c183127e256c5ee895512b600c40c1893f077a078449583eb07d21854593800a83c325540f08051005e00b417541fb8c26533a0f1c77f03c5078619889228063256c0c1893f12a2078448f81fb12662f743608183127e00c41ec84a7125644ac919894c83f70cbc5a841e192b625440c1893f03c224dc2d381fb12462374193832d0636249c4998ccb125507ee0c1893f110a24cc3008bdd10ea069455e84a683c32544360895b030624fc73d892b03f6078496041fb92a21b040c1893f12b601440178031062e24cc6c58699129a1dbc0f1d12b094e21da0f0c59712750716301930c834f0cc418d81a6836f001c4ad41b391ee08c41db41a7923e260449541738abe05ca0c1c183032a25520c1c81b0abe24ec0b9c58d1da10576372864d08f22f1c35884b118a206bc283928f018d055eaf392c082771ba462e8261173504b6501858d140904666b28a9924f62a82084d42b155903f677e884f150903aea2a8a470b2e2962068c07700f2074493340c98d0a10a45a14087802e2b3a042d28f010711e406840818ff24a3c0d7868280cf1fe43d6406592423062031cbcd1caa1e2c07e4045808a258a02bc3a9213901261539262808f0a7c1d39362808b060c4cb808112ce267c043899300c601940238067008a012402b8f390d924c4404140818306265c0408973065a018c032804700ce011402480571e721b240db8232810302044cd80871326267c0318065008e019c022804900ae3ce40c189970d922ffc98889171eb63eda040c06300ca011c03380450092015c79c8183132e1b24400808112ce0c9c96080eb12be060c4cb808112ce0324440897300c601940238067008a012402b8f390d92021419c8082810b16240c18997019222044b981a5010e264c4cf8f511ee64ea48ee8977008214ac2c8812723f203944bf40818306265c064888112e6021c4c9899f00c601940238067008a012402b8f390d92021404080b512d60c6c47740eb8232265a05ac333016a400a064c183132e20040438993133e018c032804700ce011402480571e721b24a21830906360cb4198896b12e6257c05acc3d158a3dca047c29f1ab5021e043899b133e023c4b987a90306265c05a831b066225ac0c8895e816b060c4cb887f1002018c032804700ce01140248057159e3ce2047c183132e021c4cd887f1002018c032804700ce011402480571e720cb4567408780c601940238067008a01240c18997010e45b4b0a808f04a625ca047c183132e011c024806300ca019c022899f010e45b4b0a88030132433c02b8f3917be0e9c07f8b050bd221ac44e824f048a4d944bd884b02ae25ac29d949912dd021e0318065008e019c022804900ae3ce40c189970d92259c193808702ba3eda043c183132e201c193806300ca011c03380450092015c5f08f38810725ac0318065008e019c022804900ae3ce40428081061a23ba02bc2ab010e25cc0418967100e015c4c986db110a)) (q (ReplayFast.packedGroup 6 0x3dcc873800a88bf016452d4223889e27440028a83288625b460786c914f62a041118a7c889f00145418445865a2742221ca7b01322a4a156c2ad1d0911069478586846b08d41b8443f9e0e040a21dcf0721e508d6110823481db1b943268479251e03bc07684510d2210ea21bc77d0fa110ce3b29066885f1d5480886e103b6355a211c01710be218c67880991eb1105e95f80a9001510562548f8a843308644e8440fa01a013210ac59f0429102e0d2833507220f3420e421588f21ba46628737251e0852203c7970c29100e13f87bd0d3d10068c28a4c87ef0a047e943f1866614c429583d50f910fbe98c8b0486cf0d9c8d043e98cb2195c060918c87cb059431b422b801614ac2ff923e8407548410442018402080c115826d170d0f7e70489c883d73954728861503d50f2e3f4861485fb385c240928f05fa161a1e4c14306dd0f1e2308f148787026432a878f0d5e1ab423b84732536099613291e2835f06bc0ff43c19586094a1ddc6510a8a376a151c2a316cd0ee63ab867282b305643364045816e02fc02241558242055405643b78d9a510a1d6d311150d0e8e374878502764bf21c4ca5b002e00145418b3f288638bc2cb831b149229ac94f8a0686330cf490341b38cba06ca0ddcdf11491001e329864d037500160038821000a2a0a0bbcd41055d04661508b2c801305dc07f886d10d600241e983d914220264541801714ca14ec08c400995422a64321809909ee2c142f58bdd048a105c00b8c8514ea002430e8307187a3324508400981324f7c1b684c7001107ce18c88b503e506ee328906f03750e1e1f18bd9179d091e02d920f048e23fa1bfce8326c90df61f4891886d31a1c814868886cb308c78391bf00150d8632e872086b713d433f936486b313ec3824355936e1654537408d828e01dc84b836f0bea02341dd4351955e2a4c9778a9c8693027c0a485d2868f3d6c4ed84bd14210d160ec8bf286873a4419b8bd2808b0c7c17f402d805a01148654341808a419219dc0451c5501f6022802d00f904be0168045025d0066022802d00310cde0228ada865700b4448431f805a222a18cc02d008a2292187c045005a2282034c02d008a01a2026c04500990c36022888e85ff011444d42eb98ce3e644e941e393b6078c54742db958237a2166c5ad1cf9078e55094fb153107060e08a9883bf19ec96041d58d3a277a061c77f225a030c34f41c58a0a27720e0ca29147e55444ed414faa1628a206fc4a31451025e7a480f880e744dca82402b8056025c6c980570c024ac45dc4057904200ac2d380970b8a053c23c8d93067e005c02b8073253a14b406f862d09e620b425840df88f2005c2ff8e8d0382160c06f87fb03c5037e00b882d018d01ce01585a7012e1714410814f08f2364c00b805700e6070406f882d003d037e04b802b0b4e11e42c1833f01bd07063fc882d19dd037e16c8af10ffd01ce23c8d930b4e171419f80a5034a0f2c2bf8bb924a201cc94782d7244a07540088ce712e20dcc35a81df220e4c140e04097867e00ac05280df034a169c41081c5013217dc2a18cfb012e15fa0e2c02b067e0714052c1a50b4e029484e41c5904200ac0a7801700ae0714166944280e7169c1e58072859b4a740d285a7067e1adc82488eb05121144328962526450716410802b029e069400b8057067e14b4a21904908aa169c35b904911d612c42388288829f037c0d285a7067e07140a780a519f64c8c5b0852d253903f607e8b3485571b2454b4213a3ae084a0dbce51036d0a963368582852f4a8403040978056005c2d38057067e208423c847120120a2404b88ea85130304a70812284bb169c7f48479128e160c32c94e0846753842c041df80f651ec4ce41b5836a030432881de83832bdc20c4053874e4c8c1198bfc8057037c02b805300560702053c099067e0e441508b9507a6029c7608199029a0044109c0c105b1082e12e8e2683830cfc1058252814f0e44420402b867e015c02982130132321400b8051034a082c0e092c10d6e029c015835f04d71b04934402b91d6193401583ff01821184714811e8427005c10580f90383579c43f8117a07229ca07cc82125823c3c4ec8b831519029e4e786db14e5014e06f80571042029c19f805301be0a5c296826b0426045c3ec84e909ee16b40d292910c6a017c07c87cd09622af49818617024607043be88b31e5a005490141c1859a0b54945911508e61a9c35581c1018103e619f80df052e14b43ec81a50b5a18d42eb86ef053a02bc0918185183a03e4144426b867e045c06f82970a5a06942d686350fb213dc2eb8391083a0f4400585130f9a1bbc13580af053b29e46ee8a68852f16b494e8053034a015c19f82970a664274109814f054250e214bc821014f33ec12940538b5a06944108053014e4ea494e8c9f19f6014c9d4805704a509ae15082df0246339c983837280a70cfc41085f90bfa002c08b8053067e17e42fe800b022e015c410885122d6094e00b8253139e303c5394253802e0164a2189cd0db6298a08bc5ad034a14cc0bd909c81bf0e9c19f8116814f14b42ef862e80e716b40d2833f05ae0b640ed81d9018250e49478651089e11c4296843b09d218ba02bc07306362854039831b01be16b402b8a13034a0cfc04c820b04a64774053863084a702645038847067e) (ReplayFast.packedGroup 6 0x10963fc82550b0e10d43538484855342dc53642578552095a1f4c099000909063fd83e8836306c41204409903a35aa1f7c265204a0dc21d6c5130a0e18ba01bc2af0e2a00da152c22906da0dc43fd82af29762bec21882a4874742d45d842ad8cba0ab2014c0291451074675087210e3a499c28681d086b30a7c1818c9522850b2632e8cac84730cd414f8d1d04720b22176c6530c9a41bc19a914285c326041be80e70c2615e2154cfb50c29095e7da8bc92199088e00b9376836f06dc7998614836f30c40db403fa51e08c4967403183f2052a002c005150600c451a803f110a296c402929513a106f61148b04807f2a0401f83ad140d062e299859f224d00fe54080051506296c4028031146a0c5c01f89ed031620bc0c580051506296c4028031146a16342cd859714d626cc1118a48831700c451a8005150622040de403f800a2a0c0188a3505c22a0452d8257031622045428a87206e00fc2c6859b0b2e29ac4d98a4917ba010caf5856e807f00145418031146a0c5c01f92d6831700c451a818b143e00145418a8114b60aa42c6846d14d50aa60188a35000a2a0c18b8ac914b509c688f92ee84c714cc1d14257950e098c5358031146a001454182ed140e0c5c12b89ed100e09c4524859109224b02138c00515063dcc1388533027629f44e886c904ae27b44038031146a0bb4503831704c629ac15492c084af00140188a3504e2098c5ff8a8504ae117a176d31104e10aa62c68a5a84f308bc3278b0284e300c451a844f1502098c0028a83006228d4442847082b30a9c0e8815906e9098e3008a86837b2ffc54241bb8a661bbc3ea403f93a200c40028a830d6e1b7c36a86c9149229ec53e85330eaa404489d953a80632a1c01f8271150206ec0028a83006227b440386011ee629ac3cd8a7d0d8206f425181bb007e3dcc3cd8a7d0f2e29fc32182711502001454186c104c621cc3b787af140e3efc4e841bd837600fc7b9826310e600c44f6800515060c2419482ed084100fe018848909322a1c1388a810376001454181bd10fe2a141f790b5081206ec5438271093200145418a81037a21fc54283ef216a29fc48b8a7b055200c44f68c3d140e29f43b783f90e4e001454186c100a2313c5e98fbf06b21c9c36088070e72234c382842509ba230c460889f118a09e43d9848f007d06f613881bd1501102686b8d6487df03fc6ac420fa986083a138c1bb07de10241388a8488131eec3de875b159a243c2f581a3083e51c43194405830e144c005427183760fbc3de8a870f1a1e2c7b9800b04e2013c23143ef8376001454189d107de1b2453e8785150d0fbe0028a83006227b41f78a4913a20c9c29992d7150e16240f38a5b0b3626ca1f7c03113da001454189d114b60c9c8c243cf8a661bbc3e642ed834a26ca0ddc1bb10ee2a1a0dec005037a2a0a0ddc005150600c44f6848303762a1a0dec031037909861e78d0c837706ec1ec83dd07b63dcc503800b04c203fc2228a7f14fa0bb433e8a8085db14ac5d487d507de41844364261800a2a0c01889ed100e2a1413082ed17521f5435b92c10b1218d431681a309ee17b2176c00515062a0443f840484c30014541852b0a4e2a04524887f05d906ee0028a83006227b44038261081206ec54383dd001614ac2938a8114921b642498a8508cb21fca2141bb8812001454181bb1502119453d84931d7a2a12249c86d1b5e21aa232c465122e2a12232c1bb150210441308005150621fc5438f731c4618d20dec46513d906ee13081bb1ee62a1a0ddc9d1082200c44f686350b122a1c1de80051506370c1e98a0716be126c7048b8303ca29f48798a7a80632a1c018844514f900c60de8a81000a2a0c54380b5140e00c43b7877f14fe190c60d89d0806306f454081bb150e02d450380310926126c0de8a81150e02d450381ed13a1124e0de8a81000a2a0c0dd8a870062200434f813504fe29ac24984a1094735cc4d944a1867e06947a8449b800a2a0c02883bd07a62edc50f4499888a2a1a24bc52b0a62002c94e8c4107b609fca88449587ae1f22249c6b7037a2a040028a831cee2924248c6df13a111160dc8fb522361e6400541bd83760014541887f0062200420241bb950a03fc53f891714f61114023849114b606ec52d8495000a2a0c3668a07100600ac0de89b289232a145ff8a80888b2a1448b838981fe2d5c5ef824f15dd00c61c4803114b50e262448005150621fc12b8a81150e02d4503831b13a100c60028a83092626cc2448445092a124453d89d100620e2224ac005150616342cb859b14d6292419e89b289270cc44e84491800a2a0c4008dbf13a111160028a83088a28d2018c9d1000a00c4541448993da00145418483864e2742018c6b70db61b7c3648a81149200c453e445f800a2a0c53589d1065a117a238c45f14d511b60f58a8681af035c19b433da53e00aa051cd71067a028c43c879b1ee5062e0c5800515060c8c232c807080b303c4e8418b950e2a040028a830646201c0c586011ee629ac41794430b222924299813b13a21b2453e418b950210140c5800515060c8c403882f0b1218d42998a490b2e296a202c379000a2a0c191880728861adc236840504e611945358a5b17ea39ec4d9446d9972281a232c00515060c8c403882f0b1216442ca8a49136614cc61f87d50f1a))) (q (q (ReplayFast.packedGroup 6 0xe1a048c195001a00144239207011a1e3c07e90b507ce1dfc2d88a9b0f2e2ab43ed8a13012202b41508d9106da05d411489dd050a448c20f921a815b00340564091832a00340028847142600f400a9207011a1e3c07e8a9b155a1dfc2d886c10fb602cc048928f02ad02460068091015b023490390b5223606540068005108e27e4903808d0f1e284c54d8aad0efe16c4360949b05dd02460ca803d001a001442380fd011a481c85a83e7006e004c548878f15362ab43bf85b10d821dbc3f5910508a6132480f9220807b00340028847240e02343c780fd216a0f9c3cb803d2b2e02b40848a130122101c43c4109855e3bd2048c195001a00144238a7701fa481c04690b507ce00f4acb80910f1e2a6c556877f0b621b040b5876f12221fac3f186950d263a440f88336815b003407e9207011a42d41f3803d2b2e00dc06e91d5006a0b1a01ec00d240e023485a818102ed00de3fc865d0cb6050c01b4013832a19840068005108e481c046878f15362ab43bf85b10d8203f485a83e70fb6004c3859619007a0db49848375009e09440ba806102c613c450980b32582162431b4013815a004c0ca800d240e02343bf878f0cc21bda059c19501662ab2056c1950cc200340028847240e02343c78a9b155a1dfc2d886c10ede1f8c1e3403d832a00340028847240e02343c78a9b155a1dfc2d890b501fa0a844fc92431c71004e006920701fa023485a83e700260abc01e8e8f079100f60ca8013007a003407e82af000a211c903808d0f1e2a6c85a83e7155a02b40b18a1301670c5c1888a41072227e2056c195002600f400680fd055e00144239207011a1e3c54d8795216a2ab40cb80ad0302050c09c8dc1041e2394272817f0212548c05984b082ff06540069207011a0014423878f15362ab42c280b38b1240ea056c03d001a03f4903808d216a0f9cacb8091015a101c22040ad832a00340028847240e02343c78a9b155a1dfc2d886c1216a05ac3b789110fc602b453b403d832a003407e82af000a211c903808d0f1e2a6c55690b5261205f4118803d01ba47544df885714ed02b6627834280270034903808d01fa42d41f380ad0e4202cc0bf8363007a004c0c2887880270654006920701fa023485a83e70efe00144238aad03660624009819d2435004e0ca800d000a211c903808d0f1e2a6c556877f0b621b0400941b3801a481c1ae808c832f00340028847240e02343c78a9b01fa42d41f38a1302c600349038005108e284c04690b50f2a06148a8403d832a00340028847240e02343c78a9b155a1dfc2d886c101fa1dbc3f18309007a284c8988d20807b065401e8aac82ff0034903808d01fa42d475d8177801a481c04680fd294a42d20b1c1950ede09c45564109832a003400288470cc2481c046878f15362ab43bf85b10d821dbc3f18f14816702b400680fd054205dc330800d240e02343c78005108e10f49a540ad801a481c04680fd216a0f9c38b90ff032a1324046800d000a211c903878f15362ab43bf85b101fa49c48828dcc811b003418c80fc807b0c5c1888a41172a27e2009c7db2885003e7b98814801b02649c4800f028e0234157814904621974006872316060b2445184d104c24fa41fa400d81324e24007808d029208c400985c1001a0d82009c0992712003c0a387830b6210d42da808d055e05240098443015a06ac32e87eb266a002c0bf8f3e8027051c0a08013007a37042e4865d289e314c030800b1fe23cfa056c099035606542da844301324e2400781470f0616c4366854319f61732006c195001a02649c4800f028e1e0c67d876f011a052421a804f24b23a3c12780b307460ab40f281f906a1023604c9389001e051c2da845f088606ac7a080ad011a4ce40ca865b013233ec846878306d502b60ca8099035616d49c4800f08be110c55881410b76236c5808cfb0b6202cc2fb8a4314f242a410c408d832a02649c4800f028e0234ad1878319f6117c21a81ab152602cc96a408d81324e24846819501323134557400f801e02649c482af011a0dcc80b8229013e4bfc0cb408d821202649c4846d0366065404c9389021210d423691f5035627ec04682c904de00348588a931e820bba046c0992712042421a846d188a0d2415783931632571c0568c490016061c0c2808c815b571c58c809f013227ec52182af0fc642c41cc806102c602b40678185001608bc1ba83bd197d0e6604c89fb148606ac11482510e3a193c5498f4119810e4e0ca80992712042423691f5080a0d2604c81ab02124e241a494172a5e09bc1c992ff089d0d2604c810927120e440d9c399220a0e6c26581b3069111b61c9927109962d041a4426f9682565c26893e88213065404c9389055e09bc26584d10e261c5c384837506e64e1c1309471220a002c8fa83e11de604242e78405813206ac00989fb15263d0460f4109832a3bcc04c91f50a86042485881ab14d229e41718a4284df02649c4826f0baa174404f823106c2013c80b426f81324e24157826f161a0d2697f834884df08a484b837304de094439087f9080a1752007c0992712134c2a48b8d0ba64bfcad185130cb608a4a5d825106e243e4137800e88bf051c0a0854909a6196c01e93152a0201847d2800a889f027cae385d304c2132c26982af29e910d604c8ab083f704d40fd878d0015) (ReplayFast.packedGroup 6 0x38bc4f542f186a22b3a12bc01702d6095c17889f506760f1c0c889c30db6147ca21433b85e2095c48b833a85e320a412bc9c302d60bc41dd834704ae1b7c36489e713e214cc09d8f7325d10eee25f89f507d20d9c1dd829b122e27cc4fc83c722e227a2178c16b07b60f748ed82f11de2095c20889f506ce0eec36c87990206279a208c6b707b63dcc8ed83dd02d602343c5852b0faa1f3420882810c66270c57786df0d92279c21f89f085e30f6c7b991db02d60bc44f3834713861b7c12b44bf868e095a21dce2f13d10bc629385ad23b9095e4e1801702d64b0400b816b2886095c4fa81b7087627aa12bc9e1097e0a6412b82f0897f27ac3d4801702d60f1c48b83bb068e4b0421dc58d13d10cee1dd801702d60f640d689eb06764b04184813d102612fc88d87af04da41d219dc16b0b2a06444d24313958206cc18981f084832f1421d41f38c9a09020dfc65903f206fa05cc1a1093218ba000c697017207cc000833a88db0ccc23644bd97fe465a137c53b04dd09767e6825c85db194417640a387c6028a25dc05b262912de2da8616896b16d42f640118b6a00420a6c5b5029912ce2da8dd2896316d426a40058ba60012257c5cb000912b62e780048293052400244ab8bce00120a0c1410009051e0a380048953179400244a38c1a0012250c5fd000912762fc8004893717dc00244998bc60012249c5e1000912462ef8004891f134400244898996001204fc09f0009121e2a18004890721440068c9288e3195c00a847f07fd11b614f8bb4819b406c066417180ee05c2137c26f1ed5117e693848681b3099c87840d781b2035a0b9c6e902e5117632a921c862b17a45bf42cd8dd22be2022cc2d0301007600e804480730cd401c40d1a20603420e5c2cd096105be405816e830f13bc0e540ab830e02aa0c6c315031900b632a8c0a80430084016444fa5aa06aa176d1d705d9028e81b80a288870ccc50e4435809e2e82214c6e51849108e3c38ed2880f1b9425a440580be50921fac78521e504b609681b286171d3c18543df9e8206aa1e4d1c9032d0f1e8f0816a877739fc0b54207840e07121d9cdab02210e6eaf3818087333334014435f86be04421c9caed03810e1e3fa802886e74ee40e0436faa5e06aa1b6cf4303550da655f817486cf2b1c0b54363885214721b0c7d303e10d7643881f086ab174400243538baa00120cac19508450d460ca8ef2868f06541a3434f832a3e5a004c19500110d360ca8368829f06540a740df832a037a11dc19504750d2e0ca934083c706540f14349832a403a1a1c1951df504ae0ca812a8137065404d4337832a341a18cc19518e90c460ca8ad885df0654a5042db832a1272164c19507650b1e0ca949a855b065476c4285832a33ea138c19527a509be0ca93d884d306541a94267832a525a118c195263908be0ca9356845306548fa421b832a40f210cc1950699083e0ca834e83e306544ed41dd832a24320e2c195147d07060ca8aa0837306541a541b3832a28420cbc195154d06060ca8aac82ff0654529417d832a29d20bbc1950b6505d60ca8a6482d706544fb4163832a26f20acc1950df904460ca8a9881fb065454740ef832a1bda061c195156d02566dc853f012a1fda059c1952a1d02b61b386ac81331afc6a7408d8efe233443b8063016602b4061877f1c1a03bc51c819501661dfc67080ad018638340778a0b15322a6c0468f73001605e42ae819515320d542b7957c811b0654059877f015a030c70680ef1532282c18b8a23013200146708a6f0a7e0a54046947f263a03f431c90e281fb0654059877f19c202b454c8dab15360234a3f800d270e1c94a06885d06aa55f42eb811081df026432a8dff030e3dcc5e28267058a130c218929a81670654056877f19c2030c98e868b016649240e0877f011a030c05680b324922334077853301fa1adc35d87d5152228845048a3704e6220418b8f4c81fb065404680c3015a02cc92488cd28fe03f451589fd142e050e4408b2081fb1dfc06180ad077a233467080fc822314cc2d686370c5a06847b98b010ae503f60ca931d01fa0a540888ac307bd044618b81c5021322046f440fd942627fc44082da81df33840ca8099000a51fc006931d01fa03bc0ca947f1ade04240888a2e821306546b7947f021228945898a548213065498e8ad714ed03f60ca80fd142628444ff8a01140a35bc44091ac81fb0654a3f800d263a026400280fd062e285c51b8a33052a379a07ec19501320014a3f800d263a03be0a78a751bce2a3a059c77f256902b63bf81b8812303ac960408d8efe06e4327877f0e861c6c04680991cde14ac47295930e02002c1f39246811b1d0c10d403d8d92355201bc03700ee01ec1f182a70132431491c826902b100de7b995e0802733740ca93ac801b003457a809926fd00360ca87eb0fc60034002920701fa211c556808d0ede42d43c7877f07ce2a6c2d886c101220a9c2718195001a0014423920701fa023485a878f07ce00dc0098a91007a024455682a715361fb4067817d01de0dbc53b80ad248a114452a40ad801a0014423920701fa023485a878f07ce00dc0098a9108ba1a1c0068005108e481c07e808d216a1e3c1f3803700262a4422e803d012202b400a824d03b902b6153801507ce0eec6fd8db1085a1a1c7898d21059e)) (q (ReplayFast.packedGroup 6 0x7da23dcacf08f507de1db81ef0a8607a415381f704271b9423c8cc5029507a618981e903ef0d2c00b845083d3150c0f7859f076e1b940ae873708aa0abc93586e508f219340fb81e883df153429a81aa829b3d741538309073a0b6416b8415018a133c0ec84cb042605340f74557802e3b8a2a6c1ab06964062228ca9d159e2aaa168c64f0e9647cc38e8b051dde0b4465d41d1876e193c3a581bd0a861b9460c8fe308aa114493582af12ba07422a5c487093615fa191c6cd1c5e0ae419189ea8a7b121c5704509a6ce0cb498b43b783560d2c00b853515562a4c1db81aa81a30e741508b0509263c6c068853d018214220dec2a1073a2f9c0de81d08977475c757814a891f128400544898c9e1d2c24784930a9612ec244926a8a97124c43745438356150c1a580170a9628bc94a89ca8a97371400b8a31252a27322a4c32d1399150e1a58a6314a2165c208822283df150c0f7454781d6088a284d5b52a8a424a23fc50909610f2e08e83cb05fa032c43e847f104a161a2a2c2310fed130e2bf858108fe130ca70454382822e722a0c84f0ea10896258872281a3089422380d1002114f600a9093029a01dc75a80d08a73232c2c0453594860cb44ef431386262b0c0e2452fa6222a9228ec57502fd146e4ef8b8315251466327865d13190f96030943905b205dc1f2451595d21d92285c3910a16460c130800b028e3642288c3d317b9137e2ec81748467168c8f8928f07b608ca25dd5011b82002c04f84a1095d123e24784bb1b82137a285c6550f22142a1b5c71b06d61224030450d9b3200a2285c48f0e3513be3268c2289bf139c04f848f093a12ba1edc5a30e6d00160a0800485f71b1436081f085670acc193835c83b735ac0d9406582ea1c9426f83db065e060417d817d0a72019411781ab03820444321801707d20e7c183916d109613ba032c06503b606ac1be8438825f027c3ff40658356142c17d80170382137c0cb872b0e5a0f6c197818103ba1c941f4839f0c0a0c1c8b6887900ca212c0b583bd045e04ba285c2fb09be065c28592b70355142e0be817f0382239c08842fb83b6137c1ed832f0302142c03d807905f6149c2cf8c0101ce245c6c142fb85f62f740d544419cb2110217dc4df07b6142c2ff81db0a1a2ecc2888015251e161c17d87fe8a23137c1ed850b0bfe076c19781810a1a2ecc392851105fa245c1cf83f28a230564ab886808a1b144409e81aa860355ccb0283008a17076c0d5850586fa2f72281c59f02fd140629986ef2a6254ea27fc20902e913f61b18dca89f73c1c8df800b0a564c3c3e844f7a0be058a277ce3302d513b619a911889d7017c02d84b4825f0a3c09743658c9a1b841b244e78922126403044e59956072a271caeb02d513860b386e11f5a0ee478244df83b64c440d5442d819e36e204ec14d0139103e1f481aa87ff513467e4357828e12840ce84ad090e0d0a1a8c52b093a18ca00ec649003907be2498be683b7076c0f7818106a226141ed435183b607bc81b8180847f08fc13e9266869b44a400541ef83de06aa18cc5331bad0b961c780bf21d107be197806303b705d400b81c10e4a35940a781db03de0b9418c818103560fa4116853b09bd0b960ed81ef029e35940ba80170e4a0b941a48341168e131a1a0c271036e08c2172c91703b507be0ed83db065e245c0c0401d8c960072097c53b0a7a1fdc3258703025e0d5a0edc1c10e4a07140ed835105ca0f6c197819703021cb439583410cc200a40b5837903660efc0ba801703ba0c440888ae51b8e2edc05f81ef081e35221a0c2db06231ed4032864d1ce6017c126834d085a115a172c1db06a205ac01481c502ea005c0e0872507fe0c640c081ab05ca097c16d42e58e6619841bc81b3077e077417281e507ea044418881ef1b8e02fc1a08d4a89bf044416d8c5887ff00a40e281db02d60de40d9801703e20ffc57281111af240421ffc1f1005207141bc81b30f4603f20edc1db06322ffc1ed41db80521c940ed83ff1f5a137c0f843ff865e45b40c041db8e4a076c1ff832f0f6a06021ffc1f103b2076c014872509be19343708dcb07fe0d8ca9d44df862207121a0c1d311320d02116c6e1045913767b295311065136619a88eb0071135616d87f6823b0bf408e442d885a38f2255c64d0dc233d4340422186a612b42748de082930abc00585bf04420522251c4711296128c1b244a991ce05f21bac4ab0951060e32686e5010a400423c8182829305241ba44d3851a00a401b81b2895312a403044d1829a004406044cf8f7256540d844cb80ee06c406844c9abde07c212ec6e904b9131e43588690952243a262c32502c5130e32c94b2897f05ac10dc21b03e111ae0a787f688cf11ac7bf4411a1fa276436f8a5085fb0df43cc83cb05f90f6e0e081970e4e03f210fc21f08710ed619a81f2823b0f2c841887d23da0474005432f83821ca40cb425785e2095c0b583b513ea1e14671910119be4c448c989eb06a20904131931b05d60cba032c6e50c9a01921dac16b1386095c7ae89e5110a005c607414588f233140a2433b8dca193423c8d3702950bc64f882f106760ed21ddc6430ef2119a1dac9e304ae279498883b513c10d9e3638a248677018c178432f944a279a178c9f506ce27c40b5825713ca221400b89e905e22d4419789a51cf6) (q (ReplayFast.packedGroup 6 0xd24032809d00720fa40ba80fd04ae005c21c80f7117202ac3008ce119c609545dc825b02fd02ae01481c110960d2429d82311c65004601c809d04ae3d740089311043e030c96b839d0489004601c809d04ae0fa405581d10b12004404682450c022f74670912b0a720e8c9478179062a244c00a863109622c1402794e4848b081c5c2858d14de490c539401183a216240558039002209143008bdd19c2010c45c853921720fb48d1928f02f2161400a86350a661212122c0ab03a2004404e8f5d25121634a8d41f7a20200e2008c589013a00e47ae83e9206e04543008bdd19c2093c917853924924a3c2838abd073e23540d08b05009e00442234115802e081c08a858d14de2d4453941d18156027401c82571eba412496b4115802e297c0e88acf14c502ae01c843901ee383408a858903ee1804670804319c609541f68bb9015507de08a809d007203dc0fb858d28ce0c1c12b8207025a29b41bc87a3139d07de01c809d1eba28c40fb8ce3048907de5188039013a3d7407582630489045601c80f7013a10e47068f5d002e04543008ce119c609545dc8c472581045601c811528ce03dc04e8f5d002e07dc131825185d64b020fbcf5d002e07dc51b8a3d0d9a4b020fbcf5d04a229b40fb805884a3095c1f491ab04a2221419142518a7635946c08a9e822b297404e8f5d01432e0c4e6409da2da045407e80a1013a09440888039038a005c5ff88a923f604f41ce819701861c940e0876f02fa08bc86a817f03e203bc13b8f1f0f66362c21e851708c2072a128c21f007102768fd811500720fa40ba853b002e07041a4884b04a20b6c235803917fe0ebc04e4251822a0ae40a780a100720fa40e0884b069216240ba853b002e09442a242b981ee00e2050d16d0141093e6ac8b1c8143045407e80a1007205d44548bdd19c2010c392824f053e047473d850507d604442838d830b3e1472127c115007247ec5ff83af013a07040508ce1032e010c5ee860101fa05d445c91a321722ee46f8817e81430ae414f803917fe22a48b691fb043e0ebc18b8b05009e093c91e82d7066a56d489b865f014237ea18bc0390572087c5ff916d022a05d407e91fb11521c9408883e90aea05fc07783af02fa14ecac884f50a5a072c1b78461231d0ae6118811500720fa40ba853b002e2ffc8b691fb075e07041a4809d109611aa08ac11505720c5c1cec58900722f7473d850500860fac09585271b050c5e15c81150072005c1038bff22da087c18b858d14e629bc9308b50862f297452c89cd2152298a15cd1fb22da0ae408a858904a300e45ff88a90c022f746708043075e12f429c809d04a2093c45c83ed0aca42e46c980aa85730454096820717fe45b418b82450b1a29b415c8a72848b297415c8a6283df193c3c788190e3a099416291e50862513425d905a822b45b40288039002e2ffc454872523f60ebc08a81d103ee07bc09e829f043e35640618245110a28ec51c8575145e4b041848aff03ca4af47b9800b0a4e0dbc58285e92b790dbe31686330b5a42ea122c03917fe04540fb81ef043e030c00b8a3d25820cb41b041f7946e221454641ef80720fa45ff91fb022a07441d7809d060e01440f7888514763f044ff41ef97fe283c34e89d883a3298c4428a30822b2ffc08a81d114b9045608a81d1869e2cfa08ace3f14c5027645483e9073a0a844368b05048a3c6c8a387b907ce004404e40f18e9621a45ba81670c9e1c7438d82431662018201fc39d10d500e60d58039007e2ffc08a8a93148627ec07881f6822b1d140f7403f822a00e453483cf0eaa00fc2c685970b360edc53c8a570742270201fc017007e0dbc0e88a9d1c8a277a0e8c039079e40dc51681d114850f3e5218039152640dc5168bff27aa27ea1dbc58d0b2e29e410a8a56874314cc37783cf01ce1f5c88a8c01101d0e3672289c88697005c68542d194461b244e342a5825620ba11cc28f2225045608a81aa83df21a40f7849283ef4f5451641ef97fe1d1481b864f16ea21a40fb8e5f03de2c12113c721096209342154213946228dc0a68a2e83ef0e341138912822b03c4ab480f11fae04541388039002e290c5348a15145a07dc54981d1a02210bc0e181d083ef0c5c6508bb7019e07940a68a570dd211e45dc860308b105362cb86d2822b00e40a6874517fe045481b864f16ea21a472f8b050926090c0f7c24d259a1c8421584b0822b00e45ff834714d22a4c53c89fb07be04520a6c039206e55a401c814d0eaa1b8432689211b95074665a89fa837b29e45928a9c829b005c0788d6515263f6453c8a15154a184451640f1a06e00e2065c147094212b201fcbff007306ac2a183b703de00fc040803915564aa452140818b3e1b9439b80cb042500e60f7803f0a860edc1a58017053e084c01c841508a100e611c80390ebe1154757403f807e07bc1db85430696005c04080f12a7d0436189944281e3193c3a5859f20021b9423c815d0f223f8c39b854b08aa12c4630408183de0edc2a1952b0b3e400437284790c9a1ac42be87cb251e020403c8c0101e21d845ce8b0503420eb201fc1ef076e150c0a6874b0c9e07440de82d126b604341d1938719ee00fc3d2410d89121d2c2cf810d19763a3c58285eb251e0a92086c64f24d60e8422a810d0022565a0f4cef7141d05361db81e9029a) (ReplayFast.packedGroup 6 0x1282044c009069205d40be8163017a03f40c08269265e473c0f88325225e05fc374853301121f543e6828104fe2bbc3b5817909ea00a429082a7079a002c5d78052811309a478383d7033a2bac25083430112139a029c14706ae425c273403f84d2043c28d4011952634044ef400d801a002601f80530022002413840818102208a008c097122e004204bc03f00a2025c0b1809900a600fc008827103220b6a04cc011088a09c401f4097807e01440ba803f00a205ac0f88c8101f9014e01f801106824c44138403f8022245c01f4047895631a46e5403f80a6026404b91fb001202740e0884b0692005c01f81750a7611ac04b80530132005c00891fb069e0d2403280fd1b4e011a04ccbff012d014e04b8bff00a5025e00880ff012e014c07e816b035207c204bc01101fe025c07e834900ca05ac0d581f10022111404c811082f3073c1478fa11a1205fc10b8162812f025c98d801103c20acc0fb81cd13be27340bc8445038e273a0fbc1e105664c6c0088a5d152605e42228a6d038f16340e341cd83c20acc98d8011039a07dc5528179088a237c0e341f7851a0acc008884b0c7a03dc5348179088a3f647278a5e839b078415981f7039a14bc50641f7802229a44148a02839b1b540f092d70b3607dc81b81cc83ef269c98889c083c3095c4fd41d384c2002c0ce841c839b00440d28b830b1207340e98a030672229c1d482170c6247c407541d381ee165c2c691ab051e2864ad881d1867202920e6c011034a27844f483390b2e0ea410b89e6835306a40cb41c7a09220c207bc1cf0daa18f407b92d6835341540e0419fa1322d52004c05300220e9c0044179836e0042055c19d07ae108204bc011098e1d745668375189501be130841e80a7004403789170712011c0558053002e09a404b40ab802201bc1d380ab16ae2f7c582824b08c6245c1c480470bd647ec2228bdd0c02338463690b90a0e48fc2b281e10b0d03e620892c080df004448b80ab0022005c12b82b300de06b40c8826901f101be055825705660044222806f151a283c4ec8a97051a07b40b68117170505b65ee83bd1e5101be00880ab088a01bc12b83e902f205b47ec812d051a237c42583ab0b1a0aa20bcc0ab00de00442228bdd0c0233841ee816d18da42e42c485071a2e16148ee922a82db02ac061834725ae095a094c33f033e03140944167981e27320afc411288505461ea8300827b0f54036411d935e0ca44f440ab8022245c00880ff015629a42cd89c10b2e295c4ef858d14f2004419e89fb15262aac4cc8aa4822b298c2cb8a50821f147c1ae40f785822e02029c33f034a014a055c011122e02aa078c13113bd02ae03780aa81a70acc96040ab95262aac36680ab002e034c4fd81c72581034e0088389008d02ae5498aab154a1b3450a8017015629a4028809d007e3f04516403f802200fc1cb40d1838e40ea055c34725810276008849317bd01be07f8010809714ec75c403f8bd6004407f80d1007d00e61a78a8d153e200c78f401d9706277a008c0390022012c0468dbb20da02ac81b8307160a007412681c5021e06ca00ec0110072012c6dd906d02ce1d5400e8589013a40dc58281f71a36093418c80eb0c022f74670842501a623fa025c03907d203c40ba804b00dd03c604e803904ae3d74037801d043e0e741038117110a155c2c6916080df004404e803907d239cc0378e5f01e20454037811d022200e40ba809d04ae0fa400b81c10c8616f407b411580de004404e803907d239cc72f80f100de047401c809d068e00742de8114823b027400880391ce6397c00e85890c9a10e41888b9d009e057c31888270dca0812037c98500210076037801d015606cc008906d1b7607144c28b0500520934087d01102222b940f8401d803a00e41f4806f02ea012e0e28011013a095c00b89851ce6087c6b880290a820ddc08881c1051e190c0bc8e7b09ed0076008809d00720fa44c28e731cbe03c403780390022261401483e90a82027412b81750a76005c0e0801d02220b6c679401d80de06cc0e28039002226140148e7306ee027472f83e90a82095c1a3819702ea07743308017062222e45ce804f02a2057c087817d0462007402583bf1962394c66c8e1d051a35240d48b470c920cac18f88ad116205b40e9827707f900760ee83bf1962394c66c8e1d051a14ec15f81a90fee192400e832b04ea22b40b683fc81574c4401c406f807200440378dbb20da059c3aa809d04ae3d744c28b051a36093496b86b711fe1f5c34486510a6631a2037c06f013a3d7400b80ab147228f436092c0815701bc04e8f5d002e02ac442811c81e31d2c32780f110d21ed43ca8243044d04764ba8a96815702741a5406f80221934739806f20da1d54270406f807210e40088985013a39cc10f88b90c9a095c7ae83110ec22e74027815f25ae1adc10286310c6601bc24f84a50d62054c34240a387961ff408e40118072027412b8017002205d407e80ab01464c446b8821f005235940618349051e0bbc01c8d7100ca087c988813d1ab205d43008e7b0a0a141c70a8503224d05e614782ee815700e41f4801102ea14ec07e809d04ae005c0d9828d0156519c0e6811105b615046ae40f783660a3429d823122b102ae01c83e9002207044258349013a095c0d9828d02ea14ec00b84d50022))))) (q (q (q (ReplayFast.packedGroup 6 0xa04273425d8d921b1c4e5425b839a20ba12aca9d04a3290c5c789de849f1c9404c400d801a2d8a004c00909d5093600484b4812b003404a4195801a0652125c00d19d902c600480b081e700240794245801248a2121c009078d08f6004826e808b0024022423980120eca114c0090479089e00484cc8437002479841fb80120e6a0fbc0090731078e004835e81b3003406c41e180120e4a0edc009058d0746004932e839f002414241cd801251920e3c0090451022e006808a837b00247a241a9801a390a0cfc00918ed06060048a1282f700240c04179801229020abc00913f104ee00489be823b0024533411b80122aa208bc0091535043e0048ab081ff002452a40d3801229da05fc009152102de00487628133003442e4097801a218a03ec00913b901be0048a2a80930024147828d145600dc509403f8012023414d82c6800b02b4002402d85d637a2010c1a3007d004e29986e902350006004800d265e0004009818101fa05ac0ba81970e6a00840d580c307d21764069800d02ea0fa429d81110c7605ac01682db03b500b60048181032e1cd4068803700520e04a8380bf00f900860048013030200040108285088a099a010c009001a004c07e81810002065c39a8175265e00845b183e8804306ac009c0090002004c4f48a5d14ce298c43f806e802700240008013265e0d3c0048f5d1755004e004800d00024cbc00983e900422a44546887f088a030c01683471ae240745b1402d801244d454840218026095c1598009001a0004010801307d2095c997802d0bb23af454b903b022e180414c90d7203a158a016c00d00120fa429d8051265e2a6c31d802d1ad6284a016c00d00122a6c31d83e90a7600dc0164021888a004e4fd82b3152600040098ebd1555004e0048285002500761a79442800300040b58175013200841a3801d02fe04ac2c5817d1046086a00ec021000205ac10d800900920084000817502d603f400e932f03e2003418481110c760c940b180a505dd0126010800102d6086c000816b00420d1c00e8009051e00a41e682b50a660c240c081f1064a058c3ec81a502f610d420e927109d201246e081e2809307fc024402180120084000809901fa05d40b5932f016e154404b40b78012007400080fd022205ac9978e0f03e1025e69d81f080430024000801d022203f49978099012e05ac05b800d0012044401081750a9e06045a682b710c500860048291052605d42a881810e82198c010838f057502de0b581110c764e3c0e781f081330024006800101fa00740ba816b03024cbc04c83e9011a176403280b701a70d1c01b850c816f002404680d100ca060408882e5016e025c03e40b780120fa46ec818080fb044405b807c81a30a3c26940a1801a1fda04cc0010355025e35f81f0800300240008a5d003a297c53389e914d2023407d94f8800300240068051003a4cbc04b83e9011a14ec71b80010fee095c455828f006e2882000c009003a025c0468e3704ae4cbc04c9099000203ec050812b01d639ec0f58347070e19941c085511b8d028612b82b304ae01440cf40018012426471b83e90a76014452a8a9b1546165c6f5917d142626fc73d94e3077640ec53b95230be60c9c0009244813300748248009012e023404c80fb07d217642998257265e3554050858901a218040f5935f0c6a13ac57780d31cf64ea40cd95db01ef07ec2b9800a81a700346cc89a881a300340048589011a03ec29983e904d233b444082070fb2079c2758aee8143034c12b40998012025c0468257003a4cbc54d8aa30d76026405081eb14560a3c07b89dc8143002404b8099265e055a04cc2b304ad025e54989fb003a025c54e8a570b2e034204bc01d20920024006932f003a27ec04b809905662a7431d944304524ea40e8849b142a14ec204409993f60acc00e81bc812f27ec00e8a9d13821aec6aa401d80120034997801d030205ac0ba809907d202340318096813306ac00ec01d014203fc3c2809919c203aa04cc25701fe0acc04c40ff8f0a023437485ad0a6604ec3ea87cd1ee6092c577862c814329a400e80a10b2e03fc0448a5681ff163453c40a193f60acc28d409d8936121c2c0409980124cbc12840899b261ba412e8f07050d0076004800d265e00741f48257011a018c044818102ea025e03280290bb23662044c01d012e022452e811d0141025e3c28ce104d102261f48063011a095c29d808901f6043c04b89b5137244344d140979f36355451086d5138d0226004800d1d3a00b611c8a2a803b00b40ba816b02c600740d980fd204207c200ec02d02c605d400e821502fe05ac26480fc805b00b4534406f9e762732016ca930012007403782e713f600b41a3932f011205344d6408993be408450a406f952627ec016801d001a00245528a150c7a0a3488985370a76126c5708ab8806b126c29e402d803a08540958009042a4cbc0878250803b00b41a3801d01fa05ac0ba8163036600d40f8403f872a01ba01ac28d22a90076549802d068e09a400e402d801200b401a81c5030203f40b5817502c60e2c19080bd1a6a07c201ac00904d23d749978229105d00b60048269265e00fc0c080fd02d605d40b1817d017a07c40448325225e19543be817f08463cdc374853307aa11cc76691bf0f9a07e40168b01006a04dc0ce8189175e) (ReplayFast.packedGroup 6 0x540e682870006018c00a8003000a0fa40e68043110208e4103838c808754840e68141105e561c5c78209139900560018005000207ac00a80430f0a0fd409a81e505fa06f2021c00304ae001400a817903d601bc1bc80490c020fa400081cd022e04746e38275017a03fc15e813b0dde4d7c2b781c30012068402a4015800618045c5800303d618040028257002a010c09580938a66062c04980ac8087096c4408a31142e3e6c4d54015800607ac00286011cf6168caed8bdd008614e48d1800b251e16140cd80150ade121202ac7651d7e018201ecb8f00f900160018257000203d4002803d02f605f40d980d101920fd411681e50eb2054c02a82e901aa058a064c111008a058c15a81f0808b044404681c103ae05fc69c81f0807b001407a800304ae00040e6803d01a60604064811707ea079412f875902a6015402240c986ce03fc0eb807d056a04ea01ec00501ea000c000803d0f0a193437083f5045a25a43b287590346054c02a81b91ea2040c23740558f0a479c4b486e10c9a032492581e6807b001407a800304ae02341f481cd031209a401e8a6f14be282c4db89d5051a02f406a8d551a120844082403d8096080c32180551406269c01e89c4840729844dc803d13ad06260c48e7914be275420081e7834a14cc2d6821703ce013c201841e8313075c075818883af069429985ad042e4ea40f3804f0c0a3dcc253935c831309749604177839a025c0bd40f58006095c04683e9039a00dc07a817b00ca00a40b2c175070204c62ec809681eb000c1ec800101ea1e1432686e1060903d6001800504ae0734143803701d209a407a81211f36297c72289cc824326dc72289a281eb288c50d89a9007a271a074cc3d0672069413d4005836e000e13880050006071c08789fb01ea290a01dc1c70521000e0028003021e27ec53485d925b200140018a69035629e4000803b0dc207344ef80e90bde4ea409840e993be043c0d5858d0bb23ac48c2846114ae14cc27240478dc2193478392c9237e479c0bb800b08fa143c955862d0c6a1f340b087648007000401d86e1008e03a4301812102ca252c10782af03f2000c0c481b303ae05ea0fcc3e10fdd075e0e281631c5a05d20c4c0010076011c0e380e902421b840ad82a482cb000401d8047038e03a409086e102b604ac0e6882f0069056e299859f08f24b9a090c60300ee1b8404485a30336039411980410242329c0b2863081d3056c000409f8dc213f43e84047800200ec002815b01d2011c04f817502c604ac271817a813f0004002803b02b6011c07489fb14d2295c4e08d550dbe277a023c0470eae180c07480770dc213bc32683db0b46477404f84570f760f546288d290d5d011e30180e9033a1b8427785a3013e18c41ea804682b71b84277864d001614942df8bdb06c63e420a3c1c522ee05d201dc03b03550506103882e807700ec08789fb1486071c00280f5a2ee29a2078c6c91345032e2ec848280cf047457e813a80ab0a34050403b839a2a7402a8a9d00020014033803b14ae0734065409f8c0606742d180e5247e18c40c4853102b6093201dc0e90dde027c01d91cf014a03c49388413271500ee04f859f0dde14cc25c803b08ea0934005827f004103c69d481a5225247c2074c19d0a6602b6301859f0c69019e0d580e900ce073454e805594f201545344067800202b42eb8005039a043c4fd8a2d14d20e0403381c70411019e087838114d2371c05e89c1012e4ea4392806723e102b605680e9839a2a7452b80cb84ea29a2056c0cb038e02b480c40cb842e27ec0878ff7145902b6000809f038e0014087820314d1027e2cf8533213a18b40d191f10eca019e13f8318800b00140d5403582c605ec0b5802907020a3c0e68c8f02e900160008251006a02b40e38005000203c414d4005815a03c4370864d000a01dc2508147013e019c065835309320ffa04fc19b028e128403c86e10a6616b421480b90c5e0abc3b2849109ce425c1f08141086e135c1a981d7013d00163708f0701d203d400581f9000a1264273876504fa1f3a0fcc5bf013d0016783864d0dc2002c07880050dc219343b2845b0f9d03d607886e10c9a01ec295849d00ce03d412384e68283092411f40678c9a027c03381f908dd03d632684ad095e05041ff40e98a6616b4214864d084603a2056c0f1015a05240ce84a107a2051c0298189055e0a9c07a41498dc23c1c0a481a3044102b607886e10c9a06941378149015a12441fb84e6815b051c25082ad06aa1f0c05641498dc23c1c0a482218eca1f343e785310d71052624c839506a20d32078c6e10c9a126c2438c23094603a40a380cb044212643be874306d503a6370864d0482052201ac03514f203a40e38ffc81d3043c4fd8a2d070203a407889c121d629a2078c00104a20adc04ec0f114d100d600082510dc219340e68035013a295c4e0818f13bd0a6e0e6829a854b0734152409d890e168c04e42b78a664ea410b84a10932139c7838432813b15f4070809c856b0a3446342a984ea295a14dc269105d09be9d481a5042e127425084e7080a002a128c001039a2a740d5826f038e0942137ca69035609d452b826f00aa29e2149c1c7105d0a4608e805901a50a1e08b81fb25820a16364807c84df126c9af826f09321d9213ac6c71f5109be24d935f0632)) (q (ReplayFast.packedGroup 6 0xda401189b6824300940648801152e0f244ba403380020a7c19983d9011e2f54019846d03ea316c1bf8c97015606bc22a91ef00f609b4245942d10f5032601e8801004a02446cf84650191041e0d286010b4648fc5f89234819300f4012809110022a5c531827514a102ee4008de910fe0322048c001005e00aa037c109147901a659f8a62804b00f40128117012201f4034813b00de03fc00b818e80df01f404980ba80d3009403e8091022e041c03780ff00d2165c08e406f82f201bc0258ae50301041e0128117012200f411480bf1cf607ec81d410585c20002048c025022e024401e40bb84d201a2048c1b700fa07ec034c0171c89009604880cb00d20244012803d012609a407b86c9017503de4d189cd1392220457e40bb84725032034c091019600f407b8025012202ec35b8069020a28e4505816514bd041636489cd1392273c44080588177012c0654091812205dc01e80250122024c40081828123024405d8025020a08e452f86a5167d041640092c1020a165c0848a2e820b200451889cd2a06280a048c03d0176200473d80908177009407b803d0dde012c0348801258220041038143025901a62d6853307d2180446a856f030e0584126404b800216b429986ef053e0bb419a85011eca54c428a90f7052e091431b4025800203dc400803d011a0fa402883f902a60b440658135016a06dc02582690242059c4ea8a0b14be29bc14a80d504b20ba4710802500d208344578105020e02ec0c941678096200402886c913ae27143218295014104d600081350055054e01e815302ce200452f81b729124b020b3c001067e069473c8f5123bd03de400803d011a03ec0b380f703121aec11c8b331445062604680fb1002288451b88810e0d03de01e8167100203dc0bb8093030704ac96040938c02024a0bbc801029b09a496040f7807a059c40094432582220451b8a31040e053473d8a2f0c02576c300808d07d214cc9af856f00122bbc0cd80f682cf4124000803d011a0fa4028815314462a2454a8a5f016a3f045054153900200f496081b704d2075c075403d802e059c0a98179022e071c01e416782ce054c0e38a2d14860dec1048a6882db30045e2416b94be166c4db41679002054c0e38a9d2a7a29a40e382371486071c02a82ca82cb0b8c5374087810e046a0a9c153021d055e00085d905ea02bc6ec8ddd0b3629e405489c082a72a7440089df0d9229a47e389df14d20aa4000833d07f639120a3c001034a0cfc2d181268283000402e805b03460e941f2413580020ccc377829f05da1372098c2ab13b1032e12e8a4d0dbe2752054c001253e208a019c00106660a7c02d83a515d24c8a001cdfb0003000c000817b00660b240ed81ab09fe0fa2000c0331eba000400189f501521b6c4e140018006000408d8131006b1b6c03e400180663d7400181db04a604d40a0800102621b6452b8a4501960fa2000c141026a00d40198f5d0002000c0ed81cd181e277c4e680d115fa268a0a0c0331eba000401a800303b60734555920b105e034408a40a9800600cc05441358066000c51e81310db62722098c03300063d740544035800600cc0ed813107d20bc401a814702f504c60d5803580663d74001803303b600d2054c1db039a510a019c135088a02a4088813507d205ac0e6814102fa14fc098803703660a3401981a9038104c609a83e90152000c0b5817b039a00a41c08033065e04c206bce9101ad00ce0548135006605ea0a0c3e9000602a40b5817b039a144414c8029065e0592098c13102e904d605481aa81eb00340ba40d781ae1a62076c07d0db64b02054c0a9088a03d40768003039e04d44fa89eb06ba1b6c21d4135856603d60768003039e094a076c0ed056627ea076c13501ea03b209ac003039e000c0548001034a040c0e6815e8207168c326810281db000c0e780ed0006073c05480010c9a07340d285a3105e0454081cd930dca400423c808302ba060c86d852508aa086c0cf83ac81eb000c0e781cd01ea0a2c0b340f5981e268a076c9bb0516298a074cc0f00f903463728085200211e42d38c790f3218542bb40bd88f21b9466280ed088102b637281448153000c0e680ad02ae045c08d86c101520acc0fd92c08153000c05481cf015a046c08b829903c202f40c0919100f902f605681170152000c0e7815702361b0473d813b1aaa0472056c0a9015a02f2064c3c9258102f6001824310fe26ec0e783e9017a07dc2888a730c1e298a05ec3291f36298a056c003015221fc0e781e3048602b415989d90322283c0f6800304861b2443f8a73039e01440e68c1125821584a658033153d02b600180a903c621fc0e78e7b0a220d1c50791ab13b207b40b640a981520bc44fd40a9856600d2052c0eb26ed0156243849b1f2900d601a81cd08f500d600181cd152e27d415988dc802b367ca2140038006005425f80031eba005600a825700060d1c074835d0566131200ac1ab13f60acc0014005814a208a001c0010006001400a87850c9a1b841fa91e7006a08c418283d907d60bcc17c8263082e117a01ac01519c6000a00ac00500a2000c16d8037006a0b6c73d822e800b000c00a817b000a0b24046806507d2137c0bb4015802a000c3c280010c9a1b84024c439040a21d2021c78523ce1b84326830504c6117c054837c802b) (q (ReplayFast.packedGroup 6 0xee43e682ad0f0e00947834023802e001c0088309000a043c01c8a69004601641db8026800b000414f8005015601e43c384810bfe0d94669928f205a00fa055c001053e0542003c0070a6a004204ac9d5065a28e2027d2610b1a1524103404982f20cb403e401982760cc403e400983020c6c03e4007821e00440998011007200041f8829f015a01240088309034a002400c800702821d941bf8a9d14f2295c534804f09e61a1c0ab82d5023e01460679384809f1564319401981d620040134009815a01240d2880100220c24028856f026a085c2f785d7153a28b44ef8a79152629a431d858d08ce002402784db01560e1404a80188157200404b404f8002069412680c5085a047a004c00100220c24027858d042e00240d2856f0bde16b409a83f1053e014439280f301624a442748d2d1efe033c23081cb0f821c7c4b08302809f085c0d2856f114e02acad2800b009e3c82058c00100120a7c94e87c9049a14641ea80c5259a339c16f40ad802204cc00883090072016600083f1034a229c02c86330922139c94e82810585016624e848e809300440998011015200e64ef8331138100563778e88802714a43c087d0802300440098059015a034c00a81db007203fc2c8811b0db22ca201cc11b012204ec2ca801701d9005602c8011015a034c00a80b101fe00e432680488163111413140ad802a016400980ad088a076a056c05919c6005201cc59100710166008810e8073074436980be803f00043708c8b003d004e00b8011002603a408d40138022004c07f807d002e3792009c011002a1ba408e805901a602240ad4011802a004c32680390022071c13380498dc21e140244011802220040af801300220054370940d0002322c326858901d64a3c786857c8073004401c80ad039e028440080f8815b00e4008880102bd0286095810701d5027608a872906e5021e0f7800080f701ec000407793be1b7c52b40398002005400980110dc2322c04e801f80021b8432683f5221e007a012c1850885007e0fe8077092e2f6a009c013002220041758de91102084a009c02501f6004400f801310fe29445468a63089200e200fc01f0022200417592c1036e03aa03dc33307b2023c0b892ea807f0004199829f06062e4c2c383d717c5009600a8011100200946239443005b00fc0e7402794d2036c8dc8a78804b023400fc0110139004e01680118022004c133825300020054013801f0022004c13380d10049013600083e90dca19343c7830b1cda4794356896108ee11cc112401f8022004c13382530002007c00a80270dca1934009801108f240043e5850700f20fcc28980bd18aa475c0a588eb0432169c2bc81130971007e008801304ce094c0008015004e1b94326801308f24004358879321b6013400f8d2921f6364c10c404d802a009c008801304ce20040568121181e03da013c011069e004400982671bd1004e0008011091a200400a805100260fa4013864d0dca007c03d802b0786026c04381f710fe24245318a0f0bb202dc04b82950bb214ec3268661070a0e0c2a9843d0162136c02680a1117a109a05bc5d90a76351411340878002009c00a801100261b9400f808700f7000419983d9011e4afc87d92c701564baa013c01100260d3c04880ba802700040138011039e00540098087000202dc372864d04360d6c1bf8c7b04a611e40a28e7c802700040138011039e005400986e50e9e1d3400f94390049009e0008011039e0054013802480df073ca0640278002005402b829f076a004c00086e51832357c34140138022073c1a78de88023005400882630002004400a81c7004a004400a801301121c940e3940d038e2004103870701a9004e00080150022071c012801500221ba40448013004e011e000864d2a61009e06e820706da0422009c0010b5a005404480110026009c0e385330dd2011c3268f651f5a10a403081d900de01ec2eb80b901bb071ca0640b99002081c5d180d480f700040d080c10c5e01ec14187d11e0e037409b8123059e05a203dc07b00ee12da037c0b9094212747838abb0015011e0e3880100de011c158406f838e139ca068015040e04b4037862f03363c1c3e882731e9a03566e48a1a80df128478387d104e63d3406f40138caa1df4009871c804f000400881c7002a009c01240478bb229a2013c001002a004414f81c70a661ba41da85ad066a01ac0df8077033636c40718e5d024618bc06085d708e610a422680fb0495004600a8445000200544008051002200ac04d804714f23f644e08a69142a075454991cf00de176406a8553087a330c013406f80021ba432695311eca018424c806e810f00ac012406f80021ba432695311eca01840d1804700de0d44783800b04fe06ea037c19d09420d0a023c6e902b5004600a8215004609a4008803d8002008c19982150c9a011c7b28494804b026ca06402380020a7c1da8172802b0054011813b004a046c08b86c1002e042c08e4023807a009400a81170046076c04340238122041c07f80d3002e0d9a00ac0251002008c133806f00290326000815909b101a608a806880df0324037412184ce4952037c0250046099c40080f708f6008c0128a970d9201ba064c0250046099c12980250046099c400803d020a11ec0f4401b861a006a011c12110fe009406491350d82) (ReplayFast.packedGroup 6 0x510a008c009000e076c00e83c1004a1adc0188007000a012c00880b5069e0104056809f012213c433f841103964b2403a8e6700d9010601286b70062001c00280b5069e02dc3408455082100c60128007004d009600e8009000e076c01283c08037022c00d4025800a00dc00e8009004a290c9e68a78804b2004004800703b602a4a21401d800e001402585a3003a009432680310d6e10440418d93200205740688479010a040c19d90db1e7e51bc22a87cb0342067c4434031800a012c00e8025006220040048007008100960038027000a001c00e802500a901060ed810c806300c40354027804e04c200dc01b1a61009601280c8803b2004004800703b6010400e40558012076c05c404180aa168c002804b002200947c680e700820f8c09280af14d2295c2cb823c80ab168c002849b090e130c003805507d2285406180091002076c5908a4281732b0c6f4401d95860072048c3e10121001e0028063000d00062858000816f13b400040b5876a0002058c359000102b687d8000815736cc00040a782320002052c2f5000102861518000811f023c000409fa232000204ec1a7000100be017800081370c2c00040979bb6000204acb950001024e04d8000812336c4000408992820002040d013000101ee9f5800080f33f84000406b9a320002034d1050001017e869800080bb23ac000405b9b22000202cc3330001015e14f800080a30b74000404f85b20002025c2a1000100f61c8800080770b4c000401f83b20002008c3350001001e0008009000a007c01e804900961b84008803b0112010464580068097005c01e807d001205e40e38b8f022d00f600481c7100200f403b85352885001e00086e10c9a0a8461185a308e208cc9478007018e03043c4845b02aa1d9404f401180021b8432682a1066a13b487d8757002213ea01ec801003e00240e380050b5a14cc12a8001007a1bbc326804708523d948828061018a0a8c03883ef23ca1df42db4043800244146c8403f939a1b2452f403d80020bb47b284ec804b000419a82a11a323e3407381f902d9007e00481c7089e2a4a008c3e11b6100260008005014e043c0008005003e073c20580570822088c00080050012007c20580570082069400881cf067e16240758127004a027453485d90495009600080e500820cfc88c805d00b231c422e8158803f0004004833f000a4464150839105b20d140608453015e1d5c0d28531225210740e983d1098208ac27c85d7053900460008009000a0e44150833f22320b641a2805f05ae06d409740098002001400b8011069e00940e7801f08160024a21402580020cfc1c883e9172a0f4c08c8ce704160b7c20c80c50332134200fc00100220d3c00281cf0816015c034801f004a165c0408ebd1495007e52e80791d7900460008005014e004420581328023005c008804105d64b040008005072203ac0d2814722520394115401180020014053840b00ad0016008801f000a1052015c12b012609a2002c01f000a00445618043014a00ac10f803e8057004400f804303b60c24002802b158600f428440438022007c0028ac30096010c10f80ca8087000402580050022007c184802b158600f4027926107d20124054829f167e22045178043012a376405791e900a2450a025c0110056007c0258ac2807b112c000402b803e00141f4801103a2012401580a90bb20362015c011003e012456181d1000a0fa4184808d01e602a473d9261009e00ac1758ab3110208ec51b863d007900ae008801f1586001473d804f24c20fa4054808d01e601240e8830904c600ac8248e37110228dc01ec5d9012e0ddc00086670386347c16f402b8002004400f80a9000a2b0c14f8309020a498471786b7209207cc035842307d601b200fc001000a0044184801f00323d241ec808f005602d403d803d10fe00cc208815911d607fc136887b0c02151a015c001000a004400f8f49003200ac17580b5014200f2015c001000a004400f8f4907b200648e78309016a01ec0b8846d069e00f4077841b10fe4a74a2d852d0b1209a477f84b8803f000400280110156000400880ad005601e4040801f00b621fc6e2401f8002069400880ad00f200ac0408597000a0fa429d8091061206dc00f80b106c20c6c5028a0b08d23764057939d023d02c600f80cb167d02b6000802f00090246000800500220244055c02f001102460008005002200bc04880790102165c055805b160e3232055c0010022001401780790122020417581d1011a06dc07986091c5e0d8418d8a090b8e2832050c87f0142088a002c011000a14d2054c549146102965fd8a3c800b00440028038804f1b049684005800200140e78011004e015c02d80791b8a02064e5831b140101e69f389cc80b731cc50740598002069418588eb0c9e168c094828918e2392a013c001004e016414f8017000a073c008830900b604f404080750822029203ac5230dca11dc22a81ca80b700140e780a9153a29e4534826b1c5d0166000829f06fe016ca1c403f84d64b42013c011004e00e201ec9bb06622762013c0050022009c53c80a90265009e534834f039e38ba012c1cf00e9001600281330021008e0c0831d0275001e07280e129c23c1c7884005802214d4000829f000e004418483f1000a008c32686e1008e00f40a080610eca)))) (q (q (ReplayFast.packedGroup 5 0x2e4638162801300040d5400780020772002c17b000300240008005006a046a002c00500c6000400581c702f2001c033400b8002004400486b7000a00f4009864d008e01f436f80ff1eca012403081a32252002c211843f04c2008409c83710f7a09948f2400b8026002435b8011008e1934000800500fa1b7c07f8f6500c200f400391cf0a66101c04e8fad0632007c20680710085000600880071002024c000800b082a076c417400b802211140038013002201247a48001012601ba000c00500c6000400380151e92004404980dc800300040088009000a1a3c03b400180220014005868f0001002e00486b700260044023864d1eca01840028069002a001c10c82cd0139000600486b700260044023864d1eca01840028069000e024c8e7800b0a66068c2039129013a29a42ec800100320282000c00100121adc0098011008e19347b28061000a01a400a807103fa08d492782608017004c0188010800300540098011000a00040054015802600440038093100200140248415006e0a4a009c009000a0d3c03180248023002400a8005007200240038801006e00446d28881002634f2008c0390012009c04680cb000a004435b8007009600f404a83d3014e551402880a100f606c4732827f1ced005614281168027002401f8007003a166c078400b80121adc00380050c9e026c3a18f65002a2c2c341828300d2018400f801300e20274005805b07c2086201cc009043a2a7200cc0090d6e001402580af0076155421e80cc80234124004c0070012024c00c8011000a00240038093100200dc0ef8011088a0022015c78f009609e40074009800e002409d811d0b36006600b800500820042004c0050022001c4008019006e00e400c8007000a004401b867b10020022011d28f012d0066400800500220064003804f0a220532008c007002204ec08e859b002e008c00880070276047400c8049005500460038801002100c60038005009600c40a4404f8612001c03c8005009600f40278f4900be44dca8280b08093001401e800700b2017c052807900e62eb2000c64d05ee1b843a1877d04ca406c000871b0d6639b4568847e808300dc011402b82f2071c57e402380464b0200cc02b000e04ec08e859b017e01f400c8b828073076c9c8403187a2014a015c025005600e401882668073001c002802503a200dc7a481eb029900c60028007009600f404a83d32a8a029c6738050805700940038005006e3d246f440258056001c012402b800e0fea012c9df152600e45c1401d800e05aa008ca69138200e4085400980564b02003c0070022046c01a80110012001c00b81db0092) (ReplayFast.packedGroup 4 0xbec0ba81b303b61cf439d801b0b1e009c17f802f004a37640808d30805f002c0008013003e06cc00c81c503b604443ba8777031a0c3a013c00b0002001400c81c502ea076c045401b801600040028013000e07c408882fb003e0064189873b0e7a05d40d981c503b6006a012c001000e044400f81b303da00640e282db078a3efc34c80d707610036004800d07d1008607a83e8803f0004004801f006e00a200fc0050026000400c81c500120fa40b78174803b002c0008005002606ac1f480fd0e6a074400c81db01e900660008111002a00640098001036607043b8864303e20bec7df40198016004c0008019002a0704004811100b20f64047801d02fe056402e81ff04da21ec30084a8803b002c0048019005e00ca00cc0010016044400a81c1018600640f88013000251240d94019801600040048019045e030c00a808f03ca0cda00cc00b002600040f880c3022200540e087710c8600647df81b2803306b4004401597ae0022009c00b0002065a005c0050002002c0e28009011a018c032801280170004005813f03550046000840e80170004004808d00ca002c00a8005000200440e2401580c600a2009c02900230dec0ca400b80020024414800b00c6053a005c001022207c40048829036600440be82db008a002a008c1b70011)) (q (ReplayFast.packedGroup 3 0x4014356800f05e6020200dc00700320034004804d0f1e195440c871d20b607244b0944d0155006600980070016000400281f1002a071413b8009005200b405181b306263d32006c00b000e0004009800501fa1cd401681d100420022003c00b000200140038175002e00640ed800c800f002c009800500020444003817f0d86007400f81b300320714392832f0c9e07c4189815904ee07b49088682800f002c000800502ea005c00c81db000e0cbc006400780160004002848d02ea005c00c81db00120fa42ec809900160004003800500260074327801f003202cc10080890012008c0be83e9038a07c413b83130222) (q (ReplayFast.packedGroup 2 0x400581da8003000c00280130002004400b92e502e9000e00180010381000e0058005000e0004016800d00120fa400b81750bb2000c12780868007001c0048003001a0f8c01540038002001400981f1005200540e2800319ae06ca001c007003600640068009009a1e3c1f4865500ae000c259807f058a) (ReplayFast.packedGroup 0 0x2002422280068003))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477968 : (runProg 6 (evenMask 217) (s2477968,get4 s2477968 0) p2477968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h63 h84 h106 h112 h122 h123 h125 h128 h173
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2477968 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2947 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z948 u84 84),Z4065,(R Z948 u84 84),(R Z948 u84 84)⟩,(R Z1610 u160 160),(R u112 Z2414 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3277,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z4136,Z1204,Z1204⟩,Z1789,(R Z2588 u122 122)⟩,⟨⟨Z538,Z3927,Z538,Z538⟩,(R Z1371 u123 123),(R u71 Z1988 71),Z2700⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R Z2219 u123 123),Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,(R Z1638 u128 128),(R u112 Z2468 112)⟩,⟨⟨(R u65 Z403 65),Z3382,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1249 121),Z4159,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1831,Z2626⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1387,Z2038,(R Z2751 u125 125)⟩,⟨⟨(R u112 Z778 112),(R Z4014 u63 63),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1517,(R u112 Z2255 112),Z2855⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z3103 u123 123) u128 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,(R u57 Z2497 57)⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,(R Z1293 u154 154),Z1879,Z2652⟩,⟨⟨Z616,Z3960,Z616,Z616⟩,Z1414,(R u57 Z2078 57),Z2771⟩,⟨⟨Z840,(R Z4031 u63 63),Z840,Z840⟩,Z1536,Z2311,Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3181 u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1144 71),(R Z4118 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2541⟩,⟨⟨Z504,Z3902,Z504,Z504⟩,Z1322,(R u6 Z1923 6),Z2674⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2179,Z2797⟩,⟨⟨(R Z895 u84 84),Z4048,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1572,(R u112 Z2358 112),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2951 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z4070,Z958,Z958⟩,Z1615,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1215 u84 84),Z4147,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1797,(R Z2593 u122 122)⟩,⟨⟨(R Z553 u140 140),Z3931,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1375,(R u71 Z1997 71),Z2729⟩,⟨⟨Z735,Z4002,Z735,Z735⟩,Z1493,Z2223,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3070,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,(R u65 Z1670 65),(R u112 Z2476 112)⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1257 121),Z4163,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1839,Z2636⟩,⟨⟨Z579,Z3948,Z579,Z579⟩,Z1391,Z2043,Z2755⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,Z2259,Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3112 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R Z471 u106 106),Z3756,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1297,Z1884,Z2656⟩,⟨⟨Z625,Z3967,Z625,Z625⟩,(R Z1423 u84 84),(R u121 Z2107 121),Z2783⟩,⟨⟨Z854,(R Z4035 u84 84),Z854,Z854⟩,Z1545,Z2320,Z2901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1152 71),(R (R Z4122 u63 63) u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R Z2564 u178 178)⟩,⟨⟨Z512,Z3909,Z512,Z512⟩,(R Z1346 u155 155),(R u70 Z1940 70),Z2679⟩,⟨⟨Z682,Z3984,Z682,Z682⟩,Z1468,(R Z2194 u171 171),Z2803⟩,⟨⟨Z902,(R Z4052 u106 106),Z902,Z902⟩,Z1578,(R u112 Z2369 112),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2955 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z4074,Z967,Z967⟩,Z1621,Z2424⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u57 Z1225 57),Z4151,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1820 u164 164),Z2613⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,Z1379,(R u71 Z2003 71),Z2736⟩,⟨⟨(R Z761 u48 48),Z4006,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1508,Z2231,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3076 u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,(R Z4091 u106 106),Z1048,Z1048⟩,(R u65 Z1679 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z424,Z3488,Z424,Z424⟩,⟨Z1263,(R Z4167 u63 63),Z1263,Z1263⟩,Z1846,(R Z2644 u123 123)⟩,⟨⟨Z592,Z3952,Z592,Z592⟩,Z1395,(R u112 Z2051 112),Z2761⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2269,(R Z2881 u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3158,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),Z4109,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,Z1307,Z1892,Z2660⟩,⟨⟨Z633,Z3971,Z633,Z633⟩,Z1428,Z2132,Z2787⟩,⟨⟨Z863,(R Z4039 u84 84),Z863,Z863⟩,Z1563,(R Z2326 u125 125),Z2908⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3210 u122 122) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,Z1774,Z2568⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,Z1350,(R u70 Z1947 70),Z2687⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),Z2200,Z2807⟩,⟨⟨Z916,Z4057,Z916,Z916⟩,Z1583,Z2393,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3003 57),Z35,Z35⟩,⟨(R Z976 u148 148),Z4078,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1634,(R u112 Z2462 112)⟩,⟨⟨(R Z391 u137 137),Z3353,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u57 Z1232 57),Z4155,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1826,(R Z2619 u179 179)⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,Z1383,Z2017,Z2745⟩,⟨⟨Z771,Z4010,Z771,Z771⟩,Z1512,Z2238,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1055 u69 69),Z4096,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),Z2488⟩,⟨⟨Z433,Z3551,Z433,Z433⟩,Z1283,Z1850,Z2648⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,Z1407,(R u57 Z2067 57),Z2766⟩,⟨⟨(R u65 Z832 65),Z4027,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2304,Z2886⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3174,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1127 7),(R Z4113 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,(R u121 Z2529 121)⟩,⟨⟨Z493,Z3897,Z493,Z493⟩,(R Z1318 u122 122),(R Z1902 u69 69),Z2664⟩,⟨⟨(R u70 Z667 70),Z3976,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,(R Z2141 u170 170),Z2792⟩,⟨⟨Z880,(R Z4044 u84 84),Z880,Z880⟩,Z1567,Z2335,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1184,(R Z4131 u63 63),Z1184,Z1184⟩,Z1780,Z2579⟩,⟨⟨Z526,Z3920,Z526,Z526⟩,Z1359,Z1952,(R Z2696 u84 84)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2209,Z2818⟩,⟨⟨Z939,Z4061,Z939,Z939⟩,Z1587,(R u112 Z2410 112),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2948 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z949 u84 84),(R Z4066 u106 106),(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1612 u160 160),(R u112 Z2415 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3279,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1210 u84 84),Z4137,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1794,(R Z2589 u122 122)⟩,⟨⟨(R Z550 u140 140),Z3928,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1372 u123 123),(R u71 Z1991 71),Z2707⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2220 u123 123),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3057,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4084,Z1034,Z1034⟩,(R Z1639 u128 128),(R u112 Z2470 112)⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1251 121),Z4160,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1833,Z2627⟩,⟨⟨Z576,(R Z3945 u84 84),Z576,Z576⟩,Z1388,(R u112 Z2039 112),(R Z2752 u125 125)⟩,⟨⟨(R u112 Z781 112),(R Z4015 u84 84),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1518,(R u112 Z2256 112),Z2856⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3104 u122 122) u128 128),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1091 70),(R Z4101 u63 63),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,(R Z1294 u154 154),Z1880,Z2653⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,Z1417,(R u121 Z2102 121),Z2780⟩,⟨⟨Z845,(R Z4032 u84 84),Z845,Z845⟩,Z1537,Z2313,Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3183 u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1146 71),(R Z4119 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2560⟩,⟨⟨Z506,Z3904,Z506,Z506⟩,Z1330,(R u6 Z1924 6),Z2675⟩,⟨⟨(R u70 Z676 70),(R Z3981 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2190,Z2800⟩,⟨⟨(R Z897 u84 84),Z4049,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1573,(R u112 Z2359 112),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2952 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z4071,Z960,Z960⟩,Z1616,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1216,Z4148,Z1216,Z1216⟩,Z1798,Z2594⟩,⟨⟨Z554,Z3932,Z554,Z554⟩,Z1376,(R u71 Z1999 71),Z2730⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,Z1494,Z2225,Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3073 u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,(R u65 Z1673 65),(R u112 Z2479 112)⟩,⟨⟨(R u65 Z412 65),Z3427,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1258 121),(R Z4164 u63 63),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1841,Z2639⟩,⟨⟨Z580,Z3949,Z580,Z580⟩,Z1392,(R u112 Z2045 112),Z2756⟩,⟨⟨(R u1 Z800 1),Z4019,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,(R u112 Z2266 112),Z2862⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3122 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4106,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R Z472 u106 106),Z3757,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1300,Z1886,Z2657⟩,⟨⟨(R Z627 u69 69),Z3968,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1425 u84 84),(R u121 Z2109 121),Z2784⟩,⟨⟨Z856,(R Z4036 u84 84),Z856,Z856⟩,Z1546,(R Z2323 u125 125),Z2904⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R Z2565 u178 178)⟩,⟨⟨Z513,Z3910,Z513,Z513⟩,(R Z1347 u155 155),(R u70 Z1941 70),Z2681⟩,⟨⟨Z686,Z3985,Z686,Z686⟩,Z1471,(R Z2195 u171 171),Z2804⟩,⟨⟨Z905,Z4053,Z905,Z905⟩,Z1579,(R u112 Z2371 112),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2956 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z972 u148 148),Z4075,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1624,Z2425⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1226 57),(R Z4152 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1823 u164 164),(R Z2615 u179 179)⟩,⟨⟨Z561,Z3936,Z561,Z561⟩,Z1380,(R u71 Z2004 71),Z2738⟩,⟨⟨(R Z763 u48 48),Z4007,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1509,Z2232,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3077 u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),Z4092,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,Z1269,Z1847,(R Z2645 u123 123)⟩,⟨⟨Z596,Z3953,Z596,Z596⟩,Z1402,(R u112 Z2054 112),Z2762⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,(R Z2273 u106 106),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3169,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4110,Z1105,Z1105⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,Z1309,Z1895,Z2661⟩,⟨⟨(R u6 Z651 6),Z3972,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u157 157),(R Z2138 u170 170),Z2788⟩,⟨⟨Z868,(R Z4041 u84 84),Z868,Z868⟩,Z1564,(R Z2327 u125 125),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,Z1775,Z2570⟩,⟨⟨Z522,Z3915,Z522,Z522⟩,Z1353,(R u70 Z1949 70),Z2690⟩,⟨⟨(R Z709 u143 143),Z3989,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1479 u125 125),Z2201,Z2809⟩,⟨⟨Z919,Z4058,Z919,Z919⟩,Z1584,Z2395,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3013 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z977 u148 148),(R Z4079 u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1635 u128 128),(R u112 Z2463 112)⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1234 57),Z4156,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1827,Z2621⟩,⟨⟨Z570,Z3941,Z570,Z570⟩,Z1384,Z2023,(R Z2747 u125 125)⟩,⟨⟨(R u112 Z772 112),Z4011,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1513,Z2239,Z2850⟩⟩,⟨⟨⟨Z161,(R (R (R Z3100 u122 122) u123 123) u128 128),Z161,Z161⟩,⟨(R Z1056 u69 69),Z4097,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,(R u57 Z2490 57)⟩,⟨⟨Z434,Z3613,Z434,Z434⟩,(R Z1290 u154 154),Z1851,Z2649⟩,⟨⟨Z610,(R Z3957 u106 106),Z610,Z610⟩,Z1408,(R u57 Z2070 57),Z2767⟩,⟨⟨(R u65 Z834 65),Z4028,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,Z2306,Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1129 7),(R Z4114 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1743 u106 106),(R u121 Z2531 121)⟩,⟨⟨Z495,Z3898,Z495,Z495⟩,(R Z1319 u122 122),Z1905,Z2665⟩,⟨⟨(R u70 Z668 70),(R Z3977 u63 63),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R Z2142 u170 170),Z2793⟩,⟨⟨Z889,(R Z4045 u84 84),Z889,Z889⟩,Z1569,Z2346,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3262 u123 123) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1191,Z4133,Z1191,Z1191⟩,Z1783,Z2580⟩,⟨⟨Z527,Z3922,Z527,Z527⟩,Z1360,(R u7 Z1971 7),(R Z2697 u84 84)⟩,⟨⟨(R u71 Z721 71),(R Z3993 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2211,Z2819⟩,⟨⟨Z942,(R Z4062 u63 63),Z942,Z942⟩,Z1607,(R u112 Z2411 112),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2949 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4067,Z953,Z953⟩,(R Z1613 u160 160),(R u112 Z2416 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3282,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1212 u84 84),Z4138,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1795,(R Z2591 u122 122)⟩,⟨⟨(R Z551 u140 140),Z3929,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1373 u123 123),(R u71 Z1993 71),(R Z2721 u181 181)⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,(R Z2221 u123 123),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3058,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4085,Z1035,Z1035⟩,(R u1 Z1647 1),(R u112 Z2472 112)⟩,⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1252 121),(R Z4161 u63 63),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1836,Z2630⟩,⟨⟨Z577,(R Z3946 u84 84),Z577,Z577⟩,Z1389,Z2040,Z2753⟩,⟨⟨(R u112 Z784 112),Z4016,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1519,Z2257,Z2857⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3110 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),(R Z4102 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,(R Z1295 u154 154),Z1881,Z2654⟩,⟨⟨Z619,Z3965,Z619,Z619⟩,Z1420,(R u121 Z2104 121),Z2781⟩,⟨⟨Z847,(R Z4033 u84 84),Z847,Z847⟩,Z1539,Z2315,Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3184 u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1148 71),(R Z4120 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R Z2562 u178 178)⟩,⟨⟨Z507,(R Z3906 u84 84),Z507,Z507⟩,(R Z1344 u155 155),(R u70 Z1935 70),Z2676⟩,⟨⟨(R u70 Z677 70),(R Z3982 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,(R Z2191 u171 171),Z2801⟩,⟨⟨Z898,Z4050,Z898,Z898⟩,Z1575,Z2363,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2953 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z4072,Z961,Z961⟩,Z1618,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1220 57),Z4149,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1799,Z2607⟩,⟨⟨Z557,Z3933,Z557,Z557⟩,Z1377,(R u71 Z2000 71),Z2732⟩,⟨⟨Z745,Z4004,Z745,Z745⟩,Z1497,Z2226,Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3074 u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,(R Z4089 u63 63),Z1043,Z1043⟩,(R u65 Z1675 65),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z417,Z3471,Z417,Z417⟩,⟨(R u121 Z1260 121),Z4165,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,(R Z2641 u123 123)⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,Z1393,(R u112 Z2048 112),Z2757⟩,⟨⟨(R u1 Z806 1),Z4020,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,(R u112 Z2267 112),Z2868⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3123 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1716,(R u121 Z2516 121)⟩,⟨⟨(R Z473 u106 106),Z3823,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1301,Z1889,Z2658⟩,⟨⟨(R Z628 u69 69),Z3969,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1426 u84 84),(R Z2112 u106 106),Z2785⟩,⟨⟨Z858,(R (R Z4037 u84 84) u106 106),Z858,Z858⟩,Z1561,Z2324,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,(R Z2566 u178 178)⟩,⟨⟨Z516,Z3912,Z516,Z516⟩,(R Z1348 u155 155),(R u70 Z1944 70),Z2684⟩,⟨⟨(R u7 Z691 7),Z3986,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),Z2197,Z2805⟩,⟨⟨Z907,Z4054,Z907,Z907⟩,Z1581,(R Z2380 u106 106),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3001 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u148 148),(R Z4076 u63 63),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1625,Z2427⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1229 57),Z4153,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1824 u164 164),(R Z2616 u179 179)⟩,⟨⟨Z565,(R Z3937 u63 63),Z565,Z565⟩,Z1381,Z2005,Z2739⟩,⟨⟨Z768,Z4008,Z768,Z768⟩,Z1510,Z2233,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3078 u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4093,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z428,Z3501,Z428,Z428⟩,Z1271,Z1848,(R Z2646 u123 123)⟩,⟨⟨Z599,Z3954,Z599,Z599⟩,Z1404,Z2060,Z2764⟩,⟨⟨(R u65 Z828 65),Z4025,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,Z2276,(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3172,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,Z4111,Z1110,Z1110⟩,Z1731,(R u121 Z2525 121)⟩,⟨⟨Z484,Z3888,Z484,Z484⟩,Z1312,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u157 157),(R Z2139 u170 170),Z2790⟩,⟨⟨Z876,(R Z4042 u84 84),Z876,Z876⟩,Z1565,(R Z2328 u125 125),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1178,Z4129,Z1178,Z1178⟩,Z1777,Z2571⟩,⟨⟨Z524,Z3916,Z524,Z524⟩,Z1354,(R u70 Z1950 70),Z2694⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2203,Z2812⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,Z1585,(R (R Z2406 u48 48) u63 63),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3014 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),Z4080,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1636 u128 128),(R u112 Z2465 112)⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1235 57),(R Z4157 u63 63),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1828,Z2623⟩,⟨⟨Z573,Z3942,Z573,Z573⟩,Z1385,(R Z2033 u48 48),(R Z2748 u125 125)⟩,⟨⟨(R u112 Z775 112),Z4012,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1514,Z2243,Z2853⟩⟩,⟨⟨⟨Z162,(R (R (R Z3101 u122 122) u123 123) u128 128),Z162,Z162⟩,⟨Z1057,Z4098,Z1057,Z1057⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨Z437,Z3635,Z437,Z437⟩,(R Z1291 u154 154),Z1852,Z2650⟩,⟨⟨Z612,(R Z3958 u106 106),Z612,Z612⟩,Z1411,(R u57 Z2072 57),Z2768⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2307,Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3179 u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1139 71),(R Z4116 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1744 u106 106),(R u121 Z2532 121)⟩,⟨⟨Z501,Z3900,Z501,Z501⟩,(R Z1320 u122 122),(R u6 Z1912 6),Z2666⟩,⟨⟨(R u70 Z670 70),(R Z3978 u63 63),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R Z2143 u170 170),Z2794⟩,⟨⟨(R Z892 u84 84),(R Z4046 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1570,Z2348,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1193,Z4134,Z1193,Z1193⟩,Z1784,Z2583⟩,⟨⟨Z532,Z3925,Z532,Z532⟩,Z1365,(R u7 Z1976 7),(R Z2698 u84 84)⟩,⟨⟨(R u71 Z723 71),(R Z3994 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2214,Z2833⟩,⟨⟨(R Z945 u84 84),Z4063,(R Z945 u84 84),(R Z945 u84 84)⟩,(R Z1608 u160 160),(R u112 Z2412 112),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2950 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4068,Z956,Z956⟩,Z1614,(R u112 Z2418 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3288 u48 48) u63 63),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1214 u84 84),(R Z4139 u63 63),(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1796,(R Z2592 u122 122)⟩,⟨⟨(R Z552 u140 140),Z3930,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1374 u123 123),(R u71 Z1994 71),Z2727⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R Z2222 u123 123),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3059,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4086,Z1037,Z1037⟩,(R u1 Z1650 1),(R u112 Z2474 112)⟩,⟨⟨(R u65 Z409 65),Z3386,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1255 121),Z4162,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,Z2632⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,Z1390,(R u112 Z2042 112),Z2754⟩,⟨⟨Z786,Z4017,Z786,Z786⟩,Z1520,Z2258,Z2858⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3111 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R Z469 u106 106),Z3696,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1296,Z1883,Z2655⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,(R Z1422 u84 84),(R u121 Z2106 121),Z2782⟩,⟨⟨Z849,(R Z4034 u84 84),Z849,Z849⟩,Z1540,Z2317,Z2898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3204,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1150 71),(R Z4121 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R Z2563 u178 178)⟩,⟨⟨Z510,Z3908,Z510,Z510⟩,(R Z1345 u155 155),(R u70 Z1938 70),Z2678⟩,⟨⟨(R u70 Z679 70),Z3983,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,(R Z2193 u171 171),Z2802⟩,⟨⟨Z900,Z4051,Z900,Z900⟩,Z1576,Z2365,(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2954 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z4073,Z963,Z963⟩,Z1619,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1223 57),Z4150,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1800,Z2610⟩,⟨⟨Z559,Z3934,Z559,Z559⟩,Z1378,(R u71 Z2002 71),Z2733⟩,⟨⟨Z751,Z4005,Z751,Z751⟩,Z1500,Z2227,Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3075 u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4090,Z1045,Z1045⟩,(R u65 Z1676 65),(R u112 Z2483 112)⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨(R u121 Z1261 121),(R Z4166 u63 63),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1844,(R Z2642 u123 123)⟩,⟨⟨Z590,Z3951,Z590,Z590⟩,Z1394,Z2049,Z2758⟩,⟨⟨(R u65 Z821 65),(R Z4021 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R u112 Z2268 112),(R Z2880 u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3124 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4108,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,(R u121 Z2519 121)⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,Z1306,Z1890,Z2659⟩,⟨⟨(R Z630 u69 69),Z3970,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1427 u84 84),Z2128,Z2786⟩,⟨⟨Z860,(R Z4038 u84 84),Z860,Z860⟩,Z1562,(R Z2325 u125 125),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3209 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1769,(R Z2567 u178 178)⟩,⟨⟨Z519,Z3913,Z519,Z519⟩,Z1349,(R u70 Z1946 70),Z2685⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),Z2198,Z2806⟩,⟨⟨Z913,Z4056,Z913,Z913⟩,Z1582,Z2382,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3002 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u148 148),Z4077,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1630,Z2434⟩,⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1231 57),Z4154,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1825 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z568,(R Z3938 u63 63),Z568,Z568⟩,Z1382,Z2011,Z2742⟩,⟨⟨(R u112 Z769 112),Z4009,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1511,Z2237,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1054 u69 69),Z4095,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1684 65),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,Z1274,Z1849,Z2647⟩,⟨⟨Z607,Z3955,Z607,Z607⟩,Z1405,Z2064,Z2765⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2303,(R Z2885 u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3173,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1124 7),(R Z4112 u63 63),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u106 106),(R u121 Z2528 121)⟩,⟨⟨Z490,Z3896,Z490,Z490⟩,(R Z1317 u122 122),(R Z1901 u69 69),Z2663⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u157 157),(R Z2140 u170 170),Z2791⟩,⟨⟨Z878,(R Z4043 u84 84),Z878,Z878⟩,Z1566,Z2329,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1181,Z4130,Z1181,Z1181⟩,Z1778,Z2573⟩,⟨⟨Z525,(R Z3918 u106 106),Z525,Z525⟩,Z1356,(R u70 Z1951 70),(R Z2695 u84 84)⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2207,Z2813⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1586,(R u112 Z2409 112),(R (R u57 Z2929 57) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3015 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1031,Z4081,Z1031,Z1031⟩,(R Z1637 u128 128),(R u112 Z2466 112)⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1246 121),Z4158,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1830,Z2624⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,Z1386,(R Z2035 u48 48),(R Z2750 u125 125)⟩,⟨⟨Z777,(R Z4013 u63 63),Z777,Z777⟩,Z1516,(R u112 Z2254 112),Z2854⟩⟩,⟨⟨⟨Z163,(R (R Z3102 u122 122) u123 123),Z163,Z163⟩,⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R u57 Z2496 57)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R Z1292 u154 154),(R Z1874 u5 5),Z2651⟩,⟨⟨Z613,Z3959,Z613,Z613⟩,Z1413,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1535,Z2309,Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3180 u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1142 71),(R Z4117 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u106 106),Z2537⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,(R Z1321 u122 122),(R u6 Z1918 6),Z2667⟩,⟨⟨(R u70 Z673 70),Z3979,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,Z2170,Z2796⟩,⟨⟨(R Z894 u84 84),(R (R Z4047 u63 63) u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1571,(R u112 Z2357 112),(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z315,Z3275,Z315,Z315⟩,⟨Z1198,Z4135,Z1198,Z1198⟩,Z1786,Z2586⟩,⟨⟨Z534,Z3926,Z534,Z534⟩,(R Z1370 u123 123),(R u7 Z1978 7),(R Z2699 u84 84)⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R Z2217 u123 123),Z2834⟩,⟨⟨(R Z947 u84 84),Z4064,(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1609 u160 160),(R u112 Z2413 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477968 ok2477968)
