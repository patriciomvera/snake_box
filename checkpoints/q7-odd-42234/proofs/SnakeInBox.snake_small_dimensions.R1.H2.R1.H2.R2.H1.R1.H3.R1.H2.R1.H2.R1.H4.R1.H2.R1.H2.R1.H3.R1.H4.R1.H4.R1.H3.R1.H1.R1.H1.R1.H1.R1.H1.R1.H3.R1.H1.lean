import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2452531 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106115691389105) (lf 9482761497348356702400) (lf 1204357)) (node (lf 119307817394327) (lf 1062963875027697860) (lf 136349643374616) (lf 119307817394327)) (node (lf 127005338443943) (lf 1585320401457348640) (lf 17047519332) (lf 127005338443943)) (node (lf 846777897163456660) (lf 9298226494919463764140) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1122439) (lf 13624713411) (lf 3424597) (lf 1122439)) (node (lf 120407194820755) (lf 132506252353737) (lf 15436513332) (lf 120407194820755)) (node (lf 129205167038635) (lf 1908841) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115288703129) (lf 9445818464107210014928) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1695903) (lf 118210990497987) (lf 3375485) (lf 1695903)) (node (lf 14966579355) (lf 1540278906820018198) (lf 17047224384) (lf 14966579355)) (node (lf 1433647) (lf 132506789388457) (lf 1433647) (lf 1433647)) (node (lf 35738222026805) (lf 8121024568) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 99516339658901) (lf 8560262138234951729288) (lf 10201653272) (lf 99516339658901)) (node (lf 11476967587) (lf 122060489179290) (lf 17047404630) (lf 11476967587)) (node (lf 106114751766697) (lf 132507057873125) (lf 106114751766697) (lf 106114751766697)) (node (lf 139100905971869) (lf 17249067247) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1335431) (lf 141300197728441) (lf 3260687) (lf 1335431)) (node (lf 119307280490633) (lf 13893198023) (lf 105564391079976) (lf 119307280490633)) (node (lf 101716168335497) (lf 1153045214564843680) (lf 16913318012) (lf 101716168335497)) (node (lf 8120639541) (lf 140203907735787) (lf 8120639541) (lf 8120639541))) (node (node (lf 110512261243017) (lf 112713432342723) (lf 3424599) (lf 110512261243017)) (node (lf 981871590655615122) (lf 6107603027) (lf 116560715481146) (lf 981871590655615122)) (node (lf 129205167022243) (lf 66527500738601) (lf 129205167022243) (lf 129205167022243)) (node (lf 136901614182553) (lf 9445818464106941382832) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1187977) (lf 8486466157489704943750) (lf 3506557) (lf 1187977)) (node (lf 8191210140627843104918) (lf 119311441764553) (lf 136352864600136) (lf 8191210140627843104918)) (node (lf 11745452199) (lf 9150666052579048063144) (lf 11745452199) (lf 11745452199)) (node (lf 106115557187765) (lf 1153058409375531192) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 6641530511650192507012) (lf 120410282221763) (lf 15301927012) (lf 6641530511650192507012)) (node (lf 99517145063587) (lf 68725987057749) (lf 136354072559706) (lf 99517145063587)) (node (lf 7084346957107568115856) (lf 139104127639781) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1564735) (lf 17114718399) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1597603) (lf 141300197630113) (lf 3359031) (lf 1597603)) (node (lf 7969822190145161576596) (lf 1712209) (lf 125355600674856) (lf 7969822190145161576596)) (node (lf 8560081976655523119240) (lf 130307497435301) (lf 136355548954736) (lf 8560081976655523119240)) (node (lf 8120639529) (lf 132507192058063) (lf 8120639529) (lf 8120639529))) (node (node (lf 1679517) (lf 117111747322053) (lf 3514795) (lf 1679517)) (node (lf 12684861595) (lf 119311307415701) (lf 15436562490) (lf 12684861595)) (node (lf 11611234469) (lf 62129453998121) (lf 11611234469) (lf 11611234469)) (node (lf 105016045559963) (lf 2040039) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 10134659219) (lf 128107668906183) (lf 11275378728) (lf 10134659219)) (node (lf 106113677910169) (lf 119311307448473) (lf 15436775508) (lf 106113677910169)) (node (lf 16040452263) (lf 1071986469458493610) (lf 16040452263) (lf 16040452263)) (node (lf 103916399665309) (lf 8255266875) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 5838725143) (lf 129207314768067) (lf 2080903) (lf 5838725143)) (node (lf 125906229436579) (lf 140202833862875) (lf 15436873824) (lf 125906229436579)) (node (lf 1482805) (lf 139104127639725) (lf 1482805) (lf 1482805)) (node (lf 140200686117023) (lf 141304359002337) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 1351813) (lf 9445602264933595480224) (lf 3408193) (lf 1351813)) (node (lf 1269787) (lf 132506252353743) (lf 138549740404776) (lf 1269787)) (node (lf 102816082665643) (lf 129757741613220) (lf 17047683192) (lf 102816082665643)) (node (lf 66524279119913) (lf 8855513644349823500462) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 1302663) (lf 8412634141899923931268) (lf 3359091) (lf 1302663)) (node (lf 10805829787) (lf 118761551593620) (lf 138550948364346) (lf 10805829787)) (node (lf 15906250925) (lf 132506789404873) (lf 15906250925) (lf 15906250925)) (node (lf 104466222637210) (lf 1892567) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 99516071190675) (lf 119310502109321) (lf 1884293) (lf 99516071190675)) (node (lf 7084274890716363292816) (lf 14899962058) (lf 125358687682646) (lf 7084274890716363292816)) (node (lf 132503030849709) (lf 62129722712165) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115557138589) (lf 1711436585126035516) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 18143619768341) (lf 15906480331) (lf 2080913) (lf 18143619768341)) (node (lf 6641602578041397330052) (lf 140202699612319) (lf 15436906596) (lf 6641602578041397330052)) (node (lf 103366442524836) (lf 139104396091565) (lf 103366442524836) (lf 103366442524836)) (node (lf 1144019321196232862) (lf 141304358772929) (lf 1144019321196232862) (lf 1144019321196232862))))) (node (node (node (node (lf 1335429) (lf 106115691389089) (lf 3449251) (lf 1335429)) (node (lf 88520954912905) (lf 5436465223) (lf 17046896664) (lf 88520954912905)) (node (lf 1035923583082487942) (lf 1153045214564909264) (lf 15705358442) (lf 1035923583082487942)) (node (lf 1396149973103820822) (lf 9298240007367613317292) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 1237127) (lf 13624729795) (lf 3490133) (lf 1237127)) (node (lf 120409073901723) (lf 8265082710607389065360) (lf 131953475846196) (lf 120409073901723)) (node (lf 102816082649251) (lf 66528037642341) (lf 102816082649251) (lf 102816082649251)) (node (lf 101716973658265) (lf 9445818464107210014896) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1695919) (lf 127007083520195) (lf 3391869) (lf 1695919)) (node (lf 12819095703) (lf 14564384919) (lf 125357748158536) (lf 12819095703)) (node (lf 11879702699) (lf 128108474212521) (lf 11879702699) (lf 11879702699)) (node (lf 68723839311931) (lf 991288) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 117108525703317) (lf 8560262142083443769480) (lf 11275395112) (lf 117108525703317)) (node (lf 11476983971) (lf 53332555817045) (lf 123159932829786) (lf 11476983971)) (node (lf 132503030833321) (lf 139104396091627) (lf 132503030833321) (lf 132503030833321)) (node (lf 7084401006900703232156) (lf 17249067231) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 1597575) (lf 106115557105825) (lf 3375385) (lf 1597575)) (node (lf 119309428007061) (lf 14966972619) (lf 109962437656616) (lf 119309428007061)) (node (lf 128104984289445) (lf 7181475939) (lf 2080998) (lf 128104984289445)) (node (lf 4362543145) (lf 132507192090831) (lf 4362543145) (lf 4362543145))) (node (node (lf 6198790635083801870468) (lf 117111478853827) (lf 3375457) (lf 6198790635083801870468)) (node (lf 1286173) (lf 6107619411) (lf 119859250413626) (lf 1286173)) (node (lf 837765199746654370) (lf 57731139051561) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1116998273120764072) (lf 9445818463007429755056) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 1319057) (lf 128106595147973) (lf 3539325) (lf 1319057)) (node (lf 1318945) (lf 119311441666201) (lf 17047289928) (lf 1318945)) (node (lf 12819226795) (lf 9150666052579047833768) (lf 12819226795) (lf 12819226795)) (node (lf 106115557187757) (lf 8389615723) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 7822122132367603810436) (lf 129207314784459) (lf 1884295) (lf 7822122132367603810436)) (node (lf 125905424130211) (lf 1826911) (lf 138553095848026) (lf 125905424130211)) (node (lf 434227) (lf 130307900350669) (lf 434227) (lf 434227)) (node (lf 4362592315) (lf 17114587327) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 873787397950718084) (lf 7121298999747529801888) (lf 3391803) (lf 873787397950718084)) (node (lf 7969822186296669536392) (lf 114912858317001) (lf 15436415016) (lf 7969822186296669536392)) (node (lf 8560118005452542083208) (lf 129757943210180) (lf 138554572243056) (lf 8560118005452542083208)) (node (lf 8120639513) (lf 140203907735759) (lf 8120639513) (lf 8120639513))) (node (node (lf 1679533) (lf 125907840344261) (lf 3424613) (lf 1679533)) (node (lf 10805813397) (lf 14497259716) (lf 128655343566906) (lf 10805813397)) (node (lf 15906218155) (lf 66527500509225) (lf 15906218155) (lf 15906218155)) (node (lf 103916399583387) (lf 2040023) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10403094675) (lf 119311039013061) (lf 12080685108) (lf 10403094675)) (node (lf 123708011454623) (lf 123709622395033) (lf 136353669906516) (lf 123708011454623)) (node (lf 8781505959783715651750) (lf 129758144315562) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 139100906021037) (lf 1711436586065690716) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 87421443301523) (lf 1053955576194228418) (lf 10201735192) (lf 87421443301523)) (node (lf 99517413531813) (lf 123710025195679) (lf 131956428636256) (lf 99517413531813)) (node (lf 11363464596172608782356) (lf 132507057823949) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 140200551866543) (lf 141304359002305) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 1613957) (lf 9445602264933327044768) (lf 3547567) (lf 1613957)) (node (lf 120407194837147) (lf 123709085556937) (lf 17047027752) (lf 120407194837147)) (node (lf 129204361732267) (lf 16040911015) (lf 17047715964) (lf 129204361732267)) (node (lf 66524279119897) (lf 1974385) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 1433735) (lf 8412670172895966150788) (lf 3391859) (lf 1433735)) (node (lf 14966595743) (lf 14295793812) (lf 17047175226) (lf 14966595743)) (node (lf 12684992677) (lf 132506789404841) (lf 12684992677) (lf 12684992677)) (node (lf 103366643761306) (lf 139654621610198) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 117108257235091) (lf 8560262142083443769540) (lf 16107217008) (lf 117108257235091)) (node (lf 8264866511433774596240) (lf 122060489179290) (lf 15436791894) (lf 8264866511433774596240)) (node (lf 106114751783081) (lf 68727060930667) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472885) (lf 17181941996) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10330428900450345598996) (lf 14027432133) (lf 92369177608216) (lf 10330428900450345598996)) (node (lf 8412490009117514285188) (lf 8265145767599913156766) (lf 131956697071716) (lf 8412490009117514285188)) (node (lf 103366442524820) (lf 139104127590605) (lf 103366442524820) (lf 103366442524820)) (node (lf 1581121) (lf 141304224751809) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1597573) (lf 106115691323553) (lf 3514795) (lf 1597573)) (node (lf 101715631349909) (lf 14027448523) (lf 98967321215016) (lf 101715631349909)) (node (lf 1035923583015338118) (lf 1013431976446263456) (lf 16108011632) (lf 1035923583015338118)) (node (lf 1515577) (lf 1957999) (lf 1515577) (lf 1515577))) (node (node (lf 1368199) (lf 111063963566275) (lf 3359063) (lf 1368199)) (node (lf 120409073868947) (lf 8855446076609906966672) (lf 136351522422836) (lf 120409073868947)) (node (lf 129204361715875) (lf 62129454227529) (lf 129204361715875) (lf 129204361715875)) (node (lf 136901614280873) (lf 8892402629997261095088) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 927837191354318982) (lf 118211393167559) (lf 3416479) (lf 927837191354318982)) (node (lf 14966579351) (lf 14430036119) (lf 15436677192) (lf 14966579351)) (node (lf 11879702695) (lf 132506789159081) (lf 11879702695) (lf 11879702695)) (node (lf 68723570860085) (lf 8121024568) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 117110136316053) (lf 8560262142083443753096) (lf 12080701492) (lf 117110136316053)) (node (lf 93469629776035) (lf 68725987057755) (lf 125358956118106) (lf 93469629776035)) (node (lf 132504104607917) (lf 132507057873101) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298010295745849426076) (lf 17249067199) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 1335443) (lf 141300197728433) (lf 3277089) (lf 1335443)) (node (lf 6789122479188201341064) (lf 16040714443) (lf 116559507521576) (lf 6789122479188201341064)) (node (lf 6789194545579406164104) (lf 1876069) (lf 136355146301546) (lf 6789194545579406164104)) (node (lf 4362543129) (lf 132507192090799) (lf 4362543129) (lf 4362543129))) (node (node (lf 7379454313395251101828) (lf 125907571876035) (lf 3408225) (lf 7379454313395251101828)) (node (lf 10805813403) (lf 1531274456545771588) (lf 123157785346106) (lf 10805813403)) (node (lf 1053937981860438178) (lf 66528037642313) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1116998273120665752) (lf 1666398938913718322) (lf 1116998273120665752) (lf 1116998273120665752))) (node (node (lf 1450129) (lf 119311039013063) (lf 3383707) (lf 1450129)) (node (lf 53330676293657) (lf 123709622493385) (lf 119860995244116) (lf 53330676293657)) (node (lf 16040452267) (lf 130857723322570) (lf 16040452267) (lf 16040452267)) (node (lf 106115557187741) (lf 8389615707) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1237015) (lf 120410416439491) (lf 16107233392) (lf 1237015)) (node (lf 99517413499043) (lf 53332690034775) (lf 17047437402) (lf 99517413499043)) (node (lf 3959857203) (lf 130307900350637) (lf 3959857203) (lf 3959857203)) (node (lf 140200686117051) (lf 1153061708313116862) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1122437) (lf 9445602264933595545776) (lf 3522875) (lf 1122437)) (node (lf 7969822190145161576584) (lf 123709085573321) (lf 128654135607336) (lf 7969822190145161576584)) (node (lf 8560118009301034123400) (lf 129757943210148) (lf 17047617648) (lf 8560118009301034123400)) (node (lf 35737953542169) (lf 140203907735727) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 918828892453732484) (lf 125908377215173) (lf 3285391) (lf 918828892453732484)) (node (lf 12684894365) (lf 118761551593620) (lf 131953878499386) (lf 12684894365)) (node (lf 11879686309) (lf 132506789404901) (lf 11879686309) (lf 11879686309)) (node (lf 855787295844155546) (lf 2089191) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 10403111059) (lf 114912455598217) (lf 12885991488) (lf 10403111059)) (node (lf 106113677893785) (lf 136903761928345) (lf 17047388244) (lf 106113677893785)) (node (lf 1450033) (lf 130857655943338) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 1711436586065690684) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 118208171548823) (lf 14027432139) (lf 12080783412) (lf 118208171548823)) (node (lf 125906229469349) (lf 140202699612375) (lf 136354475212896) (lf 125906229469349)) (node (lf 103916265447573) (lf 132507057823917) (lf 103916265447573) (lf 103916265447573)) (node (lf 140200551866527) (lf 141304358904033) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 188423) (lf 9445602263833815416992) (lf 3375445) (lf 188423)) (node (lf 120407060603027) (lf 132505178579145) (lf 102266661453876) (lf 120407060603027)) (node (lf 102815948431523) (lf 15503777959) (lf 102815948431523) (lf 102815948431523)) (node (lf 66524816023593) (lf 13577312605488510992432) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1695879) (lf 1630279) (lf 3424627) (lf 1695879)) (node (lf 10671579287) (lf 1540282755446358086) (lf 15436611648) (lf 10671579287)) (node (lf 15906218149) (lf 128108608430249) (lf 15906218149) (lf 15906218149)) (node (lf 104466155389082) (lf 2039929) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 117108525670547) (lf 7969930299079227113608) (lf 16644087928) (lf 117108525670547)) (node (lf 8265006124671624773776) (lf 14899962010) (lf 131955757547606) (lf 8265006124671624773776)) (node (lf 132503030849705) (lf 68726792478821) (lf 132503030849705) (lf 132503030849705)) (node (lf 139101174472861) (lf 17181941948) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 88520954929301) (lf 15906513101) (lf 105563317338136) (lf 88520954929301)) (node (lf 96218610196643) (lf 9371954918370892693662) (lf 136354743648356) (lf 96218610196643)) (node (lf 101167217803412) (lf 139104127590573) (lf 101167217803412) (lf 101167217803412)) (node (lf 11806208975238779568160) (lf 141304224686273) (lf 11806208975238779568160) (lf 11806208975238779568160))))) (node (node (node (node (lf 1204359) (lf 106115557171377) (lf 3383707) (lf 1204359)) (node (lf 119307817394325) (lf 14966989007) (lf 102265856147496) (lf 119307817394325)) (node (lf 97318121824421) (lf 1153045214564909216) (lf 16644882552) (lf 97318121824421)) (node (lf 4362543157) (lf 132507192090855) (lf 4362543157) (lf 4362543157))) (node (node (lf 1630343) (lf 1613893) (lf 3408215) (lf 1630343)) (node (lf 837756402579759250) (lf 5839167571) (lf 17047126068) (lf 837756402579759250)) (node (lf 129205167055019) (lf 66527500738633) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115288604825) (lf 9445818464107209818288) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 270353) (lf 127007486189767) (lf 3441021) (lf 270353)) (node (lf 14966841503) (lf 999917878962077846) (lf 131954818023496) (lf 14966841503)) (node (lf 16040468655) (lf 136904835670185) (lf 16040468655) (lf 16040468655)) (node (lf 68723839311925) (lf 8121024568) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 117110136348821) (lf 120410416455883) (lf 12886007872) (lf 117110136348821)) (node (lf 95119098552483) (lf 68725718605909) (lf 131956025983066) (lf 95119098552483)) (node (lf 132504104607913) (lf 132507057873069) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298023808193998979228) (lf 17114718431) (lf 9298023808193998979228) (lf 9298023808193998979228)))) (node (node (node (lf 1597587) (lf 141300197728417) (lf 3424565) (lf 1597587)) (node (lf 7969714099905612644488) (lf 14966972615) (lf 117659019165736) (lf 7969714099905612644488)) (node (lf 8560118009301034123428) (lf 13134568226422340206660) (lf 138554169589866) (lf 8560118009301034123428)) (node (lf 8120705081) (lf 140203907735783) (lf 8120705081) (lf 8120705081))) (node (node (lf 1417373) (lf 125908377182403) (lf 3490145) (lf 1417373)) (node (lf 10537361557) (lf 1531274456545771540) (lf 125356808634426) (lf 10537361557)) (node (lf 11879686315) (lf 66528037642281) (lf 11879686315) (lf 11879686315)) (node (lf 94905178124558541550665754) (lf 2089209) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1712273) (lf 128107132035271) (lf 10201636888) (lf 1712273)) (node (lf 87045020344130017658339344) (lf 123709622493337) (lf 123159530176596) (lf 87045020344130017658339344)) (node (lf 12819226791) (lf 130857723322538) (lf 12819226791) (lf 12819226791)) (node (lf 103916399665325) (lf 8389615675) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 5838675991) (lf 129207314800843) (lf 16644104312) (lf 5838675991)) (node (lf 125905692565667) (lf 123710025195727) (lf 125359358771296) (lf 125905692565667)) (node (lf 483379) (lf 139104127639757) (lf 483379) (lf 483379)) (node (lf 140200686117039) (lf 141304359002353) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 1220741) (lf 9445602264933595545760) (lf 3375425) (lf 1220741)) (node (lf 7969822190145161560200) (lf 132505178595529) (lf 131952670539816) (lf 7969822190145161560200)) (node (lf 8560118009301034107016) (lf 127558718357668) (lf 138555109113976) (lf 8560118009301034107016)) (node (lf 66524816023605) (lf 140203773485231) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 9961593105864873607174) (lf 125908377247941) (lf 3408241) (lf 9961593105864873607174)) (node (lf 12684861589) (lf 14497259668) (lf 136351925076026) (lf 12684861589)) (node (lf 12685025453) (lf 128108608659625) (lf 12685025453) (lf 12685025453)) (node (lf 104466222637226) (lf 2089175) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 1220629) (lf 128107668906181) (lf 15301910628) (lf 1220629)) (node (lf 123708011454617) (lf 9150593986187843141784) (lf 119861129461846) (lf 123708011454617)) (node (lf 106114751783085) (lf 1941613) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557138605) (lf 1711436586065559612) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 963857191810515078) (lf 13758980293) (lf 1884305) (lf 963857191810515078)) (node (lf 125906229502117) (lf 140202699612367) (lf 17047486560) (lf 125906229502117)) (node (lf 103915996881045) (lf 139104396091597) (lf 103915996881045) (lf 103915996881045)) (node (lf 864796144299262110) (lf 141304358904001) (lf 864796144299262110) (lf 864796144299262110)))) (node (node (node (lf 581639) (lf 13356277955) (lf 3391829) (lf 581639)) (node (lf 120409073885339) (lf 132506252353741) (lf 105565196386356) (lf 120409073885339)) (node (lf 129204227498147) (lf 1071984270166769830) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115288703145) (lf 132507191877809) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1433759) (lf 113812943986883) (lf 3449251) (lf 1433759)) (node (lf 12819095707) (lf 1540282755446358038) (lf 136352327729216) (lf 12819095707)) (node (lf 15906349229) (lf 132506789388489) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 991336) (lf 1548349) (lf 1548349))) (node (node (lf 117110136283283) (lf 8560226109437932765320) (lf 2080901) (lf 117110136283283)) (node (lf 11208532131) (lf 14698496154) (lf 136353804124246) (lf 11208532131)) (node (lf 132504104607919) (lf 68727060930661) (lf 132504104607919) (lf 132504104607919)) (node (lf 139100905971885) (lf 16980476092) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 119307280507029) (lf 15906480325) (lf 15436283928) (lf 119307280507029)) (node (lf 127004935774371) (lf 1585320401457348688) (lf 138553766936676) (lf 127004935774371)) (node (lf 103366241058964) (lf 9298240007368015970476) (lf 103366241058964) (lf 103366241058964)) (node (lf 106115691421857) (lf 9482770506747171700960) (lf 106115691421857) (lf 106115691421857))))))
set_option maxRecDepth 524288 in
private def p2452531 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7a1b6c00106d914fe000853e88db00042364471800211c20eec00103b91176000845c8077000401d4039800200e2011c001004500f6000803c804b000401240278002009a1bac00106e9133600084cc881f0004207437980020de21bbc00106ed151600085448a8f00042a34035800200d21b7c00106dd14d600085348aab0b44034408f85a2023a29bc0b1014d117e1978323004203d402244538aaa0fcc21a4441826204aa15fc2bf008902ce0598218857f160c009407b80de01ea155c2ab05da0afa156c2e9055905ce0f981b6802f049c29b40018002117a002c17307a9000e05182dc800300140018001075e10dc1e181850312005c229441f883e0c02152c2a508810a2e14582de817702ec06e436d86da0dac01a455f80ca05ea0f0c031005e0e020efc1df03c200d210fc21f0475154607a83148a7f03d41b6836b02f205f405b8034891b06842af444b8012002c01143c982ca08621bdc3c908950b06153848c803f0dec2a8401d803e00741604533859a152a206c22104ee08e2201c2dd08320aea164c2c9056505ce2018172857b0a9c15e40cf86c20c4a01bc0cf006e103220cc0af00a601a2204c409083111d61b483de883711d4003800b0012106a172c2e905c913b600480208967002421b44ab889210bc180449f88c61462244c11f069d11ee15382be88e3002c003802488df0db418c446d87ba14fc1ed4445851616220ccc1990889118623083c088d70df40b4446983220f0a233c3bf0a0d119619783be88c70ec428541dd87b60f740ee836e833b118c0ce81970909118e2448199093d11860c8818909090a3e27b84e105da13b2143c287051e098a22ec1290a65116e12982570749116621b85230871115e0c9819108f5115628083290935114605d80da889f05340a880e4889b0f3c1e584b2888b0ca41e3443f851e08ea00cc0c1014d005e00c801702f901261e784ba805b012401643cd879a0f3c255443d801a10f2099c34d02660e0a21ec05f02fa05ec09d80fa82670d3409983548027116c009443988aa10fa21bc45d087910d622f84388837114c21b4415889e10d2209c4590835011622b8414804311442094015802a0082016c015005900ae00a802a8017002c022400980120112003c0070089004e2368012887f119c009443d88de004a21cc471002510de2328012886b1184009441b88d6004a20ac4690025104e2318012807700ec00940398072004a013c02700250096012801280430084009403d807a004a011c023002500de21a8036875b10fc1d64409888a104a152c44d05490f2620d8414875b10f41d642a588720eb201bc409006d0a8e0d483c8819f011c0674249833e10da027c04f0b2108ee0138248805b00840164169809e0a8a06cc04f054901a600b806880d7005c035404d809a05a2025c04b01b100ae010802a81b7012c06d4103804a040a03bc02300ed037602580dc820b0094082401b803608ea11cc01b047103ee00c80fa81f3006407c4595809616522c4c2770b110ff600d83fc8b5b03a4079812c8b5703340ca81fc8b5300cc0f345a7805202522d2c26f05b1168e04f82dc8b4300a404b459f86d60d3413b8312899b0d941b3803485cb0b94266459d874609f41d443c9868e0b541e4459b80520232071c0e3036d16661e682e507a5165e13582d88b2b02e405680da8b270efc269443781ea157a1cec39d07aa110c21b455984660c4a299c1bd036e02c4299437586ea156229fc2dd05b204fc058853f0069164613e82a2829f00940a7458f82ba0e541d4458d88de01122c5c30b0a05162611082728b0f005c05b840e88770eb421d82bc8b0b0f2c1ae83d2884310fc2104433887e10ca2c1c323077d10c607a8337062d0f1628f83c4885f10c4217458187960d6c1e9442b86021096212842a8aff017c0bf457d835601940d6457b865a0efa2bcc189078510ee21384450875101e2038574855b0a9c1564577864e0efa2bac2a7055d15ce19083be882301bc0f5818288171044226840a8ae30f2c1ae83d48adf06141e14479876a11e21fec22104ee08ea1bbc3fd06ed0df613e827b06250de61ed837b06fa15ba1bbc3db06f20ddc2b7c03503ba0f72195c4c50656124a2b6c28d050a0ea22b5c393052e0ea22b4c1a701ae02522b3c1db02f515960cb83c28ac703f4089456186ae0c4a214c43f0851101e20382bc884b1134212419b83360f0a2a9c19f0aa5157e0e481788abb067c0b382128ab7064c1e1441f883e1114216455986e600d22abc2350625103e1bb85568807100c2074423880610820a7c14f0089101621183d7080a11222abc3790069105e208844d082d15560ed83dc8aa7059c10d455186fa00d2221c4450885153e0cf81788a9b111420f454b846a0aca2a4c19f01ea043a2a3c317062a09fc1ba80348a8b09e409980348a8709e416f4541851a0b6229fc27907b514f61da85248a77029416e4407880e109229cc18f078110761da84f0880f101c20e453783e606f229ac1d506dd14ce1a78355027e09e401a453184e20d4a1b8c133036d0dbe1b8836f006914be13782f705b114b60e481b88a5708fc13682248807100c223452984420d32293c0650571149625e8523831e0f0a290c51f0a4206440c780f5091114860c281790a3f06240c7849e8a3b141c27c83230a09) (ReplayFast.packedGroup 6 0x168c1ba465385ba0c24300c0b9015a1802328c2dd057602fc1e3464f84ce0b62326c0bf0c89192e3208644808b002400580448c930e542de46478c5e09ca22ec1f308ba00ea322c2dd078e0aea321c0b102fd19060f882f907d9178603185b68a6b030415d43dd8a6a0f722c3c2d10565065e25e8197094115de13382690475132e0798034821b03f4086426585a20992207c57709950e36266838c8297052c0dc436387ba0d8c1ed840f0b0e02c42f0463f8aee13121c6c26f071a002231ec0e90bc50e361c681248c770d94135829d04620a02276c00709d9000600083de8c7307440dc81b7013e048401a4131859a0aca07dc13101f518de12080268c6b09a401d405f80be0aea293c2d10a4d019e03382ba8c67072c1b845d5813e079a0a9c1bd02a6028c004455585ba0b6404f8269006914ae15d8555056512ce295803c81c7072c07180e4871706842ea434d800e12ca137c26f07160d32318c2b30576019416b462f84da002a316c00b01460b82315c0f30bc5071e25f81c7094918a6000861e87930f2401a4529871214a2073c0fd01cd189e0138023058d18461db85e68883110430846058a6e1812312c119036d188e07e8152874f0e541fb83a68c430b6416e8277013e00d22ffc3210bfd039608e80e48ba300d40e585d0825304a40de461f82fe022c0bc45b1875e142a246c1c9091a16c230ec4650025186e06082b68a3f147c285454f81820a2c2c48041078d12be257850889730b3c132420782fa081c0bf44ad83b2153a254c4b9095a0ba425442db818a02f416d4619826e0792308c6110bcd182e1da860a8c2f0b7416f82f70b111856003809d0c1a00d2309c38907d914e629c84388c230c841da8466887705bc21d40b3816e02ca307c58909120bdc1f6405180a2008a257c2e909e105361a6814d06a50f66092803a81cf039c072408f811e024c0d380dc87af0f641eb83cf095d18361cb811b069d182e29285068c1303cc0bc4489851a1622092c125069d028604d80a1091200d2060c2d901820b7a303c1eb097d122624480388c0b0f1c0bf449d82d61272060c0c1078d180e20682d8874f057c1d34601800e029a2ffc4610a0d10de29184c0830307640c0437987e60de215fc2bf086d17f60ec817a8bf70ed42de45f9877e10da2fbc3bf0aa117d629d822105b10f5625b850d0a2e14441ea84a48be70c84233451f86420ed41d78466835f12dc252816d035d031e0208589018d08862c482210079129e0c484a68a1f147c0c384be878f014c1e3444d889a12e41e8850e8be3147c1e143d586b60f522f7c1f303ea00221e0c47d0781031e06380bf05b50f1e05780a683ab06741e341a5834a07522c5c58b09f1040e08180e48bd717ac27045ed877e145a2f5c4f7055a13522f4c0e50686040a2f3c3210bcb0efc28c45e382f205fc0d1806a8337066c20a45b98b72105202ac0bd00aa01da0c0c0f5033e06022edc0090bb50cee0b3833b02290a2e145858905bd0da61ee83db06d2007c05880b70bc30a2c16f8589057509d6114825f04ea08922eac03503b2175207fc0e901fd177e07981808bbb0ff412f437b86f606ba086c15b021907f60e381fc8bb7001c00584348bb30e3c1fb83ec8baf091416345c78a16126c25384310a010bce17985c68bab01840bd41d983b2075c01a45d385ba0b6404f826b006911f60c9818f08f903ae075831683ab03a40bc4125824a00220e6c1cd039600d20e9c1d503a600d22bec1790afa05fa2e8c11d036d173e02d85b6865313e419484928b2313d417184e888ef11dc2c8400188ee000200fc477003d0db623b836c88db11dc23641dd88ee077222ec47708b9002623b8008800f11dc003400b88ee002a1bac47706e9133623b84cc8b0f11dc2c3440f88ee103a1bcc47706f10dde23b83768a8b11dc2a2454788ee151a015c477005500d623b803486df11dc1b7453588ee14d22e6c247063d163623b8463000e002c0048027063d12ce23b800b0965154623b82f705f2163229fc47701ea154418b827f0a7d074623b81d089db11dc00584ec84730adc15d82cd0471172e1da851c8b9314741df412b86a60d340a6812a8b8f11dc135803501360b72227c0eb089d138e1a285be899f06a42d040ff81fe044a24ec16f093912d617682fe895f12d41af84ae889711dc003844a85cf0b9426782e709c51716142827501b1170e11d801b84c2098c13d801a8b8300a408b45bf80520452238c15108c711dc23843d385ca0f4a023c477015e00d201bc047006d0f561e783d488830ebc23140e181c211022dec4770012001c0058412887311dc0048007001610e20a7c477029d11c600484708b77162416c41c5879e071400243d5838a0f522dcc19b083503ee07080fa8b6f0b4415b447983460b4403285a088ef11e423b455f8342157a1b1c36307b516d60c4841a8b670f3c0e183d48b6301ac0bf45af84e20b622b2c5650835160617485808ac3029416f4111820a044204bc2270ac20f4a04ac095012e014403b426580ca0ada10fc263043e099229fc17d02f202dc29f41d1839e074401a459182fa05e418a8317016e09fc29fc13f006911ce19084770a7e0c52054c0ad01510a8615082cd06050a2e14582dc882b11cc004800b000e10520efc0b700d1000600081de88970004225401f8002)) (q (ReplayFast.packedGroup 6 0x13e1d7812900c60ebc17883b505f20bdc0cb85f3009d065e1da8147898a15ec28240bf87c60ea2045c5650871018e1d7860a803f0ed41d78507003e065c1fc80bf05b20b741da83af028e17cc32b8063035e0e4c24486010ca6191414f839f013607c401a821903ae022a0d7c3f905b219641f682990b11018e1fc81ed0146018a0a3c01f017e065c1fc82d905ba0ed42d98147078e121432282770c1e16240ec828502f6080c184414787f20b6416e81ed014a0fb4307828d07320acc15d8119028e0b3c0db81c900d1065e1da83af0a0e007c2f884b9079504ee25281af081216aa094c3b50a0d007e00f8117876a0ebc283410f82c603cc08b404d832e0f0a016c5030b0a13e200fc3b7076a0ebc00f85f3021e02fc16e82d9036201341fb80550252153c2c4860f0ada0adc1008167040a0b5c016808c825302fc16e83af0c621934045c3f706c60b741f683930c02191415d82b30136106404582ee809b06c41da83af003e17cc08780bf05ba0b6409d854f081a12242c4827700820a1415b82d70be204a42618035009a02741d283110c0906c61da83af003e17cc05f82dd05b2027c05181b102760fdc0f6806380c60fb20d8c40d0bea18841ba80ef0629031e004845880c70e4c324401f876e043c05f82dd05b20ed41d7801f00c6031c2a78277056e0b5c24281d90abd031e1da80bf05b20b74087801f00c6147c1d785c90c8a026c203406383da14ec04f80a30c5e104c00482670ba1007e08780bf05b20ebc00f840100c604ec30780c703ed04ee1d7835a80c70ed400f83af0802043c05f82d905ba14ec051862f0826002414683ed03620d6c20685210785007e1d780bf05ba0b641da81b30a3e110c031854f056e0b5c13b801f013a08842f880f10c51007e00f803507be04ec18a41b3817e11b408782dd05b20ed404f80a303660f940db81d304ce16f20d9c1b30a8a0f7a087c3b7017e0b640218589007e191405f82d9008616241d78631021e07bc32b82dd076a14ec04f8119045e0aec159840708320d2c045808702b6072c2aa8413089e188a117c0bf021e195c0cec3af02d30ed42e4410f876e0ebc05f82d9008616241ad40bf876a0ebc28380bf076a0ebc2f982f105f20bdc087804f809e16f2087c0bf076a0ebc2f9832b05ea0bc41b880630a9e0a2c117823705f20bdc2de82f105ee05a41b983750622027401d8643078606140ce80fd02ba043a1b9c39507c60e82031c2bb0566030416b8063080d0dc61da83698c7e13e2195c3b5075e0cac283404f872a0fdc0af804e86570ed41d785f306560f9c1f180bf05e20bdc23583a106e60dd404f81c306e10cae05f82f705e20ed41d785f307c60f9c02782f9065605742de435b8c6217c2195c32b077d070e17b809f016e0b7c0a581fd04e5038e00481230bde06da05fc45d075e0bd417883b501c60da428384610a9e08dc14582b701320b5c1f181c3090a076405f41c38a0a142425e850309620d6c0e144c3834614fa242c579094111861d783b505ea0bc41b4850701c618c415d82b305ae021c045806307c60fac2f882ef842e186410d418b877e0cb426240e388ba0be417b83b5075e0da4283818b0882111411782370516158404f8035082603bc00481230bde038c18a81b705de0f720c5c3af076a0bd4178863107d60f8c15d82b305ae022c04385f1043611f4318815b0316118223ec2f905ee16f21b4c45d07c60da222ec3af076a110e28e8466882f145c25b8411838612fa1e5c47d07850dfe19684c2864b0c9427e41cb8396055c109435d8a1a13f41ae8516830f143428b84a50796061c0e3800484b7090c12d41fd85ee0be40054183800e002c00a406f80de060c20b81fc86e3185c15d4069816601a21b3c38f0b1904860908367069d0dae01885a8837b14ec16c85f5004e00542e2825e83530d1c0d485be82a7054c0db81bd026e1752177c1d106e20dfa14cc29905de0ea4102830886570cac27c41198a76048c08c8555007504ae0ec81d704d60dac095440786620c4c13c803486630c5c09e83128377041408a414b829606ea06cc26304c209ec06c418b8a0a124c19884c4830f061c0c5848487bb04fc0f343db87ba0f6a07dc5ad01f50d561538406855b150c1c141f586e61562094c02f01ee151a093c1f50251005e09380a5002d04a60518129007e0be432a82710c59049e1cb812708ba09c41aa409785d2153422180970559102e0cf853e831b0d0c29f40f581ea11dc0a2c11702260514082407b819a0634208840b00f5013e1d4804f0745197613e80d8896b16c4283408f80520b4404740bf834202fa239c0f508e5071617184b482db05b40e2445d872e117232bc3f70cad143e0b8850e815302e405445c1834e1702137c36104dd133e23b80f5022e044c0ad810488ef03c423b435385aa133a0a6c14d01c20d4a208c16f031a1042035c053015e01aa05fc17b010e0f1c05f8216854b05bc152465b8476097a022c0070089123e06f802485830b0424746598ca20fb22d9c6590c810dee1f9846c838705bc1e781c30b6607ac1bd41e3803e0f7c18c813b03c509b6020800f04da029c17043f187e211b20eec3f303b91966020803f07310bce17982d88c2b049430a803a8bfb067c2fe43ef82c2084a1b1c3ef06c5195e1ca81ef07d9195629d80388b47) (ReplayFast.packedGroup 6 0x17d408e8001003e06dc09f8137008900be168804704c6015c0148033094a0d740b5802e80b700041fb864a809f12fc0e3813b0901012e066816b00dd011e06e82d1009500660238005803e000417b82f9000a001c1ca805b088a0064118828b0ac2186c04e803502b2013c22d407b867217ca00cc00105ee0be40028007003e016c118828b013a00d40ac8019088a0e5430d825304ae02fa02dc00500be000417b82f9000a001c1ca800f075e006402d83b507ee057c2f9859d04e614d202dc2f7000a0be40038019075e0bd400f800500b60aec02b804c8033003c0008363003e02942b081f3037209cc14e8279074e0daa002c2f905ee000400f807b045600142318009004e020c2de400580f6001417b82f9003e08c4115803b0396153c222823500020d8c1d7828b04ca006429b861b0c0a07840bd825301d20e9c0d6407b85f20bdc000801f00f607f42318009004e11f4041c38f06720c7a03dc00500ce0be400f852701b6000415d807b07ee057c0f7821b02ea086203dc005003e149c034c3af006101361e5807a80630ed41e58506800b0be417b8001075e00142a883bf06420d9c2de400580020e540028445003e08c411a8363075e00c41da83f702be07bc2f983a90746094c1c086330c3500c6002828b0132007c115803b000208d41d7836300620134029c3cb096e145c1ae8410809b0a2c20c8001072a007c17c82f706c6038c04f83dd03ce0564022c45b056d00c6002828b003e08ac01d844505a2186c00f82d100020e5417c82f705ea0d8c1d781f301c6027c09183dd03ce02ec0a9844102b203f41d281ab04aa0252002c2f905ee000400f83af000a15440fe80090836009c0c1804d008a0cfc018404d8012060c013841b033200841a2803184c20b440cd400585ee000400f8031067e152c2ab831703ea0cc4168835706ea0aec20c82df04e6004407c815d000a0fdc0f78068800b0aec02b83af00020d8c0e1844d093a0f2c002404b811e06ac048403386520752018c00106c6007c1d782b30a560aec168805703be02bc0a583b500620fdc0af81ef016500c602684a5096e145c1ae84bf090206540b6402f830e12fa000c00105e2007c16e82cd005e014c15b402f8066000417882d904d60ebc00f853307e20b7404c85af0a5e0b3401884b9047200bc09380b9076a0c1c1f0851d07f202841ab83c1082d00be0178045069a00241e380130c720c8c0f68538806300cc00082f105ba007c29983f10a5e16bc01783af00620ed400082f1003e0b3416e80b9060e0fe41d785330a0e14741e2403180120ed4025402f807e0e5c017803080bb05fc0bd80e90359013e09f813d0afd012e28e85f880030ebc00f8001076a08d42214001800200cc00f83af0a5e16bc16c82dd04d6073c132806700be0b2415d803500ae00c4025864500720ed4076811f020612b4292807a8097028c2fd4031807e005c053400180960bd4019801f076a0004132806700be0aec060827104d617140d98035035e00cc00f83af0a3a04842fb803b0236039a017c031005e04cc1c1827107b1000617c82f7003e0ebc15982d1000216e42a8400185ea0ed402582bb018206cc2e2803304d609c400f83af0002020c02e804f0069020e15982d10076020c01585ff04bd020e1a180ea80030fac1f18033072e0bd41da804b057603040d985c504d609c402b801f05660b4400082f905ee0ebc28e8121015a020c02e815b08a200d410c813f0c1902b615982d105761064295803b005e0ab4092404b85f20bdc01980170bf5000617a8033003e0ebc15982bb05a2012c060826b076a02b4033836f000102b60ee80ad03c602dc23a40ad80ae077428e8083877e01ee27a84b7097e137c03d848080970f8c1ed4033803e00cc17882cd05ba0b6409885890882010414a828906060c1413183f9015a012c04182b6826300cc098801e800b129428b81c70a1e0012019c3af02520ebc00f8033046a05a2019c0330286067403383b50a3e101c16c40338066007c1d781cf044e08d40eb850d0a2213f4185835903820f5422384330b960c3a0e0c3af0066075c25b850d07a2129427a81cf0a9e050c00f82dd06f616dc04c84bf09020704303813a83af007c0e782350339073e0a18047808e007a0dec1a70b4d03be01882690072029a023c587080500ce1d783b50a0e050c22e81d7003e08d41da853b05b20b7415d80a3008e00cc0e781f701de191a023c0a3008e099c13c81bd01e20c620dec5550076004c0de834308ca13b20fbc1f30c4905ce08c817283af050c00f845d046a075a077c043003e08d4259833101de04742f441d785ba14ec04f852a82870ebc094801f08ba08d415d81d700ce050c0608573080d050e22e81d705f2007c2a582d1046a019c06d805f05ee07dc0f681c90492038c0db814303fa1874276414382860f8c10c41f788ba007c2a582d10795075e1da848483a715e425141cb83a2038a0d9c223087d06c6121822482430d24015825e80b7016c16882b481c308241078094819f07bc1cb83ec803f0ebc00f8128809f0db4306401f809e007c1da83af032e0e242f98121013606c41b0826f019e167c18a834f0a520b7430a80e08363065c090804f0361026e2d782d905ba09ac04d84cd014106c630186448243007c02783890242174a0d7c0f708dd))) (q (q (ReplayFast.packedGroup 6 0xcf407f802b086a090c13a85fc80570ec40d3833d0a7e1404014801f0ace05ec2fe851b037e0724024802b0202176c149824704c6097c16982d10596089c27b84d50bd60ba4202402b8a36146419e833b022a14540aa815b06be0c8c1ce85db070a173200fc07301a2166a00ec55b08fd00660d1818c800b0cdc26140038bca00061d781290006001417885a50006007c00282f1076a14942cb80cf00320fa42de8485000a0bc417980d3019e0ed400081d90432085c0b08135025e04e410381a1020614c4028806b0191006600282f1076a149406786410b79000e094800505e2007c00c83b50a3e14f4001839305320fb2001c003003214f41da800505e2147c3278505090a0f0c2c181850322064c27c849308fe11dc0c084cf00b2018413680148033000c1da801d003e148c00282f1003212f40f885b301a619041e1818504360e7c3294019800a0bc400580090031000e00e801f076a001417880030b7a148c25e81ed0a820fb2001c00505e2000a00ec3b50a0e001417883b500560074282402b876a147c24283c30b0606140c8802d09f1007e1da800507f21492002c3af0009006616e82d9000e03bc1394005876e045c00c80050b4a006400f83b50af212841e183bf030a06442398492803f007c1da8525005607c42de402b80320ed429280050b920fdc309401982520ed426d83b50096147c023860b003e00bc01582a7003201141e1404d8b82037c08240458af206442508045092500662c5844d09620a9400c404582ce067c2a48477020900be2828045090a062c1e181850322064c249802f08fd012e002860b076a07b429d801f009a012c2f983f707da0e4c2dd804f0b460c4a027c1ed000212140e4852d036e027c07d848c809707b400081d3039214b40db809f00961722026c0010c160ed400281ed0a76007c0228485039214b40db809f0097123407880f70259011e1da806306f212d41bb85c8808b0e6c2e44037865a0cbc245403389f60c9c263403180620c94264401f875e007a018c32306fd007e1da8507076a001400e801e805f00a407a401f876a147c00f85050af2128423383c3065e0614016c53f0925007e1da800502d2007632b85248033007c28440178b8a1772002c2f905ee17ec1d782f5076a136c00c8005002e0ed425a806303ba07bc1cb82eb083a00bc15381fb0282142417484b1079e0efc1e183210a3a06140c48193094211dc04b859f0256109c21682bd08f6007417f830100e20a0c0658037042602ac0ab8034800b00141da850705ea00b41da84da805b0ed403181ef005a0ddc1ca802f87ee057c2f9859d074615bc10a821b039a076409f80b503c900b61da82eb032e00ac01685050a060efc19784f10a1212bc2498581088e11242108429085e15d423d83c30602015c03c806d030a032c2cd847e805b018c1da83790b9100ae00084d0803f12bc016401980020ed42684005876a16c2000c01f0002001417883f50541001600c802b075e007c000807b000a0e24297809b008d00660158001000a0e2432b8017007e007c31d83af0b5e0b741e3801904ca191415b8033013a02c402e803a803300bc01582dd013200142d780010cae005c01f801f06c60ebc25b8517097e0f3c0f58019008900be00f8001005600142d78657007e00641e5402b875e007c000807b000a0bdc17c802f0056154400083af003e01ec0158579083609942ad8414805700041fb801f0c760e240af81ef00560ea405982bb04a60ada017c02f075e007c13280308067133401a815908b500be01783af05f20bdc0458550805f000400f83af00f6001431d838907c600ac2f080688057133401a8159074500662e785e1071a00ea006c219010a0852002c00106c6007c1d7807b000a003400c8235046200ca00cc005000200341fb801f0032149c1db8067075e01ec16c82dd0b2a00bc02d8651071e00ac0ec83c880570a7413c85770756097c0b3802a805f007c293800107ee195c0f681c9014615742ec83ed043218bc0158393073e196a006c019000a0ebc00f800100f60b6416e8265005e012c2a782b704b20ed42a785890082007c118823500020ebc00681ad02f610f429b400d8b12010c020800d013a08840748604801b00d405380f302c60034088404b875e006400f800505b200bc2c4828900020a5c118807b0bea18840e880ed02fe05e42be82b104c60424072402f8032007c132800505ba0ebc00082bb0592015c0178395072601341d780a30872148c1a6402f80320aec02b801f059209941d7804d000a006400f806704ca0b641d7800100f600bc14b8267076a0a2412f803503a200ac30481850786141a017c2dd014600bc0f980478b1a16f2017c2dd0146007c164805f04ca0b6400083b50b7a05cc01781d100560a742bb825e805f04640b9815d0c4618d40e84019800a0ebc00f800100f60d8c00c8235046200bc019c2d907ee12242c482970ad60e840b28380805f00cc0174045809e13d2017c3af003e001400c82dd013200bc11a800106c6014a019c01f003200bc2a785b6805f007c00c822b000a00041d7802f09120e541c982e10a76028c063402f800a007c00c8235075e00041b1807b05b20b742c48289076a028c04f8297076e01540178419006607a41e584f5094a145c26f84bf0902143c02540338c42) (ReplayFast.packedGroup 6 0x163c00f40198032001401f80270036010c012403f8046069c03080d50b35009e0d3818d007e0014012c2cb05a20b4c16a8027003e059c001c0510a3a000a00fc1a70052013408a401b800a0b2c16882d305aa069c014802500b2001c025801f02b6006c013c3450082014200dc047022a11c400d829d074a09fc12f401b80360142012c00505aa009401380010082176c016c0230052069c046815b005605dc2e04027800a0b2c16882d305aa009c1a1834500a1009e01481a700be001416582d105a60b5400684cf00a100360d38029021e003401a40258052069c02f800505960b4416982d5010e012c00f802500a20d14006402585a60b2c02382d105aa00a4020800d0037005c16c400d834e00a40b3829d09c6097c1148024800b008c0d38029012615a401681bd00ae019402c80cb01a20034027806b00be01bc013800500ce16c40208070800b009c0358023037a034401481a70126019419e800500ba002c00d406780ce01c610f826101b209ec087803480cf0d0c1a2834700a1009e0118029034e024c02c804f037a0344035805f00de0034065806500ae15a4013822305b201c41a3806680e3008c0de8029034e024c02c8569005a0194006804f00d6034402f806f004e090c11182d90152002c0ad823d0196015c10f8145022a133c0798177029e11c40a48035036a09f414e835100a2162c22683af051e138426a82a7087612ea037c2c70482189a035c04f0046175c037804f005a01ac03881610c9e00d2038c06f004600a40d380930b62010402c802d022a170406f802501e608fc13a803480df00b4014833d048e098c149803500db03cc0b085c080d7010c01181bd01a2069c014806b068e0a8c0708211034a06ea035c00d004606f40658029034e024c02c806500ae15a4033806b09860142035c1a70052059c14b81150b82098c06f823f00490146034851d00a1019e1908343068a01a4028c3bf09a613a426f8591008a0bb420f404f8052013c1438321067a0d1c233404f804606f40688029034e024c02c8569008e017c31b8029034e008c0de80d100be15a4023802d009e014202fc0e9021a0022028c029034e008c049805900ca0ee40288343068a0d1c15f4051899e006a027c04700220ee41db83b30bce051413a84ca808f0bec00082fc801b011c0118029034e024c02c8065005a018c22981bd01a208fc005815b0482090c00681ef029e06a41dd400d804606f401481a701260164032802d00c6114c068823f0016056c120824303b600341f983fb0775011e01481a70046024c02c8065005a018c22981db0ad2011c3158034808f08a4130825d068a0a4c32e83de805b069c03080d50b41008e011802d068e1842011c265005a0d1c020834506860c84023806d034e00a401180950196035c2c98069077e13a426f859105da10ac15540418002179a011c02d068e0d0c1a28023008e069c014804100e603442d0805700c2013c125824f0476088c028405587e61792028c0c300be031402a830505b60a041ab805100d214b4033804509a1019e21084470a120f341e9405183b6084c08585e2809f030c02f8347068a0d0c190806d009e0144114825d05220a6c035404f8186017c062834706860d14190806d00ce013c12e829100d7171416d8069077e01ba022c06b008a0aba037c4d309d2137c15584250389013e031806d07fa0b6c31e81bf0392013a035c2a9054e135a034c4f509e6160c277406785360c12031c0e903b6178a016c023008e069c0148063008201d406884cf08f200b400885c2805b011c0d3806301a21684030805708f201d40118029099e010410f80bd01860144016814504c203cc0bb823d044600d42ae829b04fa0b6c0dc814d07be162c2268443075e0a3c26a84e1054e0d5421d84a880c7003c0118047034e00a4032805900c201f40318051005a0984120807680c7004407484770ac6002403b8245003500b6028822903b200d40b0802c8047011c0d38029067a0174031844b048e008c02c83b900ed018e19e81a7005203fc02380730186034401c85a104860184131826104f6017e0ec83ef00690176080815b0229016e12380538526097a027c05309fe144c2c18516808f011c19e804e80a7014c223842900b601742c184e909be0aac27a405d89ce13cc15584dc80b7139427782ab09b1011e0238029034e012c04082d50be6110c0b383f70ad6138c2a981f1029d014e17383d6809f01fc00740478052069c023804b8686133a024c1a70acd011e03f82d5005e0d14007404585ce0b8c275402d837600ae021803f02b604540a782128047069c01485a104c6098406a827b003f07642ef8034801f00a40d3817b001e045429f8167041a0a8c0158442801f069c0be80e902f607242fe85670a7e00a4083800f06a61684169802d076a040418d831d04ea008c00f81f908c6086c14983ff04be09fc22d402d834e05f4074802d007e0412007c1a702fa041c074817b0bfa00a406b80d103fe083c151800f01260b2c0158105008605441dd800105f60fb2017c5c90a3100ae1da802a801f00a4040800f02020c74231829304c5003e082804302a2167406c82c50476003c03b402d834e00a41a9808d0b420b0c16983bb020a000402182fb0cae110a011c1a70052008c247859b04160452015c1a70052)) (q (ReplayFast.packedGroup 5 0xf0c00d801500260064003c007001e0f0c001800a8027004c292401b831e1302009c00f0026007c1e140138786003400780130035008e00983688043003c0008368803f115c0018017802e0efa00dc00306d10016002800e8033003c19a840a802f13141998492801f003c00b401588d2126a008c015077d003e1e1800f0022062408b4017896a0ed424f4015806e125c19984c680230ed4250400f894e127a006c19308fd001619b840a80070f0c0c880010006124c1df83b508a9000e000800d034205e40bd80f101ee00141c583bf0642124c1be800301120042006c001001a0724243816f001e0764119830d000205c424983b50b8d003e00081db0932072424383cf03b206fc00a8495077e124419083230652125c1c3829d06ca003a00ac4910ae20c2c1df844706520eb41dc82c0801b0b4400640138682102a004c3bd0011001602c8004802308b412d400f874a08341d0400d8abe01940ec82310571002e0c98482800b00e40024009877e00c40194005807a00ec0024007881e1402002c007000a0d32003c3af0bb500161e180050a4610e2002c3bf0b7a0c840c2800b0012001c00a84630322008419d81130026117c2da4003848608b412f4001834e00a4011803f00020cf402e80ff000600d4002816706761704007846301a2023402c800d0486123a007c29d00b60e4413f83a4800b000419e800500b2003a002c03f000600d400081a700520cf407f800505aa005c218801104860afa00bc23304520afa008c001034e00a419e80ff000a0b5421882bf000a00a4000833d05a20b4c21880170361000e000833d00d9000600282d50002000c0d38567010e076c30f832103b6069c08580550439000e00081db007e001416582d105aa069c014801102c2056c01a804900b2021c031845300060eec1f981f1042d004600081a70ace170407481a70052045400081db000a021c01581048003001416a82cb05a20b4c01181a70052000402b804b0b36032c0078321068a01041df80690a22134c274851709fa137c1af859105da12ac2cc40038452002c11f80528003069c0c680230052069c00180cb011a016400282d5003608f4000802f007e069c0b3834509c600342e08011091d000600180cb000a0b2c16882d305aa000400f8167068a006200fc51d0bda14741df80690a22134c27484fd06be011421185988037000c065800505a20b5416582d30a16000400f801902ce14740348509077e0b9426984e90036137a00fc321068a01a41df84d309d2137c2c8801b85da0d5200cc02d003d000e00282cb05a20b4c16a81a700520064128824d0096000c0b3850b07ee) (q (ReplayFast.packedGroup 2 0x7400183b500021492001c4370003003c0008003000e0ed400b40018786000400580050019000600083bf001e0c842054001801e0004004800f0002001c1da80228017001c1da83c300420032003c3c30036001c1e18457001e001c00980030021001e0058005000d002e1e1800b001e004c00081468027) (ReplayFast.packedGroup 0 0x183b5000212d2001c49f000300041da80068003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2452531 : (runProg 5 (evenMask 217) (s2452531,get4 s2452531 0) p2452531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h51 h58 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2452531 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1618,Z3316,(R u65 Z21 65)⟩,⟨Z560,(R Z1952 u110 110),Z4029,Z560⟩,⟨Z931,(R (R Z2458 u44 44) u64 64),(R Z4152 u63 63),Z931⟩,⟨(R Z1321 u122 122),Z2804,(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1673 65),Z3710,(R u71 (R u65 Z115 65) 71)⟩,⟨Z619,Z2054,(R Z4057 u51 51),Z619⟩,⟨Z1039,Z2647,Z1039,Z1039⟩,⟨Z1413,Z2906,Z1413,Z1413⟩⟩,⟨⟨(R u71 Z312 71),Z1774,Z3873,(R u71 Z312 71)⟩,⟨(R u71 Z727 71),(R (R Z2194 u44 44) u59 59),(R Z4101 u63 63),(R u71 Z727 71)⟩,⟨Z1110,Z2686,Z1110,Z1110⟩,⟨Z1482,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z1482,Z1482⟩⟩,⟨⟨Z459,Z1849,Z3944,Z459⟩,⟨(R u65 Z824 65),(R (R Z2328 u105 105) u125 125),(R Z4131 u63 63),(R u65 Z824 65)⟩,⟨Z1200,Z2780,Z1200,Z1200⟩,⟨Z1526,(R u123 Z3242 123),Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1626,Z3386,(R u65 Z26 65)⟩,⟨Z568,(R u71 Z1997 71),Z4035,Z568⟩,⟨Z985,(R Z2485 u110 110),(R Z4156 u51 51),Z985⟩,⟨(R u27 Z1379 27),Z2834,(R u27 Z1379 27),(R u27 Z1379 27)⟩⟩,⟨⟨Z187,Z1720,Z3719,Z187⟩,⟨(R Z628 u69 69),(R u57 Z2070 57),Z4079,(R Z628 u69 69)⟩,⟨Z1048,Z2662,Z1048,Z1048⟩,⟨Z1421,Z2910,Z1421,Z1421⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1798,Z3878,(R u71 (R u70 Z342 70) 71)⟩,⟨Z735,Z2251,Z4110,Z735⟩,⟨(R u71 Z1148 71),Z2695,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1508,(R Z3104 u122 122),Z1508,Z1508⟩⟩,⟨⟨Z468,Z1883,Z3966,Z468⟩,⟨Z873,Z2341,Z4137,Z873⟩,⟨Z1210,Z2784,Z1210,Z1210⟩,⟨Z1534,(R u123 Z3255 123),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1633,Z3572,(R u65 Z33 65)⟩,⟨Z576,Z2011,Z4041,Z576⟩,⟨Z1000,Z2586,Z4162,Z1000⟩,⟨(R u27 Z1384 27),Z2838,(R u27 Z1384 27),(R u27 Z1384 27)⟩⟩,⟨⟨(R u70 Z278 70),Z1730,Z3763,(R u70 Z278 70)⟩,⟨(R u70 Z667 70),Z2158,(R Z4084 u51 51),(R u70 Z667 70)⟩,⟨(R u70 Z1089 70),Z2666,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1457,(R u123 (R u121 Z3027 121) 123),Z1457,Z1457⟩⟩,⟨⟨(R u65 Z396 65),Z1833,Z3906,(R u65 Z396 65)⟩,⟨Z771,Z2264,(R Z4117 u51 51),Z771⟩,⟨(R u71 Z1155 71),(R Z2750 u125 125),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1513,(R u57 Z3123 57),Z1513,Z1513⟩⟩,⟨⟨(R u27 Z493 27),Z1895,(R Z3978 u63 63),(R u27 Z493 27)⟩,⟨Z880,Z2411,(R Z4141 u51 51),Z880⟩,⟨Z1269,Z2788,Z1269,Z1269⟩,⟨Z1570,Z3293,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1637,Z3615,(R u70 (R u65 Z67 65) 70)⟩,⟨Z580,Z2045,Z4046,Z580⟩,⟨Z1032,(R (R Z2592 u113 113) u122 122),(R Z4166 u63 63),Z1032⟩,⟨Z1390,Z2855,Z1390,Z1390⟩⟩,⟨⟨(R u71 Z308 71),Z1742,Z3833,(R u71 Z308 71)⟩,⟨(R u71 Z714 71),(R (R Z2167 u105 105) u122 122),Z4088,(R u71 Z714 71)⟩,⟨(R u70 Z1099 70),Z2679,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u123 (R u121 Z3039 121) 123),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z450,Z1840,(R Z3928 u51 51),Z450⟩,⟨Z786,(R (R (R Z2323 u105 105) u110 110) u125 125),Z4125,Z786⟩,⟨Z1193,Z2754,Z1193,Z1193⟩,⟨Z1519,(R (R Z3184 u58 58) u64 64),Z1519,Z1519⟩⟩,⟨⟨Z528,(R u70 Z1941 70),(R Z4014 u63 63),Z528⟩,⟨Z892,Z2424,(R Z4147 u51 51),Z892⟩,⟨(R (R Z1317 u89 89) u122 122),Z2794,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨(R Z1586 u91 91),Z3300,(R Z1586 u91 91),(R Z1586 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1619,Z3333,(R u65 Z22 65)⟩,⟨Z564,(R u7 Z1965 7),(R Z4031 u63 63),Z564⟩,⟨(R Z949 u91 91),(R Z2482 u110 110),(R Z4153 u51 51),(R Z949 u91 91)⟩,⟨(R (R u27 Z1345 27) u59 59),Z2805,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1679 65),Z3713,(R u71 (R u65 Z125 65) 71)⟩,⟨Z622,Z2059,Z4059,Z622⟩,⟨Z1041,Z2658,Z1041,Z1041⟩,⟨Z1415,Z2907,Z1415,Z1415⟩⟩,⟨⟨(R u71 Z313 71),Z1775,Z3874,(R u71 Z313 71)⟩,⟨(R u71 Z729 71),(R u123 Z2206 123),Z4106,(R u71 Z729 71)⟩,⟨(R u71 Z1139 71),Z2689,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1485,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z1485,Z1485⟩⟩,⟨⟨Z460,Z1850,Z3946,Z460⟩,⟨(R u65 Z830 65),Z2330,Z4132,(R u65 Z830 65)⟩,⟨Z1202,Z2781,Z1202,Z1202⟩,⟨Z1528,(R u123 Z3243 123),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1627,Z3432,(R u65 Z27 65)⟩,⟨Z569,(R u71 Z1999 71),Z4036,Z569⟩,⟨Z990,(R u57 Z2493 57),(R (R Z4157 u51 51) u63 63),Z990⟩,⟨(R u27 Z1380 27),Z2835,(R u27 Z1380 27),(R u27 Z1380 27)⟩⟩,⟨⟨Z188,Z1721,Z3758,Z188⟩,⟨Z633,(R u57 Z2076 57),Z4081,Z633⟩,⟨(R Z1051 u69 69),Z2663,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1423 u91 91),Z2911,(R Z1423 u91 91),(R Z1423 u91 91)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1828,Z3879,(R u71 (R u70 Z343 70) 71)⟩,⟨Z739,Z2258,(R Z4112 u63 63),Z739⟩,⟨(R u71 Z1150 71),Z2698,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1509,(R u57 Z3110 57),Z1509,Z1509⟩⟩,⟨⟨Z469,Z1886,(R Z3968 u51 51),Z469⟩,⟨Z875,Z2382,Z4138,Z875⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2785,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,⟨(R u27 Z1535 27),(R u123 Z3256 123),(R u27 Z1535 27),(R u27 Z1535 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1634,Z3591,(R (R u65 Z34 65) u69 69)⟩,⟨Z577,Z2038,(R Z4042 u51 51),Z577⟩,⟨Z1001,(R (R Z2588 u113 113) u122 122),Z4163,Z1001⟩,⟨(R u27 Z1385 27),Z2840,(R u27 Z1385 27),(R u27 Z1385 27)⟩⟩,⟨⟨(R u70 Z279 70),Z1731,Z3778,(R u70 Z279 70)⟩,⟨(R u70 Z670 70),(R (R (R Z2164 u105 105) u110 110) u122 122),Z4085,(R u70 Z670 70)⟩,⟨(R u70 Z1093 70),Z2667,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1462,(R u123 (R u121 Z3028 121) 123),Z1462,Z1462⟩⟩,⟨⟨(R u65 Z399 65),Z1836,Z3908,(R u65 Z399 65)⟩,⟨Z775,Z2267,Z4120,Z775⟩,⟨Z1158,(R (R Z2751 u113 113) u125 125),Z1158,Z1158⟩,⟨Z1516,(R (R Z3179 u58 58) u64 64),Z1516,Z1516⟩⟩,⟨⟨Z501,(R Z1901 u69 69),Z3980,Z501⟩,⟨Z882,Z2412,Z4143,Z882⟩,⟨(R Z1292 u58 58),Z2791,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1575,Z3294,Z1575,Z1575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1638,Z3620,(R u70 (R u65 Z68 65) 70)⟩,⟨Z610,Z2048,(R Z4047 u63 63),Z610⟩,⟨Z1034,(R u123 Z2638 123),(R Z4167 u63 63),Z1034⟩,⟨Z1391,Z2859,Z1391,Z1391⟩⟩,⟨⟨(R u71 Z309 71),Z1744,Z3835,(R u71 Z309 71)⟩,⟨(R u71 Z721 71),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z4089 u63 63),(R u71 Z721 71)⟩,⟨(R u70 Z1100 70),Z2680,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u123 (R Z3050 u91 91) 123),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z451,Z1846,Z3932,Z451⟩,⟨Z787,(R (R Z2324 u105 105) u110 110),(R Z4126 u51 51),Z787⟩,⟨Z1194,Z2755,Z1194,Z1194⟩,⟨Z1520,(R (R (R Z3205 u110 110) u122 122) u125 125),Z1520,Z1520⟩⟩,⟨⟨(R Z550 u44 44),(R u70 Z1944 70),Z4015,(R Z550 u44 44)⟩,⟨Z894,Z2430,Z4149,Z894⟩,⟨(R (R Z1318 u89 89) u122 122),Z2796,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1587,Z3303,Z1587,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1621,Z3337,(R u65 Z23 65)⟩,⟨Z565,(R u71 Z1988 71),Z4032,Z565⟩,⟨(R Z950 u91 91),(R Z2483 u110 110),(R Z4154 u51 51),(R Z950 u91 91)⟩,⟨Z1375,Z2806,Z1375,Z1375⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1687 u105 105) u113 113),Z3716,(R u71 (R u65 Z126 65) 71)⟩,⟨Z625,Z2061,Z4060,Z625⟩,⟨Z1043,Z2659,Z1043,Z1043⟩,⟨Z1416,Z2908,Z1416,Z1416⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1777,Z3875,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z730 71),(R u123 Z2216 123),(R Z4107 u51 51),(R u71 Z730 71)⟩,⟨(R u71 Z1142 71),Z2692,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1488,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z1488,Z1488⟩⟩,⟨⟨Z463,Z1851,Z3948,Z463⟩,⟨(R (R Z840 u89 89) u113 113),Z2332,Z4133,(R (R Z840 u89 89) u113 113)⟩,⟨Z1204,Z2782,Z1204,Z1204⟩,⟨Z1532,(R u123 Z3244 123),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1628,Z3472,(R u65 Z31 65)⟩,⟨Z574,(R u71 Z2000 71),Z4037,Z574⟩,⟨Z998,Z2541,Z4159,Z998⟩,⟨(R u27 Z1381 27),Z2836,(R u27 Z1381 27),(R u27 Z1381 27)⟩⟩,⟨⟨Z190,Z1722,Z3759,Z190⟩,⟨(R u70 Z661 70),(R (R Z2138 u44 44) u58 58),Z4082,(R u70 Z661 70)⟩,⟨(R Z1053 u69 69),Z2664,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1426 u91 91),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z1426 u91 91),(R Z1426 u91 91)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1830,Z3881,(R u71 (R u70 Z344 70) 71)⟩,⟨Z758,Z2260,Z4114,Z758⟩,⟨(R u71 Z1152 71),(R (R Z2747 u113 113) u125 125),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1510,(R u57 Z3111 57),Z1510,Z1510⟩⟩,⟨⟨Z474,Z1889,Z3972,Z474⟩,⟨Z876,Z2383,(R Z4139 u63 63),Z876⟩,⟨(R u57 Z1223 57),Z2786,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1564,(R Z3261 u125 125),Z1564,Z1564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1635,Z3596,(R u70 (R u65 Z62 65) 70)⟩,⟨Z578,Z2042,Z4043,Z578⟩,⟨Z1002,(R (R Z2589 u113 113) u122 122),(R Z4164 u63 63),Z1002⟩,⟨Z1387,Z2841,Z1387,Z1387⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1733,Z3823,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z673 70),(R (R Z2165 u105 105) u110 110),Z4086,(R u70 Z673 70)⟩,⟨(R u70 Z1095 70),Z2674,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R Z1475 u89 89),(R u123 (R u121 Z3036 121) 123),(R Z1475 u89 89),(R Z1475 u89 89)⟩⟩,⟨⟨(R u65 Z405 65),Z1838,Z3914,(R u65 Z405 65)⟩,⟨Z777,Z2269,(R Z4122 u63 63),Z777⟩,⟨Z1163,(R (R Z2752 u113 113) u125 125),Z1163,Z1163⟩,⟨Z1517,(R (R Z3180 u58 58) u64 64),Z1517,Z1517⟩⟩,⟨⟨Z507,(R u70 Z1935 70),Z3984,Z507⟩,⟨Z886,Z2420,Z4144,Z886⟩,⟨Z1307,Z2792,Z1307,Z1307⟩,⟨Z1576,Z3298,Z1576,Z1576⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1639,Z3707,(R u7 (R u1 Z99 1) 7)⟩,⟨Z613,Z2049,Z4049,Z613⟩,⟨Z1035,(R u123 Z2640 123),Z1035,Z1035⟩,⟨Z1393,(R Z2881 u64 64),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z310 71),Z1746,Z3837,(R u71 Z310 71)⟩,⟨(R u71 Z723 71),(R (R Z2191 u44 44) u59 59),(R Z4096 u51 51),(R u71 Z723 71)⟩,⟨(R u70 Z1102 70),Z2683,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z3052,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z454,Z1847,Z3934,Z454⟩,⟨Z789,(R (R (R Z2325 u105 105) u110 110) u125 125),Z4128,Z789⟩,⟨Z1196,Z2758,Z1196,Z1196⟩,⟨Z1523,(R (R (R Z3207 u110 110) u122 122) u125 125),Z1523,Z1523⟩⟩,⟨⟨Z554,(R u70 Z1947 70),Z4019,Z554⟩,⟨Z925,Z2433,Z4150,Z925⟩,⟨(R (R Z1319 u89 89) u122 122),Z2797,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨(R Z1610 u64 64),Z3305,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1624,Z3341,(R u65 Z25 65)⟩,⟨Z566,(R u71 Z1993 71),Z4034,Z566⟩,⟨Z978,(R Z2484 u110 110),(R Z4155 u51 51),Z978⟩,⟨(R u27 Z1376 27),Z2833,(R u27 Z1376 27),(R u27 Z1376 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1693,Z3718,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z627 u69 69),(R u57 Z2067 57),(R Z4062 u63 63),(R Z627 u69 69)⟩,⟨Z1045,Z2661,Z1045,Z1045⟩,⟨Z1418,Z2909,Z1418,Z1418⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1778,Z3876,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z732 71),(R Z2218 u105 105),Z4109,(R u71 Z732 71)⟩,⟨(R u71 Z1146 71),Z2693,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1494,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),Z1494,Z1494⟩⟩,⟨⟨Z466,Z1880,Z3954,Z466⟩,⟨Z872,Z2335,Z4136,Z872⟩,⟨Z1207,Z2783,Z1207,Z1207⟩,⟨Z1533,(R u123 Z3254 123),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1629,Z3566,(R u65 Z32 65)⟩,⟨Z575,(R u71 Z2002 71),Z4038,Z575⟩,⟨Z999,(R Z2562 u58 58),Z4160,Z999⟩,⟨(R u27 Z1382 27),Z2837,(R u27 Z1382 27),(R u27 Z1382 27)⟩⟩,⟨⟨(R u70 Z277 70),Z1727,Z3762,(R u70 Z277 70)⟩,⟨(R u70 Z664 70),(R (R Z2140 u44 44) u58 58),Z4083,(R u70 Z664 70)⟩,⟨(R u70 Z1086 70),Z2665,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1451,(R u123 (R u121 Z3026 121) 123),Z1451,Z1451⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1831,Z3904,(R u71 (R u70 Z345 70) 71)⟩,⟨Z760,Z2262,Z4115,Z760⟩,⟨(R u71 Z1153 71),(R (R Z2748 u113 113) u125 125),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1512,(R u57 Z3112 57),Z1512,Z1512⟩⟩,⟨⟨(R u27 Z484 27),Z1892,Z3974,(R u27 Z484 27)⟩,⟨Z878,Z2410,Z4140,Z878⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2787,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,⟨Z1569,Z3292,Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1636,Z3614,(R u70 (R u65 Z66 65) 70)⟩,⟨Z579,Z2043,Z4044,Z579⟩,⟨Z1003,(R (R Z2591 u113 113) u122 122),Z4165,Z1003⟩,⟨Z1388,Z2847,Z1388,Z1388⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1736,Z3827,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z676 70),(R (R (R Z2166 u105 105) u110 110) u122 122),Z4087,(R u70 Z676 70)⟩,⟨(R u70 Z1097 70),Z2677,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u123 (R u121 Z3037 121) 123),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z421,Z1839,Z3926,Z421⟩,⟨Z784,Z2274,Z4123,Z784⟩,⟨Z1191,Z2753,Z1191,Z1191⟩,⟨Z1518,(R (R Z3181 u58 58) u64 64),Z1518,Z1518⟩⟩,⟨⟨(R Z526 u91 91),(R u70 Z1938 70),(R Z4004 u51 51),(R Z526 u91 91)⟩,⟨Z889,Z2422,(R Z4146 u63 63),Z889⟩,⟨Z1312,Z2793,Z1312,Z1312⟩,⟨(R Z1581 u91 91),Z3299,(R Z1581 u91 91),(R Z1581 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u65 Z1670 65),Z3708,(R u7 (R u1 Z101 1) 7)⟩,⟨Z616,Z2051,Z4050,Z616⟩,⟨Z1037,(R Z2643 u113 113),Z1037,Z1037⟩,⟨Z1412,Z2895,Z1412,Z1412⟩⟩,⟨⟨(R u71 Z311 71),Z1773,Z3861,(R u71 Z311 71)⟩,⟨(R u71 Z726 71),(R (R Z2193 u44 44) u59 59),Z4099,(R u71 Z726 71)⟩,⟨(R u70 Z1103 70),Z2685,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1481,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z1481,Z1481⟩⟩,⟨⟨Z457,Z1848,(R Z3938 u63 63),Z457⟩,⟨(R u65 Z821 65),(R (R (R Z2327 u105 105) u110 110) u125 125),Z4129,(R u65 Z821 65)⟩,⟨Z1198,Z2764,Z1198,Z1198⟩,⟨Z1525,(R (R (R Z3209 u110 110) u122 122) u125 125),Z1525,Z1525⟩⟩,⟨⟨Z557,(R u70 Z1950 70),(R Z4026 u51 51),Z557⟩,⟨Z928,(R (R Z2456 u44 44) u64 64),Z4151,Z928⟩,⟨(R (R Z1320 u89 89) u122 122),Z2803,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1616,Z3311,Z1616,Z1616⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2452531 ok2452531)
