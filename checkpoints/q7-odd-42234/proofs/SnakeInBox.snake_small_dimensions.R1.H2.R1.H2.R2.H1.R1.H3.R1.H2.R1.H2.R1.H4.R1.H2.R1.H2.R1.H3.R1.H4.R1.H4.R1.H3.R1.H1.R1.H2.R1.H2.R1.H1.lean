import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 62125695688749) (lf 131954281152576) (lf 62125695688749) (lf 62125695688749)) (lf 7449731147) (lf 130307900137643)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 1116998273120780440) (lf 53332287348761) (lf 62129454063665)) (node (node (lf 53330676293661) (lf 14362001415) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 139103053766861) (lf 1153060608667254972))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 1612349146718330918)) (node (node (lf 29138736029715) (lf 3490127) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607913) (lf 123159530176596) (lf 132504104607913) (lf 132504104607913)) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 120409073868947) (lf 1089553) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 136904298930391) (lf 132506789224625)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 96718788228420168508112928) (lf 53332690034775) (lf 17114587327))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292327) (lf 126458467762266) (lf 12819292327) (lf 12819292327)) (lf 8855446076609906933904) (lf 69826572574827)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 51133398212635) (lf 2039991)) (node (node (lf 88858040197222780681601030) (lf 14228267092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 123710025195679) (lf 70926889590849))) (node (node (node (lf 253969) (lf 3309873) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 16712016073)) (node (node (lf 84628054252200188107210772) (lf 3441003) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638497305) (lf 131957099724906) (lf 31339638497305) (lf 31339638497305)) (lf 1540282755513507910) (lf 132507192058063)) (node (node (lf 10805829783) (lf 1105937) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 122060489179290) (lf 17249018041)) (node (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 106390194929471084095537232) (lf 141304358904001)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 100066832859176) (lf 32438747504683) (lf 32438747504683)) (lf 1646665) (lf 15906709701)) (node (node (lf 1187977) (lf 3506497) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 14027448523) (lf 129758144315562)) (node (node (lf 32437673615379) (lf 3187075) (lf 32437673615379) (lf 32437673615379)) (lf 34638576050203) (lf 53332287332425) (lf 111225898279995991730552880)) (node (node (lf 123705863954585) (lf 15033171975) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 123709890928797) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 12885426228) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443753096) (lf 16040927463)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497287824) (lf 136353669906516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 62128917192781) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 11275378728) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026797) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 10773096719422698307588) (lf 11274616849) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 141300197744825) (lf 69825498701911) (lf 70927023841401))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 129207314800843) (lf 62129453998121)) (node (node (lf 84022336846697872777953286) (lf 3473761) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813353) (lf 139652607492186) (lf 31339772813353) (lf 31339772813353)) (lf 12544200349672429617172) (lf 69826572574799)) (node (node (lf 14832345237) (lf 15033475168) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 1558297154291458074) (lf 1892567)) (node (node (lf 127004935774371) (lf 14630920282) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 140202833862863) (lf 70926621089889))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 136905372803241)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023593) (lf 136355548954736) (lf 66524816023593) (lf 66524816023593)) (lf 1540282755446259734) (lf 140203773485287)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 68725987057755) (lf 141303956185305)) (node (node (lf 89464347826477860678565896) (lf 10200973336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 106390194929471083827036192) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616866) (lf 116559507521576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 15839592644)) (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645356941328) (lf 126457259802696) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 13893198023) (lf 62129722712141)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371814563866) (lf 66526963769417) (lf 141303419363561)) (node (node (lf 7084274890716363292816) (lf 15704342535) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588483047582) (lf 139103053717661) (lf 14093889002892771967038))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 14630469684) (lf 3288703019) (lf 3288703019)) (lf 58829979639883) (lf 16040911047)) (node (node (lf 117108525703317) (lf 3539287) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608667668) (lf 123159664394326) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353743) (lf 16175177901)) (node (node (lf 6241361947) (lf 12214902838) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 136904298930377) (lf 991317)) (node (node (lf 774711505958748292) (lf 12214255633) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197728433) (lf 52232909938767) (lf 70927023808625))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 128655075131446) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 15638257865)) (node (node (lf 118208171548823) (lf 3359079) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 136354475212896) (lf 35737953558553) (lf 35737953558553)) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 2214846491) (lf 15704563818) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 122610379350171) (lf 2039929)) (node (node (lf 127005338427555) (lf 15436226662) (lf 127005338427555) (lf 127005338427555)) (lf 13490495683) (lf 140202699612367) (lf 141304359002361))) (node (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 1925227)) (node (node (lf 119307280490633) (lf 3441009) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608588390430) (lf 105181121517887267174711324) (lf 8389501021)) (node (node (lf 128104984289447) (lf 109961363914776) (lf 128104984289447) (lf 128104984289447)) (lf 56630151012419) (lf 123710025179345) (lf 141303956250817)))) (node (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 15839297700)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 138551887888456) (lf 132504104607919) (lf 132504104607919)) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709622509781) (lf 141303419347153)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 35738222010417) (lf 9298167940976811278492) (lf 17249067231))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 16107044916) (lf 4094042157) (lf 4094042157)) (lf 113813212455107) (lf 66528037642343)) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 1396146674501730326) (lf 136353804124246) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132506252353737) (lf 16980484269)) (node (node (lf 10805813403) (lf 13422362629) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 9150593986187843240088) (lf 696373)) (node (node (lf 56628540153895) (lf 12886089792) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 69825364418639) (lf 70927023743041))) (node (node (node (lf 1417373) (lf 3522857) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (lf 6241787981) (lf 128108608430249)) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 131956831289446) (lf 66524279136281) (lf 66524279136281)) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 4228112411) (lf 16912523388) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 999920078253801626) (lf 8120901689)) (node (node (lf 8486322024707295297670) (lf 16107315312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747322053) (lf 9371954918370892693662) (lf 141304358969585))) (node (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 1630363545496281162)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 66526426882133) (lf 9372026984762365821102)) (node (node (lf 53328528793625) (lf 13422362631) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 123709890977949) (lf 140754468831452)) (node (node (lf 101716705222793) (lf 123155503644696) (lf 101716705222793) (lf 101716705222793)) (lf 118210990497987) (lf 141302345441489) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (lf 6375989319) (lf 130857723322570)) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (lf 1116994424628641944) (lf 66526426882121) (lf 111225898279995991999184976)) (node (node (lf 53330676293657) (lf 14362402902) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866551) (lf 139103053766813) (lf 2089087))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 1612345848116068390)) (node (node (lf 29139004465171) (lf 3342673) (lf 29139004465171) (lf 29139004465171)) (node (lf 7084346957107568115856) (lf 126458065109076) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62128917192783) (lf 16980484331)) (node (node (lf 837756402579759250) (lf 1187973) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 136903762043081) (lf 9445818464107210014928)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3211553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 47830836371475) (lf 3375457) (lf 47830836371475) (lf 47830836371475)) (node (lf 855785096552431766) (lf 131956025983066) (lf 855785096552431766) (lf 855785096552431766)) (lf 8855446076609772716176) (lf 69826572574823)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 52232909840411) (lf 2089191)) (node (node (lf 88859811084653856798556166) (lf 14362001425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1450199766641705027) (lf 123710025162959) (lf 70926889525345))) (node (node (node (lf 385041) (lf 3375413) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 13758980293) (lf 16712016041)) (node (node (lf 84628054252196339615170568) (lf 3457387) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 136355146301546) (lf 66524279119913) (lf 66524279119913)) (lf 1540282755513507862) (lf 132507192058031)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 1810525) (lf 16712016089)) (node (node (lf 89464347826477860678582308) (lf 17046683665) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 106389051217826615441096736) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 102265856147496) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485877828) (lf 15906709669)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (lf 14027448519) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 66526963769429) (lf 111225898279994892218925104)) (node (node (lf 106113677893785) (lf 15033491552) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751548590) (lf 139103322218701) (lf 1720445434923434078))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 13422362676) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1663051) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 3424599) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827363070096) (lf 138552693194836) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 1286173) (lf 425989) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 11342749859) (lf 11275477032) (lf 11342749859) (lf 11342749859)) (lf 106115691323553) (lf 53332690001951) (lf 70927023841393))) (node (node (node (lf 368657) (lf 3162407) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 129207314768067) (lf 66527500509225)) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 126458870415456) (lf 31339772813337) (lf 31339772813337)) (lf 121510599237829) (lf 69826572574767)) (node (node (lf 14832607389) (lf 15435874309) (lf 14832607389) (lf 14832607389)) (lf 864795044787617948) (lf 1558296054712582170) (lf 1892535)) (node (node (lf 127005338443943) (lf 15033171985) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 140202833862815) (lf 70926621089857))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 132506789159081)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 138554572243056) (lf 66524816023577) (lf 66524816023577)) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 14966579355) (lf 425991) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 53332555816989) (lf 136904835801273)) (node (node (lf 101716168335525) (lf 100065759117336) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 106390194929469984315408416) (lf 141304224686273)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 15839592612)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 128656283091016) (lf 106114751783085) (lf 106114751783085)) (lf 14966972619) (lf 62129722712109)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 53332287234073) (lf 132507192074449)) (node (node (lf 8264866511433774596240) (lf 15704580202) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 9298167940976811344076) (lf 14093889002892771967038))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 15033172020) (lf 3020251173) (lf 3020251173)) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 3359067) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 4093911069) (lf 12482723845) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 136904298930329) (lf 991285)) (node (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 69825364451415) (lf 70927023808609))) (node (node (node (lf 1417361) (lf 3375401) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 15638257833)) (node (node (lf 118209782161559) (lf 3408231) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (lf 120960776315076) (lf 69826438324271)) (node (node (lf 2214846487) (lf 16107217008) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 121510733373595) (lf 8658034777)) (node (node (lf 127005875298467) (lf 15704342545) (lf 127005875298467) (lf 127005875298467)) (lf 117111747289283) (lf 140202699612319) (lf 141304359002353))) (node (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 61030211084363)) (node (node (lf 119309428007061) (lf 3457393) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 139654889193596) (lf 136901614297241) (lf 136901614297241)) (lf 1777753) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 123709890978005) (lf 141304224653533)) (node (node (lf 128105521160359) (lf 116558433779736) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 141302345490649) (lf 141303956119745)))) (node (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 128106595131529) (lf 1892455)) (node (node (lf 10403111059) (lf 3539273) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 139651399532616) (lf 106114751766697) (lf 106114751766697)) (lf 16040845519) (lf 16175177963)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 119311441764553) (lf 132507057660081)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 96718788228421268288241712) (lf 9298154428528259072156) (lf 17249067199))) (node (node (node (lf 79790579942186610048679940) (lf 3162395) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 16643981364) (lf 7315267629) (lf 7315267629)) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 17044108140563) (lf 3539291) (lf 17044108140563) (lf 17044108140563)) (node (lf 11437260579666835849238) (lf 138552827412566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 95509714816837451367415836) (lf 9150593986187843141784) (lf 2089209)) (node (node (lf 56628003266595) (lf 13422362641) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 123710025195735) (lf 70927023611969))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (lf 7315529805) (lf 16712081641)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953542185) (lf 136354877866086) (lf 35737953542185) (lf 35737953542185)) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 4228112407) (lf 17046683653) (lf 4228112407) (lf 4228112407)) (lf 35738356211759) (lf 122060556427418) (lf 13872528070709319761976)) (node (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 13758963909) (lf 9371950412022486253726) (lf 141304358969569))) (node (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 1630363545496281130)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 48934106603545) (lf 9372026984762097385646)) (node (node (lf 53330676293663) (lf 13422878792) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117039) (lf 121510733455565) (lf 140754468831420)) (node (node (lf 6789194545579406164104) (lf 126454038577176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 141302345441441) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 139648178307096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466154191170060422) (lf 9445746397715736690848)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (lf 7449862223) (lf 130857723322538)) (node (node (lf 50029859676187) (lf 3506553) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 48934106505241) (lf 111225898279995991999184944)) (node (node (lf 87045020344130017658339344) (lf 14630469639) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866543) (lf 123709890928845) (lf 70927023726655))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 837765199746654370) (lf 12214255668) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 13208364209916567142438)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 128657088397396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53331750395977) (lf 15906726093)) (node (node (lf 981871590655615122) (lf 10200743941) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 93469629776035) (lf 10200743953) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744829) (lf 53332690034719) (lf 1153061708313116862))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 66528037642313)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 1744981) (lf 62129856897103)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 1558297154291458122) (lf 2089175)) (node (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 140202833862871) (lf 70926889525313))) (node (node (node (lf 647185) (lf 3391797) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 15638012073)) (node (node (lf 84628054252200188107210760) (lf 3539307) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279119897) (lf 138554169589866) (lf 66524279119897) (lf 66524279119897)) (lf 1540279456911376406) (lf 140203907735759)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 53332555817045) (lf 16712016057)) (node (node (lf 89464347826474012186542088) (lf 17046839422) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47833655337027) (lf 106390194929471084095537184) (lf 141304224751841)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 105564391079976) (lf 58827831894059) (lf 58827831894059)) (lf 99135754491495030974873608) (lf 15637979301)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 91880723694654925561987088) (lf 119860189937736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14966989007) (lf 1941613)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 53332287332377) (lf 132507192107217)) (node (node (lf 123708011454621) (lf 15435874311) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751548574) (lf 139103322218653) (lf 1720445434923434046))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 14227767348) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 50032947060803) (lf 15638257831)) (node (node (lf 117108257235091) (lf 3473751) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286613) (lf 139652204838996) (lf 33538930286613) (lf 33538930286613)) (lf 101553901283135817486237712) (lf 16980517101)) (node (node (lf 2214830107) (lf 1089588) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 11611185315) (lf 426001) (lf 11611185315) (lf 11611185315)) (lf 141300197744801) (lf 69825498701903) (lf 70927023841377))) (node (node (node (lf 630801) (lf 3211559) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279136309) (lf 128657893703776) (lf 66524279136309) (lf 66524279136309)) (lf 121510599237781) (lf 69826438324327)) (node (node (lf 8117414157133615939732) (lf 15436128358) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429847708) (lf 1558297154224209946) (lf 1761463)) (node (node (lf 127005875314855) (lf 15033573472) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 122610245099727) (lf 70926620958785))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 136904835670185)) (node (node (lf 88520954912905) (lf 3375473) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 139654083887216) (lf 66524279021593) (lf 66524279021593)) (lf 14967054551) (lf 131407411994799)) (node (node (lf 12819095703) (lf 1105972) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 53332555767885) (lf 1153058409375531192)) (node (node (lf 92919941079177) (lf 102264782405656) (lf 92919941079177) (lf 92919941079177)) (lf 56630687899719) (lf 141302345490653) (lf 141304224555201)))) (node (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 119858042454056) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 129757942939812)) (node (node (lf 1234000593027235859) (lf 3424585) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 106114751783081) (lf 131954818023496) (lf 106114751783081) (lf 106114751783081)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 66526963769369) (lf 132507192074417)) (node (node (lf 8265006124671624773776) (lf 16107044871) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 8265136760400524181660) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 15435874356) (lf 7315234859) (lf 7315234859)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 954846693886673028) (lf 3391835) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1396149973103861798) (lf 128657222615126) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 6241394717) (lf 12483338298) (lf 6241394717) (lf 6241394717)) (lf 35738221977645) (lf 136903761928345) (lf 1024085)) (node (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 52232909938719) (lf 70927023808577))) (node (node (node (lf 1679505) (lf 3424553) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 136351656640566) (lf 15906349229) (lf 15906349229)) (lf 6241755211) (lf 136905372803303)) (node (node (lf 7896026205551489900678) (lf 3424615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 139653010145376) (lf 31339772715033) (lf 31339772715033)) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 4228128799) (lf 16643981317) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 122610245001371) (lf 8121032793)) (node (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13758931139) (lf 8265145767599913156766) (lf 141304359002337))) (node (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 59930564976683)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 53332287348821) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 12885426183) (lf 1318945) (lf 1318945)) (lf 106115691405487) (lf 123709890977997) (lf 141304224653501)) (node (node (lf 97318121808009) (lf 117657945423896) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 141302345490641) (lf 141303419248833)))) (node (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 128107668971721) (lf 61029808136231)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 8781650092566125297862) (lf 139104396091627)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 136903762043093) (lf 141303419314385)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 96718788228421268288241696) (lf 9298167940976408625308) (lf 141304358756543))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 16912449588) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 47830433718291) (lf 3178845) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396149973036613654) (lf 139652339056726) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 1794139) (lf 2040039)) (node (node (lf 56628540137507) (lf 13422960712) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 123710025195727) (lf 70926889590897))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 16175145161)) (node (node (lf 31338296188951) (lf 3359083) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953542169) (lf 138553901154406) (lf 35737953542169) (lf 35737953542169)) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 86441664369572614550798358) (lf 17046741118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 999920078253801626) (lf 17249018089)) (node (node (lf 26940786663433) (lf 16644186232) (lf 26940786663433) (lf 26940786663433)) (lf 14295834821) (lf 1843297) (lf 141304358969537))) (node (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495894168) (lf 53332287348809) (lf 9372022478413690945710)) (node (node (lf 35736342732825) (lf 14227767303) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 139103053766869) (lf 140754468700348)) (node (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 9445746397716005191888) (lf 3162371))))) (node (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 11274715176) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399019) (lf 66526426882073) (lf 111225898279995991998988336)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 139103322218709) (lf 70927023595583))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 12482723892) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 1612349146650951718)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 131955623329876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62127843418185) (lf 15906726061)) (node (node (lf 981886983952629915) (lf 10201636888) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 136904298930389) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 53332690001999) (lf 2105473))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 129206509461699) (lf 66528037642281)) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 138553095848026) (lf 35737953558581) (lf 35737953558581)) (lf 6241820693) (lf 62129856897071)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 12765570287955624935450) (lf 2089143)) (node (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 123710025162911) (lf 70926889394241))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 15906480331) (lf 136905372803273)) (node (node (lf 84628054252200188107194376) (lf 3309933) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 139653681234026) (lf 35737953443865) (lf 35737953443865)) (lf 12617996333166656798742) (lf 140203907735727)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 53332555817037) (lf 16711884985)) (node (node (lf 89464347826477860678582280) (lf 92369177608216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56629748359235) (lf 106390194929471084095471648) (lf 141304224751809)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 99135754527523827993837576) (lf 15906414757)) (node (node (lf 1712273) (lf 3457347) (lf 1712273) (lf 1712273)) (node (lf 91882494582086001678942224) (lf 123158724870216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040730831) (lf 68727060930667)) (node (node (lf 10404224882845128286226) (lf 3359103) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414163272302936090) (lf 66526426865689) (lf 132507192107185)) (node (node (lf 123708011454617) (lf 15436144742) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751483038) (lf 139103053717709) (lf 1720445434923302974))) (node (node (node (lf 1122439) (lf 3424531) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 14362001460) (lf 1417261) (lf 1417261)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074917) (lf 119861129461846) (lf 4094074917) (lf 4094074917)) (lf 114912858317001) (lf 16175177933)) (node (node (lf 4093878299) (lf 12214255621) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 136903762026649) (lf 1024121)) (node (node (lf 11611218085) (lf 1187892) (lf 11611218085) (lf 11611218085)) (lf 141300197728441) (lf 69825498701855) (lf 70927023841345))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 126456051843126) (lf 15906250925) (lf 15906250925)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 131956428636256) (lf 35737953558569) (lf 35737953558569)) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 1302559) (lf 15704342533) (lf 1302559) (lf 1302559)) (lf 1135012671898615964) (lf 122610379350219) (lf 1144050660230742198)) (node (node (lf 100617059360931) (lf 15435874321) (lf 100617059360931) (lf 100617059360931)) (lf 117111478853827) (lf 122610245099679) (lf 70926084087873))) (node (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 9150666052579047833768)) (node (node (lf 101715094446217) (lf 3408241) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 138555109113976) (lf 106115288719529) (lf 106115288719529)) (lf 122610110881943) (lf 140203773485263)) (node (node (lf 14966579351) (lf 12214255623) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 68725987057749) (lf 2072701)) (node (node (lf 128104447402149) (lf 105563317338136) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 123710025212065) (lf 141303956250849)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 123156577386536) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 15570862244)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 136352864600136) (lf 132503030849705) (lf 132503030849705)) (lf 14966972615) (lf 13429788191944845393964)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 66526426767385) (lf 141303419347177)) (node (node (lf 8265006124671624741008) (lf 16107233392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 70922862583841) (lf 9298167940976811344028) (lf 17249067247))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 15704342580) (lf 3288703013) (lf 3288703013)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 954848892909928580) (lf 3440987) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1396149973103861782) (lf 131955757547606) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 132506252353741) (lf 16980484301)) (node (node (lf 85837127663781805736280084) (lf 12885991488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 8265118743802991411352) (lf 1024053)) (node (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 69825364451359) (lf 70927023743073))) (node (node (node (lf 1286277) (lf 3457321) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 138550679928886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 3457383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136297) (lf 128658296356966) (lf 66524279136297) (lf 66524279136297)) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 122060556427466) (lf 8121032761)) (node (node (lf 8486322024707362447494) (lf 16107044881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14295802051) (lf 9371954918371161129118) (lf 141304359002305))) (node (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 61030076604459)) (node (node (lf 7969714099905612644488) (lf 3539313) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 48934106603593) (lf 8855513644349823500462)) (node (node (lf 35736342749209) (lf 12886007872) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 139103322218715) (lf 141304224522429)) (node (node (lf 101716168319113) (lf 119856968712216) (lf 101716168319113) (lf 101716168319113)) (lf 113812943986883) (lf 123709890896033) (lf 9482770506747171700928)))) (node (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 1612349146718330950)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (lf 1712209) (lf 132507057873101)) (node (node (lf 120409073901723) (lf 1187845) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 119311441764505) (lf 141303419314353)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268019740704) (lf 1826911) (lf 17114718399))) (node (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 17046683700) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 47830836387863) (lf 3342685) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 52233044189259) (lf 2040023)) (node (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 140202833862875) (lf 70926889590881))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 7315628109) (lf 16175145129)) (node (node (lf 48930482233367) (lf 3391851) (lf 48930482233367) (lf 48930482233367)) (node (lf 66524816023605) (lf 139653412798566) (lf 66524816023605) (lf 66524816023605)) (lf 1761367) (lf 132507192090799)) (node (node (lf 10805829787) (lf 1187847) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 120960977551514) (lf 17249018073)) (node (node (lf 57727112241161) (lf 16912449553) (lf 57727112241161) (lf 57727112241161)) (lf 14295867589) (lf 53332555735073) (lf 141304358904033))) (node (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 5302214727) (lf 1630363545428901930)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120780456) (lf 66526963769431) (lf 1974385)) (node (node (lf 53328528777241) (lf 14228185172) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 121510733455517) (lf 139104060407996)) (node (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393151171) (lf 8302034753247350751392) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14402a85950b3219542978c6c91af1d0c4e848ab921e2c1c3ad4655939a13cc2b189a718d62774295851d137a27142d0873b11561cf43f189e509e6023c04689d107da138445688af11ea233446b8919180a313c394869d0caa2752602c7e313ca023c046808b00da01bc35e86fd0f161e5434e87bb06a21cb44dc876b077522ae2d089d917ca12ac2f088c7120222ac6024c778d5a307a5b5c08f011a18dc5b54c758c961d6a639cba50bc931c60c187cd0bca2026404875a98df1cec636c9dd18d71ccc4d748cb919a232a610c01102423082634c57d186d319e3ed8c6098cb060c6148c638bca315645388c2985730ac4f08c610e76318a615cc55185601bc035857d0b0e1752631cc55185601bc03585d90ae6176a630c72f13b9315662a8c4298bf1c0c62ec90f18b724444764c598df61a0a62ac74518aa315e39789e098ab30ac037806b0afa161c2eb4c538d7e187a628c7c9095614442f040d38116022416282d305d626cc4d380d30a3e03f2627c08f011a1cac3b98726989b193c37d4c4b935631260dc8620988f1424622c4ab0bc130ae6158c3718871cfc4ee4c418f720d7c5ce8bca987f245461ec90110d930ee48a8c399202235261bc731138130d6360868313a930ce4578c31919a21c2615c9c1186230aa404c80911fd30c64e0806f00d61cec2ec85db0aee30be39a89e0985b1cec4ee4c2b8e622772614c0c109c5309e1458704984b1b043c54bcd8f762f3260cc57d0aad195631b865518322742611c5770ef930862278560983f1f4c3bd4c1d8fa61de260dc73f1389222e48d839d101f203c4454c05980a138a60cc3ed182f1b3430f4c158b521e2a602c0c11809304e255870298231f3c255870a981f1b343104c0d8182302e1a982b698131fa43c04c078e7a2742434c0e5106721a44888832980b1d044d94c0382fa0294070480192162002600c181104b20940344237847a08dc1d04bff81820ae25fecbbd08152c564888b1497a71b345e94bfb830617a25fcc74513892fde193839c902f167c2ad47ff902e013a3fec7ff0ff92fd61f684e097e7082c10785490a8a041c0868433085e2c6244ec90911392dde3f58bf116d21acc5bb4bf18efa1dec2c88bae976312dc5d84b6986922da25f7c46d08d218425f5cbeb17db162c35b877897d72dec3bc877b0b1a2da25f4cb3b08992f9e23783e097c72f7c35b86b917c52f964ec87b713c91ad65ef86b50d662f8e592805f17c30d243be4bdf8ef21dec1a38b2497bb2af428e8aac964b160c5924bdb892a12243954b9f828a11cc5cf4bd984a6017a44bc8f5112d2f5e1ee84dc97ab094402f4bd386be1e32408c81111a2188a5e8c6110ee6134a5e7c68d0e0d2f362d48bcb86be1e3a5e4c5a917522f1e5a884e0970f240445548a79222229a497c92f170e25525e2c63917870fb430f4b798afa1dfa403c069100e20b2497c92f16f12f06199830c977f12ac2f44bbd91a224444484bbb8daa1e2a5dcc3410ef92ede357805e90b3203c42c4855920221525dac3dd0c212ece359872c97631abc3964baf8d662e7a497c0c10e8224ba5d6c3ed0c452eae1c1831c975316a43c74ba78f162e965b088c2974709dc03e48099012231a5d0c88310cb24344324b9f8d6a017a5cec915101221b415a4837919a20da5cdc6cd0c4d2e661ec84d2972f21a44888880972b202447f483b921220ea5c9c8ff120222125c8c3dd09a52e3e3c784850f192e361af82b4907b242c41e4b8b8d921e2a5c4c811121e1e3a5c3c73312552e1615083ba97072cd4310485787be017a405c80b10ad2e061a0831c96ff16ec2ad4b7d8efa1dec2c7859116f71ae402f4b798e7e25025bbc58f0ef12dd65b0886296e71ecc2d1878e96e3112c2b04b6f8ae6156a5b6c2f70542080a5b5c6ad0e592da61a3805e96cf0f742c384d296cb1ec4361875b0f1a2d8e47d8b619222243a5a2cb4511f52d7e47f890111e12d761f5861e96b7225c47a8902909f23e44274b598fae1de25abc3dd08512036406889896ab1a8c3bd4b538f2a2d46455890112292d3e366878c969b161c5a5c6ad16931fa43bc4b478b620fd42704b459222234259dc46516752d0e30b861308e21ac402f4b418f521e3246ec91111b92cfe233824900bd214e0f188d11222214a59ec5571677119c3bc4b39818e03145994b3790de2cd647a88d6966706f40df8b0b96160002598c1210ab52cbe06082b6965b06e415a4b2b8f2e1dea594c6bd0d052c9e30c86110cc606c2592c58100bd2c8e1c2832296430d145894b1f8d0a1a2c12a846700bd20964128819809e200e4018818963b1afc31047fd8ffa000258dc44b0d112c66000804f0ffa242440b4b17922221a258ac8d10c3d2c4e35586a900bd2c462248b0f8ba2155a586c3690f190fde1fb844507952c2e034880112162092584c82500d12c1e48888fa95ff0f1c3414af995f22a045218af7160d2be657c8a5315b20b4c3ad86370c7e1cc43088a9507ba2bfa57ccb0705a62be2583c75b0c6e18e432287310c222a8c1ee8a90960b28d431c8a3896070b7c5214b0185d2282257fcaa30c722a9a57ac4f315ea134c1ee8afd95fa2ac42888a8a95fb13fc2818a8e95f72bdc5218af985be289257bc2cd05a628a257acaf515ee2a7427f8aa095ef142c27c8ab095eb2aa455c84f515a1) (ReplayFast.packedGroup 6 0x21b612182a68ee3060c16e839c8d43270449f877106e60dd41bc8aad10da1e9c48782a119d22aac1a0877d0ef61a845d782f70b1a2aa43d98aa099d30a843d3897f138224fc3d487ad15522a8417b873d0cd233a43b6490f90da1e9c3b88379155a270449f8aa70f561edc555890f1541316e3f586a090db21b462d4ceb8892155a436c9c1127e0bdc43682a10fe21a846754ce98a6614c40228203040a067c0ec46a186821a841de486d938224fc4368aa10fe633a4555890f868233d43be86b9196921b66758aa719da1dc41b98a4706f22ab41a8873d15461b0c39f8a9d0b521e4c487891111862454480886d05ee0d043be8a2d0ac631145448cf31a213456392848f0e59344e22486eb0d0534464f98cdb85962cba3b8ccdb15121dc4551873d18b51dc63b88637138224fc31d863f154e2aa415082f70fe20ed419f833d00be2edc5f7872c91c723d44714d0f8232156a686c04101fd219e48088669a1706bc30948df921a237a684c139076d341e2d48cf69a0b1a9434184630c21340e0b5831c973f12dc30146a18ef62e7c3be469f8d3e1a8402f4d018d1a1c1267fcb130ef533f610d831a9047208c0344cfb893e17a2678c4430d0523ce2d7878e8ee31dc462d481f809e230440f47dd8b6613823b8c9c1127e0bdc3b88cf119d51dc639f8a9d19b62a243d387dd0fe21f9c3f98aad154e2aac55084fd095616a467d8c15122e243c47a891111e6230c38187710bc133ee3ee8aad0fe22a9c67cc6c30e7a2a8a67bc0c105960ae461984e699e30d043bd877d076a0edc1278473028a017a66dccdb05ee316a400c8010001200e146804f1006217a66fc25f04ba0ad266dccf10cca28b467b8c5b13821db42988cdb0682337a66dccdb076d33de6788cf318b533d61a0877a99e719b429a876c99e333b462d4cef808203d2676c7e719d72aac674c7371459339e62e870499cb010429a80fc99c703044f94ce196a230a266fc737155533760de862099b7334418e4cd98d9a1e2a66bc2230635335639f8a9c99a3057c09c819298b7334455448d18e06316c4684cd3888e0f2a668c7331459333e1ed8610963f0c8c18d813d163d3336034882310252ede3588bb699970da41864cc9961a1e34663c359148533162be877d18fb156c2ab8255027a2cec02f438d818231f4660438b871a01dc1c54cc398be2c32660c0c10a0a139265fcc310f1932f648a878c9977100424584990e4d32e613a8226996f16442c7805e996b162c2c6805e9967016c02e834a9963009430b4caf88da12ea656c2cf06a60ad2655c1ab0c25325e0dc8c970c3d2e8e0198ba29953008401284d8994f09341a54ca58e76328e3a28ab8904724244114ca1878e113a64fc021028e2eba64ec021004a136a64dcc8d09c1325e59b82b4990f0144491857d190d1c2e145870a92c7274431b863b12c626f22ccc52b0b31229648088a498d327146348c42906b240441a4c31992e245a44ccc3111312256480889499331b346244873911a21ca64bcb350c3d2d6e5ad840a992b1af43424c9385ea0eca634cc5718d20142648c3ed191f138430f8c8d966a22b24b1c08f0112258c037842708520f3c203488780a6221a622c4fd188930d635e8c34991330ec3c54c67972a1d6a625c5170eb52d5e63389e480a30144491c9e111ab1cdc4d745998cc21662028c05118d91666047808916ad10de48b870900a723d44794051886e014c4ea882d13b216644e48c2b011e022c044805100aa1cec39e87410e7e27944e889b3138a1b042d989230c0a27342ca8be5184a2454480889511aa32246258429137a322e31d8bc2989718dc3318c4a99130f341ee88d71379248e39d89e513921cfc4e285b30e7a274421b805313aa20b44ec805100aa1e9c3b9875d0fca309430889cd0b2a24541e683dd120226f444a88d78c761bde27e83ed0956102a029c053124601bc02a86a30d06113400983c7164d10de036806f086e1bdc4ee873b113f1cf437d46f7886e01b4037889f0d461be43a186f6913f10dc4ec86bd1392227c4e888d713ca30dc3d885630b0e27342d1878b121e24444618c51137a2fe63288bb491af235c44fc4370b3230ac047808b00da014403780550c361bec44f85950faa181244fc06f086e01b430d86fb0dee27644e485630b0e273444f8bf9137a1d144e285a107da314462a84e097f3014c49183dd0c22186433281b100de015400981a1089a1a2244fc4ff17f110de35e8599139230ac047808b00a201542b186ad191219c436d86d913ca274441689dd113e27342ca84370a2226f447fc65d1769227e3f48604905b1ab4047808d0fc6196c39644378b46257c046808900fe1ecc3c589151226243c480890d1222235447f88b5118617842f28c8b0eb60b14310861f0a8a15240d9847b0782114c0a88437113e21fc4168069036e26ac32f8202991718dc31f861107ba26f2644c6ad011e0234644864d0e5a1f8c6364c898d5a023c046806d00de1bf43e9872d0cb631b232ac3590f19166632a89dd0b32149c643c9c10e7226ba642c73b13c9320e36183ed19032f1c3c54c7f81820b44614835f18fb30cc15b46558caa166263dc6530c212dae5b5863913b131e615b8b390569209e4138068989f19343084c0585ca26ba583c0b901e91956397873113c2161c4e045999392)) (q (ReplayFast.packedGroup 6 0x28dc3608a389b431df43bd86b91649367e39f8a2e9b3b1d2451a46878d0e28da6cdc5a909c536663668acc9b2f2b3c3608acc9b2b06e46c9cb9d0f1936460d182249b1f1cfc55e4d8d950e0d4c52c4d8b94aa16a43a68ab89b1304042ad4d878d8629f24a9c73f156d254635186ad12a21b044a94d858e7e250a6c1c74112dd360610c86849aff0c9c0bd839c9afb003400480329af719ec22b867e9aeb1a9c30c4d318c9a184a694c34916d22cec238855f1aea136a45fc04f117e15c263ec77d18fa1de2662cd290b02160c6984c9d8afa1df43bc8255193a331435186b700be04f40a3855f09b635e6249890e9aef35c41864d758132264a6b9c6c1161935c6417891a9adf1b0c5864d6d8956144c2f04d6b89561b043814d69939e26344124d67836e06d45854d658a3e134a252c5670949358e3a68a54894b12942f04d618c2e184412981b09abf2fbc25d4d5d85160e6a6adc28b12892fa63518be9196e1de26accae109562a4a5f4c6b90ef6094412386190d0a1a241eb849517d1355e3a58a349aab232c2f04d5390ee22dc5f9830a9aa3354455084f7151d354627a84fd1511353e5a8878a9a9b2ea43b88d4b901e246a5ecc6170c2225c435b8bd89a930a2c16d839a9a8f193c3308a909a8b0be43b64d4386d20ada6a0c9130f1534fe32d86129a7b02c426e4d3b8e96295269cc3d707950db6141870886d70db41b588249a6f1cf45274b19821a2c6269ac4ab082134ce69485910b1e34c65898b690ef527264e4800d0012002c43c4d2f85162482696c83911ba2fcc33d483d907a043a695c741144934a63bc877d06922c4a693c741148d34963a08a4c9a4706144028844970706e45c14d2194621684517483d907a2c2268fcd1f05d20b7c5034d1f941a0b8c51442d79a3e0b5c1718a249a3f281c1668a089a3b347468f8abf0b662ac268fc5a30b522aba68ecad5157a16845644d1b95a215a45624d19891a125c2134b1f84462c7a68bc4a909462092688c72f118133d606084e699e733cc50482ed13d533ce16c82d713cd33b656a8569159133a65db805f07be1862663c27504f20692658c69f0d052fae03d84930d1625341124b8182de03525b2c1830bcd262e4cf898a93470d641b48a42933f1e3c4c18cc69337260c5298c2514a1265e35f8678932705ac091498f80de01ac2ec498b94b62f2c5204987804632c24c1c3690f1d25fe24d86fb12f701dc2ec496d8e221c5c341496992d225b4288851713f125b6547851513e125a65688a010a262a5a044c96d12d1011e044804692ef25dc50482d113cd25de17382cf13d525ce05884d692db25b4558850713f125c626c814909a525b627f851513e925a65688ab90a0228024b3ca33145e13fc51d49618c3224a60d0892885e727a41798a2492b30d4c167839a929b1a0c124868a928b060c17383a0925309140d8492186a60b3c0dc82b5123b2e5c1cd49118fda2faa486c63916c9242e3d68c14802b254c00a49099286242a480c93f121123e649b890091eb24c447c48eb92b223d2466c94911d523064ab88cc9173257446048b592a222e2459c93b116922be49688b29143249c457488f929a2282446c929111d21fe49a888c90f3251443f487586e62e02046c92110f100be00f802e802f005c43a407d84d20232023c01f008d010e00f8042808b007c022403d810200f201dc081007500fe040803e807b009c01e403b804e00ea01fc027007d0036006807c8017002c03e4009801201f200ac9970029242e4c18014921325fc00a490192ee005247cc971002923d64cf801491d7262c00a48cd93360052460c9a3002922e64c98014916b25ec00a48b392da0052457c967002922864c78014911f25a400a488d92e6005243fc987002921e64b0801480e701cc00a407180e2005201ac035002900ce0198014805f00bc00a4875923a005203ac075002900c60188014809f21fc0274069918201a240ec8eb103920164758804800323e4000484991f2212240ac8f91029216e485885a909724244254831921220c204ac9010129210648688b4907f243443a4839922222ca09bc88d026d20be44688789057223441c4487919a121a414c8cd1171208646688ae878723d41e144879142121a1e1c88f07850576420815c826f20fc09b4095905e0252034c82b00d120764148068809f2084027481b9036013a402c81d009d00064028000967300a459c4b3380562cca65dc03519751ad63f586b495eb1d4457a4c0385ba300a672c7b517a52f1635f8bc499a30bec679429185f63392147c085051d0a360428290830b020c0c241a9810a0a3200ec01d0351032601480c8838700ac0e141c18056070201ec019007900ee00c803a895b021c256403f803200fa436c7e719e90236046886c995f023c6574be7804a2f9a260c08f0981101e01a8406880300d42004405806a1012201c0350805011e01780468987023c26144bb811e12ea25fc08f097d12f604784bc8167008405940b5804202d205bc021016d0a9604682a48547023415142a9811a0aa2155c08d055506460458190832f022c0cb4043805e010a022c02f0089064e045819281ab00c406a41d78066075a06bc03101ad0f8601283e0854f02341534195811606520eac03303a9076601981d88363008c0d84ca181163342487c4631941) (ReplayFast.packedGroup 6 0x960028943126a2524743895d004624dc4988c3d122a2f32010c025124e1ccc4a88956803f0a2c003c4ab0e11000e4988935004a249c0118937058e015c010801f056e02e407b8175032a058c0af8002800b00944938ca9127d000e011893712620b1c003800500060e745fb832512753a5e28f84d89d2308841914e019c0200ea654c51f19512126424801c964708845914e8d844e0c821aec2c706ba031c15b4e8597260e726d8c5b907d2138249ac935127d2fde163835317ed3616360878c92770c7443f4935804a249c2948ca890f703ec07f816101ad009600380050006009474244dd8b4e36c2012c003000a001c7488007000a000c74c8023126e00944a48931000e001400185010e72240474e88790b4231fc39d895c804b1374003800500063a42011c007000a000c7508957115e3a5c47584dd126a000c00280071d2e23ac7508957115e3a344ae8931004a008401184d9127d008e4a48d8509e60d043f3877d0ac600140018007115e21ec4938535004624ea43dc5a9000e001400182cb01821ce44808e9d10f2138c45488b110e60adc420887a9067038c41982b89d4f06e4752c3ed19ed3a8e3f886670ed93a86399892c9d3f1b444114e9d804a008473b4e9b8b461e3c43dc54906a2040418e4805900a21ea49ac935000e00140018e659d12230249ac003000a001c74b88eb1d1a257449888af1d36252473282cb126a242439c89010a3a32a2732c003000a001c45789271d3a2546297893f8e7224fa011c02500461dec30b85a912a124d649a83690b52399274ec021003e000c17c873f01fe03ec0c380d69d3700140018007115e137639c84dc9d331cfc48444dd800e001400189010a4e137274bc007000a000c74ac737115d3a4e43982b89ccb14047324e918e6e23aa747c0c709c53a36743892c9d17174c2ab4e898e6622ba743c0070006001439d8e858e662302741c341063535fe1ab8d7e9d0316846224e7f873e04cc1cd4e7d8fae1dea640c5b9190139ee2d08e629cf308843424e778afa136a73ac17102d60c7a739c28b12b139c61f68c529cdf13ec63f4e6d81fe03ec0b081949cd72fd462a8c469cd31a7434149518c6e001c002800312a2193c648888e9ccf124c2af4e6581820adc4388821185137fe6ff839c9cc71f3c6224e618a32135a72fc6a70d4a017a72ec4e517b332343114bbd977a10425bec3f307ea2c2a44cc73d0e821cfc55e8761058a2f647288899140a0bec17c8a8716fa396639c8aac97ab1dec3bc861302962f525becadf14b2288c0dc89e512ba396454d83ed0c86188c46d887316fa0ad244cce5117b21cf456f874114b21cfc55e8761058a27944ae8899150e1ce472c8aad15360fb41c68b7d86a629c45be8e5b86860d1465b805f08e21de244ccbd911322a6c72cc73907ba2ab272bc1190abd226639f8abd0e7a2b7c1f68bd9079a1d0452c82c505f20bdc5028a23018214140dc864300720ae444c840e9cab12e42134e53878a101a5ecce510eca1d9c4f2895d0e722f645564e518e6e2bca1a7c31d0646091c1a74e4f863a091c1914e4d8516191c3844e4b856e390c1ae88229c9305940c84e4787060c6a466c9cd001600244664e458e7e276a721c2b704c60ae21f2c3e509c9215e26b84d90296215a720c6651c7f01042124e3d8c16183423a4e3b87b237da71cc00b001a00c271bc5170a0a2ae271ac3df189d38ce04b80b29c630a7c3944c818d920fa46404e2f81ca38b641588b09c5709541a54e298ae6135a713c58d0ef938963008607091a12f2711cc391785261e3f98531185619844c389110b1a2f82710c087010a1c2270fc08b011e31a43014e1d8d961e325bdc6b716f538660a08606985730ac70c44dd8042009449f858709b930ae045808f1856181a70dc58709ad3866045808f0c09385e2c3877c96cf14945b34e1596aa0d244884e1385c60b6c5414e118a4a15cc5c84e0f8e9228ba706c2e703060e7a705c369121937266e48a2e9c1306d43104e078ab638166ea84da9b830d646e04e0387da102a700c815103537fe40788ce895312a422e87029bfb0f942704dfb87ba37da6fcc09f09b537de28d84d29beb147c26b4df38afa135a6f8c57d172137be231855e9863184c30c866107c12eee36a83eb18622eea68bc0871a2d20e641c88c29bdb0d646a4c3271a9137ae1ac878e891710a4308842508da122c25f4de98a562e42422c8450aad379e34d86109bcb186449486889bc7193435686129baf15ac6eb4de186b2377e19387709bbb13f46edc4ab188a04d42f44dd98d462b8a253c4a70d221c0a6ebc1070a9121160b5855e903b061440e884488b317a422c85e49bab04ec04c80b29ba704ec26d4dd1907e220a69ac02d004e34d44bc4dcf8d461dfa6e6c6a30c31372e18582070d090db6365836c9b931d345124dc78a5a2e426e2c6370c962ed45154dc388c212ea6e0c183073926be4d78009001a002c4574dbf8e7e34726dec3dd09b136ee005888c9b4f002c4604d8b8b52369c6c54db98e7e270a6dbc29f077536d63668ada9b67210c58481851b6312842f44daf8e8226c200dc01b003224bc0714d378e8234da30ac3dd0c2936b604984e29b570f5c2694da98e7e26025e3c5b9178e2eea6d3c7410e7e2922694c57d0ef21df46948c7c9b4b28e43618a349b47))) (q (q (ReplayFast.packedGroup 6 0x23564ec88d513c227140698051139a12ac621807f079a27743fd891f18d21de25e2c06d00de01fc4e280d300aa10241f08aff186e1bea5adc5a30aca2e9c2f049c5985a034c3a189d113b2191402889cd0a22310c4dc87cf095601fc1e68745138a1d1c1f68b5b15f126ae0bd8c00923f191448f40d393b23bc44ea8c5f13ba034c3a2807f0c8a01444e6851109560f344e2874313a2247e5e283ed17f9034e4ec8c5f13ba191477889d50d1a01444e684ab188626e44f2891f0d82271406989aa98bf1cec77889d50d1a01444e68db313b1310e02889cd18da31bc62f868d18863bc44ec89d51b6712ac39f89c5123e1cf431d89d0990b196c3f8872c98bf31b464388d517ca278261bc73d18d92f963f38778974b2e9449f4b5f8b4615a42f049ab80a22734288868d1886276425587c90e06257e5af875a8507243c2ab407f98da306c14189d10e7a01fa48fc9d900a227344f28be5123d01fe02889cd00fe184462189d909563bc44ea868d050627444ee87c90c8a1d0c4f2891f8d82317c779445d92520c6a141c07f00a22734308868d18863bc44ec89d5095618ec35f8e71187223c438187c9185a2f9203fc637186e271463589dd0cb6198c32789d91356274464283ed00a2273425584fd12be01fc48f87b70b521b0c58a88c311da22446ed85e90e121c0c208840b05060a2c143845d0072077440c86251b662cd40aa89170f253bce2d48c249de31a8c4914eeb801e02ca621c6ad124530de6358c4281a7034c61b46c98b5a1b247634d6b8c9235aa774c0b916ad396e1eb84da847b0d7c7574239847a08e40f14e1f9d26236a402c7f11a890cee402833a999b333401d4d9b84461a12630c52d09ad315e3eb877c985f048c2ad4c07802202ca602c23b04820e825b5c45f08b617aa5abc4f51b35263e46d88731719258e3b184d28fef155c39f898e8a431eec2d18bca890b0f24201408b8d3a1de2028c4851382022c4de852500a22e42047ce231229022e5b5852113c22d5c0458051011e12144e08c0713ba149c2ff859f16d61fbc4ec87f7180a30bc4e2878b122a1cf44e889631c4530be6038c428fef1fdc5b587ef185d30ae2d98bf48fef30ac1ca87f713ca2dac3ed8c2f93ba301e2908c568fef27645b585210f061b0c60387f6985714844f08b6b13721fcc6304b6b890a27042908b6b13c1301624289c10a4227843d38b6b9856149c6304051890a27042b98050934f0a1472d44858a4230ba23ec47d090a1c0a290c5210fca31b22e2c44b0aad1486615852113ba171460289a70a5230da2e2c52113ba17144f28ef1011e022c77586030b3e30ac27986ad0d4627644ea87b1184a24545ca8ee88b8b1d0c77885c51dd614844ee808f0116180c2cf8c2b13a22dac35686a313b2275435f8edb137a149461b45218e7630ac2908533134e14c4778808f01163bac301859f13ca26f44e2882d0d4627644ea86c11c3e301a778ceeb0ef13bbe1af8b2e9ddb1ccc4d74eeb8aee0142774c7310eb62704322852513793b9e11d839a9dcb1f543be4ee38afa0142770ce4d0516177c1d04edf82420c8276ec4db0132156a76dc50319213b6659a891712153b5e31d8c129d7f04842af4e1f8c763afa2e2c9c50b8a387a76ac737135d025e07f80fd012e035a769c8a717e93b466ea855a9d9f109c72984289d9b1a941ea868309320f2a765c2a10e493b261a48b129d8f1ec43c54dd1948229c464c8a6892b30d4c4ac8dd106153b1611186889c3b088418d827b0d09097e12f8e1c9d870c74191814b048e017a414c82912313b0613d839300f21be275fc50519213af6239814b00bd3aee75b858d196a2ebc75cc3430ef520f62a6854502b204c441e4eb78efa1de41a28bae936726cc0058009001a23d275ac7eb05421cb2759c82f11c93ac62b98e609ccf399c2ad48a1934e002c006800911413abe16382b49d5b051c0594eab945628e4517863b07da323c754c6bf146d3a865038a35144a28e45148a271466248614587cf12413a765968ab29d3310645f34e5b85122092001c0031cb538e60018e3896f7000c5bd4e5f8006397a67fc00319fd34ce0018d3297ab000c5ea48578006215a63ec00318f936860018da0998b000c6624bdf80062f7a6bec0031af934a60018d2899d3000c6744be980062fa258fc003163d01ce00180729963000c6584071800601c2018c003006101d600180748067000c0194035800600d262dc00318b532de0018cb6976f000c5db4cb5800632d234fc0030d3d2fc60018bf0975f000c5d74b7780062dda5f1c00317c52446001891096d3000c5b446b580061ad2592c00316492cfe0018b3e9687000c5a14b2780062c9a02fc00300bd2c4e0018b129643000c5904e878b661e2a73cc52d01653856231844c995304f4091495d8b0e2d22266c1490b2a1344266842092af09141124951828a064a4a4c7311201250e2558cc2926f000c49b493f8b52178249dc7d50ef124de3f68e14926b0bbc16140e181820382498c6690ed924b63768e78924f16cc612426387da168427040578b66138a012c5b30f1d008e2d084e28043155c24d868280073a844ab874100050016131825d0735000e4968023126e24c449a89491d0e25743dd835f00420094002891b101e000a002c931000a250c01189371d0e257449a8bcd1291) (ReplayFast.packedGroup 6 0x69418c855a9ef7004c1f084630aad18be3988a2c880b183400983e108c611a42ae849d0632101431781a49e0f3c1c5758aef0f922b4a7bcc72f1b4d3dde08c814706413dd659982b49ee7046439f855b0b9e13b40048da71ee61dfc3978bea9ee700240a389af09ae3dc639c89009c4f017c2218cb084ef09dc1c8409b82ce026c06b43678e6e28fa1b2c36506ce2c22488c7ed1c4e24427b7c1b70d9e18827abc00b1ead3db6234846f0c0d3dae150865704053da6733890f0abd3d9e733855f121e136a121c7290e4609a4121865f054538062d084ff09c135762928f6490fb06040c18e0086e301a443e837098db31b41cf495f8f9614444af8c109633041c58c42e98f960ba46ae4f658ca23bca7b1c16b0646340c12382269ec32d647afc77d06922dea7aec4d912e202ca7adc5f30bda134a3dec7bd15d93d6613687289eaf002400688b89eab2a1c3e58aec9ea7112c77e4f51801a0024005890886570cac68b4f4f902600fa7a2c5150c8e3d147064f4d88e6017a100c2030402092c1534f4b80be0f7c2694f4984960a927a3c5291e0a135a7a2cb930eb538e62e08e3884671b7c14b8726803b066c130823300393d0e5d385e69e830bdc1da83b70536051402f4e9f8da63a7a79fc6571d693cf636689dc8e2f1c7c38b8256908f156c2ab81190886017a00ec1c3108e007279dc5a30a0231fa79cc34319f93b962c38ee49e6f3cdc4f782d313d53cde17582d9148539263038e490bf938363e78e0c9e6b06ac30b4c898d9a32246074f338fce34ca706c28b1c19087e10f800a9e63161c49d41c783a6071c3374f2f96f61dfa796c33f067a017a795c3451e530d0c02f4f278efa1de41a28b7a9e4b10bc4124f238fa63adc5f88f21868632da75bc7d31d6d3aee3f48eba9e3f0fb42d98a8c9dcf09047734f1d922620fc6654125824a017c0b483431d93085c18d405180a23b2275ec0511d793b0e0288ec29d77014475d4eb780a23ada49bc051126d000e028800296f701445bd4e5f80a2397a67fc05119fd34ce0288d3297ab01445ea485780a2215a63ec05118f936860288da0993b014464e4bdf80a22f7a694c0511a5133a60288ce897d301445f44b1f80a22c7a658c0511961002e028800a80130144004400d80a2003262dc05118b532de0288cb6976f01445db4cb580a232d234fc0510d3d327e0288c9e97e301445f84baf80a22eba5bbc05116ed2f8e0288be2922301444884b6980a22da235ac0510d692c960288b24967f014459f4b4380a22d0a021c05100850116028804480bf014402f4b1380a22c4a590c05116413c6e028857f0af6017a78cc2eb0a0e1d6a081c81b0206209a6d3c051001a369a78bc5a119493c560288cb70d753c4e576835f15013c4652681b915953c3e1af82b6997f1b0c31d8cbe9e1b1804302846b09793c2e0288b130d0936ee028800d1b753c26175875a9e0f3c1c3de87bf159d3c1e56887c315d1340e0b88d029e0b01442c2858900bd3c0e27e8bf49e0330ec3104eff8f720d7c3c94efd8d121a0c13a822498f30d4c1698c789df709cc1124ef994b61ed45364cc580a21f9c6624ef780a21ab46678bd49dc70bdc39e8a350e7e28bc7718a2b0cda1db43f38a3d1de63bd639a8a2c9de701441ee8b910c22185c4b8847304a6017a771c73b147e24c451c83ed0d8618ec30f82f70e7628fc4988a390d862cd448b8ee31de3198c3b64eef91b2208427e85a917e93b8e3f987e71466242c51e4edb8b52320a766c1b90c86188a498c2f70fe224c2754c3ed0a0a26e4738cc8d09cd124624883c9089939360098447044d38e6028844300be15e4089855a986b059c61a4e358c021c642ff4de182e2376e0b4855a9b87086c3424dc18d9a28da6d9c66b1745364616c8a24908f212c4234d7d9456140c5174d6982da02726b3c2fb1a19321e2448dc298e3032c0384c6f86b228a2256c453095931b60bd8d1698d711942274c6989ea16842f04c5f858e302a504c2c705b62822621ca29144e0cb47504c3782da0e2261ac09b024530b602880091c71306e51c8ea9146930062448461097d2ff60ba8290832f06540cb8141008203ea5f5c0510016003400488ea978b01041024ba38082080a5bec27900df01440374b5b85a23bba4e8c51513a11bd63db8ef28de7014409d805e8b2f1bcc03d86f48b27164c02d859693cb00b45be49e18056359a4eec63f1db510e621c8ecc93b31eec6e0481d810620724eac94b1ad127461758c7089bb13f426e49cd8d5e38d24e2c7cb1c9927063dd8de0937b126c5f549b98c7639c24abc5191c35226639d889884e309c46c8448589221212491c1a112ad247e028800b00120034447482d80a2002c004800d11f116660288ba280df002c6be406d802606c2035c1b10c310146037806d00d626bc02889bd18d627742cc873913811fde1ee84da81a70da415a407f8c6e1842028c051124501561af81b91d5d0146028882d18d9014602a89c501a6310c02889231dc61de43fd873d13b227144f289d10d8618ec03f80511886034c49180551dc61de43fd89cd09560f343fb8c1b11ab0fb42058b1511211fde02889cd09fa306a02ac07f00aa10241f083c700a227344e08509138a27940698c43137227643e784ab00da01ac0378c3516b627245e289d5186e274446a8c870fed)) (q (ReplayFast.packedGroup 6 0x104c33283db0cc219746ed8ceb120200c444688c1002a13c4484888f09f2373c3bc8fb7064a1e9c47c8fb117260ba2675cceb0011223e480873511d51e767f6888f07c10e3e3ce838e911f017477e41f183e2223c3bf831506860d146f7805e911f074c0f883510c6e3ffc1eb8f69050604843d08d110cb6193c3318741111d344668888ea911f23d447588b9116a0054446888f0f56402e7eb900998762d3a803c00d00123f8e4a488c09fa300242498ebe85072cc47f4855683e30a0c0f88fd10ef107c60f88faf1ffe3e243a0839300f6243c2ab873f1fc61762802c73f0a4e3eea275c4eb15dd400e5728a5715ba3264510500195e61cd45564fff9ffa2aac39c8a3c9ffb1cdc77a4ffb8e5e2bc26e8ca671ba2282a7facff515591ea63d48af315de1ec45754da39b4628fa7f6c463078e0f827e2ca670d8629aa7d7c73b1f113a765248e9d14250e2e5678acb159a29347eb8a16850707c41a88fed07160e3c03d890f0506167c7e287790efe157c3d3832502020b043a6875d0bb217cc6f98faf0f1e244c41f8ff90e620c3452f4ff9861a29b27e2cfed07161d047c44405880a3f143e28a869fef1cdc5174ff5953613dc55e4ff395ce2a6c5768abd15be0fb435f8c8e850707c47f68283071d24965788ae3152e2ae456d8b4f07da30ec60b401b803624927f6c7a11fd93aa65528a9d148e2a2455189f31d522a9a7f8ca7714e629f44dc8a8083e301e448781f09fdf0c9c1864fed8e8e156c2ab8169121e01ec1c44feb8d9a1e527f4c90f078e01d27f1c5271fc537066e08a349fcf2b9452b8a3d15762b7450186cd19b630fc3ca4fe594b20b3451f4fe389ae3f861608f68850701ec1414fdf95ca1b3456e4f7f9efe2a043e38ace9fbb105c23484ba9fb7002400a4fd98a122ac27ebc1b916392c0e5818a55058e2a0a581caf716053f563d98ace9fa72bb456a87c915e13f461d2877e9f9f04f461a47a98f522bc43d58ae8858302641604fcd95d62a143e78ad28c5718ac5798aeb0f6e2b4a7e5caf315d61ee454241d383a6378400582730b3218340d24ea795322b9456e8abb15d6280c7548a568f7b2b6450e8a9514a627fc7538ab68f531ea43de4ea981823aa27c4cf891f931cbc275c7371475100627584009f8f08740d24fc58f5610127e1c2d70eb53f063c7878d1f3a1b0c7cf4fbf8e663ef639c8aa89f731ce452f438384f609cc34241f182e205a42ac41d38706074c0f8841900f2003c73384d7058304ec09141f180f20e0c03d81f107260e3c0e9800f0c1a0f7c7db874b1f72173424985bd09361a0c7dd8e670582048c02c82289f77196c7da4fb999d601e403d83930e96003c73381230e821d3402c822905813ed67cb8f938e6e3e4651a8a2f146628fc51c8a2b1dde07ca57ecafd152e2ae427e8ad0962328cc3d68a3e8f872bcc5728c8915b907c60e9838300f601e40078b111cce048c02c813b027a04e411481f10832135a0f8c60d0f861d0c39d81f10cdd07ce51a8a2f146e26e451541f1834a1d1c3cd81f303e20ef41c447c38cbe19340ebc1a50e8e075a0e9c38300f601e4009860d03a610ec224849318620f8432886650f863ee41c74f119432299c53e8d49146930be07d80fd028202da5f2c73914711f0e3a381d7001e06941148059185d0afe7888a1683a718341c1807b00f2004c0078b0f07260e3c0e987c318620bc402d805d024615742cf85cd0b7a126c3418229034a06cc15f8be500b6198433180470cb6003c31b8f970c563e4405b8fb501f613cc7c94fb59efa3e4e7c98735154a32245514f939f262af23e1c38300f201ec5878393071e18343e1855709361a0c7da83db1f733e3c7dbcb690efd3ed600983e1038e3ed20e9c60d00f6004c689865103a60f847dac1a500ba08a23e1c0790706004c007865d07c2016c091855e870701ec1c18e670632183432f864d0f853ece1d483a70e5136d66da8ae29f63347c3ad4faf95e23eb63988aac9f572bc43978af29f532b8c6448ada85830694160874e9f4f2bc47d2c733147d0e0e03d83831cce0c6439e8fa38c1a3e2e3318f8a9f2f2a647cb8aea9f432bcc55d85a915a53e7e56585a915653e765768ab70b522b3a7cdc3ed15693e6656f8a7d15962acc50c8ad713f61bd46a58e0c9f2f2bcc55d8ae515a62b7477789b89f2b1b346474f9395aa2a6c5568adf0ade39aa7c8caed15b232245704f8d95b20fb454a4f8b8e82075c0d2462b8c562bb43d68ace8c571eac31547c3834a0b040eb462b8f862b52202caed0f5e2a021c1c38300f218342028e6707ba0f7c18c83150232069402f862d038e09dc12b829b0cdd10163068383080a17342498f8b0c56157a7c5c55f0c5a0c640d244058c1a0e0c7c584050ca23e327c7cf8f15de1cc45554f8f8e5e1cd45544f8d8ab618ae3a7831905820692202cf8b0c1a0e0c00983e1080a118c762855d0b2e0c6431581a49f17183403d80130e9a155c2ad874908760c641f081a50cca075a7c4caef0e6628f27c3cab90b522b427c2cae91f071ccc51c4f818efe1de41a087fa87071cec1c14f7f8f8a1f0c53d4f7d9efa3dfc4f9850115413dfe27a84fb13f13df65588a9d0a1a27d27bdcf2b0efd0e0e30683831cce0f741ef8319062a04643a1866f034a017c0f88256870718342e8838300f61d0c7bd866503ae) (q (ReplayFast.packedGroup 6 0x156a70cc4490b7a155a57cc68516fa3d1437d48939f123a843bc877f183a24ec3d390650e8e419c3a2874302020c941e686371c322bf44498af920d7240c59a90698e6607ca7cdcad7152635647cd840a9c330f743328e18a0cf156c2af85d1121d41967c487790f323e243bf87790ab6155c09e846300be091c3cb8f0a91272bf45368a9715a22b6c55c8ae91506295425583ed06a6102c449883f1ff1418e5658bc3151d4186022830103f5417e5598c2913f541763998a3284771c2411d8702a0b7044c02f4e8b8ba601e4745855b08c6243c36d8d80a0b30ce452d50578db61e92701ca45149a29242558e029a1304f46845055966a3b32829c2ff01e93a765308a4914ee0d4c74e5051948a2fd45274e03948a380c52747bf8f7e2faa827caa3153a2a847818a88a073243c81c85d10f4941268248a46a09b06fc825c0c513c941261a98a74a06740ac2f987788adf15bc565455d8246087c24d855ca063411c22190330d0a085481850478d0609d43445045859a0b944f55043a0861b0c529898314d5410e5338983149d07160e281a4a08301dc37d8d80a07f01dc37d503d823a01c281dc737146540e624a890ea06f296c1af8a40a06b35c41855033843e1a126c0c113023a360402f503180be08940578072a05f155c814855e9b033604038502d86d2291a815cf691be640a60b582c0a04f27d428189f0a0472b44500850d15512bde57b8b031449404e1b48a549d1b29bc1b48a5695cb29bc56e8ae514ae1b3458647a383aa08ac13e438f94d20d6453f431985321ca20f8c0090245074e0e981f10f46404c18c838f0c1a0f5c3a0873b20463a341c8886d1ffd409681286c30d822b5a812cad90d9a2b82746ce8d06863ffa811cb251ffd404e3d181f103a611bc32d90130c1a193c6188f1b0e76310a809c1d308de1e8c32d860d18621cec327857d0ae61984808c73f1f69402e1eb8f8e9d1b09cc136825697270dfc7464319878e1a241c18aff063215840b88b929f7f086c3444ea5893a003274ccab50b522b321c7c171071d1f063e08ad315de1f345424def957628f452b8cdb140533ae36d86848f831f0454187c715a11f063df87c114f5310e1c1821b0d0a1a2422486fa88332bc45718a1f15b62ba48058a5486272c941a18da083e3074c23783510c1a0c4c1c1841903e21e8c32d864f0cc230c42b9857d0c561cfc61b8737202130de51f8a39146a28ac7f18a2e937b29945208a0b14e2289c52e8a6714c227b40dc85a909fa3a920f8c01303e226f40b8800c9683153c341849b0df51e8e0e9841ba01a3de220cc31303a6106c39d84188f3f310c51e441b8a9e1e8c341441983a610642b990208833074c18981f1201a0c4c0e98be71d32106c332865d070611bc3a3841906fa3a842ce813f0ac211245a0441986a20bfc1c48c3702c603f46f78ceb1df507c6008844b03e10c4e0e984191f7e0f5c3cf90130e7e0c4c810c5771ffd0c4e0b88312a03f1f9c5f1501da03a407c56787b914f5407e3db87bb1501407656a8aed0f9e2a1a80dcaad20331ce451f501795d21edc56850158f6a1ec454050139f7e0f5c7bc4fcb8af2017a7dfc1d31f7e15cc1ee857d0f3e3f2c327873f1f753f2e0e9900d1f7d1e7e3d0841983a610643cf4405880a3f2a808ca9915762b745758fe315e5403e5448aa7153a2ab45518fe387da32fa3cfc1d31f7e15cc2bf84cb0afa403c7f1900d0c9e18ac1ee83511f761e7c1f1901115322b745758cbf15e540461b38737147228d465f8a2a91f301e447c500f9f7e1cec0e9900d8afa3e220f9c1f31471401e5728a9915762b744dc8aea9fc7074c7df857d0cb63e227dfc60d03a611bc6188f799ee63bee77d8aa89ee71ccc3174f598e62297a7a2c1a500e53bee39c8a3a9d431f5c5f14e19864a3efc7504def9bb61cc46f0cad115d21f3c5414ddb954e2a843e78a7499d71cc45538aa1142227cc53a8bc185d63d125c9c49b00191c56123868886670c9c38a432d86660cb45144b4197d600247bc492184f63d62484c90915a61eec54249098f5e1eb453d479f8f3e1d34278890f02da23e603d83928f3f13c461a85608e2b29bc5698a57150a2b7457589211441106600883c703e10e3e03c8169121e1582189c5d900f61d041c941f18ac204fc0b4812283a7074c0f8838f0c1a0e0c189879f07ae37841ee83df08321c547e880751682196c32784bd0df61a1410d805f0eba3dcc3b185d91173386426b471588320e0c59888470ab601d410d83150d0a095c38a86290df510663d084188627373c1a183450626017c447c4630d111e7e0f88383071e074c44781711fa21e7c33083d11fc51e7e447817103e20e0c3cf81d31fda1a0c24d800d11f22d02447c1f1070618341c781d30b8a2cc42ab8ddb120201d42218c310e62369a3cfc7a1071e07c40e985c51662223a20cc84704361e7c342438f83e2074c1c1841907ae37841ef88b9071e10641eb81d31bc207c41c188b9137a24241c98741168300246884909883237840f881d307ae1e8445cc38306a2156c2ab8ceb0202048c224887f00b204f477d877f0d0a23ac35e879f117226bc5e0883f12262d0446088f98cb6313220cc1f10706074c20c8171137a00343ce866111f10e3e3bc8fb7071d23e60b89006883307c41c181d306a218dc2e2879d0832) (ReplayFast.packedGroup 6 0x344c7c48dcf1f020d0c1a2884700be17041ef8fd120b33dc44d74fc78e6e2faa673cc250d82339a0e8cfc703a2002a457c0b3115e3da41ef811900be3e2482ac3430efd410610b81a4915f1944059860d1fda3afc2af862d1f121dfc18b81a512021ce44574f999f322b7a819ce0312293e6656c900f1f3140c656c87ab15bd3b6e5498ae11db62b32789cf1314a5403e53e835f149d3f66111832284d7002c7e38cc704d61ca27e7d001204a403c3c68735122a30e48034fc79f8e002a0e7c00b043a06940e7874e924b2954541835f12493eb676280751f371a0c82386fa92f701ec4bd42e9a05e135a059c2e901663e6c3ae8c9c9f3702cc174866117ce3c763ae87789ce7409466489151236203c7018ad9143229f47398a4e9c07225461c838b1f36305c6078e031f1a2ada701cc39112a380c78e81b907da284a7bfca7115be2bb45118a871a5e2962059c2e90cc2193c32d8f7f1ffe02cc2b987410e7e0cb25ceca6f15ba2bac5108a3d14ae3a340dc86c3161a0b245ce48338e6e28e451a8a0713d228940dc86c305aa0da45ce8b0c865b18ac19990771fee1cdc4198a2b09fa28ca059cfff07be0ba433086630c9e196c7bf8637065a02cc7ec902709ad02ce05984f30a3a149c315833310662b4c56e8a9915d63b6c55d48339fee1cdc5158a39146a3b6c519433386ce2bca059c741004212f426b809f2082156c2cf80b30f4e18ac30385bb031e20cc3de87ab15ba2a645108abb147a295c1998a028f7b2a5455b8a3913fe14143de483390662af2059c73f01653d665038c49144902ce01090410ab6167c04f8047016617640b2816f1eb20be407e4f599eb23eb45698add15322aec7a28af29f5b3d647fb8737106628ac51a8a331e8b13f464140b3804241042ad859f013e12f43f98f450c0e06340c780b3001240c435e8fad15ba2a645108abb15e628f452b8e8d14060fb4164838c9f5b3fdc419878b122a1cdc5158e23146920ce56f8a23153628fc52c8a05066706e401c82c901821414419432d9ffe0f7c17486610cc6193c32d860d1efe18dc20283331f9e0cb45728af2865b3eb439b832d147228d45038a291a5e2892813d02f1ed2243c802c07905813f66330864f20093f3e3a082e89f5b1cdc51343338e7e1d047d6852f0a4e26f4199879e9f9b281c514889314493eb601084d72082156c3a084bd008e1d743b28fad0f3e17640b2816f01fa26f4199c73706653eb60108f450c0e05040c880ad043e3a5674a88ea98b3411c0108c589eff1cec1744f59952a2b3c55b8a3909fa1ef278eca931fae283a0c9c3b507720be40c94d519efe3f322b7cd5115163f6454e433386662a1220dc56f15b90ba620d82e89d6315f47bc4d3b8e8e2952656c57d1ee525b64078d4891ab224c82a886e912706e4656479d865a4164513455d8f2e1a12174c8931f121de446a864d05d21fec7db83df1ef10ba646a86530c9a224c2ae8f890ef21dfc19287a70c6e1fb41748f6920661d2c08085571f4e243c03c82c11be613cc3ce8a6d15c62ba452a89a3061a1b047e7479d9f861ccc6d1879c85d3194c326832505d229b45718af115d2287c54186c10caa246c4078e731a750ba67ac8fad0e622a9453a8aa714220d6436082e912b3352c32a48d5912615747c487790efe409c19287a70c6e25b45368ae315b62bc43668eb115a223541ef8f6916d204044ac8a8291ab2bc45718adb0d9a2a5c53683cd0c6e3fb4554850911aa197c35a8a1f150641d432a8915187232646b148d595b61b3454b8a6d064a18dc57484ab11aa2ae42af85570202167c3a68c251e3a2952758caf10f4e1fb483a9079121e3fb403c8eb092db224c2ae8f890ef21dfc19287a71ee60f7c7b48b6902023e943998a27145237044acc3591aee19522aec8931f121574326865312da287c57489591f6e0f7c77d495995e229b43bf83250ef21e9c541828b0e96256452a496d8aba194c32688931f121de44b687fb1f6e118c7f1c6290d0525b63bf83250ef21e9c3f68fa70e961ccc51c8a271452281c512828b12b339cc4ac8881040e2d8434286bd19911e7647d890716c2203c6648a0b14d6296c520835f05d115764498f890ef21dfc81387a712da197c2ae83df00422da420187fb0f3a42045368a9715b62bc45748a8315720d647f150818ef21dfc5b487fb0042100c3ce87a71f4a41fc3998a2906b230da83fc733144d40d66f58d870f1525b63bc877f204e0c943d3860d0c6e19bc35a871112da1a147f68207048e33a409e81470ab637cc2cf907f14da2bc45418359206a37aa83fc4f30b3e3ec447d8b610e6641f651f907b944e37ac514502787ba3de2801c65514512b968018c3b15c91c8639083ba968b2d145e14e37a04e38dc2838a8a9fc329741ac8a72871f1e3c1c786cd20e53ac67f08eb0a0f316ec2ab506f8e6e28d24cdc99b20de29a283bcaeb15ba2aec54c8e8d1fc5404e61a855a883329b480984189b1b3634538507594da24941ac8a82a0e7299c1ac8a7ca0e33e1c5785043a0861e2a837cc2514d541b60588f46804311240104af98526095a10fc21f15f1419653285a914c1361e6c38a80a0834104160434d849a0d327e7cd7116191e762dd85191f9d15767f683e10f3a1a0c344904700b6003c2ae80790df53f3e2ad8fcf09e13d1670c85c12082))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc5728fcf0e6a268c52f449d8ec61d74786441788363de2209c9a31b190f865348a7114ce296c6728a40878b011c829422b92921cec0e781d3115e2c9479c81d3039e22bc5928e4f0aa625241e288af0836105c20981cf164a0d0c0ea846f03a62cac18d849d042608aa1e2c8af039e2c944a485770e2e106c0ea846f03a63fb41f084c3078a158408f8343165615e418d4af9954212ac5444949883607540e7846f129219847f68561027e017c7ff83430eba36824a4c7170c1a106c0ea81cf08de074c4578b250b0615dc1a18da10ff62be466b8413082e16f42cb894904570f44610822a99af3fb41f084c31f7e0f142cb8561093a047c0064949843e1272115c949023e08ac03849499b4e002c4a44be58bee0ee238bc65b0c1a106c0ea81cf08de19747f683e1078a158409f811f00be22bc1a18da10e3a1c442bc8716915f106c7c745ef942206e4523441b88361cec20d81cf0ae617bc2be8f1b03a619841eb80b30b7a40422f7c65b083516f610f8fbe8af3084c752441ba01a073a10fc5531c9d0756457864f115e1cec457821f039e11bc20d865b0a9e074c306866303aa30c22a7c62b052640720eac0130f4e153c2bb85790b7a17bc701840500be3e6c2cb81d4843f22bc39f821e97bf2f945534b4195be288c5738a8714b229c47eb8b371125087e457873b043d17b67558a3487172f0c1f68e7085271f9c5ef421f839e0a4c2bb897b0afa335c457859f0c6e193c3308b41043e40943c58915170e3e4439c904e8527335c45781cf0a9e167c237864f0cc61984149897f0d06106c1c583e0852722bc33086630c9e335c0e7854f0b3e11bc0e986370ae615e42de85c10bda17bc1f0805f1f360034009821f0b2e18a448a8c39200e37840ea87411f9e1cd48248dd083ab0a4c3a083b903aa091c13e4de18cc63e8a66bc65b115d32a652e8a0f152229144498a72988f1ec47ea49939bc241743e687c9150122be7bc841b87ae073c2a8846f03a63b0c059422b842e0c8a0e7c1cf078e22bc78e8557115e1cec6238ca9039e0f1c0e888af03a63f7403d807708363f741e3801300220f441ea807b097a198c3278cd70b2e157c4c9805904560aac13e874103a9335e2af87f31326335c09c876b0c0d3f762cf8e0307ae3f742e685cf00193f76331838b8c560e2a7d4c49b0df1380e2de85c10019311e65488af1f52311c39d862a988f22bc39d8c469a8f3fc453f4c479f52073c1e38845195207444578c47078e21142cf800d0b9a0f5c331838a988f01ec20dc73f0bb10e2e3a0873d200218a448a8919119618dc61c838b079a0f442b78e0315b2351c551841b188d3ea60e783c703a2074c4578ca90cc60f1c42285bd001a1cec2af81191f47004c32783d50e82165c0ea805f042609f4126831a95f33cb457c805e99af34244c9490992122bcc56a87c7150d32a632d88af839e0f1c00888af19ae157c4228ca90efd2ffe5238bff13e50e3e1c7878a9f333d545788f8b95d21ee45414f55a02a3d52794cf2915e22a0c3dd8ad09e533ca43da87b314f53ca656a87cd150d3b265548ab91d2b0fb427b8c8e87a71dfc1e98f28915f073c1e3855f0232335c1ea88ae9d171e3c1528c251e252be61098af89ccb29541af8a8299af402c0e74c4d891a126c39442a594fe2f2c52841d1908a0084823800c839f02cc0e781d10f4e1de41528b310aae419c39d8c4d0506243c39e821700f63e8a626c0b30436196c0e98405189a0cf466b42a5839e1cec05981cf03a21e9c3bc8e651af2157c08c88451d7e167c0e98e950e7a3a2c202862b0b7a16ec005821d06363cb431b86630cc20f7c3a080470ec61d9405b809b01f61ef475387ab043f3fd47f941d1839e02cc0e882a5043e155c2ad828320ce243c18b873d04a201ec7c5421f839e3c7410f4437886e1e2a3e1ceef1785087e0e7873b0166073c15281d11af2157c10f83170b3e18dc306864f034a06cc67e87370f8533f651f8a35191228da152c1d1039e02cc0e9877f054a0a0c7649066854b1cec6bc855f0232211475f859f0cb6087c18d8217043a002c2e685bd0e7a1d7402f83cd0c6e198c33083df0e820a940239001016e15bc06b87630eca409407d83b50f1640cc7cc421f9af23afc74a41d1839e02cc67e8fa91662155c2ad8847023e0c5c128873b0cb611240598c4d03a2087a626c65b089201cc62686849f53073c78e8e659cca33f21a7c147069d39960e980b3039e19844968fed08c615541918f2d04361d8c1a7814710ad33f605981d31cca33f44234e65839e1cec74581d30166073c3278e6518b13a2e32d81cf9f5202cc74581ce9f531dfc7c44e8b925a118c7958f889ccb155418e492d8abe0c5c3444629a04a1e2a18cc6e70fc20c62135c7a70ef1073e31480b30c6e183449681cf0cbe19741358f890ef21dfc3d38343068a33a48338fed0abe0c5c0d281b30b3e406c7b98fa884d702cc7458e650ba216fc3cc8fdd04d539962ab9067121e085c03d81d6839f02cc496860d0c5239947c48f810efe0d0c83385bd0b7617040e750678aae156c231811900bd3f46528835f14fd3996059892d03a639942ab87990ef23e22732d0670232118c02f821706360d0c7c4492d81660a0c6bc8ebf1cc922be82a805e8c5322bc05981d3125a18a458f492d915e02cc49687430c9a) (ReplayFast.packedGroup 6 0x18dc54183590caa24544898917123630e441f8053101e074c6078a3b13b626644aa86371fde0c9c6a4830b143e09840ce820b0cca070454b884f094e0fac0814331964a1dfa0f7c109062a40940478f89016e0cc420c83e11226237c7b9857d09b640bc2158733146e19e434683310cca0c547c4841917c61fb404781090c6e3dcc2be80b709a61ccc7c8877f074a07bc2cf8cfd036613bc49a43e197c602dc3b5862906a2167c0f78b7b0ee60f822cecae1159a356438141ef816e16743bf834916fe07bc30c4b7fa02624d220cc3310cca0c547c480b716fe245420c4b7f98723dcc399857d193a07cc26985190ff518b661c906888330c54812808f0e66400c5134331862a40940478f89016e18dc33783310d1a2dec2c184191226237c7b984db205e10ac3998679146d1066314859f07c33dcc26d813b0ab50cc61988915172a3dcc6f884f30a5a1d6c171c73305c6281a198cb890c52167c656877f06920d1c7b98edd0c59042618a9025011e3e2431b83e115b62ba4536841915c629541b481db0cca2c3454b89151226245c61e8c39107e014c0e9862119ba129c1f383eb037e29b44ed899912aa28ec4a18a8317c61fb456884ab0e1208ec0d4885d10be208c3fe881902120cc47fc49439fde317c0ab809316651c7e3bf8da10aee1fea1f0c315204a023c7c480b70c6e1c7c3328b7f0d1a2dec2c183e117c61fb43998a2714722894519894314552dfe7c48315011e1c7c3329025016e18dc2ce877907c21fb47b9873309a6289c51c8a35144a3e4427983690a3e2434492c2d913d10f8657b83e1122a2e543ad8f73102f13cc26943e199920f822cec59d16491c7e33782d71ee61ccc6f88a27147228d451284f31c1511162e0855a811f3e240478b7b068a160c08c83150d461ae43468637184219942228321063a09cc1c08b931cce002a222cda1204a1c7c5748a9715c6205c4888ad109561c0c47788ed11be2d8433d878d040e111240bc7fb16fe249238fd0250e66205c51b89130e3e157a40bc8170c5130867c4808f16f60d1408c83150d46409435c868d0c6e19bc6108adb15c60c8418e820706a219ec5a78c3591c6245a610cda1184221d41fbc3f70ff530867b987330b7a28d45038a250b3e06e467e46b58e9a2bf218acf89168a1ab404786b50cba197c05b8637062a2e2456d8a6d150628ec5718ad120ea0d6439c86cd0f1a2aa448d857d09a6147c40789c114012e2668f8f730e6615f42698a271452370427988ab0ca90c563568619062a1de46d0825116492d1635685771691120e27180bd13c90336066803088fb11f424188f11872305a587c6c316892b962de8f1b1c0926f651582cd1489268e51682cd148d105e27984f7082e2aa24c7c20719290bb605089e085c70b8c17689e8816f182405b48af8f1e1e2c78986c3201d1dae812878c8e3f10ac46f86788e2f245461c90070e6e07ca2face6515e116f678d855a85270a4c587449995320fb455d427d8dca1ca2047c0b31f12023c30c827d062a12642cb8b251b9e0d1402f84431d7e3eb22cbc251188616f46e743158cbe1c44189c9290d0909f61898778811f3e9c04790251f1202cc31b86190e2e2b6c13e8665035606bc54b8b250ef23e043bf834500be17d44608b311eb6167c2dd8ec884fb1c5c5718adb1f1202cc30c808f0b2e18dc337892904fa3e045928251035a368476f87fb062a230213eca1f125228ec2bb87790efe1fb41a2834305562a0c709805f03621c74259819f14aa11d421d827d07020dfc00547179f1202cc30c808f0e3e06ac0d78b250ef23e043bf834500be17d47448b311eb63dca2fac717087e17d471e471f9f1202cc30c808f0cde1dac0d68b251f020fde7088f72862b24a40d882511dbe0fdc22e837706ea0032047cfa71f123aec35a8f290cba197c31b831515b62b8c50f8a97150628ec3668e130e3a29543a68f871572023c3c5471d8372263c64c43158cbe02cc7c4861912523aec45781ad033e2c943bc877f0e3a1c4438f834500be11d421d827d062a156c0b885d909da134c7b9494996c22e247cf8b4f1d3109f6191827d023e002a457c65f1f1202cc3b5c61903620944656877e88bb06c4128845c8933112c1e5868309323e6a38bc55b0aae046421f805e8b3b06bc30c446582422cc4727831d0ac23c6c261814b08ca1672316cf1b0af3136c73c84d287ef0fdc03a41d5925207540d845758012369a2a9c00b001a00247a885031165130e2ba8fca888b0d4418f441b88921b7434144178ae6134a154c75b0e5e28841768a028527111403a422d888a0032115ca17159a3264526421f863a0c84139822683ab094418f41d395b6305c57140b3816e1cf405941cf801a047c2b040b3839e3ac40e781d31f1e3c6c1eb80b3043e073c7c780b707ae02cc78d860d03aa1584090862d20823442091c7a70ef502de20b873b039e130c2bb841b045602cc1e881d5082e160c1e38561186a1cfc2b7865b0526198c008812300ee0aa4009815f00f22c9430683cd0a9e3e6c1168257064a02dc80d80470c6e1d8c3a080f71ce626f2261c4170e76073c23781d50836183411580b3078e0f4420b865b0e7e198c009801103a618dc2b0813f0246017c2ce807900ee057c7cd822d09861fcc786876b076e09341dd44c3880a0aa412b83250e82)) (q (ReplayFast.packedGroup 6 0x2a5431e8a0e9d931b0c31d8ec8a00711bc3084d678a6a359a800c53305f61db27fac32d05a227a27f9cb43176e092c3964ff19fda3f7682389230d11352e5508a9d14ea2ab451689f306b227046a58ba89fb7345c2f54d458fe614cc6a24c0d85a2303220fc3e3093e107a58ac73b15bd1da639d8aac865b0b1c16589ee83af075c1968b15193a15f43b484d70ab6134c09d80b31626409a7eaca290f9e28ca58ac1d70e76075c1968d69065a075c39f901f0cb6407433186610c6e2f7c58a8fcf95463eb639c8a34962b406c3618fad14c2282c52e8a6514b60fb4255828b162a23b43844fad8ade3e8c7d68fcb945e1ce454e4fad99060fb42d48cbf06b229ea7d1ca890e7228aa59ecc230aee2cf45b44e999a9627026b4c7e51ad10cb60eb873b065937e616482e113d5247648e8eae865b37e40eb8661016e3a647ff8efd0e820cb24a1c35312853e7e57586c315e53e2e03c903e9f0f409435f8ae69dfb15cc29384d29dbb002c7ed4bbd977a187a646cc8d0c493b2661c8bc315393a8639d8a709d33196c0eb4e9381823a4a739ccc101820b545c4cb8911611c863f786670cd2011c17c818f0a6603f4302809702da1c82738c4f70a0a27ca019c19f00652f261f68bc89bf31cfc0eb4d75a05a297a66bcdc1147d32b655286cd155923565378a9914422a1446a8a5695eb1a8c3bc41d783ae1e9c0478f8915ea023c0eb87a71f1202dc6d086ad1ce23072595c57d18f92bd676e8be313252b5e35b8cd694370b2451d41d783ae13ac0eb808f1ce62b5c76e8ad115d22bd43328a970956076c7508a8315b62b8c35f8a6d13b6255431b8a1b1bf22ae457e8bc307da234c46c8c39107e203446588f108221c0c253823b10fa1a342f585630ab61dfc08083251ff12bd60eb8a1f1ce6023c7508a8315ae29b45718ae90c6e1d1c56d8a55139e2cdc7eb4ad7816e075c5368e7315d22b6c0478ad71d422a0c51d832715ea287c6978d3a95eb1a8c30c8d7503562c9477e84431e392b5e0eb84ea94ff21dc7f74a1b95061e8e1a98d3a8c17237447642ab8d7206b430c41d79f12023c0eb8cad1d910a4e24a844e83af3e240478e73165632b457a8e9903ad08b656b8a7f14a2224c50d41d78aae156c63e8ea1016e1e6c7bf805b00b204f4089811705561dfc305822d089e01ec149822903ad08b600987a304593dfe5bd877f0c322bde128834a95eb023c6568f891ce62cac76e8df915ea3a8431b86650e8e2bdc7b3d06b0eb532b66568f889ea715f40e84edf85d627a2595cf891dbe1a8c05b861912521a242218b2b1e3b373c2ad82511e1b04f402f4b2b9f123b7c04786a3016e18644948685164a09445954edf9f12023c05b8d751d422c946e7896d92da0d2a76ec5770faa31f2764c79718f93b165238ebf8e722892758c245163535d60d78d749d57058c0b680fc9d4b0a6c1d949cf939e2b6a74cc747011d3a263e98b7e9cf31b9c1bd87a491ab0fb446a4465870e11940384e73816e023c7c486ad183a307c738cb2503e3094430c415f82be04e40f84e658bde0ad45234e3d8db61a6c1c186851c17248c30c494d8892253220dc69f0835380e0b481d0939f224c52a484f939e213c4dd43898e8e01e403d86e507121e926fcc745011d34a617a83ba870b0e1458f807283a3156c16084da819f112c0e84031819e00c2630c0b118c12ee65dc8d289bc340bc26d4dbb922a30f45ad4da78856157a6b4c57718f9222e4458b4e8a1f14542878aa09ab31fec3bc4d11980212fc247868299fb28cc28a89e885cb289c17289ec99cb14b42694cd78b021de20fdc251049a07ea64fc0b11c513256589877e988729f416f8a34929b253418a4c21859a0ada607cc9f0ef12e4e139831c971321cc15d4b7f8afa2fc40458779175e327c09e8f6692db04f42ad4935840e19fa466c00d119922762be84d2909f021c04089c307da1042425c18905811c7e0098f5289df0bd40c783bc8907110c762443588ca35a400444198aea105e08f8e4f0b790fde36a83f50c3d0f866248d62862b3c6c42342619bf20ac20cecf2d033907be0418085073d074e0048dba838312d423a419d863a0c6c08c821b00bd0426016802b0c45040e2218474811f3e9c7c4808f0f4e2f8c7948b451eaa3e2a047cf89016e0c5404781030d4618640848adb15d229b4361819d0cca06ac0d78a971dfa2c942218dcf0ef23edc02f87fb150604f432a855b122a167c2dd8b871572105c5fa419d8d46287c0ce8a3b12521ce43448aa9088615f47db419d94da2ba4541865506b2246c4b68a3a821302dc7c481030d4618640478109035606bc77e8b250886373c02f814709b63dca084c0b71f12040c3518619062a19bc08486a312521a242218cad1f6d0426351871f04a22c941fb87788207023c18a8f890c6e14f48128109056607bc56d8ae914da2b8c081839517c61fb4568819d03b6199454b84ab04c2245448989171872237c02981d3181e129c384823b07ce0fac12e81a910ba212c44e81c1086a083c33f426197c61fb4314874d20e106760f78f89020628ec5f187ed15c62b6c4ed8955062a409405b86370cde287c39c8aa90afa37c46fb84db09e614b47c38ab91baa28043148c89191e156c7338915036a06dc2ec8b87029e120a081c1ef15c6023c536831515d22b6c08482b3204a) (ReplayFast.packedGroup 6 0x1d042634e4185f6010429a82911c82109c0cb83db00f212fa72ec3f30c3d349e7a780e48e6b2c8c5f58a391f821cd451e4beb8e722c8e5518e5d17d624546938a751cba2a84591876897d72a8c72e8beb1a4f1b0c3b44beb987a2a8c72e86ff145a29d4550873b155a3b24544866117d618f45088d2709e63df417d87410082291c1638b8d1e1e06cc05c82010522404603b81969a4f16a45c38c3d0f9e26fc49e84e107ea349a591c5a916453ff650882db148e17bc5c64beb8e7629d45568c39187a2a8c51689bf127a1d0452383f70c3e0fcc5f548878e0a221c1d04fbd8fa236866d08ad795ae3caa72ecaa71f823ffa0bfc17f0bc934961af8d249a4f0fcc6938beb86be0b1c7454b239dfe349a468c6bf095626e431d88d08de30a1438245d3805a00a40158e5c88cb1cec51f444b97d6073e1c381ce870b0e140908b22839f047c7ec80770ba6119422581ce870b1bc4110838508961a2a7dcc2c7187a2e1c1ae8eaf056e41342704da78f1e1e2c1a886bd163d308e2988ffc95eb14cc04b40a79412029c51345bf859e2e32053ca29014e16fc51f8359146a167c7ff85770fca2d1457a877918463ee451c8a370d1a2dec3ca813d1226237c6d389969f7328fc66b808b1b49267e4cf8fb91475267e504899e9a971cd452f499f9f7228d47dc8a270e82267a59ec915170e2d5a4cfcfb9145e3ee40538fbd133e1cec209901d0b3e28fc5198a291b4a28e4512812909ea31fc51589e91a962cf2805c5351ffb19843b64fcf985230cc606499f814e1cec7e087411212167c7e78ffd1a961cd45798a8514ae28844cf8c3f11253ff620989090e6a2aec5698af302522a627e7cf7d0e6a2aec5798a8514ae31fc5014fcd91aa2aea7deca2d1f7324cc7de4af58aee1f9457a4f7585ee19b43b64d678d462b9a499cfcf1f723dd449985bf0b3e3ffc80f87e50aee1de43be82550696050c0a38fc10e72359a17ec76d0e820bf26b3ca75153a2ab455383590d861e5448a891b187a30e44078ded1422359c6458a889acf359c3a08fcc9feb2af43d58ab69fe322643b64fdb9866336a657c9230d091cae3958caf0e4924ce4998fcf8e722a8a499c9331413407c7ff49b585f214d475149339eea167c7e78a0914c229ac52f8a6514b613d439d8a710e821b0c4da893314820d7c1638eff122a30f45c3835d056a0adc27081bf037a412a504cf751f9e1ce45044d4b8a6a01043368d190bb205bc0b2829091670024006800b116528262cf8a75154e376c39d8aad06b240d46a589151236203c3a08a089f9f1ce47e74fd78d360e0a7e7cffd15563f063f1865b20153eee23684be9f0f345c2f44f75814e3ef25d9c4b5176539ae3278e6a824b003c092487d8afa21f200cc08300312f063e48bc09e2b05c478a4ef78cba3bda6f6c7b91bd93d8e31e8fd69d7b1bfc75e4be9993a2fa2488c7ed12222fb65f68b689d170adc06380c51ee939ae3308fba97931e0c7454435824210d248ec2c7123904a627e8bc8824b04940944bc78a1239aa1fac3f5178d1c863908d448e3b0b6c38e487da056227200cc01910f9257e322895e9e2b01dc7b14d6b8f6e35aa1c4c7d307113c46268902696bf1eb45af4c698aca31a264fc529193d3b6e27b8bf4870b1bc41c24ebd8c363e1a73cc4731e29098e27e826288270c142094e4d872a3fd271bc7e11cf138563a88e368803125c2004d7180f639326b4c3c71c29331612a8ebc97bf20643ff8b0917be1ff25e2c2f5178931f6351861298bf16ac0bd85e497bf1b1c0ddc1bb0c412d063628b08964b16a466c40a79ffe35a47ff80a703ae2c9435186111fe2184a592cb410e763ffc0538cc5202240740eb86a30c262c945ef89290d0a1af43a08b3c96831cec80d4b258d46184430983db035e2c9478e40a78e7e1d040534a6986b219546b88fee845b2b7c5a0863d1445029e73290110e7631f43d38fff0fce1f9480d9025014e104c6648915123630f44078fcf17be08b4504856f1db629dc5248a2f1126317c5fb8a6914253b6e27a8d898e7228ca116cc7d0f4e404439d8fff0fce406c8128cc9122620fc2098f11045a29dc5178d891fdd08b663e87a71ffe1f9c3f280a70e76404480d841317be3c448128cc91226237c41f8915187a156c2ab8101013610ac18683250efe1a345bd8997027208b41488eda941330f453a8a2d148e28247648c5f17ee2a24534c0b917f9029e39f87411ffe31f43f290110e76029c5348a70814f3f2c39d90111ffe31f43f287a70fce104c0538fc1122a30f47e68b870e72131e51989e9144a03045ab40a79efa2af4556895b134228145438ad515da29640c18c0d05a221c461e88371042232c44280e118520e741cf84c7014e16ac19482851fb529a67be8a6514c229ac4f68a4114d216a467086f4a05b417c5274fcd953a29d44f98c0d148d3c463a08fff164a31f43b987e70f4e404439d81d71a16406c5ef9025167b2cf4732ca5f0e72289a59ec4131992245448d8c3d101e3c4450487391f99282653a8a2d141239924b6c57718461de412a8b3d12d931f67ff8c7d1ffe075c2c0858316f62f5280ac24d20271cb468a84baa0233ffc3f181d7201539be2d48e6e9fab28cc51487bb147d377e7ea8a38972f377c5cb8cdaa0172b5c3568bd499c7338c54e5007a00e190c31d8a1ca00f))) (q (q (ReplayFast.packedGroup 6 0x22fe3488693117d2ee66148a008aef1fb42bb8bb89da73e247bc8019193a15f43fd85f31eb621f4747c3df1ed241a408c8b3e8f8b29bc53587c514b53a260068edc9cff06bc5a148b5801a002400588b49a53061c6944e3f907e3fba71bc6b10e4d2fae5f58a469c070f34264450f8a1e27cc28589f89a4b34945654d918fc2415a6c0ce5d167133960dc81e6999b2f140ecc19f03b131b652982cd14712f6e73f8c6c844f09141134bbd866a0e6a4c0c2890d261c12272c02d005213944c042878d260a1c3824bad8c8a191c5074b2b968606bc02f45ab8b563a3a580c2d316012be62538e4091ab2b2c31f8a8e80331cec00c8efb00323dca3dfc74714491e6657c8aa6874f0e9c548864515b11e5e4a883b88ba314b471f4579976e23fa275d05b0b79112e5818afb14750f2e3328f3483af41146c889e8803300641ee83cb0f3200642258f1b09ba075c78744dd8ca23c3a225cce51c0d0f2e3cc80190e760f74806855b166204642bc40e183060b44070434f869e0c721c2c1791a2d073e1fd83ca823b184c39382691245006639d844b039e1d0c3cc81d700320e1408e857d09d504762e285570ab6110c089811d00be397c84188c0870b1d0c3cc81cf03ae006439d844b09ba13aa0e7c44b0f32006439d8315070a174435581cf0ae91b9654c8bad1575112e397844b0e761b947c4444b8f32006418a83850ba21aac22546e58e861e640eb80190afa2cac2ad85c50aae1374221811316261e5c6c046ab8afa1aac82a44dd8afa3d4c1ef8f1d18f910663eb8d32882f2b7455d874711a9057e769889081e7051c59f40198e8a1e6420c873b0e861e6400c87a716563c1c3e0841702be03ca20bc79900321e9c595873b0f823c1c3a1841701e7075c079857f1e3615ec14f8bb7202503ce3a1879903ae00643d38b2b0e761f043a38f071c6e155c079855a882f1e9c595873b0f823c1c71b83790f4a1b9420b87be8833419c7d743a78c7218fc54a434d8c7e2f0a0e8c3ed1981006639d87990032419c7c4415f8e761f8471b83790f4a1b9420c4019a0f21cec27590790f321d0c39d857d16561f4c2ad908115061d1454b8adb15d218ec57186bf15a212ac4ed899915fa2ae483583ed13721a4c3488bbd11b230e440688cb11e2102c003801f079a0a1400c8e770bd213746ea85ab01b23332079c09b01e63c44487903917b6135c1d382a1075614ec02380f481e71e642ad8e030fc23a242ad87a50dca057c0e884db09a6044c6ea80f30699420e0d68612a0f341e43a28799210642047d750838e761d0c57e874715f63d9e7b3873316092cfe5bd805f0efe09443094317862e2cfc3bf50818fae2caa83cc73b1d123e223dfc7bf11990d361db834d077541de26d80b11efd1e6639d8f890f32327283ac0030ef941ae54b8ab915c62b4457488d115b52c9e08e8b2683d70a6c1d981eb04ad41a630480b2a0cf1f545954c93830e324a729c1810739025e82f8096929b394c60a46ef85b6279a2e8c5d10dde253282fc1950282051426b5053815a13625cbca6f150a2b4c52b8a03147a2e5c55d4fcd9f9a2b7270fc3ed03720b540608e1f1d9925b63f2896c897f11ac25f504d987a1e4a825ca8506be295a727ce4f0645412639e8fcaa0832af451f8a5919b628125ffcbff153918ce3198726a07f29ec5268eaf1465085e10b8320886b2e4c21a46f984f61be2819c679186a1e32815ca9d154229d45e68a46a04f2a2c5478a950dea2a4a6cbcd9715a940861af8d92974719b417d8ba2a0131fbc33490009fab010417d8c2e9f971cfc0534b838c7a309a48ecadf15da2a1c52c8a3f14460ce414581b91239015656e8af315d6295c02a8a211f3e21bc31e8b829f83290c3dc8a529d9306e43618d9295af26bc0e9882d001a247c4d9871d116924ce44c8a3e814f2b5c76487511266029a57ac2f9031e2bd256bcec920422b5a7dec21b1cbe1a2256bcec91ffe1f9456b877c9e9f3c3c308846700bd2c8e31d8b229e1f185c129861093a7047c222494f929e26444e988249d931cfc1984d2594ca29ec5268893142d2e4e5c9832080ab2b7451e8a851442015452b4c6b88d6305e396872304de0a8a115cacb142e190c11542a599b20a9260ac427084a11a425f49d993b227a25f5ca750f2628b25e7d00715b228643248a90964f1584635855a9647402460b4a09858e0b3c503499f8efe11d47954793858e0ada39ac3d50c210cc650483308d77016c02c86ba8bbf1864059861286630cc47e545978e7228ba003c63b000d0cc659183311f59131e2b1839b073e0c942ef8bcf0efd0cc63a8899f098e3ffc35e8fc11f7a165c57690250d460cc22cbcfbd1f821af435f86c31d7a359c198c3310d061a147f6821b04462c9a263c751133e131c48a879314f6165c542890b0e69165e53d8fbd150e2fac60a43318d463ef43308c7d0c220f6c2cb8f2b06611e4e26389150f26349439d8bea9a4b349439d8ad49a4b34943c64e4f9c9e089a5f5c9091f8240723c9c73b17d6131c48a8fd5147e16a43c9835f1a55390625589a70e112d5e39c8a288e6b1cec54344c7970e2c8c39a86ff0e762fac5198a3f09ea16a45ab8f0309c202e451583e30cc2390431e84c7140d390637f8c391c821d047ac4e41970e28cc2d48f031456198427a84e107c62d5c05c84c79c82) (ReplayFast.packedGroup 6 0x6e476688db10e63abc4d7487f8e7e3d4439d8f571caa2b5c4168741136613e4006800b0012030476a88eb0fc62dfc4e485b300ae3f3c5c3887f122a3aec29088cc9d130bec04b4ad795ae26ba5b6c66916d92b5e56b800b001a00247b84ad796ee3f1a460c531118113e668c87411a322b5c27c8c2d8e763d5a56bcf3511423bec74480090016003468c873f1ea200bc4da8af5116613f446644f98012002c00684f31a32395439f8f511df63a2401a802f09f2233427e88b30cce10961ee842489f334646168f35114226bc17d80090016003472a8efb1d1213e43f7873d15ae1cdc475808b8b0e022a616cf3511423bec7448d191caa13e4279800d001600240178c2d0e7a03f407d8ed5028223ac0ca87e90b0e40240458ad69e6b3bec7448009001600342798d190e7e3d4401a802f0a0a140445988c111993bee77d88b31a3200340058009005e1d0439e873b0e7e26cc48f8f571ea20fb427e8505119a228457a882d0f720d7c65f4efb9a3219f472ac00b0012003482c4c418b663102460c6671ca915d6772858704aa24ea2a9cf6d09a513e6279800b001a002401a802f0c6e13e448f85530aea18fc31c8efa8aa713e448f863709e6002c0068009006a00bc6168553002a18ec31e88b3111a10941ee89011faa228427d873f1ea1154e2a988b309e6002c0068009006a18dc01784270972233421284f9185a0f7439d8fcb1202175c27a84f11ea1154e27c891f001a002c0048643111a1cfc7a884fd0a0a233480488a089f3002c006800909f21cf446044f98012002c006803509e618dc3a48f51005e154c27c842507ba240277dce891166109421383dd0972240428588cc9ddb35146ea4edd8d5a307276cce1110f13b4e5b18b249d63016410d8f0a9b871a9c6e14d199dda15d20ecc1d904092a1655d890915091c862948daa8bfb3d241d9449d8e7e1d046a2818f0e422bd403c849c83233b3c03c8d190bfa18140a281909c5f1fcc2988f748e2b33140a5861908de0f1c38a805e9c53271c00c89e29be316a42d08a590032292a6aacd551231341e361863b1a0d36362388b689abf41a477e4d2982de03f2686c65b1009341e76c8bc299df149c7144ced841a0c2a639caf30b462b1a542ca03150a31cc52b4ccf99da2bca666cdbb179931ce5798fa11b762f2a5f1ca0314422b4c5428a57158e2a6455d81830c6600e40608e2e978b245461e8d42977315946394b1d86a20c6c209cd8d082640da492ca5b0f5e29ba45fca4b06be29e243ecabb0f5e29da429caf31f3e1e2a428c58720e921365e5835f209a245218ecf2b06391d563aa8a4c9087332481b878c8eab28944f58a431382290238cca3314f629341af87928c670304280802287d714bc82941d1970e0742144c891114e098a11bc6ad11fd02a619a866d05ba0e8411b828905622bb40548aad0a563fc43f18e5087b70f9c1f58b0a82ff15ac0bf41eb8ef61de41a18cb48397309c62e8cc882db29c45308a4114ca289c68389ec819705bc2ea40ab87f60f44211406f80be2dec667403380820bd40e589b505423dac5e2806f030e00cc129824504a207ac1de8eab0fd6210a019c04105420bd47b58bc507b6061c02f80ab00660fec1e88423019634a41de816d028e03d2065c7190ea902ae17a80ab01950f6e02d84b507b62edc3198422908714b47c745d985ea010466682028bab175400c85d88f53062c686429595d22b6c58e8ae2811f006404741cb83960a5410140cb8196061c67747558ca21842247c48f0936181238fc3dd12e119f633084158a563bca137c5a70c2201ec13784150e45169e3088d150e5a105620a8d5e892f0b3c0dc885318910cc62ee83310ff63682198c5dd09be0cc42be8de887df29645388a3f09be0c9c1a98739092e2ab43d38c9c8387070c4268851100201a42d383ef09c1125e51f9041140a30f4442877087d31cdc51842d98e6e289215ecee512760ade0a38b7a85033ac438f40eb81d613c209ac019026a1ea41408af115d21edc3dc8ad112222a0a140c019026a1ea43d38be31ea906166238fd2826b3b4c15b8a551df600645788ae90b3e2b8c6128915170e2bbc4888ad1072a13142be875509e60b6443e863709e600645788ae90b3e2b8c61289191196245c029891311be245461e8ad10d82276c4aa853d152e18ec2558adb0bc217a409a88bf0e0e1d244bd8ab90a763ea406c82bd07d20614140825b1086206422a867c857b053c1b780c70bb20af424b81b30c690fa654b89990b3e006455c853b01b2207423b83e90bb2121c215884485b313cc262801915e2309448c88cb122e014c48a8b870d82276c4aa853d05b212ac54b887d8a3614b45dc8ab88eab15f400c889d1be621f47b48f8102762dea16ccf350bc10ade7c18ed3056e0b644888f8e85b315dc7c442b785b23dca0aac15502a60ada16ccf890b3e3b743998a37144a0b6461286450eaa2c1448a8a2b170e3d9428d852d145e30a44f442d9944a13142cf853d05b240943148915122e24645ca805311963d4c5158df109e614b4492875a9ea7388451b892b1ea628ca16cc4c50b3e006429e8a37125626b45128a331b46309448a891712322e5402988cb1ea60b64515875b09e63d927a9c5110956314479ac7030bd204d445f42d9859a0b644de89e90a5a3d9276ec0191f49)) (q (ReplayFast.packedGroup 6 0x3a1c512874b1b4914de48a8919170e232c2718e630bca02e45fe8a2a87231cf43a090490b26043c3e887e30f4e14342b187390a6d05a6190831b02d20e4225fc4bf1d9d14de17d8d1d14ea2a7c5538a47153a2ab455182c71a323104426866d008214d40d980b901fa404410042a58d863a1a087c10f1b12043c286873f0e820a9475f8b570b2e1ce44f48e6f08c90a9608790490b26143435087910e7e19a43a08cd10e7a15bc39d8b570a6e34dc52c8a4920a21eec4168b87122a0a9229bd0190b2a148448a8b870e7233c451a410fa092158c28686a10f221cfc334874103b60c145168a7515422a7c523810f19a21cf439d904f155a2e1c48a8520821f2a741638aa1137e25f47be89f319c630a40c18c7f115222c45c38ff1108220ac43988c70a6e03840728c0306ba390c2f18409014200fc409883b1046043c23c85468f232f1c3c887411d7d2f1e3c886a10a1a158c39e8d4f19a21cfc6c48739146a28e46ef8a2b178e28ba6a7c73f0f221a8428685631efa36246a785971b7e1ce46ef4dbf8e72319451447918e7a4124350850d14ea376c3c88aa70ac62a8c39f8d1995122a7c5508a9d0ade39ec62a8bf48f232a842b18cd10e821cfc4f98f7d148e319454e46a18e761a82153c7cf09560a9a350d0491b7d143682486a10a1a165639c8a308a1b1a846c490490b261f9c436847306823d041bc8dbf0d42346482485630b261f9c39e886d08e60d047a0835106f20dcc17b8595028a0ef4150850d122a385480d450d8a1a2e1c39c8ec5185228fc51c8da51dc628bc3db87910a46246451588cb1ad934663508d191a9f1ce44f44d198d4241242c987e70e7a21b423983411e820d441bc82f70b2a05141de82a11f5a334439f856f1a3a346448a8de11bca22b459a8d4f1c2a359c4dc8aec9c2b1e545aa90249a9f2a6c6a78a949bcb13841318f8d1a9e2a6a6f0cabd156e353e3db878e9a332e1c39c8cf194563b6c5174ce18afe3f2a65ec527174a135c6d58b31815e01c22e2c5c5166201c2429c85315b9326e111832099330df41bd8008985b0f741e54c0b9c2a2ae45008505152d2e967828f4a82c305842ff4b85940a1b044fe450f8a1e408a1bbc37706351bb6376800897070ddc004407595e22ae43e18ac480e71b04574407180e201d4039800896ff2bc45008ac514aa29b455c85b319c2260a56bc4610d050766334852f0e8201140ec82028dc71b8c3708008939316cc56349b394ce29f45278c0d13f526be51c891f8e6e2baa480ca47153e297c54e8c0b187e009247ac525172123ae32e8ef2919b14a470d48c1804a2d4402b48b59e363782133c78b04ce1e3a459c2f51709228627f85e4911b19945da487f8b663a520f5c1eb16f616341a2877c90f316cc7ca48478f061f6c7f8482d8d461aae3bc86110ccf11bc5ea45eb8ef202c4715422d845a2bb22bbc07b0721144e54f8aa7148e338c36187c288e311c426944f98ebe2272212c4d309ae11c437942f1918a230c4208b611d350a9e0c185130bd5093e2d18dea83a71a6c342402f8d7e2e0a00bc6a31bc9005612782a6801b1aa4678400b8f922efa004cd1909f200340058009084a005439f8f51002e1cf448f873b1eae1edc3dc87ab0d86233441688eb005e38bc459863b178623644108c2b10f215dc7e5402f8016003400481d30cce002c004800d084a005439e891f0c7a005c39d8f570f5623ac3db88cd0f7220b449b88b5135e1cfc7a8802f056632640dc82c915ea236c74988a0802f26bc00b88cd05e21f947e342f180160024006866705e220b435581d305b61cec7ab82f1105a0d7c0e9800b0012003421280150e7a3b2448f46ab8e763d5c00b88cd001600240068425002a1d044d9873d123e1b0c35588a10cc64002355c73b1eae0bc4416835f0e7e3d4466d8c3d19790576085817706ae16d405f8e3f02b9109e64d862485e31cec3558017119a1fcc39f8f510016002400684f91eae109c6a2876d11420b1417b82f103a626cc4d780c10e7a247c70f81b911660ae443888210e72015c76c89008f87015c2d98d4e884f1cf421386611165109e48f8f57002e233439f8f51001600240068425002a13e421380351abe21e2213c91f0e7e3d440058009001a109400a84f9084d1aae39d8f570e7a1cfc7a8800b001a002400b88cd0a4e14c44598425002a13e448f84279f96272401ac5b31905005e39d800b0012003421280151eae1cf448f86c30e7e17747ab800900160034212842711661cf448f8f510b5213e401a802f002e1e2c31b8915182a2e1c29a8741114230a44d940178e7e3d447ab85a90f16245461c8016811b15f43558846802f1cfc7a88e5d0b52002c004800d09f2023400b878b07ea24545c384e30c422ce4333c74111e9109e39f8f51001600240068425002a1cf448f863b0e763d5c36187c2884b1cfc006800b0012109c43f88b30cce00bc01a852b0849109e3a089b31ea2002c0068009006a00bc43f88b311822b5c41688cd1202109c29a888d1141109e005800d0012240401a802f10fe22cc46088cd0cce2b5c4168741136613e4213873d093e3f2c39d89c91eae15943dd8ba50a4122367378c2c90ff2b5c3a0800d001600240178e550e7e21fc450852f16fe22348048e8896ff1cfc7a8873d123e0fb43a089b315ae20b439d8f5706be) (q (ReplayFast.packedGroup 6 0x10de3cc84368b270e3439c846507220e3439c8a2f0b263e8c32486ff0e7a28d47e58da510fe28c22c9c38d0e72198439d8a3f0e7a076c1c8838d0e7228d431e838d0e723f2c5188a3505660e4437f8da50b663d6459a89170f163bfc3db8a291a8a28ca2a3c8290a8914fe5a98c288a6b05c42ea45318f7219521c8c38d0e720e4451c45238e762bb21c8cfff071a1ce43988a3b0cb61f8c35687790ef60e448018b6887231ab43f1877b0ef2196c2918ebb06863cac1c88c6a8a471ab43f1865b19662f52151c26f04960a8a289c693041619ea286ccb51275125e1458496871b3dcc08742f18b463092176c77b0efa1ae465a41f98b92172a087caa90e7a043a0bcc6f518ba35aa087caa905e22a947e58aa3021e07e4553838d0a1a2a84508863d0e761cfc3a08aad1a3a17bc3db8c8881c70b8407280e302f20bb2286c9111ffd0e3655481f9154e043c5088aa305e22a9453a850d148e3d8c46d8873071a1da2286c741155112fe24d85d483f3043c7e58a9f15460bc455281f90f4e1f643f887ef155a29d455085a319b2245461e8741071b284452385ef0b7d07e67ff81f90e8212fc0878aa30bde291c39f8a9d14223f2c54f82f1145a196c35682c91fe21cec402886d17fe35d41c644bf94ea1cfc54e81f9021e3f2c54f8aa305e2291c516865b1fe21cec7fe835f071b30fc5568cad0b661e520fcc73f05e22a947e58a9f09e62a740878a11154607e4544864307da21e43b441f9821e3f2c54f8aa30a6214d42918aa10e8227cc3458a1083230a9c0c1853f0bd1043e3a086631ffe0e3425f86ad0fc6043c15082f71d46261c2d3410f871a3ffc25f87e319a21cfc3568a470cc63f2c54f8a75021e14c425c8c230e5a07e40c8410f93e62a743f18aa11efa168479d8fcf155a297c0878c1c897f0e345168fff148e3f2c54f8aa70a2629d42c98ddb0a8e3ffc516838d154e144c53a8593097e14322c9ca47058e198c3f2859303d640041af87b9120114367ff838d0a2629d45168a471f962a7c6ed850d0a8f0bec805873f032e1f442a380b9109a2ab2286cfff071a144c6ed8aa1148e29d47e58a9f13e633542d08f3b18ca3f3c55685630a1a297a289caa715463f2c17b87e7130e1cec39f900b15423df45568a9d0f6e144a1c6ca2d1ffe291c5448b5713e60b2c4f98a89148e3f2c54f8aa305e21cec39f8aad153a16cc1f68e711d520e3463f86ad1aea21b453a4b579ffe198c7e58a9f15460bc417d873f153a1cec5568cad16ae1db43d387e3129a18ec5534b578cc61cfc54e8fcb153e2a8c7ff83ed0e762ab42d982f1154a13cc3af853309c221e45c3863b122a2a9c81586ad0542169a178c2f11ffd24f66dd878c9203291c39f873d19c63f2c480468b8bde291c16a8a4713e62a745ff8c330c650f4634d8d3e85e30f4417884378d462d543bc814b00be094438a8c3087a31f443f18aad154e33e435190490d1618dc21b87e505e231f43088b5707a235a45b2807b092a32ba345c7e515421f8c553868b094610dc3f38a750fa22ab43d382f1127a26fc3308c7d0c220f445b28a5f06b2195448a873f0e7a1d0461e8c39153a2a8c5238beb1b0218825b2cb5720923cac2268dcf092a0e44189468b945a1cf43454b578d123f744948f2b0722373a345c4370fca2a843f38a750fc62a9c3e88aad0f4e0bc47e58aa3153e151c3c58915122e246448d8c3900a6232c40786210e1206cc13f828b14222e8c4f989c116ca297c2b1856f9e56373a21bc73d0fc62a2455387d1155a1e9c7e58aa3153e1b0c31d894d19a90bc639e8fcb15462a7c7ff868b15121cec39f8aad153a0bc43d387e30fca2a9c2b7803485e310dc39d8aad0e7a3f2c54f873f153a16cc3a0868b1ffe1aa402e877916761dec65a82f10d120c948278a5f1aea081c454883f061510de39d8aad0d163ffc39e8fcb153e2a8c50884370f331aa43bc8b3b08de005a21bca890c861e9c3f187e70fca151c553879914ea0a2c3618436966f31743c5495b9bfe0a9a345cfff00ba016c34545cb8b9600224a6cbc318763a1a079c671129a256c30883df0e6e2bcc41d857d1be603cc6e7495b92b6184430983df07ae06bc0d5805f00e202bc26b85911ca1256e338894d9ace394241dc6110c263f7449487919ad2125434246dd8dba1b7c00446a19c722112345c66100dd15de03c85768cdb2cdc62445e38d0a125434445978d0a1a2c233844c8b2b05c400444bf8e7e3df2203c37f1d210fbe058814b09ad007e37f85dd150e407400f4331962631642318b3e815319b451f859320322ab439f87410a563fc43f187e712661cf40548041012e01e425f894d09a502a680c8aad0a5619b439e8a3f1fe21f9c54387e315da1e9c3a08a590e7e2af42c98ad5140a02a419883ee85230d4418e40a995aa060c55e80c10a020b1c4d0895b159234743198c65115222c45c3856b10ca21cc40788c71c860d740548f86832f14d4020866d185e0a44008819700f2101c60a45938fca14c47f845478fca1f4455085a3155914363e88f2687231cfc178d0490b26043c3bb87d10f4e14342b18d1d07223df480d85370e7229d45508a9f05e227ca29bcf7d13d228cc5188a2905e3060c17885e4872341242c9810f0fa234743f187a70a1a158c1c88a2d147228cc5188a29145e28fc27a85370a42) (ReplayFast.packedGroup 6 0x26bc05780da838b3a346f740af8d461a6c0e280af0d4e1a3478d8f890e7e10e42f5d06f15b910e600c83331bd2006431585c50872130a2e2c6c315a62aec54c8eef1915130e5388a5d14ca341c53044398d8637a421c891700a61cdc81d8ed7145510e63c58b0d0e7e1d044a841c5816a10d20a4c4c30d41045e08b8070827f06ac0e240b58d4e130c05a800f197a412205ac0b50d4e1a943798cef209102d635384c31cbe156c2cf85bb0e821cf47e58c9f19de397c0a086a70986386405780190d4a1a8c34d80b51bd2149c6af84bd0c0e1cf43d387f301e6104c61b90430826245439b8c3d1bdd03ce0798a3e815f1a9c72f8119086a412478d813f193e33bc65e80af1d5a326a09fc13f1cbe04643538148886b1a8c7c441499e36157c733868106460c847bb817110ae13b42ea413f9cbe046409f8c9b0296156a09fce5f02322dc435386a30b8a04fc0388cc5029210d209fc5c50892158409f812100be10e403843eb8a5a3bca198c4df0bba16845ab8f9c816f036c39e83eb0bd62b0c05b8a39123e14bc2f58ac310f200641f5873d09f215f419845eb94721d04529886f15020b1c1f5873d0a5e21ec44c8acf108e2bb439f8ab70b6617ac5938a1d0b7e247a2f5c52f0f4e10142c3885109ae17ac70b489990f628e43a08a5310de2a042978b3d152a1cf456c8899170e24542908aed1fe21f4448f487b90f6148a44cc26312a521ee4378a8114721d04529873d0f0621ec3d384050cc618dc56c8a1d0e3a2fa4570487b9502294c3c18a39058e1cfc55b85b3164e198c50e4879816215fc26b486f947221bc48f449d8e7e0be424e486f8e762bb417c852f167a2a5439e8ad90fce1cfc6998c9d0eda2adc5708ac30c6e0fb443c84fd12222b3a1f5c52f167a2a5439e8ad916ca401c5a98aeb113a2b0c1f5873b0fce1cfc6998aed156e2b8426983ed10f2161c27e8ace87d714bc5a98aeb113a2b0c51c874114a62d9450e82c9167a011c1f5873d10de21ec058889916f62a7430c8aa10ef522663d387e50fa22b3c57685a3164d21be5b28a1d14721d045298b3d152a1cf456c889910de2cd47668f8d12a522665408a53143a0b2456c81b9171a226257ac325192912760c78af51a52127243dce9710f52d9629784d312e2198c7878f4d0c212d5e00c8ac296a71cdc51c4b3d8cfa036a593caed15b2294c78988af164330fc5964af795ee0d0c5908cb70ef12bde3be859119fd2a9e29784f90afa37cc0588c94954b2b2c6cc8ad48e5719a417b89310fe20a8429581d900f61caa4f5c1810bd1234657388d115d90cb619689eb144a0b745214aa394520d7c51f4951949a37c45244011802215847f48f5c8023004403c8b2682c70ef41da816312a113e627c904891a32a6c4688ade9543051c57b44f99542327427c8f110ebe37ca27cc4f919392a862be8aa11d1e134a550c75f193a412254fc5e918aa30a254ecf27196e1ae475c4a898fca07aa53ac6c32041284630d8a29140e28fc6d289f386be3652377d03115b90b9e17389ef0dde27a2173c2e705c20b7450642e794520b9c503432d9c9a0cb451449d98b4633624c3c4311e4925b61f68bd917e9256e50a85b3144524065bb80da91ef387c5174887898a036a2c5c58b16d121b65f88587181e386a414ca07145e2894513853f13d11f8e03c80770df91e665198a2713b228a204ec09d00e11d563aa8a588ed328bc5198d2114523f3c4f4472d86d23faa345c58701b5199e55985b31581193e356865b0fc61aaa1ddc6670ef10e3651f89e9145228c45138a2f144a16cc7e742a38b4e0a8c309437b831e1fd41de429985320dec1dd432b8b0e3022194c35506ae0ca419543078516060c35f802f110e23bc47b88df101e19ec1838e0c81b70e3439c873101b628ea2f7c6c11985172e0c182d112b5172635f85938e862b6a1c2c5e5070a17822b2c68315c514de61a867a89eb1fb43c044659f7e3ac424a8d68872335546f540db8e7e3ffc1c8838d0e7228bc27a89e909f6119450385cb146617b406d84370f4e1f9c3e88a29147e0a2c0c18593101e4124706894514620d6419285650a6e289a2c9c8cf0bca15948248a3081b71cec1c687390b9628cc2f68593146e13d42328043145e27a427d8391147e1edc37a85c9122a24644528b87119613841f19049146215946348d6d0bca127c7d180db1c06108a2f6ca2f1a4216a400c8a3e8b971cec2e54593871a1ce451784f513d213ec1c886ff0b25172e7ff87e503d60e3439c8a2f147e172c1c68739145e13d44f484fb08ca281c7ff87e503d6289c51f853f1a55164e32786610bd914fe06082d5185230cc6a14465871a1ce451784f513d213ec7ff83910dfe198c2c98741105a289423281eb144e1cec51f8da306d214fc2e5c59f0b6625b45184465871a1ce451784f513d2164c3a08a2501823ffc331882d146e0e4451984650b932cf437a4593871a1ce451784f513d213ec7ff83910dfe1e9c3f387e50fa228a45198a3f030639bc2d48a250e963f2c6d28a3117721e2a27acfff07221bfc1c687390b26281c33185bf146617243e88a3f0e7a13d22e4c6630b7e334439e882d0e763e422dfc7e5200113d61c68739145e3f2c51885b307221bfc6d28a3505f63ffc2ee84f50f6e1f0c64180b91f46065c3f38cd08b270e3439c85931a55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af421a8c1b0fa61ab454e8f31144e33f43a28768886b10d45f487d30d0a24a46e68c7d07ba19ba28ac0db062628c452f8a3d0a0e284451d89e9144a28a45048a07141614546d28dc1011628ca189ca5f147a141c5088a3b144a28a45048a070032023c51f8a0b1b4a370435e869d062631f252fca111f9129063a28a2e8a0f29045088a3b13d228a45128749145e141c0608743147e22643da88c08a2b28a43da8a070a2a1cc42908a2d122a2e5452ecfb10c8e37143568a3894b71d0c51f4a41942228ec4f48a25145228245038a31003228fc3da8e0f0a0e33345198a4110e6241c3988c75145a38445154a41944a27a400c8a3f16b628a2508c73d13d228945148a09140e28d450881b9145a3f2c518873f145e030427d873b147e22645c480569423281c5128a3513d219f45158e1f1b3d282e4f48783113228a451287b51b2a28d43c68915187a2cbc70749f394521e0c51c87b9145228d45128a09142127b63638b4091ef289451589e911ee281a4d5cc2710bf3174743485b90b6217a49ec7ef0a4e1db22dac5b5017e138a479c36311e522ce0598efc8dc712c413e45998dc6166431a427d8fc209f237ec7251a2a1bf241dc52f01b511ae23584ba8fb707e43d247d98bc2179422d89aa81171fa404547c58ca6023a36ac6d516b916de2db83630f1d16fe0c787f51165067e0cf81b082db1cf40b645b98b722e2a0b6c16d01b50d9e1b3883a82db1d040b641979f762ed20b6ca6702da282c520819714d6289c39d8a710986296c2df89ed0cfa297470f8aea8b7f05b429787c50cfa297c53244c38d861ee44f94197832e289a0e8c52f100905b6575874102da289c17d89ed05ee296c5338a41032e29ac39d8a7108261ee4361893c832f193c5d1416d8e82299c33e8a5d02da1e9c39f8a61032e1f643f887ef14e2104c0948a64832f1cfc530816d0f4e19f452e8a670e822904535819714ca1f6c3f985bf14e227b4361884303a224520cbc67d0e82290439d84df14d6299c53884c314b6065c66689ec82db19f452e87411482198c533876d0e7e1cec27985270a5e29845388a6513da01141f68ccd02da296c0d984c316da29aa537c56914dd2d5e62a826294df1684631826294c7149c49889b514bf011c24e49258fca161c29384d30efa36343bc47c58f8a193c32d8a6f100a14bc6a547c59cca29ac533873b0cfa1cfc261ca710f6e29742ee8a61098613f45378035203e298a0cbc7c50e76065a3e2cea10b7e0bec3c18b650a5e39920cbca5b14e224942df8a6516ae298c533864f14be24545c3873f14c2098c52e867d032d16fe5ab8a6314ce1f1453786630b7d1f163b780db20121f14535873b14e21b0c33e873f14ba29845dcc63b12992d5e5338fcb16ae2dc45138ba38e6e29ba5b8c52f10f213e4553889d1be62c4c55080b318f92d963fc8ef096af14bc00c901f126229bc53586630cfa1cfc6a284c293e70b6c4f94a5f8b4626ba0cbca5f0bba1cfc17d873b14c2065c7748a7096a71cec83f8a6c966f17cc70d4b278afa39dc44e8f5b0a523b4257cc57d1f6e3562575c73f14c12b865d886ad16d234c43c081af19691b2e36583610f1924961ca89251df21ee43278a6a958f28ec52a884d1505200628d8ef286cb0004400882706ca33b255fce1b0b0e02c46d58b7b174a420c056410982122f7a551c7cf15f1057e27e815e953f1f3c72044c78f9e131a53ac7cf17b5072e3dc81ca908f211c5f148af8f0622ba4a9c501153d1ba63dc8a7487231eec1c845cb8f9e172a2a7c01918b1093e3dd824e8017144400540e18a02038215ec5870579061600c854e82431ba434141158ea20612038c11500e1046e08d8070815b02b403840d7824201c204cc09900e102460488070801f003c06b486f98ba304a21ac6a70869214e058858917ad1a9e05b80da8d4b229c66045c595862b1c3d58ac881e731cc42940b78e7e0d9c20a86630d4e397c351869b01e602dc29780b105f61cec7a3876d0ff23b8c39b8af30b8a2b72079c367082a198c05786a71cbe1a94351869b1546254c2c4852710a2135c21287410e76051c64d8405141a21bc0794aa38e822a8a557c737158d2a8e55184f306ce105405786a30d361cec3158aaf159e2afc5658a8f156200d456a4aaf8d361a8c0578367082a1cec3158a0d154613cc5708ac315922b045468d07155d2b8639b8a39147e28d45158035145d2a8e1b38415015e1a8c34d8aa31dc61cec315873714192a8e34d86a3015e35441b384150cc61cec54287f90eda24cc437cff710de16cc1f4486f915e24545c3886f1546141456cc73714552a8e39b89e8941b2bac5798add158e2a645018abb13df141401a44158cc610524d7c78b206a3f124bbc0b713fd0d9e3a080db0cfa1a6c3528e5f123a254c39d80af0d461a341b349538fe61624293818d1c490d9e5e7862b06ce2bac5798add158e3e7c54c895315a50d9e3158bcf06ce1cdc51c8a311b4a28ac51989538b462cdc609491d8d461cec34d891d123e1cdc44c491d880a015448e89531b0e29f45148a0d14860b246ca495385b2282439b8a111469247e8258af291332a8c512487b816214bc07b486fa05a41442718bf5018227c2428c5891979211e4bb89ef141a0b5452146a18b6629241af8a7688731b0c62440af8d463e2439e86a30d36) (ReplayFast.packedGroup 6 0x277c32789d70512020c7144289967a26ec2228b3d13760184031804b00ca0124026875d13aa02044ef864f13ae18f439f89c30512213a041c7b7010507862d1862881070184031804b00ca0124026875d13aa02044ef864f13ae1b0c31e8e2111e230e46248dae81032cf439f89c303c2275c60b806100c6012c0328049009a1d744ea863d010626ec04089cb09f6341c5378e2881030184031804b00ca012402689d507da021404080870e76278c3618e2110be23c44e388951f963bf41e6840c89f715fc4dd42c98d86217a0f0c1e1136e0184031804b00ca0124026875d13aa26b427d88111376190c164873f109d0b26030806300960194024804d0eba27540f089b7135a13ec40889bb0c86226c42c8daf00c2018c0258065009201343ae89d5010a02041648ce490230184031804b00ca0124026875d13aa020404189b50e7e1d044d28df9138626c406081b910d113ee40889b50e7e26944e184fb0cfa26fa408c741137636e44d8806100c6012c0328049009a1d744ea8e1f09ee13f44d289bf14c6272a0f7c811112107860f082cf1b5d07863d781e103de1d044d8835f181d07863d7806100c6012c0328049009a1d744ea808501022214440885516c21cec4f188510e82069c4d881b903c12146030806300960194024804d0eba27541e8894f0e822f4c4d847af8f5e303a3dcc7b9181d209639b89de8ebb1cf437bc9db0d4b1ccc4d6457f9396111627e8db8882b097c0d440a9a07a1112046c0af16a9007e06d808d003e02a420a875d0a3b184430983df035606bc428805e882b0234293801f12663bc2054c415104a02a220ac01f0cc60234499893c816f06ac0d78cbc811b1cf406d8bd901522bb40468ad5003e2b7c39f8abd0cc602dc20a86130c2228fc54d81ab035e0f341eb83df1fe218ec02f86f70f4e2cc444b84d7119215fc65b8ac8811b1cf406d852f0e8228fc56f8a0514b213cc56a84c50a3a14ac5ee8a9b0d4a230c4408c33150e2f7c0c1873717ee2bcc538864f01522efc2cf808d1a392b2656a8ac9199e3a02619ce590e6e2bcc3278f3301511a961f686a498632edc358906c83a71b640e94b0b9332255458546e38fbe1e9464c86e309620a7c1d58f050c0530be32f8eca9857124c6b48618978b0b2c5e28982982f1eac6074c1593961eb4607c73b13c530263f68d328b37017402c859a90d321a415c457f8032303c60a857f18122bca60ac019011e305c00f457f8afe00646078c1518563f2c0548f1b015e06bc2ef4c2b80323fea60ac0190ede30522bfc76f0032303c7d58019003e15fc7e54c0f8e7a3024607457f9e3615fc73f4c2381ae0c8260bc663011d305600f8faa9807300c3084c0f80323eaa604c57d01b50a0e1418d790abd300e326808e97ff343c5bd4bfd82fe02f40844bf5806202720cec375208e110c0ce4beb93fe177a5aacb5517692f8e42285d50aad2d56328808e925b091c5c547158d462d544168dcd0ef21c543328be68d53110c354858112592f6e06d8f890a52161c6d549d38ae6274a511ce87161a372244fc0ad09b10a060098b8a830b00640c2889f050213e47da489f8032007c0b6901f0e821fe64198b9c8f3f09440a3805e8503177c3a0801905021e7c3fc857d1be62a843bf479f8bbe3f743a082810e7a1cfc2218019193a1e7c78d84d7113e1bcc2de479f835e015439b879e850314743af8c9d0bbe3f74140852f08860064542889f13fe1cdc18949ff835606bc02f81170b79227e2ef8fdd089200644bd8923113e1a1248ec11716623da473b48bf8dbe1a1410a8e268d431e2c350878c904b1cf4353479193fe2a045298c0d156d1a8635088be8817248c03d8d68850f18f448a89171872014c7b7828710490cce63e86a3125218443c88688803f2cf45ec8bdb0e82296451f8a2305921cfc56a8a9b157a13f457680a90c9212ac199873d15be06e41f6891d003e18642ef83cd1a3a057c205401f94462a1c1458649034e24a40f1868510aa1af4478801e87a7135c26980b116260f4a199c0a901b63ccc1994bdf9212193c80e4bbf95aa2bb480e8bbe97b710dc5768bd98c9e0cca5ebce1d0df510de37f80a9086e0cca5e3c5271b8621445d244378fca2fa421b4ba38e6e2e725c5c6850d1212542264b898cfa3f2a590ccc70df5217e42f8708955b32747e5437f86360e041bf800891a301742398c16845b1e0c1598a29146a28bc5188899140e1ebc590802481531d044438aad0152149c19987e5147e3fc43318a890e7a249411640a9910e02a43158af315aa2ab433e8ae70e7a2bb434788d11b1d02a656a8aad15da299c27c873d15be2e2451180a90e7e2a6c55e8d1d16cb18ec5b24b8995be13e456a8aed14ce18f439f8abd1a3a19f454d8b6587da13f46474b5d817e02f45854b418172040404e4b2f9d32093a58ac97715862b3c55b8a3914a63f6c3194aeb8a5e417c05680f694cf1cf4291c52314ce409458a4a678e763af2291d0250a45297e7cf8adc949f294c5288c53149d282e5268ad51b2e2c32504c6d90d091da62828c2a8c831ccc51445158e9a2bea283c5030f62320a21ac3ed0a0a33d2035c05d0d6e01aa189c31314be28f45038a111476141c51a86411452289406d8515147e10d462488db166a21cc4818893144e2a743d387d519fa3ec221aca3d1476)) (q (ReplayFast.packedGroup 6 0x243c5f140cb828a1cec00f816d06d21d0439f873d00f623e41148d09034a2a1419681b30e6e335c6c9407980421cfc39e80a71e3613e439d801f0e82136c269875f0ec61d9c29786171c0e37542cf897b0abe399c0048467089e05c40b2879f0026393c1db8413172e0e3c196879d12361cdc4078798809b258c30840218e7e1cf405380af00f23c6c0108be30886033c2ef816b008e017c39d801f0e8224a40d8868501ee05b402685bd09d63c7404d81390dba21ec3fc404d803e1af4023897f0baa032c0b2864f10f6013447b8a3481ef0c5408c85351fb101e639f873d014e02bc2ef81450e761d040d7824b048a06b412886850d122c6c5bc86bd190e308c00f816d06d201e46428ba3186d01e67e680f70e6e01e41678a28828b1cec00f873f0e821cf469b814514ae193c52986c303b205b411680a7203e139421b8cc91236203c80f8b710ea908b639d801f0e82051452b864f14a608b47e087b712222932116c7410e7e292439d801f149616cc0ec8d37028a295c3278a530e7a410c48a8b87187208b452687e5167a29141f6863b1db6293c5f48a46845b1d04525873f1492051452b864f0e76007c2d9873d03b2410c48a8b871a6e098c59e8a4483b31d040a28a570e76007c3278a5303b21e9c7e087b706820bb452641d98e82051452b864f14a61cfc5248d370e76007c06d867d1512291452689511e890626395893105ee0a8436f852b03b105ae5f581af0356032c2aa805f16620272054c73f0e7a2e2c34283670dba02a48418148828b1d0416c4079803e104c07b82d900f22b6207bc737140d01e683786430372325c6c983ed10f901b63f7865b05fa01e439f873b01ee123c2ed806c81ef17dc0a288d11fe6017a036c7ef0cb60bf403c876d0c9e123c30280090e1a09d4308861301ee166c0368be681ef1cec00f816b01b20b1439f86bd1e0a094458e80f71442295c56e84990c86325a07bc2c50e6e08b417940798a66011c3f7873f0c9e1cec03c87e3031213a43b280f70c0a1804386836707a218444948d690d110d9e2b980a682df1cdc55d416b94561cdc54c40f78e9e14cc023849d031217040b8816f02d603dc1a7836689d306243f7853301fa1db4389816f0c09139e7828e60897f05ac25f4437949a290c3e787c714a6193c52b440f830e034407c43ef80f623e42fe437f8b86171c00442c9a0261e0414f8cb6838b1914609402b8d7232dc3be402792d6009c01541118a521f542ba85871dca134c1f78003069500b6150865715c1009e013873d1319009e4b5802700571ccc4cc40279b52009c4d0873b13320dfc088863f12f218e44ca802713421f4c77b40298c2a06bc65b40278222009c4c2802b005200b42d984e9115a2cd45cd8991038a266431c863f132a25e40f7c69b11fe036a0e2c027130a00a401685b309d222b459a81ef05922652088c1111332009c4c2802b005200b431188d9104213a439d85b313410446398897d0ba6140c4bc84f302223bca013c027133207144c484ff0ba6009c4cc81c5131213fc00c89a1005a00a42d484e7005622b459a8b9b132218fc4bc808d01b50dfe397899c838b009c4cc81c5133a0dfc20789790a06174a207c02713321cc4708897c86ff18e45a28994838b009c3978998804f00644d0861b0056009c0168fcb038a149c77e8573079a0b244ca86c306fe259421b862511b220345c889790a0a103a272c7e5155910de31d8b9112f10dfe088802b0e8235144b5896f12ea0b1c37442c98c9e267439b896a838b186c7e58019134204444c485a9038a22b45c38b35122a07bc4ca82c912ca14046c1802b005a33dc4b542c98a5e1d044b78805179a25d20f7c02b005a1b0c31341c5803226844c485a9005200b427441118222266431b802b005a196c3308995038a26240f782c8838b04444cc866112f2196c4ca86630c6e00ac014802d0e7610dc361862511b220840e2897d1abe26142d984e8859325e427e8d34838b137c27b84e482231ccc4b540878bda28ca042c2230436046c088844100bd020603b807906fe05a2032c7eb1a66036a031c66b1d9501360b6804d122a30f439b81c480c3272455d404d961a25443c5404b8b42140467b4049935a209435289db01b601244e3901f09f215f464e804b134a2a9c2978b711e561dd46f983d3090602b2025c66913861a944ed8049138e036c64e87e51396407c4db8e29199a36ba024c0db0d4a276c32789d700c2018c0258065009201343ae89d50e3e278c040863b0cfa26ea040c66913860204030806300960194024804d0eba27540428087059119a63528e4481031a944ed8db900c2018c0258065009201343ae89d50d4a276c33489df0c9e275c3dc89b70e3e278c3db89cb010226a471789bb0c761b0c80f89c710fe24944df471f8d4a1cec4ed46698d4a276c60a86a513b602044d487af136e305c4eb866905ee24f406d46f78d5a2da4195457f8a361c7a27dc529157d11ce15082f51b65111628d86651de51036038805e85332cec79542898a523d1c0588ba484fb2fbc80941f9896e1fd414c837d03f20024301847304f9020e32f8bb081031bdc06d808113be020c4e589250102277c04189cb0fca1d7455689c700c2018c0258065009201344ea864f13ae1cec4f186c30c7a021404389b70f72217c6dc40838102) (ReplayFast.packedGroup 6 0x1bbc0dc867d008e127404b8abb00c2297c54c84991406141421340978372007c7fa87ab0b6625dc54a8f8d0a0a39cc3c28426807300840ed873b00221fcc2938145003e1cfc3a0873d0cfa1a9c023849d00722a445598ac10cce27ec060850500ae14fc3e18b8702da1af448a8da7178d00e633e876d0c6e00440a2873b003e1cfc0dc804d00f22adc54589f50d860b5401c8621028a1cec00f88db166a2164439891703ca079c069878d034e09fc0b683510c320ed41ef8f2c80f316cc78f8a8d158627dc66086c31919013633e81db028a1cec00f873f0e821cf402686c30f7901360dc8f010f15008649285270022051439d801f0e7e1d0439e8021143a284c0b18a151432256c15289150cfa2e1c0238a0f086a12744f340218a4e1fcc77840118e76007c39f873d014e00443d3804d193a02cc2938021080a01e40b182f7012e1db20b1ca1d0f56288204bc73f0e7a029c6af80b280f302cc39f873d014e357c02680b3004200443d3873f0e7a029c64e873b0dde076c04b9007080a058c2938cef028a007c3a0876d1dda0b145b7859f0d4e1ef403c87ab0d863a3424c8c9682c7357c6a240b380221e9c39f873d014e013464e873b003e18ac5ef81890326058c29782f903a226d443c804708361a7c45f80b30012134c0c38eab1b6e3c6a0c9ca210f5a285a0b1c73d0e7e029c008873b003e058c3d689f909ca051439f8ab10e7a387c56541638e7600443d3873f0e7a029c64e814515ba2aec7d08a030372025c54c8643086a22b459a86e4812f1cf45c4404d80221cfc39e80a7028a1cec00f84f9009a0d9c3158bdf02c624c40c98abb15a63e8451082bb1406140433e8add1532190c04b419389f2004439d873d0e7e01341b3862b17be058c49880a7028a007c3a087ad1562285c15f822b11b621cc0c98787053e27e415dc65b03a10a7e06082d50575064e1158b35122e1cf439f804d06ce004439d801f0f5a2b345528acb09f218ac0538f1b17be0a7c2bd8ce10f4e05143ca872d06a205b4761811f067a064a115c0110e76007c3d6873d0e7e01341b384f90c562f7c0b18931014e1d0411584e58cfa2a3a0b1c4f900221cec39e873f009a0d9c31580a71e362f7c14f857b0f4e1d8c3b3852f0a56404c662816280930124585448f80922ff2143c0491a45009e0138049050d119e013804916b910de01380490fb10f6e013804913d90d96013804906c90f460248027130d0ca6013832881c701240714385804e0e121dbc02700920f6a0e1c0270092070a1c7c02714e90e2e013804915450dc60248e8a86d701247dc434f804e012454f41098092042219dc04910050cb60138049134d0c56024802718f10bce024894285b3012401383708547009c0248b1884ef009c0248e9e84eb012419d426f804e012441e426d804e012469642538092009c725424980922792116c049004e0daa114c027103907660138d16833b01240138d528003009c0004185804e1ff20b5c02700922c220b2c0270092209a09cc049004e208a089c0270092201a034c027009201a207bc049103d013e024804e81ab012440d40cf80922062065c0490ffd02d602489e08153009c0248bf28137012459c409980922cca04bcadd15762a647ef8a0301820e2a026c4f900221e9c39f873d014e1cec3a0867d009a18ac5ef865b03a2025c3b3809909b63da41ef8ca101362edc5a1805f0496404a04dc13d0232044c68483bd04da0e4a04cc0970ece13e4008873b009a18ac32d873f0e7a029c5ef81d10f4e133c3088f0f0c2e1abc5db879f0de605047038e670a6a0eda04bc4f900221cec026862b0cb61cfc39e80a717be074426984d71baa3da2026c4f900221cfc39e80a70e7633bc77e85271abe3da4776809702762edc20240118e7e1cf4053873b0e8200441b38cef1dfa149c0268f691e22047c04d842504aa094c124831b1abe36ac776809904ee069204dc73f0e7a029c0088efd06ce01347b4852719de22cc04bc13b1b562e94841809880f31cf439f83671c32029c4e980090442008467784e50e76033c2a783831c3a06743428443069e1e7c5908098809b0044010873d0e7e0d9c70c80a70a4e3bf467784e50e76007c3a0867d016a357c1ef851d0bbe011c494879f0d0a1bec70e816d173a1cdc3fc849d13e5008639f873d014e149c77e8367016a357c6d583df07a2147449480a880231cf439f80a70cfa1cfc39e873b004213e403c80110d623e5c39f873b0e7a3e4a008c02109f21cfc39d80111cd61842008c04d00f2177c0d7804704a206b4122824b00ba008427c873f0e7a029c39d801f0e8241a41eb84cb09a2026c190809d0196404c3b080971702004406a40978e7e1d0463881d1012d032e5d18f908137013439f873d014e134426583d720d201e42ef81af008e06b4125805d004213e439d8741013640f406b80cb15d60be407d40cb830a404c3f88a850e6e2842026c0790bbe06b412581af004213e439f873d014e1cec00f8741009a41a47b483d70132035c26b816d0ebe14bc2d387f880f3008427c873f0e7a029c39d801f0e823c6c03c85df009a41a47b483df07ae017c37981170232044c26b81ab02da1d7c3b3852f0ff209bc15183931a1101e6010873f0e7a029c78d84f900f23da41ef83d70c1e109402f875f0ece14bc08b81190196))) (q (q (ReplayFast.packedGroup 6 0x155c2cf88450ef20a0c1ef84751cee22747ad848d1baa147c2ea4283803228fc06d857d0ef21e9c5bc83251f6e3cac514907b144e0d646bb42498e6628c2057c1ff0e6602bc518422b8c1e136a057c7330e5e1d4421580db003215f42ab855f16f61ae405786ad193a04ec212813509b617cc1ee874b0e9a3e420ffc7511f110796361847d0f1624544898c3911be187c23f899680e7299c03941d18e9640920c9c66500521fda0c4cae3146e0b34528407380e62b8a0b7c6c70de1058e182834302c605bc0d887c51b421dd43bb8f2b0d52184414183d501ad05be5368da10eea3cac0a2816f08c618443a5808e82df3cac6d0877509062b8c3a68ab902de1ddc2ab416f868a36843ba83431e561e9c00c8af10b3e1d2c56d808f19b21844037891507be2a5c5c38edb155105165368da101b60514795877507be300c099414581b615f43b781131b9e2dec356814482c736843ba85de828b04d468741338032036c7c481130afa36847c083451e560d0c5d283df0be614a4572411381b62de47c440f395a22ae483885a100322b1205bc30f062204cc116407995722554500808908ce01d202bc2d7143e286c52a404b96ea0ac2010ca010e922ae40608cdb10e22084319805715a23574605401181b601e4008873d15ba008456980b70e76007c02589090e82247c094867d15310046010903b009603cc05b873b028a007c39e8bcd122a2e1c06d80110e6e28d4131867d1455004600883e881e71cdc51440b78e7e01e47fb8aba80971cfc0258a2f00961cfc03c816e80c31b0c5d38d6c80971cec00880790e7e00840a2873d016e044c0b18add15a603cc41d8a03031212640228061009606cc5b6862b141903ce010807902c6044c39d80110e7e051439e80f3167a2a620c4c0790e7219f455540f395a62b742048263170e24540c9806105ee24c40c480f283272b4c17c81891a1a03ca0c4c7a70c56196c3b641638e6e02da089c0b7002201e455740b7802228c439d801100f21cfc0108d1d028a007c39e8a3d146628d45888569016e044c5158f03025222a45c38369108224540b6854513b2242c74d842b146e1af419f8cb082271bfc2b48409136a27a406086330a0222a45c387c311820fd442088c70dae0dbc089854516be228c25640b780421cec03c8a3d0e7a28d4519801f1472341c515867d1de901e603c80da816726cc55940798e82193c03c873b0e7e00440108d1d003e1cf45ef88af122a2e1c0a280b702c60d7c8078a7b1e0602ca0b1c079016e1d04327873b0e7e00440108d1d003e1cf45ef88af122a30f40a28b1502c6251c5658a3314f61c6481f835d018a06f40df82490cfa32fc547416380f202dc3a0864f0e761cfc00880211a3a007c39e8bdf115e24545c3816314f229f413180b282c71d0439f80110042193c58a8079016e1cec68e801f0e7a2f7c457891b101e2464465891700a6245461e814516b6058c4a58ac1146a27ec1ae82c70a5e025c33e8a9109fa39ec64084a50ac60cb426b84c7073602c457a8a6682c71d0439f80110042193c58a873b003e1b0c68e80790e7a2f7c4578915170e02dc7818145187a2d6c48d880f1232245c33e89f1151a30dc49c852f047a0d743c982c7098606f40df80c5012e283c124866305f61db45e883cd02c60dc409c83c3085a032c1968bbc82c70044546873b0e7e008468e873d08ee128c2438d6908622a4c3538f9a816f1d04327873b0e7e00440108d1d003e1cf45ef88af122e014c489883f122a30e461e814512822ac45598a77156e28bc361867d06be08f42618a8b142618ec65f86630daa304c1f382f30d1a05b4308861307be06bc7958cb70efd02ce33e8a72814f3c0c5154097866e394a03cc7e701b601b6036858f196e2da435c877a80db3d7c3bc40218042036a02ac1850195008600887410e7a149c01087ef0cfa196c03c8055201230c414486110c26420c1eb824b015a1c9403684d680ab01e402a80210cb624f4162867d0fde193c2938011028a1cec00f873f0e821cf402282fd0a3a1a9c5db858909ae02dc0a381410c0e38d4258871b0b3e176c0ff8d030366104c15a8fe710e21cdc410809680f3015433e80210c9e149c0a2873f0e82298c498807900c301845104097945e28c44f48769145501e6293802112621d0453180550cfa1cfc39b88f680ab0084327873d0bd50136782803988e2017a010c5270042386c3f2858705da0adc3bc40218cfa0084008873b003e1cfc3a0873d080a00e4331851d0d4e299c38b86a08073008439e873b003e1d044f9873700a9008600881450e76007c39f87410e7a249401082f705f219f401c86ef15ba2acc56089fb012e2a4441980c10d7a148c282816d11822f1c1a88b1e80731cf439f873b003e004433e8039179e0514026806195762a6470f8a028073284c0b18a15143228744f389ef141d00860108a670a4e1fcc3b686370e7600444928145003e1cfc3a0873d0cfa198c023849d0072018404b8079141e28745098a1513de279a04bca9115662b044fd80c10a0a1f0a03cc73d0e7e1cec0a28011124a149c3f9876d0c6e19f43318741003e0084023849d0072013603081b9009a01e47fb4061803e1714377809702c500e60308ea68043149c3f9876d0c6e249400881450e76007c39f87410e7a00840ed80390b8a) (ReplayFast.packedGroup 6 0x1f5c514832d12be03963a6844a814f1ccc01f80af145e036c5f48a37086210bc053868d16f61ab42c88dfb145603940a9c5a302431d1451f40e58e6628e432287c901b616440958a2f12561df40a3834909ae28a428f828313d22e5478440dd94721f2451b8a3f1b46039461240a7814e1dea061ca3f1b4619346e040a78e6600fc51780db014e0f7c5b48a290f9a1de439980db0006289c1ef8b69064a2fa451b856317aa18dc3a68733145224ac0578a2515f60d4c3ad88fd172a20fc0ce85430619029e06d877903e232da04dcaa10c3100fe21580db015e168401f8b8709c20f0423f84e3172a30e4399892b01860b4c51f87b3014e28e4090839502ae026c5fc8175145611542b586450eb6037435e86831b45037625586450f661e2c48b891900a6232c11d800b02a60374143409b8e6624ac05c80db146a2c146d2875b0c420b140d9809b144a0b0c3bf83a500d9055e39980a7147202bc2d0803f170e2e5406182d3147e1ecc495842b01b613841f18d39078211fc2718c390ac632dc1178175146a2c1478182a51456244c48c83dd1082232c15585490bca17840488157025a114c08441758b42036c5fc8a2b1d02230c5b08c250f162ca451b40a781b62ddc39980af0b4200fc5c38b9501860b4c51f87b30856036c27083e31a72029c3bf8cb702ea28d47818a2b0cba00a452e8a0682eb1ccc06d8d3102ea06bc6e28a06814f1ccc51f87b3015e168421580db05e60bdc1ef8475139a12d40538a3485ef0c943998a29147e24ac057853d1e56289c83e8359122620fc420830d0616150410380a9171628da179c325145228fc49580db0ac6163c3bb8f2b17d2289c83e8a3706b2244c16bc83f10820b56054830a85a71ccc06d82bf024228e460f8c1d196e09446988a351e0628ac163c65d0c290afe06d87d716b21dec144c58f16d104863e4873301b604845fc8175038b191451541218e6628a43e486ff09c20f8c06d8a35160a3c0c7d88f19051228aa061c0af0b4200fc5c384e109c60f0423f8c3d0e662dec35b86a30d5a04ac51c87c9038a0c945b483451452289c06187430241030e3998a27145228e451b892b015e28fc6d1907d06b2244c41f884111be030c18541c58e661ab451c87c90d4628dc06d8b7b0b2204ac35c86b70d1a24ac05785a1007e2e1c27083e3078211fc2718b95187217743a882bf147e368c4938913122e20fc42088df00a619ec0e2820714560f740618a271e4e0c6c3fd832106e61bcc51284d5018214b44f440c3885e144c054854101850afe39980db0b22137c3be87d714521d0c58281f31f623c64144c3dd0cca17444f441758ea21d6c3a5844a824324ac51a83150f7d00fe05785a10e66036c48a803f0c8204845bd86a30d5a16441a48a3714721f246128c57147d048621580af0b42245406d803f0c82231c43b873302420c941a08b69144e0f7c2c7847516b2127c51f87b3127e1e2c2a086bd061e081c33b8686824302bc48a80db007e19044638733120228e409087c914562fe451a82a51cfa28fa090c5a10e6628e43e48e810ac62d646e78a3f1b461e2a01fc03f015e05d42b584550ac61f341ca89150b421ccc21580db0512048460e907d147e3cac3c589cd0d7a1a0c66b412182ea158c22a80af0ad600fc14485a10e6610ac06d8a39024228ac5fc8b05056e306c39980db17f228d41ee83250ac61f341ca88c7191e0f8c15f87f70cca18542e88aa113d2267c0c18cfa857f1f341ca88f1110a281c68f8ee0856f0f7444680168243245405785a10e6610ac14f84810d9210c44ee8a3f146e048451a429f918e002c0bd8645125623c42158283069e1af43398683146d0a26399892b015e16843468b7b0d461ab40a38a37147210c415d8283145500fe05781750ad611542b187cd118e168439980db1b9e1dfc3468b7b0d5a24ac51b8a3908620a0c51582bb016227a40c1803f0bd10a0e47888c70c8a002c1418c10807f373c3e68915110a21dc2d0873301b62dec356892b146e28e42558927145628fc15d813b016227a4175803f144a2eac51382b7053e0ca4410839f120a0a2215dc7f701b505d63e688c7015e1684399842b0bca17840c1845308f205d44f4426787be1adc23a41758f9a231c2d085e1093e17940c088b70a92040462f8395122a2384399892b02ea099c15d868d16f61a8c3568345146e289c83d80a9147e19ec3a18c1a8577036c65b8395122a231c15d8a3f20f63cac1ef899e8577036c65b8395183a28e47318a2b07ba14b44cf84d5028e0d2a133c325125608bc12a8343048e033c513816b06aa06743448a3682eb1ccc46387cd0bca05d449585e1093e060462f891501b60aec11786b9019e05ac1338a3f183e28e47318a2b07ba2fe429682ab146a2c14363889f191e0f8c69c42bb996e0aec5bd805f07be11d215dc0b102990ae647d890516c2232c133817f0709077e3e48c510a222022072c91700a6071201fc18305a60304319895311622084255882b10e62414072825305723c6440981df007d0ade45b88850306375c1ce83a106ae0cb214fc5b505d6060c196839f06520e82144c701065a1d6c1ab810b07320c32141c17b0659030e065822d06220834107813901860612124c30b0a8202a20ffc18305d63a1462540af8e6610ac0ff80af0492036c2be855f0202)) (q (ReplayFast.packedGroup 6 0x17240058011023602bc05d87d715061e8c00580111476046c05780bb0fae2a0c19380ff0d462b8c346803f0cf63acc185403f8016004405780ff0d462b8c05d8019158a10bc08d87d71506036c5bd809514762554105820f007e0a8c53f40bb81b6002c057801101fe2dec351809502361e9c3568ae915c6164451d895508562bc403980bb150607c4536832706b229a429881011226157c41f88df158a0c2c289842f041e0a8a0f8c00b002202bc07f86ad15d2036c08d87fb16ce2a5c31d8adb147618dc27d8af116f616442158e570e962b1452a81df8bea008205dc00b015e03fc35186ad00e6036c08d87750f4e00445748ae316f61644346842b0fda2b440908c25122a244c48c88df119619ec10380bb14da0c840cac0db0276396c03840bb8016004405780ff0d462b8c346867b01b62dec04a811b0f4e1ab4574859108560c14289803f08aa10bc2298ac50bc213cc174409595c616441df8433123a2b1201fc0af01fe2dec095800b0022255406a86a315c6083c106830501b6164435c842b007e000445a84db158a027c05883d10546025405d8a00823703fc0578b7b01b6164400580110d5a2ba43518ae30d721adc3468955193a3c9c5628a6d086610bc08d83dd152e18ec56d8195007e1d0c57880730cf6238c48b8531150607065b4877c832b3c9c53680db193a2b1451d81990efa2da43a1817595062ba4571895515e23e64039865514d2244c15188df0a25046e05780db01fe2dec2c8811b028e1df208dc0ff015e2dec06d859109b503fe05786370d56002c00880ff14da036c05781c10b0e2b442be8ac50eee32dc51d863708562ed43098a971fba06bc5718a1f0c922ba45bb8c1f15062bc4193817481ff036c31b80af038232dc841800b002215f456287770b0e164451d8bb50c26184454b81af048a0f5c26584d1143e011c190831b0c86192408d83510f362b6c5748af10e962ddc52a82ff032a03fc01041c1815e18dc06d81c10efe3cac1ef8610838302bc31b842b03823f7463e41c181b602bc005801115c61dfc1928a6d0f4e28ec4aa8637176a184c3088a9707be2cfc5b4879f04a204ac09e8a831ed22b140e08ad11e62255c3f48af115722ba403983590b66249c53489130a820b5a0e0c42f086210cc00580111506036c53687a714762554057817515e21f4c574863b0c922b6c50f81ab0e9629545818353007e0c2c41f8883073635fc196403f8416083c01f417580160044536895506b2093c2d18913107e21041248ff882af002c55c8a0101822a0c1688ad101e6264c04481830c66254c4588479105621cc1298d2682a7163c35983d903810486568859f0b46306456240af815e03960088fc881bb231c4628b871082138c5a085488187148461f8b8c815f002c053c01115dd002e3a8800b1f11015608383d0807f0f7c1eb805f012204ac02a400b8e66036c005803f16ce28ca01fc00b0e66036c5198587014e1dfc39980db001628cc2c380a71b9e28dc7728a3f018627a4515892b007e2dec356812b1472368c32280af12221902057c7b1015e0bac3ad890311f6014c5b089810d9616dc1e840a78e66030c4f4800b146628ac01f80af01b6029c5bd86a30d5a0d240a38a37147228a44ab86450f960bac517875b120623ec59a8b6103e6249c52d40a78e66036c0058a331e6228fc4f48587015e1d44215891112ba1de45148a391f320bac322875b11fa23ec41f8b6101ba3cac51380a720f5037606d83df08ea17e406d805b80ba016c5d240a78a86029a061c733001628cc06d85290b0e13ec26986090efe036c399800b1466161c29484d309f618241ef88cd057a28fc06e80b100be1d445ed803f015e10ac5b48f2b048e0bdc2a18689018503763d387b50f022da432040c3a0fe1ccc06d84fb119a0af40618a3f0b0e14a426983df0c1218dc5118915122630e45ca883f0eb6029c3c087ed1f621454329832b03e5029e1928b6918de0c3201fc00b0e66036c27987530eb228ac51985030a2e161c51789e91b56134c26b84fb015a0f7c05882bd0c12183402f8a3f0efe1d343a4895d1222091c51288991b4a06940d98d9280171ccc21585dd001613fc2888a2b01b613cc39983dd1722136465b82ab19fa28bc06e80ac801702bc399842b01b600fc51780a700160f7428d8dfb1eca136465b8a350556037407288eb1471039639980db015a27a465b822f0ac61e9c49586ff0c72039432087d7147e168c15c875b0e9a075a072c5dd0ea20e543a287fa81bb0fe469c400b8e6600fc0578a2f02a61ccc21580af007e28ac07280a70f4e28bc0058a370d061af406e8a390fa61fac28a86d9147e28d43c5863f115503763998a2b0f4e24ac39780b70f16048205bc4ab0c8a245c48c805311961c0c11d8c51094a1a5c2b5804f11d1002e39980af007e28ac07280a70f4e28bc49585dd0ea219c4218842f02ae28fc0ba87eb1472037461286930cea244c48c883f1196314400585630a823e0405b8a2682eb1ccc51f8a2b0f4e14546ce863f115633620abc733015e00fc51580e5014e1e9c51782bf0fa628a451c85150c8a10bc218875b03be2e542b5829e81cb029c3d38733007e02bc517892b0ea21a345bd86a30d5a04ac51b8a39086210bc322815701ba1f5c5148283172a03943ad415792561d442d185a5147e) (q (ReplayFast.packedGroup 6 0x1de4078865f15d21fec0a884ab000e0e5422a856b0476097419d40f1807e002c0108adb02262b142d1878b122a30e431081b301b63e240c58a8316d20ebc1d883df0406134c26d80f10089064635e86cd0ac9062e0058113158a168c54b8a3b1f12008456d803f0856036c4a6878b15722464465818b03220f7c13384d3093e13cc28f85e9030628020c8c0db1e56017c5368147165e215c28f8a008317017402c8b3e82eb163c65b8777202905560058f8902262b140108adb01b6055454b81750ac6164465b858716f606bc3bd81510cbe2d0a0a8c03f00162bc456885a317762ba43fd86c3095601841ca878b1e86245448989171872210402986210a92001c0a8812d04ba08a20bac00b02aa2a5c5788a3b1f12044c562802115b600fc06d877f1b9e1a345bd86ad15c640945748433085e253455c817915a224444ab8519016237546d58971008a2cc4304819902ea29b43a68321043a0c040d1820082f321bc4ec415583b6002c5788f8902262b140108adb12aa00fc21580db16ce0484014877f1b9e1df43468b7b0d5a2b8c81286290ff604ac574842f1912339c489839504ba237c19d82310cf500a63328591005105363328dfb0afe00a65bd8028828b098c652413b8956064208dc6c31355030e0dc80c282273e2421580db0afa155c2cf855f001600645788021011e00fc64e87a70236135c26d85f307ba0f7c5688a9702261a3435186ad0c5201cc4378ae88227036c2be8113027a2cfa08dc57d0abe40bc09d816316f62de2010c00b0856036c01080111f123f24329864d02362b142be90690aae005c3a5813482371d0c06d81450236002c00880210c9a2ba43298a1f14763e2401f842b15e201cc0a6891102aa2a0c14587491572217c4d5849f0d1a099c05d877e829b002c01080110c9a046c578807301b60514571842f08622ba43298a1f0ca22a5c7c48955007e10ac568812109561edc6128913122e20fc0298d6b04761a340a6877f1f0215ac2a0832514da08b47fc41559222036c3d38f990ef20af430484da829b002c5688ae315d2255401f842b01b601cc0908f430f16244c48b884100a615241b6815102f10516005801100421944329864d028a1e9c5748a9701b63e242c38ad1095632dc117856302362b8c50f8955007e10ac3a58a5500ae05343eb8af100e604847a1878b122a244c48b8c3d1082014c0aa854906da05e609683d0829b1d0c3fd414581b63e242c38ad10b222dec65b856315d2011c54b8a9d015e1dec5368a83064a094430c84cb09a21d2c52a82ff06a639b42e58a00823700440108f8908561a8c7f140bb96d23cac5418a6d06b225646a440af81b61dec144877880fb1dcc4b98b1280e30cc455b406d8f6e330a010c0111f1201f400580110e9629543a18af10e9210ac06d8a3b004201c45bb806d12222ba43d38ad1024202bc1f58a97095602ec30880ff8efe03761ef8b6881771e9c01f800b01b61a345bd86a30eea02c40c58ae3029a17bc0ca8a6c815f2b445748ab915e2280404480c118522f145c38a6d122a3e0437a8dd880e3008400580110e9629543a48ab90e862bc406d8a8300e2280466680af169a2b42038c00b00222a0c010842b00fa28ec3a58a550e922ae43a18af101b60fac27d8afd15a204847948bcd158e245405c8c3d170e08f427081b307c634e431a80ad013a1af426d810107be29a459f807114d900860058011085601f451d874b14aa1d2455c874315e2036c2b1858f0afa164465b8587158a2dec7878ad102422fe43098bd507ae132c2688a9715fa06bc3d380dd188a011c5748b770bea0bfc7368020815f002c52a8af108562a0c2fa8b5b187a24547cc8bcb004a167c2ab8ac480fb0254005801100fa287c3a58a550e922ae43a18af10856036c057868d16f61a8c356859115c62ba403980bb1402030407f83dd1de62d9c26d84f315a204ec3db855f00e903fe0058ab914aa28040608ae915e200fc54b8c0b02f22b444888a831f32072c0a28074817700441f584fb152e05e456840af8856025403e801100161d2455c874315e21d2c06d8bf90c22420c02383df077632dc02f87a70efe3cac5b48147027a050c42b85f505fe157c2798ac516fe2c1c460409580223e2203ec01100163e240e480110e922ae43a18af10e96036c0d58c7d1bc6185c30981a515c62ba403983dd0d1a081c33d88e3122e1bd4568891109f601f4830403f8016036c057801101fe1a3435186ad15c62ba408d87a7007e025456d80bb07ba183c54b8649143e07240f88a6d0e861d2c0d28af114aa081c03985371ae507c60058011015e03fc3568ae916f6036c2c8803f012a2b6c05d83dd152e192450f81c90c1e0694103811b0f4e1a8c571868d08561d0c3a48e5715e22ae456280730a6e3a1a05dc0af01fe2dec06d8591007e046c3ba86370c2e068405d8dd3064102ee00580af01fe1a8c356801116f6036c2c886370c2e02ec578807315d200fc0d58a1f0c922a5c6fd8ab90332046c3d38ae30d721a3451d842b14da22d45628433086210bc743817512261fb446f867b041a318403c40bb8016004401f80af01fe1ab45748593012b036c31d863d152e30b450f403f815e03fc08d877516f6036c2c8800b00221a8c35c803f14da065410f403f8016004405780bb01fe1ab457486a315c6) (ReplayFast.packedGroup 6 0xafc541858715a232dc11785630056234c41f89550fa62fc454e832500aa29b204cc35507a102460058f89004e036c2c88b7b057e2a0c2c38ad10ac600ac46c88cb02262b142158be9056e1f4c54b8ae91cf6328a015c02700163e240898ac500422b6c4aa803f0856036c0488a6d005602642c88cb716f608bc05d80be8133002c0488a6d02262b14015810d021615042a180a3004e1e0c51d8f8900422b6c4aa803f02122b8c21984310176082c1978edd15d20a5435f86930a26026413688e511da20bc4c087050616097416c4091804e002c7c48113158a008456d803f01b62a743ea87d70fa62ba40848ae3052a02443a28ab913722a5c3a38b9114aa14b40dc815681233e2406d800b153a1dcc3bb802115b6009c3e98ae9007e042457186bf0e8a2ae44dc8a9707ba00a430c8a1f125231247238a548057009c0058a3b1f12044c5628a6d00561f543eb8a830122158c05440bf820a2b8a054c00b015215243a280f28123002c0138f8900561f4c57487d715061f545368a3b02262b140108adb01b602440848ae30152152407980bf1bf62a5a084cf890d46046a05fc00b024102460058a3b14da009c7c4802b0fae2a0c19387d315d21f5456880a302262b140108adb12aa00fc21580db0ad602443bf8dcf0d1a2dec57186bf18a60f8c69c810900162a0c01f80db07ba0aec59880b1079628041738307143d02460058113158a009c7c487d515a215ac22a87d315d21f5c53680a31476008456d8955007e10ac06d877502362b8c21986bf18a602fc1f1834b1a7208bc12880cb02762a5c1ee8615055619940488a1f1c12061209dc00b00422b6c0138f890fa62ba43ba811b15c604864dc8ca48237009c0058f8900422b6c01f842b01b6041615b8683152e1af45e18ca2817f051c0058a83007e036c21886bf18a602fc15d8a96817f051c02c856b08aa25541f68ab910ae13cc28f8a0102760b7446488cf00a6203c6bf834e8057002c53680a3004e28ec7c48113158a008456d8955007e036c5f48ae301e22a0c19380a9005602fc2a485630ef21a345bd86ad0256051c57486bf020a2b4415d8109952e304c477883f00f2083c18741058016036c5f48ae31cc22ae43fb89b9152d02fe7c4800b004e03c40158cb301b62fa4571802115b6167c05f85870aea3cc415e805f0d5a39840a18ae9157218044dc8525152d02fe00580bf004d00ae06d802b0ef503c606d80af857e2dec2c88be0815322ec417800b0f463fba051c027001628ec7c48113158a008456d895501b61e9c54e8be914da2b8c2198431015e1dec15f8779064a2a0c2b18cb7045e02a446980bb01e2152445d882f061e0c34107820d06ae0e5c02483d1014604da078c0db004e3e240578f31001602fe56881131e2e2b1205dc42f086600fc08582a3020e0f4436781ba8153036c7c487a7001602bc3bc8cb7045e158c01382bf15061dec1928f3115a2044c5628be915c62a745368955107e0156054830b061e0d5c1aa80548153210478b80a8815f002c06d8f890f4e2fa45718a9d14da044c562802115b625543468b7b0d5a04ac2c88ae90efa1afc192814706922a0c4c98e6115721fdc54b89b911a6237c03c820f0cf501e635f842f086620fc46f85130cf60a8c106830d06ae0f42013cf8901b6009c3d3807516f61adc356859103823e6203ac7a701b61de405785871e51009e0058af114763e240898ac500422b6c01f842b01b601d450f8027152e01e40c8894d157202fc0788b35122e1e2c090858712ba146457484d307be02ea078c00b143e008456d803f07c102fe06d800b00422b6c0138a9715e200fc0898ac5085601d450f80790322253455c8a3b1f121dec3bf85630b0e2b440a88b771506384c0618d6280f3002c51d8f8902262b140108adb007e1a3435186ad15c62ba48128179129a2b4455c891115061c746b14027801601d450f8af11f12044c562802115b6255401f842b01b60f7400b8ae3086610c421786cd017e03c43bf8dfb0d1a2dec3568ab902562ba42d982a50236009c6448a8300ce06d448880790a5a34f2078c6cd085e10c4219800b12aa00fc21580db0ac632dc2c3822f05562b442d189d91912245448981b51872210430f854907c634e404880b5030a041406540bf9f12036c11b800b00423e2451d8af115b610ac03a80db07ba005c57186cd143e2ba405d858f04ce12bc2598197083a2e4203ac00b15e228ec7c48113158a008456d8955007e10ac06d81550212064407883dd0cca05340148193056e134c5b381210c2a2ae457184f30a5a2b443c5879f086610c421780751402245448b891904ce054c05f8c3900a6232c24f8ae90476123a084c9550d1a2dec35186ad02560d141a48ae3204a2ba45368a83086210bc534810b065a150c67340f180162a5c0aa8af114763e240898ac500422b6c4aa803f0856036c0c8894d157203c4488895d12ae14645418ae9028e2e94117834314da0d642988a69021604340838cbf122a245c23f83c11872014c084845708a61c0a078c42b0016008456d8af1032205541928f8902262b144aa80db15a2168c3c58913107e210407885630b1e1ddc5b48f2b17d22a0c5368ae306b20b52078c42b0016008456d8af1032200fc0898ac515a2168c3c589151872188448b8053152e05540ed8f8912aa))))) (q (q (q (ReplayFast.packedGroup 6 0x302479980a31f020d0465b858f0afa037c10d800b015a00c418d83ad075203e2005c51f079e0fe40778e971a22002c07584208147147c05140dd88323ccc006866f02090346699807d01a1022e04580d18efe0374269408b85ea042420c8c091a66164465b858f01be1ddc14d80ed09a202b4077808b0012175c1c190471d4a124407484f081170344649817109e21d2404540ef87fe334a076c2f51d2e103c09383d717e9028e0848c0901da0bd402080a3162603bc64a8e3b16d103be2c780df1a2203bc74b80fb079e00c2077c0ad07f21332076c4191a6630246fd86a3056e0f747b28591196e037c3bb86191802136444f808b049624a422384211e1603bc07686fb07060eca051c0b1014504262be887905d232542218b68820b10646048f330d4631f430883df07ae2da457c8b8b1b9e091465b40398b0e051c12a80388207369474340f78b222eba078c58f196e15f47958125042d037e2c78cb70afa086414040a98f4e2fc43e040a385ea1ea204cc7510e66259a01dc4ab09fa0fb42f4815f082205ec01d881502c9022e1e483ff1f3501d603d80770ba901667e98115202d0036006893700b1003603a8be90f4e01643f3808b0e960032045caf115a22b142d1809880eb1a8c5fc857d1a26016402a8fb709820f7c081405980b2004405140598d46161c6e7807500ba01641a18251048e3dfc2ef83d7171501d62c38dcf011600445f486a30152194c06f8c7d0c221ccc1ef83d700ea1e7c59b89fe8153161c6e7808b00222fa43d386a317f203c431b81050c32177c1ef80a91e5601d43998641147e28ac5188a2f144e16cc28180f71bd5041631b85871b9e022c0088be90f4e1a8c3068929164e1a1405486bd020a1ccc03acac515d201d45784105947628fc5188a2f102e3a1c07bcb631f6103c63518c7d066624a43428d1302921bb206fc5871b9e1a8c5f4865318fa18441ef83d71e561e7c3a584fb1c36139c27985f313fe0e32051cf890d462fe45f487fb0c9a378c36c81d30d0624a41228c87196e08cc0518922801b1ccc3a88f890d462fe45158a2500aa24dc51c8a330c8a14440068915172a3f0c3298c7d0c2206bc1ef8cb7017f2da46e7400d8e661d447c48937146628e451f86a3001a289c7c08133196e28c475885a30d7a3b1a006c93714660da45868b730d7a28c42be800d1f6d02ee3998da3147e28dc397875107ba2fe426e80bb1cf228c409a8e068177001c5fc868d0e9219e451788e3122e3a1a02ac23700a901d66e7853d0f061a8c03a80db01522ae42d9809915b602ec47a8a9681771b0c5dc40a981b6398428c814709a636ac5d283df1259028e06d877f1e560d0c1a283df139a134c308861909b63e0432981b10a523baa04cc53d0f06001c06d809914da3e2435180750e9629541b48983122a244c433883f108215142b18dcf064a0c2c10386850d1212546b486110c32136c51d8653034e027c02b82b0813302645008f890f06001c06d86a300ea028c2b18cb70a8a3ac442086bd1a81028e06d8dcf01760d0c1a28529174902663c1853d01b23f245778a3b0d4601d400380db0e96028c0548ad10176158c2c88cb70a8a3ef423288411e9e231404c40bb8d46036c7c08dcf139a3caa054ca550f0624dc0ef40a39f922bbc3c186a300ea03643a58a551476036c5fc8a6d01462f144c1896901be246c49b880f17ee2a0a051c7830a7a03647e48aef0d4601d43a48b7e813319343288ae91ada2a5a048ceeb09b501e642088a880cf2da427a40558d5a1fac4e6864d16d21bdc164403d841a082c1e8402b8b3e156468e40078022001a013cb571d01008607b88e70d2d002e73a85d6800f0084005842b01b62b6c0898ac51f12009c01588d91042001c57186a3056e3cc454b8ad104c6328a003c00b1f12009c01f8a83000e3b74574802b11a6237c0898ac500422b6c4aa80db0d7e00f45688ee50faa3cc41928a9d0d1a2dec536867b0256083c03c403d8016008456d8f89004e00ac01f8a8302262b1446c8821007a02a454b403f8fae03c201ec00b01b63e240038dfb1572008456d80271dba2ba435f8113158a10bc218802b187223c446c88210146255401f803d0d1a2dec382812b065a1fdc5c880b109e616d4500403d8016036c0038dfb15720f7401588db10e6009c51d8113158a00f42a0856b00aa0d7469d4055800e3e243bf83250016008456d80271dba2ba435f80a3007e00ac61c88f11302044c562842f0862234c41f895508560f44196816f0e1219d424f830f133e29b201ec0db000e3e243bf83250016008456d80271dba2ba435f80a3007e00ac61c88f1130217746fd80f307ba236446588d31082044c56289550856152401e8a6d133e127c38485e7050a06040bd83d0807b042c08380990339001e0158c3911e2236c407885911b2208446988410146009c0058a3b1f12044c562802115b6255401f80db0ac6164465b858716f608bc56882bf15060244571805515d21afc0548a970052287c709828b0e12001c01e80670b4a0e3c0ac85488153002c0a240078b0e2b440c08337000e0e8454b82db0052287a01ec6bf085e10c40058a8301b6161c5688cb7045e255401f80d507160cb41e88815152e00a450f8e13036e079c0f1803d055e356a02ac00b02262b140488ae31f12009c06d859116f6) (ReplayFast.packedGroup 6 0x44783419f80222bf20cec0111f01066e00881c6833300444b44089802202220cbc011143d06560088ad0832700444aa419180222a0a0c6c0110ff50616008853882a70044571411d80220c0207ec01105fd03d60088a5481db004457440df80222a5a059c0110a7502ae0088ab8811b004451d40858022280203ac0110cdd011e51e85691465003e36d80190d360614341800f0fbe01d461780471b22124c6b48960808f1b6c00787df00ea011c34d8683015638f43d086e31fd901d600787df0db61a6c34181850032090c2588d6900ea3f5c00483871c7901d600787df0db61a6c0c2824309621a0c00c84b7089a1e943ed85f1042a054c06d400f8022003c0768f88808f061436d869b1b361a0c042801906f21f846178d9103aa30aa007c0110db61a6c34181850032011c32e808d124618647f6800f015e3e22007c6db0d361a0c00c8185011a248c30c8d69008e1974643865f0c9a18dc0078075031a1d1404c802b04860e243d382a911f62c5c45387471e6e32a469280b304c63a72046c6db0d361a0c00c8185008e1974643800f0e8a197c0c6809904e61d1c1348319011a1cbc42340478d36011a007c6db0d361a0c0c28019001e1974023c6130816379a007c6db0d361a0c0c28c87023a1b6c34d8683190e01d43a281850cbe011c0c88d910fc21d1c18c80df1c623ecc3948923044a0eac30c800f01fa3fb426780f48323197c36d869b0d061d143a18c87031a061412187d30e5e105a03ac7450db61a6c34181850032124c03a8d691c1506360f786db0d361a0c643818d0e8a004454b8ad108562ae4079874315b63c0c03c818a831b061434d86db0fa60194121418b8022006401580f315de346c2a241858d3633aa048c0910d0906060088641150503360d580cc82f71ccc76f8a2882e33e9400f416f8c1619e20b6c029172105965c3836b0385058e1ac8d4c82bf0a8c2a64159803200aa01ec67b007a19e20abc1a1044d05560238e6c82a71a0c57f844112e2017a0a8d0631561052600385448117022c01241459e4e051400f85a3005600442cf816317fe1dfa0a2c1210fa22a0a0a0c16d14d9007e00f8af0822b045426b413b853a095a09ac5e109c211ec21b41338a3636f2093c64703d104963bf831b043632da076c6db0fa61a74076408d8db61f4c3d28729189a023425d40af8fae02ba090c7d71ec103c62c880f082371d2404c40399dca3cc429280391c3504561e980ac805700ac51841138e1a1c3c3fa86b3175e2da42c6818d0772180c13d81710936002205dc7f5173e019a041c2a1010502ae25c865d0e45024634180858442086c0428009087a35c4206408d88da2b5a02ec375170501362c2805d009a223c269406f85420dea021c74d013100ae00887331589004e3288bb500261a8c779852b1f11004e0098c2d07ba1944779852b09ba2ed40158e790fee01bc04886511de614b41ee8013176a13740158e790fee375461681cf180e02340218cb9092a0c7c3a186f88123024400983dd185a19445da84dd005639e43fb8ef30a561d0c3a58ec1011a01be598806e811b004c32883dd0c2e0fec04681ed0c6902463288ef307ba13742958743012201be0378f888123004c3288bb507ba13740158e790fee30b4779852b1aba185c35d8043166205043be808d0ff607dc0fa83b280571944779852b00562ed2021c147198a1fda009c6511de614ac5da801300571ab47c440138e861d2c32888011de614ac5da801316f60f7426e8cb709b61a8c35b852d008602342798d5d0c2e016401587fb1e4e327405d8b7e80570c0c49481410f3e375465b832107de3e9c02c844f17c600ac414873316fd02366ae83dd0ca22ed405581cf09123eea009c6511de614b402183dd09ba185c5da819f1ac224a4009808d1cf21aec048408d8ca23bcc2958d5d07ba2ed404681130c6a0ff42cb41138dd63eec3188422817702ec399803f0625042634486851f1612545be40f9802229543998a2481ef135c26980b107be2cfa054c7a70f82264c79480db01523b74077c0ef14da32cc07b8cb7049a094407d874701f103ee626838881f32a0c3a182c715b6295480984bb0c6e197c3948a1f0d7a19b44e740ef9e423ada076cc1f053239a2075c1bf06b60ad2074c0d50336212206fc37d1b2103760088ada81a3001c33c40b78b422282034c06910c1028e32e83dd0a4a12e40478429035e010a047c5251e0a2e42045cb510fb901f611485e880e30f1c308406180e22b3a028c007206500c6047808b1a661e9c799803118122ddc3b7867100a20184051807d1471028e3388b771e6634cc60480310116023c028873300c31e9c3b7895515a22ba454b8adb14022b142d184ab0d8601843c5856b0ace245c0298c1304760082028c57d1b9e34cc3bb805116d22ddc051408f88323ccc7d3408b88323ccc5bb8f851f4e2ddc0058c091e66022c51d8a33145628d451785ed0a0d022e5bb800b01163ccc05b808f0e662a5a047cd330f4e3ccc5bb8733157200d4082808f158902de799873315b5028e221854e811730247998b7712d2002c57e407d8e6624ac5198a2b1462369428885a3016e1e2a018cb770c6e0412005cd330832147c03e800b01a232dc2c7857d0eee00c404580dc8063086c7df8eb11716111c3a48bd6801734cc28f807d0832)) (q (ReplayFast.packedGroup 6 0x35ea10ec0e5014e06840a081530142056c0c88195030602a40c98239047d02de0a980e5014e02840ad8191032a060c06c80a9032622044448b611196049c5a780b701ba08fc009819916d5049e0548783024e06c205bc2dd0306087405b41a182a6064416e8195030602a41ac832702c602de44580b682b7064416e8195030602a43c186ff031a2a740a089c106b20c9c444888b11960374153801301bd028607280a70f061a342b180a1031a1de2050c19102a6039404682dd08be06540c180a7015213140c9868d0dfe08fc0ad804f046a301411688831102028442088df16c2001c0d0867f0da61b4413b88bd0ae2168c127826f0f1d056e0c8808d05ba158c0ca818301b202a40a98783025604c42b5877f02b63cac1ef89cd09b603746ea8eeb1116094c01581b11e2a124c3a685d482b702340a089c106b2056c4414273969e33641af8d8a84db23fc06f426981be004c06e4241864a0ce43bf80a6847f0cd419b804e84731a34228845b08be115c34a80a71e561dfc12185a30bce20e42a2422d847e09046028ba1056108965928b511e0507de1038f2b063507ae3a380f481971a4c34880ca809f013c4748698838713cc0e18b910331079e6ea84db09ae06161ee81578e9a02ca05bc0b701b901de03b8157010105fe1168225001105d63bd8779045e2da20adc83f0345053e01d90290055052e6bc890f200a094a09ac52d1731049e3a6819502a602ac59280fb8e960372073c74d015502f64898841029102de3a480aa816b21046eb404786b20b5c489824e80832eb450e864b1529008e0a9868f01d9003e3a18a3500460104023800e814706bc09d408f811e07dc2bc408f8146023c35882c6808f036c04a86ad1e61003e513800f146e05641338a29011a24ac00c8a330f9a036c00380950fa61ab463b8edd03a632cc2b1814b196e329c12880fb058e28ac0ba84bb0c7e197c394875b140e1af437388fd120600244208b35029e152c7b7861f1c1204341db40418046025479180da804702540118a33011a099c5148a390f96033451a87d505da010451b80470d1a2dec0a380db12ae28bc003899711c230e45ca81f31e3207dc4f4404794663cc406d40418faa0bb419281eb144e02341338a290f961a8c3a38be90a1a28941288d2f0e2a281a01bc6110c321994494402382b2008c5158a35019a02341338a2914721f2c2ee80190a221d6c47d88a704c62902011c267011a177400c8a2914721f2c0668a35125605640238037016a0104503828b0e8a28bc04c80870eb6240c47d8905120e014c40588a71196203c0f381271c02008c0db861d138a309c11f8135071e15ac0ad81d8808305641348267011a177400c8a29008219944f481ed03061d6c47d8905114e232c3a285dd011a28bc0438e01083e17a205ac047006e0564066808d04ce28a451c87cb0bba006427980b50eb6010448289e9106e232c0c180e7013e1d145178185016e158c3fb404782b203340468267145228e43e582690bba006402384f30eb602d43328745120a232c47d88a709e617740468a2f010e380439883e3145a108c296849f17f627a205ac0cd011a099c5148a390f96177400c84f30eb6241c4078905119623ec4538903101628d44958159140e0a2c3a28a2f010e38040118b4707e609b429689e903062f044a285b513a205fc05e85e908b20ca405a8569047209d2136c62f0119011e3a28159019a02341338a2914721f2c134826d140e17745178099010e3ec448188fb120a014c45388cb1c020f8c210849f18021c2c4e285e118d21a3460d8047056e28b2136c5dd0cca122a134c08d07ba18ba0e9ca33011a142c28881d284cf00fc04a4265960203d41678196842b14a410a425d882a0a320bcc7b702f102466cd809084af14f4226402b8abe00aa129c55b0055035e06b802a822f045c015424d8b0600aa124c5510055046608c802a823f047c01542438afa00aa118c43f005508be2c0802a845b173c01542298b7600aa113c449005508962e6802a844310ec015421f888600aa0f8c6bf09561c0c47788df000e265a0bcc6bf02f105460f88150843b1eec6a640fb8fa603ea061c2cf018507fe3e681fe842f016450542158fd221b2101c65f165502061bb8080840324bc23341a18f7623ca019c6590065048e09181a0801b003406d41f78a5a214a0fac58f1c7507c646a819483df0b940a041ed99fa02320f4c9bd01bd078e4d1810e839b3f9400f40cd960a023200cc733003100ee2ab802a8033347c51482eb13d200640ef8a2a8033078c51781cd010e026451482eb14661f3468f81db01b602543ab80cd147e00640158743188625b46488f0304ca22a45c38841118e05242b18edd14721b1401d40cd94520bac4f487cd1a3e072c16281e90e96310c6d28dc10252197c1a88de718fa0b0c1eb80cc83d327746ab41e38e9a072a0e6c4df010e026468f81cb0366073462181e3145618fc4b641e39a3e28a417589e903bf036c0b6c0950a5a05b20eac5610055074e51681cf91fe28aa008c0111b6902a600880a881df00440774189802206220e5c0110895015e008805681e700440794049802201220e4c0111f31071e0088c0a8387004428741c18022273a0dfc0110d6906ee00883c4836300442fa41ab80223ca20d1c0111ff1016600880588343) (ReplayFast.packedGroup 6 0x3b40468085015603cc35f80d10242016400f80b70c5103460ca8193032203440ac80d702822eac07c8c291c5a038206bc32702ba0ac401e88dd10c503460c6877c819b031c04a8013088a05b45b380890e66003c02dc05900b5031e0098445012a00a4446868d16ce033400c812100b21ccc66b8a35146e28fc51780c714650336009844502da0254014888d0d1a2d9c0a980dd01da023404280ab032a1afc16e81910242016400f80c7964a02de48988df01a1016e0668a35146e28fc5178a331da61d6a02ac7330292168c519402386fe100c25e800902c213c2002c68d000a016c02a8023014e221c08785871e62007c488877f03921d2c05b874d01ba24440c8807302a6161c07680ab16ce037c31d8bc307da2cd4591891706b218a474381410b3e3cac1a2803b04a60884118811f062e035c09f8008816f1a34002805b00aa008c0538887021e054c3a585870efe0c9479889110392064400f80730e9a02ac07681970516037431e868d1e62007c0c98b6701be01d45e183ed09f6236c59a8b23010a203c48b836106c602dc1d085b9027205f406540b785c2023202ac68d000a02dc5a48054816f00143458054815f0014047c9110129020e39c808c80b7016c06d407f8596021203cc2290202094a02dc68d000a016c4ae809480b71a3402d8023014e00142c381531e62007c07681b10392361448a886701ea064461e807909a60f7c48d880f122620fc3488693011a072c11e8e1b013e1dfc0468193064a3cac1ce839b03460ac4145812d01d101e628c85290156021466d808c80b7001402d80231222029a02dc00500f2016c047800480f301e406f80f5000a14a4042851901561fd403f89cd01ba387c0418196811f1bdc04a407f8dee015203cc005011e008c5b380a6800b054c3468005003e02dc06e8079004603b405386bf01b602bc0c880c701be1d1c07a83dd01da0374446861900fe065c0d38496818f02dc002801f00f2054c06e80ed0d7e1d140ca80ab01e62d9205ecaa109b501e606d80bd000a007c05b80dd0d1a02bc00388ff01be1d140ac81950156062c03c8262817b02dc06e8005003e05640ca868d01b603140538569017a02ac0798195029222dc5c3826304d903163e98edd01de31da05ec0050e8a007a05bc0050e86007a002c00501b501c63c180b7031a197c65580710b3e05fc66c82971226237c05e80c5049a08bc3bb805f035e084c09d40c58efe00ac795842b08c219fc393820704f60c8a05ec24901ae1dfc39a8f2a80e3197c65580bd0232035c0388611040611bc01d40bd8cbe094c0ea824d045e01c4227829300be122414e8e368147065c3c180f5036206e405140b79e4e1dec1178f2a814703d40c880a904ca364a050c73701190016002805581ca029a023c3d70c21001600281950d1a011c1a08a9d0efe1e9c3f58563048603b403985a300aa02f4314406b8e9a03d202ac1950b462a743d3801301be12ac3c58919119617843a4819e808f00140a987830d1a011c03580dd00aa016404b404b832a168c02a878300b21dfc1928b69011a0f7c30886190ca6069c26d874b013e1e2c02b804a812f015407681410efe0c945b4808d07be136c3088619013e194c0d3874b01ea015c0258d7280d7054c02381410ede00140ca81930d1a01ac04b826b009d025e0ca81750f4e1dfc5b483df026a359406f8093815603cc112406b82a6011c0a0876f000a06540c9868d04d6013c3bf8b6906920f7c26d84d31baa3bac129806b111a13b4059404f809e244c4ec404f8b46001c366884111be05242a68dd70cfe117c085820d046a083c184804f019e07640af879502d624641f88486808f0014023815280ef194c6854047832a090c2d18cb7068e158c3468b7701da048c05e8c24800b054c07280a1000a03740088195032202a4139891b101e2464465891311be210441f891518722e1c61e8085014e1e0c34680470566362c03b8141153a063447f80df01261dfc79583df1aca02ac03f8bc28127037c121826301cd01de05380770ac60524121407783220d6405380a90f0606540c9868d0efe1de4192818d061a0c2c37f88ff041a08d406f81bf00ee116c250804f026210da03bc9eb0722117c0274047814e02a40c88783032a064c34680f50362011c0a08893011a072c5348eaf0f26025c19380eb1dce35fc04981bd07360c2c33a80770ef2063437f88ff009e0a3c06f845b10ba0edc09c85ad090d01de2b182430b460522023c783036203d405380a9032206540c9868d153a02340e5818d012e3b9c59686ff009e065c2288d7b1e56081c3bf80a3196d0016050808501ca029c3c181530d1a004c0028a9d0e9606346f189cd0c9a3cac308877f07ae32dc3a4824b048a05a403b831b197601ec2cc4005811a06440ca819302820c9c00285630486168c023400583220504046832706b2004c0548783032a064c34687790efe06346598de30c9a1e7c59f8df5028602ac079819f0e962ea407a81cb122a244c48d884d018e031461e883f101e02e4757830b0376001410781db02c9029606f8195032602ac0cf8dfd094a0a8a050c08d014206440ca818301ca029c05481530f06064c16e815b0342050405b8c05043a1dc41a881b1024e1d2c489891b0022237c0fb804f014a04dc0808007126a0c8a0fbc45103ee))) (q (q (ReplayFast.packedGroup 6 0x375401180e50efd047600087331456312c4f440e588260054025868d01ca01847d240e59226237c05dc0070e6628dc6d186788047161c28c84d307be36ac18e85770e922e4c011404b8002071c07f88fb16c202bc0b840158002161c08381c701fe23ec5b08b17002a373c351800301ca262c421859f0d7a094c342813d048e0d2a00ac001020e071c07f88fd107e23ec2c38015064a000c209807b16f61de408f81010176012a07fc7330eb6071451c40bb88262d8458b80e50176361407f407b828e04f405a84da802b011408e85870efa1dfc04186b9023e375421284db0be60f5c304860f0076113c03d8015040a1ccc189411f84a602d47ad40038b0e3cac0418b3b0006381401541078b0e255c1148dd504a503fe51b89fd14a22b9c0608fd1184103be576835914d5023e1cd808f073903ae4fa80251409023e0bb808e81d32bb40128ab681cb2a1c50280e514b1035606a84d681cb29c46068abc81c33a1c3c585a3156102d60158d7904a502be05a80af14ed035e01e817081ab053c0a584d2819f2104215854481771e4453540b58b662f22057cab514922adc1af8d84814f2dcc0128ab08137026c26d4097812e0502028c07300a102860088050812f0d64028408f82fa0cb2041c0831baa00ac12984631eb5020e26b84db0be6118c01d407f8e660012037cc7b00ee0f7c65b8fb680db017c65b84d7028e1dfa02bc63b02f1012e1868a60807b311c5b98243007a012c5b4878f0f1a2ea42cf803b043e40943a480568097311c3c78b73188e16a40258057188e01863a4876a80af01846c28ab48097090c6e7403d8486311c3c1818d007a167c3c7403d8ef21df412a803b04a62cec7864021843e1a22000c0570396000415080e1011e01fc1628021014e1fac019803d031e01bc2df8b6903f202ea01ec0e10396015c0008021014e019415082c5009600fc62d803c809703840e58057011e000401080a70fd60a8432b8f3f202611a4627403d80020384047807f00ae072c053803d031e039405d85be807b00040e580e1014e1fac0a080570542023c03f82c5007a0ef41da8187009500f607081950002072c05387eb031203740e68011015e03e40c9808f064a05d42d1872d122620fc46f80b51996042c01e404b8fd60e8c47c83930f0211ac490402181c20282000c0e100ae01fc000808d0cca0fac39c81e280030384047807f00ae072c04a8001032a1fb45f680e48003000406b81cd012a0384076808f00fe072c2ee87b70042043c036819d00961dfc5b4809702a6002c10f8683005612fc01d404b81ae073407085dd012a023c010810f00da06740a0800101f201fc0e5808300e6012a041c0ed0f6e168c4c189191196244c41f8915170e0da406f84ab0bba064c06c839500161dfc055819f064a37742d58db10bd21294185807d04120a1a036c09501c200840878001011e015c03b8cb680430384041400181ae073404a80e101da072c00087a70fda065401081410682036c07080df01ba18ec04781cb00621dfc0c4800502f2090a010c0e101be12ac06e86c30c761dbc07c808d0326015c0ed81cb072a0da46b7806d122a244c48b8005114a30e441f80530ce200c466e823b01aa078c188830b0a1204bc15680210ada12a4264400181c2037406b81cd012a037c07c808d011e01fc0e580cf064a2da41a081410002063c2c58739021e14a42a940d599861c2411d800504b606a4338885b0421000622880ed0d8618ec0c9819500b212ac6b789151226245c61c883f00a6332c11d800102e9033e047877b0129000631d810b020e043406780d507b6337400083e70c3d03963f684ef0f020a6c65a40e181c2015c07c82cd001e28fc072865f0ca63692072c0db01c203e4166800f039603946d1810501290396047805701c21af40e582a10e4a1fac04a40e18eae0382048c11f0dba0242070c0db012a072c5bb80e0806700cc03140e181f20b34047807f00ae072c63680e1001606240078a3f0f62001c0728a3301d228d407585630486168c2a389d881d703fc6b240e98a3e01dc3298cb701ed038607081e901f20b340078a3f18da1ec4495808f00fe03640e58395145e140c0728a33010e12ac5b2878b146a245448b8919001a2e1c02988cb031216ac11d85e91bba129c14340e58b0e14a426983df00cd01fe07c81d700fe0232071cd730f1605140a040d784ce072a047c1cb04ce023c3518094811f023c06b80e301da03e42ee8059039a072c1ca818900e6039203ec5dd0156067c2d5807c81cb1a3406d8007012a014433c86b906d2238c65b8141122e051461240e381ae023c2ee80590d1a03e41668c6d01c207a432284ab012a1a8c0c48da30e06001c0b740e183ae077c02b408f81f2072c07082cd011e28ca070c195011e072a06bc6ad012903466e7803b043e2da2066cba50162139a034c5af0b5a1e24384823b04be01a412e40bb8fea2da41a48341175e162c25b88f91242165405d403388e619ac15082790bb21b8401940c7823200aa044c733002600a40c98153000a037407680850156065c00f86bf0c7a02545b3808900b2065407981e5164a32246738915036a06dc0ee88351872397410080e28053004c1ee8665088a05b404a8b67005202243fb809f111a185c3468b7b0d6e37540d3879f0256031c066815301ba) (ReplayFast.packedGroup 6 0x45c7ee8253190e08cc0bf403b803e05041ac80df032a04a4055402b8006010c5f4818d0d46006400f8195032201b406e802b00761d3407a80c3032e197c63e8611035e0f7c65b856e8077000c00c8195003e010c01585a317d2063403680dd0d46037c055819f07da098c0458b8706a2245401d80e08087006400f8191000a054c021814106b202843a48019003e0644021814106b2023419381530006065405580f31752058c48a8913123202145c3883f1196068c18581010416083c0528243016a41da021c019003e000c54e818d00da0044002815301ba065406f86ad008602dc4ec40438006006406e80110086054c046819100e2065c321871d00d5010e0a98093032900763518be9006e157200cc01d0032060201dc6bd008a369c1a18f2b068a33a4682865f08b9006639980430d5a017c0018019147e28cc51a81d300a2289c01d824f122a2e543ad863f039d00ee028800300861ab40e9805f04861dfc192803b07ba02f4163403b947e289c1ac8a3514660064515863f0eb607fc47d89e916c241f42cf808704a600ec28f8df50582059c24284f080a3000c02186ad03a628cc02f801900a2073c51f8a350c7e1d6c47d8b61114e14841318dc880a3000c02186ad03a6017c51a80190056335c0e78a3f0c7e1d6c48188fb166a2d841a6878d145e1d3444c404380be000c0b8818d00a22fa454e80290e66006451c8a3513e6289c1ac80431219017e399805e80db193435680471bc62734009874b1e561dfc65b80f100ee092c122874908ba020465d85770b31017e00980510d5a313c4e68003003228fc5158a3303a6017c513835900c2168c5b98915122630f45ca884118ea001c503854d02021d2c32686ad1956011c4e682031662289c51f8a251a8602e404e40618c9a1ab40238de3139a004c121877f167e094403d813d00da282436c8253080209c431a405f8026000c3a58f2b0efe32dc2c884cb09a201dc18980fd02a901460018171031a2a7483f83590e66000c00c8a2b1466144404780d6808b1e3c1a881248057090c57b818d0d3a1dfc795821f012200aa01ac0b31baa02d42694023823202d426d84d3016202ca00acdd50641000e00a8747169a000a00dca37145628bc51a85b31e7900263f485870a4a006a001c0150e9a2d9c004801f032200540018141015603b406f8023122a1d2c06e863b0d86388a011c0ed0a621b0c07d4003815603b400f80df0b0e1d2c06e80af038e00d40014009802a161c00485290e42233407b84d3015a02c4304860d03362e940d282470efd002600481c7004623ec5b080150e961ccc0284009838e008c47d8b6100123e92011c17b01fd002600a80230b0e00245f4874b0106373c3518045038e26bc2cf8253027a2cfc02f863700ea091c084868503f61af4162878d01fe3f84839806114ee2c3c54040618caa03bc5878a608047071c00480150e963e94011891518722e546a381f305be03fa011c1c7204a3d9c0c0865503dd00262c380af002a1d2c2c3800300461a8c6e783431e560d141ef8ba50012136a011c0230c5a2452011c7330045000e54e85870006373c3bf811f02322dea004caf70b0e17ec2fc85f30efe0d147958dd5099e38cc203899f087a00241c0817280a328fc0818a2e804728bc51f8a37124e28e200ac0150e8a005401c80150b0e24ec01180f50d4601360c88ee5064a161c088815902a602ac00780df03261f540e3808501823c9c5a98c0d06a63f3c0ae886b10e216c441f8821061a0c2c1f2810d041e0d92011c015003b1ccc007401596ce007410a8014803b00542c3804d032206c400f808d004601440a0801d015637d40588c9516260d2c65982470e421a142f186890d7a095c03c8a68803b01340468191002a06c400f80f5004601440a080ed01be161c6e78cb30d461c8419385290002233407b806d013e02b431b82190d0a1af44218d93122a244c48d8867187220fc40782b1061637b45e1801c80a314a42c3804a809b0054294858700a237d40588061192a2c4c0268cb30696091c39086890bc6095c25e82290bfe212c12940619f4a0054294858701ca104c0288df500021c8406680ad035a018448a8913187a237c0038733030228dc6d18a25171a19fc0d98207034903962c38015015f14a402540519f4a161c00a852900a2012c2c38dcf19661a8c39085290002233403680ad04321ccc3428a2b145e1af42818843011f2d8c07f404d8b0e32547958529022a088c0264051802a14a42c38fa50002012c06a80af122a2e5407f87331af9012e26980f707be18247bd401b897222e4724401596ce161c5a58587002a06c400f801b0a32041c2698dab07be008c6e786a3009601b2011c153000a014200dc08d01ea03b404281910b0e071c0558cdb018221ac61e88c1107e24546c281531b9e1a8c192800302820c2c4c78654802b161c00a80230036255c28c84d31b9e1a8c6d583df028e017c025c2470d1200962f182568037008c00a85871b9e3e9419286a30002071c07f88fb16c223f441f801b0826210c01286bd1b96298200dc3250002071c07f8905106e006c483880f11f62d8479584510e662264075802501d22e3c0478a76804700542c3804b12ae146426983df0046051c7958413167e18dc08e873311f628fc5b080608047161c00a804b12ae)) (q (ReplayFast.packedGroup 6 0x1640cf86f509561f0c6408915122e24640608c3d170e014c46587071bba337c03e401b8f06004c00480ab008e054c00780df002a005c06e800101ea194c039800501da000c1ca8019048601bc0ca805901c62dec2558915122e008c61e8053028203540698707016606cc13f82f5016208ac0fe4017801203ea00ac00901da26e477780190329004e00180130fd60a843a286ad0cbe20b475a80150042006c3a480168043000c3f586ad04f9005600187eb0cbe20b43568c2f005a005200dc74d0065005e00182a10cd61fac5d98b6900c61bf43c087e304f61e5a00ac00305421fac08986fd1d6a09ec25b8b6917ca019a009c00312221d143a680db001203d400f800b00e6054c0028059032a03b40018395001e037c3a480dd0c76015c609824311da2d84071400b8e9a036c00480f5000201440cb8059003e065400885a3001605041b48983001a245406e8c3d1659002e004801f032a00442d1800300160214351805901da0d040ce80450ac632dc48c821b119600546b6813301bd002600182670011003e023802880133e9406d8009001e090c6e380130e9a0064008874b0e663e42009c00f0486004400c80090026035427980590002023c01c4013848606740258b7b0a3e008a008c2430006011c6e78b6907be087c00b400f81b63e0c00480d900320164001801b0566004482e85a3000e1ccc4958a371b46003c48a8913170e210446f80550a9a02ec2b5810101961d3443a8831013228bc51387c31b5a042c06440118006002400d801300320164351801d12521a1435e80111226210402a800d0ac6371c018401b8026006402c801b0e6628945038da3001e191c48a8c39172a31247e1811b1469006e00980090032016400186a30016041404c86371f8623ec5b080e10d7a1a144948dcd07ba003401840138026011c014874b0e9a1ccc00d40138002011c014801900b2010c399800f145624542888b9501fd00267c180db0042002400c80590026090c01380d5004a0b8c01790250076167c3c58915172a00dc1ee8df7006900ee12182531baa061426d402f8e960022012c0190012004c01280278486000c0f38874804b004c00c802100520024121815701a9004e010801900b2010c01282e3004e004c1ee80351bee07842b1891310820152013c02505c6008400c8059033203fc47d8b61005d009602185a30042002400c80590ede00a40e8878b122a244c48b8b9511be014c01b802503de1d2c39980bb125628dc0278a34804b008401480090032000c43a874b19420e9c01d40218012000c3518047003a24a40128021048602fa012c6a3008e002400e89290d0a1af400181050c6e0b8c00c80590086168c3c58733122a07b4633401d800637341ee874b006100267c180db004e33cc00c8059004a002404c803501fe2d8c00e40358132004c044805a803b002401280190132009c679805901fe02cc47d88a7003a090c01a84d6803b01640708d970d822e14528863315690026012802719e6006402c8749204a00f412181c31bf6010407f890311f6014c59a8b61009a30942cf80091ba21ccc00e403d804a009c679801900b200bc48a8913172a210401b8dfb0ac6015201bc19901fd00be399800e804b009c00c805900061a8c0828637004a02647e188fb16c2003401883dd006e1a1435e897f01c2090c06840258d46000c3a480311bf60f7409981f5056e090c2c88037180e0092013c0db00a2006401e80990002076c02c8003072a00a405980ff120623ec0298b3516c2009c813864500ba40944a4804d02a200bc612405d8052006402c800300de1ae45bd86b71cf210940118291014d014606d80478d46000c446806f006100f601e80da8013000c1a0800904a500f60238749204a010c00081db003201640018395029a06641d380ff120623ec0298b61007a0134612806909561ccc515404d946e01fc2ce40478e92036c001814d0061010e00c905c8077000c1b9834100b20bbc3a58ea50766409465b827f1a02067201cc0270486147c06a402f895601a2015c24300060d043bf8c95018e089c340805d1d05009e00c80591336009c4a8906506d200f2013c21714c900766b98a248033244400140118e9a0382007ca3705e228ca001c00301b5002608c8f2e8007000c3d38be900060044004800f003a004401c8009800607240d58215001100460018011001e006400ec73301510066008800f0e8a006407c8733009900663a38011800607245a681aa8007000c00c81910022031401383dd003a004c06e80ed000a054c0148197005e23c461c8f6303d5009e00c800303220044062802b0d461d0c3a280dd01be03b40ac8195011a02ac0798f03004e22a4456856310ca225c12088d7079a18640d3874700020982015c0110032054c00280df0006031407681950056037431d81f080571d0c008c003005600443518be911fe0632008c0190056004c00f8191000a054c00880970056000c54e8237031900ae00c801f00060654046819100861a8c5f4818d0056050419383590076093c489883f0616081c34486850bc61c44023861107be095a01dc019011a06440158141064e000c0218be9031a1a8c00f824300c2373c06e8cb301360f5c01d80510e9a065c06e819106b20704051886b0d7a20fc6e540518d46197c1018c7d1956) (q (ReplayFast.packedGroup 3 0x3d8c6b58268801700ac00183410efe01142b18cb71226033c7df400980062404004400780261d1c00480e70012007c0038153000a01cc0ca80ed016e1bd2003c009003e01640468001032e03b400186a3001602ac0798015002e050406d8007001a041400e80dd0c6e24a436182a50d0a178c48a89130df630e442082591c1239741fb854d021a042c024401780121a8c001834106e63ce43bf8cb70e72043a00ac01101b5004e48080028003036c000800f96ee000a000c0030012000401f801e8003036c00980090156000c1ca8047001e00140a9807301be005400b80f50002006c00c80ab0b66037c3c180ed032a) (ReplayFast.packedGroup 2 0x9500062444001826701b600240ca8001032e001c07a8003003e001403286a3020a004407680590c6e168c00581411306003448a80dd187210e2002c009003e036c0ca8001032e001c07a8003072a00140a9800f01da01640398013184a038c2d182428027245448b8c3900a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h90 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,Z1794,Z2484⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1167,Z4098,Z1167,Z1167⟩,(R u7 Z1974 7),Z2736⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,(R Z1424 u90 90),Z2230,Z2878⟩,⟨⟨Z755,Z3959,Z755,Z755⟩,Z1572,Z2363,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,Z1847,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z424,Z3686,Z424,Z424⟩,⟨Z1207,Z4115,Z1207,Z1207⟩,Z2016,Z2783⟩,⟨⟨Z625,Z3901,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2255,Z2904⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1613,Z2383,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z187,Z3462,Z187,Z187⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,Z2656⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,⟨(R u123 Z1366 123),Z4134,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z2062,Z2808⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,Z2285,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z919,Z3994,Z919,Z919⟩,(R u1 Z1653 1),Z2412,Z3277⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3550,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),(R u114 Z2687 114)⟩,⟨⟨Z550,Z3805,Z550,Z550⟩,⟨Z1389,Z4158,Z1389,Z1389⟩,(R (R Z2191 u41 41) u59 59),Z2838⟩,⟨⟨(R u71 Z717 71),Z3941,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,(R (R Z2328 u105 105) u125 125),(R u123 Z3085 123)⟩,⟨⟨Z972,Z4012,Z972,Z972⟩,Z1741,Z2456,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z4033,Z1006,Z1006⟩,Z1799,(R u114 Z2579 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3618,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z592,Z3866,Z592,Z592⟩,Z1442,Z2234,Z2884⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,Z1581,Z2368,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),(R Z4050 u90 90),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1851,(R u123 Z2625 123)⟩,⟨⟨Z437,Z3718,Z437,Z437⟩,⟨Z1214,Z4120,Z1214,Z1214⟩,Z2025,Z2787⟩,⟨⟨(R Z631 u69 69),Z3906,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1483,Z2262,Z2909⟩,⟨⟨(R Z868 u50 50),Z3981,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1620,Z2388,Z3265⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1892,Z2666⟩,⟨⟨Z495,Z3761,Z495,Z495⟩,⟨Z1377,Z4139,Z1377,Z1377⟩,(R Z2139 u41 41),Z2814⟩,⟨⟨(R u70 Z677 70),Z3924,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z928,Z3998,Z928,Z928⟩,(R u65 Z1679 65),Z2416,Z3281⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2691⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,⟨Z1393,Z4162,Z1393,Z1393⟩,(R (R Z2196 u41 41) u59 59),Z2843⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2332,Z3095⟩,⟨⟨Z977,(R Z4016 u90 90),Z977,Z977⟩,Z1751,Z2460,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1027 u5 5),Z4037,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1824,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z368,Z3652,Z368,Z368⟩,⟨Z1189,Z4107,Z1189,Z1189⟩,(R u71 Z1997 71),Z2756⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R (R Z1454 u25 25) u61 61),Z2240,Z2890⟩,⟨⟨Z786,Z3969,Z786,Z786⟩,Z1585,Z2374,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),(R Z4054 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1866,(R u123 Z2637 123)⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,⟨(R Z1290 u25 25),Z4124,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2045,(R u114 Z2792 114)⟩,⟨⟨(R u6 Z642 6),Z3910,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2266,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z892 u90 90),Z3985,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1628,Z2393,Z3269⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4072,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,(R u114 Z2676 114)⟩,⟨⟨Z507,Z3784,Z507,Z507⟩,⟨Z1381,Z4144,Z1381,Z1381⟩,Z2161,Z2820⟩,⟨⟨(R u7 Z688 7),Z3930,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2306,Z3052⟩,⟨⟨Z937,Z4004,Z937,Z937⟩,(R u114 Z1722 114),Z2422,Z3291⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨Z568,Z3828,Z568,Z568⟩,⟨Z1408,Z4166,Z1408,Z1408⟩,(R Z2218 u105 105),Z2847⟩,⟨⟨(R u71 Z732 71),Z3950,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1559,Z2354,(R u58 Z3175 58)⟩,⟨⟨Z984,Z4020,Z984,Z984⟩,Z1758,Z2466,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,Z1839,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,Z4111,Z1198,Z1198⟩,(R u71 Z2003 71),(R Z2779 u50 50)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1468,Z2250,Z2899⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,Z1598,Z2379,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z161,Z3439,Z161,Z161⟩,⟨(R u6 Z1071 6),(R Z4059 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1879,Z2652⟩,⟨⟨Z474,Z3739,Z474,Z474⟩,⟨(R (R Z1346 u25 25) u59 59),Z4129,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2054,(R u114 Z2797 114)⟩,⟨⟨(R u70 Z661 70),Z3915,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,Z2272,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z907,Z3990,Z907,Z907⟩,Z1637,Z2399,Z3273⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3515,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4076,Z1110,Z1110⟩,(R u6 Z1920 6),Z2683⟩,⟨⟨Z527,Z3791,Z527,Z527⟩,⟨Z1385,Z4154,Z1385,Z1385⟩,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R u7 Z700 7),Z3936,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1538,(R Z2324 u105 105),(R u58 Z3068 58)⟩,⟨⟨Z950,Z4008,Z950,Z950⟩,Z1730,Z2433,Z3295⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,Z1420,Z2226,Z2856⟩,⟨⟨Z746,Z3955,Z746,Z746⟩,Z1564,Z2359,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z994,Z4024,Z994,Z994⟩,Z1774,Z2478,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4030,Z1002,Z1002⟩,Z1795,Z2485⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1170,Z4099,Z1170,Z1170⟩,(R u7 Z1976 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z583,Z3862,Z583,Z583⟩,(R Z1425 u90 90),Z2231,Z2880⟩,⟨⟨Z758,Z3960,Z758,Z758⟩,Z1573,Z2365,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1848,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z427,Z3696,Z427,Z427⟩,⟨Z1210,Z4117,Z1210,Z1210⟩,Z2019,(R u114 Z2784 114)⟩,⟨⟨(R Z627 u69 69),Z3902,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2257,Z2906⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1616,Z2385,Z3257⟩⟩,⟨⟨⟨Z188,Z3470,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4064,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,Z2657⟩,⟨⟨Z487,Z3758,Z487,Z487⟩,⟨(R Z1369 u89 89),Z4136,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2063,Z2811⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2291,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z921,Z3995,Z921,Z921⟩,(R (R Z1661 u41 41) u49 49),Z2413,Z3278⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3563,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1938 70),(R u114 Z2688 114)⟩,⟨⟨Z551,Z3806,Z551,Z551⟩,⟨Z1390,Z4159,Z1390,Z1390⟩,(R (R Z2193 u41 41) u59 59),Z2839⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,Z2329,(R u123 Z3086 123)⟩,⟨⟨Z973,Z4013,Z973,Z973⟩,Z1746,Z2457,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4034,Z1013,Z1013⟩,Z1820,(R u114 Z2580 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1181,Z4103,Z1181,Z1181⟩,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2235,Z2885⟩,⟨⟨Z777,Z3964,Z777,Z777⟩,Z1582,Z2369,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1055 u69 69),(R Z4051 u90 90),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1852,Z2627⟩,⟨⟨Z448,Z3719,Z448,Z448⟩,⟨Z1215,Z4121,Z1215,Z1215⟩,Z2028,Z2788⟩,⟨⟨Z633,(R Z3907 u90 90),Z633,Z633⟩,Z1484,Z2263,Z2910⟩,⟨⟨(R u114 Z875 114),Z3982,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1621,Z2389,Z3266⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3498,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1895,Z2667⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,⟨Z1378,Z4141,Z1378,Z1378⟩,Z2154,Z2815⟩,⟨⟨(R u70 Z679 70),Z3927,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u90 90),(R (R Z2301 u41 41) u61 61),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z931,Z3999,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),Z2418,Z3282⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2692⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,⟨Z1394,Z4163,Z1394,Z1394⟩,Z2201,Z2844⟩,⟨⟨(R u71 Z727 71),(R Z3947 u90 90),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2333,Z3098⟩,⟨⟨Z979,Z4017,Z979,Z979⟩,Z1752,Z2461,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1828,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3653,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1191,Z4108,Z1191,Z1191⟩,(R u71 Z1999 71),Z2757⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1456,Z2241,Z2891⟩,⟨⟨Z787,Z3970,Z787,Z787⟩,Z1586,Z2376,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),(R Z4055 u90 90),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1869,Z2639⟩,⟨⟨(R Z468 u90 90),Z3733,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1322,Z4126,Z1322,Z1322⟩,Z2048,Z2793⟩,⟨⟨(R u6 Z647 6),Z3911,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2268,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z898,Z3986,Z898,Z898⟩,Z1634,Z2394,Z3270⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3508,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4073,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),(R u114 Z2677 114)⟩,⟨⟨Z510,Z3786,Z510,Z510⟩,⟨Z1382,Z4145,Z1382,Z1382⟩,(R (R Z2164 u105 105) u122 122),Z2821⟩,⟨⟨(R u7 Z691 7),Z3932,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1535,Z2311,(R u58 Z3064 58)⟩,⟨⟨Z939,Z4005,Z939,Z939⟩,Z1724,Z2424,Z3292⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1150 71),Z4090,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2703⟩,⟨⟨Z569,Z3829,Z569,Z569⟩,⟨Z1411,Z4167,Z1411,Z1411⟩,Z2223,Z2853⟩,⟨⟨Z735,Z3952,Z735,Z735⟩,Z1561,Z2356,Z3198⟩,⟨⟨Z986,Z4021,Z986,Z986⟩,Z1760,Z2467,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,Z1841,Z2594⟩,⟨⟨(R u65 Z405 65),Z3660,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1200,Z4112,Z1200,Z1200⟩,(R u71 Z2004 71),(R u114 Z2780 114)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),Z2251,Z2901⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1609,Z2380,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z162,Z3441,Z162,Z162⟩,⟨(R u6 Z1073 6),(R Z4060 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1880,Z2653⟩,⟨⟨Z475,Z3741,Z475,Z475⟩,⟨(R Z1347 u59 59),Z4130,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2059,Z2803⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1506,Z2274,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z911,Z3991,Z911,Z911⟩,Z1638,Z2409,Z3274⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1113 7),Z4077,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1921 6),(R u114 Z2684 114)⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,⟨Z1386,Z4155,Z1386,Z1386⟩,(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨(R u7 Z703 7),Z3937,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1539,(R (R Z2325 u105 105) u125 125),(R Z3077 u59 59)⟩,⟨⟨Z951,Z4009,Z951,Z951⟩,(R u114 Z1731 114),Z2434,Z3296⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),Z4094,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,Z1421,Z2227,Z2857⟩,⟨⟨Z749,Z3956,Z749,Z749⟩,Z1569,Z2360,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z998,Z4026,Z998,Z998⟩,Z1775,Z2480,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4031,Z1003,Z1003⟩,Z1796,Z2486⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1172,Z4100,Z1172,Z1172⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z584,Z3863,Z584,Z584⟩,Z1428,Z2232,Z2881⟩,⟨⟨Z760,Z3961,Z760,Z760⟩,Z1575,Z2366,Z3220⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4048 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,(R Z2619 u59 59)⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,⟨Z1212,Z4118,Z1212,Z1212⟩,Z2022,(R u114 Z2785 114)⟩,⟨⟨(R Z628 u69 69),Z3903,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2260,Z2907⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3979,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1617,Z2386,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,Z2664⟩,⟨⟨Z490,Z3759,Z490,Z490⟩,⟨Z1375,Z4137,Z1375,Z1375⟩,Z2117,Z2812⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z925,Z3996,Z925,Z925⟩,(R u65 Z1670 65),Z2414,Z3279⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3564,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),Z4082,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),(R u114 Z2689 114)⟩,⟨⟨Z552,Z3809,Z552,Z552⟩,⟨Z1391,Z4160,Z1391,Z1391⟩,(R (R Z2194 u41 41) u59 59),Z2840⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2330,(R u123 Z3087 123)⟩,⟨⟨Z975,Z4014,Z975,Z975⟩,Z1748,Z2458,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z4035,Z1019,Z1019⟩,Z1822,(R u114 Z2583 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1184,Z4104,Z1184,Z1184⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),Z2236,Z2888⟩,⟨⟨Z781,Z3967,Z781,Z781⟩,Z1583,Z2371,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),(R Z4052 u90 90),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1857,(R u123 Z2629 123)⟩,⟨⟨Z451,Z3721,Z451,Z451⟩,⟨Z1281,Z4122,Z1281,Z1281⟩,Z2034,(R u114 Z2790 114)⟩,⟨⟨(R u6 Z635 6),(R Z3908 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1485,Z2264,Z2911⟩,⟨⟨(R u114 Z878 114),(R Z3983 u90 90),(R u114 Z878 114),(R u114 Z878 114)⟩,Z1623,Z2390,Z3267⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4069,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),(R u114 Z2674 114)⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,⟨Z1379,Z4142,Z1379,Z1379⟩,Z2156,Z2817⟩,⟨⟨Z682,Z3928,Z682,Z682⟩,(R Z1532 u90 90),(R (R Z2302 u41 41) u61 61),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z933,Z4000,Z933,Z933⟩,Z1693,Z2419,Z3283⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2693⟩,⟨⟨Z564,Z3826,Z564,Z564⟩,⟨Z1395,Z4164,Z1395,Z1395⟩,(R u123 Z2202 123),Z2845⟩,⟨⟨(R u71 Z729 71),(R Z3948 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2340,(R Z3104 u122 122)⟩,⟨⟨Z980,Z4018,Z980,Z980⟩,Z1754,Z2464,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,Z4039,Z1034,Z1034⟩,Z1836,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3654,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1194,Z4109,Z1194,Z1194⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,Z1457,Z2242,Z2892⟩,⟨⟨Z789,Z3971,Z789,Z789⟩,Z1587,Z2377,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),(R Z4057 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨(R Z471 u90 90),Z3735,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4127,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2049,Z2794⟩,⟨⟨(R u6 Z648 6),Z3912,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1492,Z2269,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z902,Z3987,Z902,Z902⟩,Z1635,Z2395,Z3271⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3510,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4074,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1914 6),Z2678⟩,⟨⟨Z525,Z3787,Z525,Z525⟩,⟨Z1383,Z4146,Z1383,Z1383⟩,(R Z2165 u105 105),Z2823⟩,⟨⟨(R u7 Z694 7),Z3933,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1536,Z2317,(R u58 Z3066 58)⟩,⟨⟨Z948,Z4006,Z948,Z948⟩,(R u114 Z1725 114),Z2430,Z3293⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,Z2710⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,Z1418,Z2224,Z2854⟩,⟨⟨Z739,Z3953,Z739,Z739⟩,Z1562,Z2357,Z3199⟩,⟨⟨Z989,Z4022,Z989,Z989⟩,Z1763,Z2469,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,Z1842,Z2613⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,Z2005,Z2781⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2252,Z2902⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1610,Z2381,Z3247⟩⟩,⟨⟨⟨Z163,Z3443,Z163,Z163⟩,⟨(R u6 Z1074 6),(R Z4061 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2654⟩,⟨⟨Z478,Z3742,Z478,Z478⟩,⟨(R (R Z1348 u25 25) u59 59),Z4131,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2060,Z2806⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2276,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z913,Z3992,Z913,Z913⟩,Z1639,Z2410,Z3275⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),Z4078,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),(R u114 Z2685 114)⟩,⟨⟨Z533,Z3801,Z533,Z533⟩,⟨Z1387,Z4156,Z1387,Z1387⟩,(R Z2169 u122 122),Z2835⟩,⟨⟨Z709,Z3938,Z709,Z709⟩,Z1540,(R Z2326 u125 125),(R u123 Z3083 123)⟩,⟨⟨Z957,Z4010,Z957,Z957⟩,(R u114 Z1733 114),Z2435,Z3297⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,(R Z1422 u90 90),Z2228,Z2858⟩,⟨⟨Z751,Z3957,Z751,Z751⟩,Z1570,Z2361,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z999,Z4027,Z999,Z999⟩,Z1778,Z2482,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R Z4032 u90 90),Z1004,Z1004⟩,Z1798,Z2487⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,Z1979,(R Z2750 u125 125)⟩,⟨⟨Z590,Z3864,Z590,Z590⟩,Z1430,Z2233,Z2883⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,Z1576,Z2367,Z3221⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),(R Z4049 u90 90),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨Z1213,Z4119,Z1213,Z1213⟩,Z2023,(R u114 Z2786 114)⟩,⟨⟨(R Z630 u69 69),Z3904,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1482,Z2261,Z2908⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1618,Z2387,Z3264⟩⟩,⟨⟨⟨Z190,Z3488,Z190,Z190⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1890,Z2665⟩,⟨⟨Z493,Z3760,Z493,Z493⟩,⟨Z1376,Z4138,Z1376,Z1376⟩,(R u58 Z2136 58),Z2813⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,(R Z2298 u41 41),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z926,Z3997,Z926,Z926⟩,(R u65 Z1673 65),Z2415,Z3280⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1941 70),Z2690⟩,⟨⟨Z553,Z3816,Z553,Z553⟩,⟨Z1392,Z4161,Z1392,Z1392⟩,(R Z2195 u59 59),Z2841⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,Z2331,(R u123 Z3088 123)⟩,⟨⟨Z976,Z4015,Z976,Z976⟩,Z1749,Z2459,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,Z1823,(R u114 Z2586 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3627,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1186,Z4105,Z1186,Z1186⟩,(R u71 Z1994 71),Z2755⟩,⟨⟨(R Z601 u5 5),Z3880,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u25 25) u61 61),Z2239,Z2889⟩,⟨⟨Z784,Z3968,Z784,Z784⟩,Z1584,Z2372,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3405,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,(R Z4053 u90 90),Z1057,Z1057⟩,Z1860,Z2630⟩,⟨⟨Z454,Z3722,Z454,Z454⟩,⟨(R u58 Z1287 58),Z4123,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z2038,(R u114 Z2791 114)⟩,⟨⟨(R u6 Z641 6),Z3909,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,Z2265,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u114 Z884 114),(R Z3984 u90 90),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1626,Z2392,Z3268⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z4071,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1901 u69 69),(R u114 Z2675 114)⟩,⟨⟨Z504,Z3764,Z504,Z504⟩,⟨Z1380,Z4143,Z1380,Z1380⟩,Z2158,Z2819⟩,⟨⟨Z686,Z3929,Z686,Z686⟩,(R Z1533 u90 90),Z2304,(R u123 Z3050 123)⟩,⟨⟨Z935,Z4003,Z935,Z935⟩,Z1721,Z2421,Z3284⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2698⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,⟨Z1406,Z4165,Z1406,Z1406⟩,Z2203,Z2846⟩,⟨⟨(R u71 Z730 71),Z3949,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1553,Z2341,Z3158⟩,⟨⟨Z981,Z4019,Z981,Z981⟩,Z1757,Z2465,Z3307⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z1035,Z4040,Z1035,Z1035⟩,Z1837,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4110,Z1196,Z1196⟩,(R u71 Z2002 71),(R Z2778 u50 50)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,Z1462,Z2243,Z2896⟩,⟨⟨Z790,Z3972,Z790,Z790⟩,Z1597,Z2378,(R u123 Z3242 123)⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨(R u6 Z1069 6),(R Z4058 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨(R Z472 u90 90),Z3737,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4128,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2051,(R u114 Z2796 114)⟩,⟨⟨Z656,Z3914,Z656,Z656⟩,Z1493,Z2271,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z905,Z3989,Z905,Z905⟩,Z1636,Z2398,Z3272⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3512,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4075,Z1105,Z1105⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨Z526,Z3789,Z526,Z526⟩,⟨Z1384,Z4153,Z1384,Z1384⟩,(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1537,(R (R Z2323 u105 105) u125 125),(R u58 Z3067 58)⟩,⟨⟨Z949,Z4007,Z949,Z949⟩,(R u114 Z1727 114),Z2432,Z3294⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2716⟩,⟨⟨Z575,Z3832,Z575,Z575⟩,Z1419,Z2225,Z2855⟩,⟨⟨Z745,Z3954,Z745,Z745⟩,Z1563,Z2358,Z3200⟩,⟨⟨Z991,Z4023,Z991,Z991⟩,Z1773,Z2476,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1846,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨Z1204,Z4114,Z1204,Z1204⟩,Z2011,Z2782⟩,⟨⟨Z622,Z3900,Z622,Z622⟩,(R Z1478 u125 125),Z2253,Z2903⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1612,Z2382,(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z164,Z3458,Z164,Z164⟩,⟨(R u6 Z1076 6),(R Z4062 u90 90),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2655⟩,⟨⟨Z481,Z3749,Z481,Z481⟩,⟨Z1365,Z4132,Z1365,Z1365⟩,Z2061,Z2807⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,Z2278,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z916,Z3993,Z916,Z916⟩,Z1640,Z2411,Z3276⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1925 6),(R u114 Z2686 114)⟩,⟨⟨Z534,Z3803,Z534,Z534⟩,⟨Z1388,Z4157,Z1388,Z1388⟩,Z2170,Z2836⟩,⟨⟨(R u71 Z714 71),Z3940,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,(R (R Z2327 u105 105) u125 125),(R u123 Z3084 123)⟩,⟨⟨Z961,Z4011,Z961,Z961⟩,(R u114 Z1736 114),Z2450,Z3298⟩⟩,⟨⟨⟨Z315,Z3613,Z315,Z315⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,(R u7 Z1971 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,(R Z1423 u90 90),Z2229,Z2859⟩,⟨⟨Z752,Z3958,Z752,Z752⟩,Z1571,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1000,Z4028,Z1000,Z1000⟩,Z1783,Z2483,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
