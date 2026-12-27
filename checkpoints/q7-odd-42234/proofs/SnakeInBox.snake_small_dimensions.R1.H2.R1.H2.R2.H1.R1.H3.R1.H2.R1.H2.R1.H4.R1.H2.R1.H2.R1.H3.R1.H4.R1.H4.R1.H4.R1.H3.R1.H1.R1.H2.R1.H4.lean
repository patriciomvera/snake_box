import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192090799) (lf 155653) (lf 155653)) (node (lf 11342749859) (lf 3424585) (lf 11342749859) (lf 11342749859)) (node (lf 139100906021037) (lf 119859653066816) (lf 139100906021037) (lf 139100906021037)) (lf 14967038103)) (node (node (lf 1433735) (lf 17249018089) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 1810525)) (node (node (lf 18143619768341) (lf 141304359002337) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 13422878792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527527676485877828) (lf 140202699612367)) (node (node (lf 10805813397) (lf 3473689) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (lf 7449731147) (lf 57731273269289))) (node (node (node (lf 1122437) (lf 9372022478413690945710) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3359063) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 138551887888456) (lf 35738356244535) (lf 35738356244535)) (lf 66526426865737)) (node (node (lf 1543675923) (lf 17181941980) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 101715631349909) (lf 141303956119745) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 16644104312) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560226109437932765320) (lf 123710025212113)) (node (node (lf 10805829787) (lf 3162407) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 126455112319016) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 16712016073))) (node (node (node (lf 79791760533807327459983364) (lf 132506789224625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691405471) (lf 136353804124246) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930389)) (node (node (lf 117108257235091) (lf 17249067231) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 14362386518) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 9298167940976811278492)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396149973103861798) (lf 12886089792) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129206375243971) (lf 9445746397716005191840)) (node (node (lf 53328528777241) (lf 3309873) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414163272302936090) (lf 131953475846196) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353737) (lf 15973834922))) (node (node (node (lf 1417361) (lf 2040023) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 3342701) (lf 101716705222821) (lf 101716705222821)) (node (lf 9371810785588751548574) (lf 131956831289446) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 51133398212635)) (node (node (lf 47832447000599) (lf 70927023808577) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 17046741118) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 981886983952629915) (lf 3162383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136309) (lf 16107315312) (lf 66524279136309) (lf 66524279136309)) (lf 663629) (lf 1612349146718330918)) (node (node (lf 8265006124671624773776) (lf 3350935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064504349) (lf 139650191573046) (lf 33539064504349) (lf 33539064504349)) (lf 120960574849172) (lf 62129856929839)))) (node (node (node (node (lf 1204359) (lf 140203907735759) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472885) (lf 131954281152576) (lf 139101174472885) (lf 139101174472885)) (lf 48934106603593)) (node (node (lf 1695919) (lf 16712016057) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3441023) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 48929945346057) (lf 141304358969537) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849709) (lf 14362402902) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877768) (lf 9371954918370892693662)) (node (node (lf 14832345237) (lf 3195163) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 136349643374616) (lf 136901614297269) (lf 136901614297269)) (lf 14027448523) (lf 66527500509225))) (node (node (node (lf 1105927) (lf 62129856913489) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3490135) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 123159530176596) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769369)) (node (node (lf 10403094675) (lf 16980345020) (lf 10403094675) (lf 10403094675)) (node (lf 368683) (lf 12080685108) (lf 368683) (lf 368683)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 9482770506747171569856) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447589) (lf 17046757502) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 141302345490649)) (node (node (lf 10671579287) (lf 3375401) (lf 10671579287) (lf 10671579287)) (node (lf 7084382990303170461848) (lf 138549740404776) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192781) (lf 136905372803241))) (node (node (node (lf 7379382255801213173892) (lf 1085498367650955440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 3514795) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 126458467762266) (lf 140200686117047) (lf 140200686117047)) (lf 136903762026649)) (node (node (lf 99516339658901) (lf 17114718431) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 15033475168) (lf 4228259887) (lf 4228259887)) (lf 14295834821) (lf 53332690034775)) (node (node (lf 87421711769747) (lf 3514795) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973036613654) (lf 14228267092) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129207314800843) (lf 15637979301)) (node (node (lf 87046200935750735069642768) (lf 3359031) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399583387) (lf 102266795671606) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906933904) (lf 8389533803))) (node (node (node (lf 1679533) (lf 2089143) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3457393) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581121) (lf 131957099724906) (lf 1581121) (lf 1581121)) (lf 1558296054712582170)) (node (node (lf 84023517546408279781031942) (lf 70926889590897) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 10200743943) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 4093878299) (lf 3293455) (lf 4093878299) (lf 4093878299)) (node (lf 31339772715033) (lf 16912621692) (lf 31339772715033) (lf 31339772715033)) (lf 13758980293) (lf 16040927463)) (node (node (lf 2885984291) (lf 3473729) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977629) (lf 117660227125306) (lf 35738221977629) (lf 35738221977629)) (lf 48934106488855) (lf 69826572574799)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3359055) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971869) (lf 116561655005256) (lf 139100905971869) (lf 139100905971869)) (lf 66526963769431)) (node (node (lf 270353) (lf 141303956054201) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 57349) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 68725987057749)) (node (node (lf 84628054252196339615170568) (lf 141304224751857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 15033491552) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3178785) (lf 2214846491) (lf 2214846491)) (node (lf 101717107875993) (lf 100066832859176) (lf 101717107875993) (lf 101717107875993)) (lf 13893198023) (lf 15638257833))) (node (node (node (lf 581639) (lf 7583965233) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3440987) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956063) (lf 136353669906516) (lf 69823350956063) (lf 69823350956063)) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 70927023595583) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 12483338298) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524836) (lf 11275477032) (lf 103366442524836) (lf 103366442524836)) (lf 58829979607107) (lf 123709890961617)) (node (node (lf 14966579351) (lf 3522857) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405299277976) (lf 105565196386356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553901350691461298487312) (lf 1925227))) (node (node (node (lf 630801) (lf 1024121) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 3424615) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 105015911309471) (lf 139652607492186) (lf 105015911309471) (lf 105015911309471)) (lf 136903761928345)) (node (node (lf 6641530511650192507012) (lf 1153061708313116862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 15704563818) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 120407060603027) (lf 3211529) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 14630920282) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173263995074) (lf 1605796)) (node (node (lf 123705863954585) (lf 3506487) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844155546) (lf 117659958689846) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429617172) (lf 8389484589))) (node (node (node (lf 647185) (lf 1144050660230742198) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 3408249) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738221944865) (lf 136355548954736) (lf 35738221944865) (lf 35738221944865)) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 70926889525313) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 12080021511) (lf 62125695688745) (lf 62125695688745)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 6241394717) (lf 3195157) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 98966247473176) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 11476967587) (lf 3391811) (lf 11476967587) (lf 11476967587)) (node (lf 95509714830349899516968988) (lf 128655343566906) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1540279456911376406) (lf 61030076833839)))) (node (node (node (node (lf 73733) (lf 9372026984762366017710) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3342673) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401632412) (lf 126457259802696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426882073)) (node (node (lf 1319057) (lf 1024093) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 1187845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 105181121517887267174711324)) (node (node (lf 84122774184073) (lf 141304224686273) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 15704580202) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595131529) (lf 106390194929471084095537184)) (node (node (lf 2080595991) (lf 3391779) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 116559507521576) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 128108608430249))) (node (node (node (lf 1630343) (lf 132507192074417) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3342685) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672815) (lf 123159664394326) (lf 69823216672815) (lf 69823216672815)) (lf 123709622509721)) (node (node (lf 46732801155093) (lf 1720445434923302974) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 13422862408) (lf 11611234469) (lf 11611234469)) (lf 11953868503918561476612) (lf 139103053717661)) (node (node (lf 32437673631771) (lf 3227907) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 12215001142) (lf 846777897163456660) (lf 846777897163456660)) (lf 113813212455107) (lf 123709622460577)) (node (node (lf 35736342749209) (lf 3440943) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576050203) (lf 119858847760436) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353743) (lf 61030076604459))) (node (node (node (lf 368669) (lf 1024053) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 9150593986187843141784)) (node (node (lf 30238247673875) (lf 70927023841377) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 16644087928) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 120409073901723) (lf 3244301) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 15436226662) (lf 1515577) (lf 1515577)) (lf 6241755211) (lf 61029942616103)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026805) (lf 128655075131446) (lf 35738222026805) (lf 35738222026805)) (lf 121510330671253) (lf 1639378441600598060))) (node (node (node (lf 1302673) (lf 8121032793) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 3506553) (lf 58827831877675) (lf 58827831877675)) (node (lf 96718788228421268288176160) (lf 139654620758136) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 122060556427418)) (node (node (lf 7895918115861830975622) (lf 70926620958785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 12483354682) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 10805813403) (lf 3277079) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 109961363914776) (lf 66524279119897) (lf 66524279119897)) (lf 5436465223) (lf 62129454243913)) (node (node (lf 10773096719422698307588) (lf 3227975) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139101174472891) (lf 139650460008506) (lf 139101174472891) (lf 139101174472891)) (lf 14967054551) (lf 69826438291503))))) (node (node (node (node (node (lf 286725) (lf 140203907735783) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 3457353) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021021) (lf 123158187999296) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962077846)) (node (node (lf 1695879) (lf 17249018073) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 3359103) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744829) (lf 53332555817045)) (node (node (lf 18143619768329) (lf 141304359002305) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645356941328) (lf 14227767303) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135164195684672269221896) (lf 140202699612319)) (node (node (lf 12684894365) (lf 3490073) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719541) (lf 126454038577176) (lf 106115288719541) (lf 106115288719541)) (lf 6375989319) (lf 66528037642313))) (node (node (node (lf 1220741) (lf 1974385) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3408215) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 139651399532616) (lf 35738356244527) (lf 35738356244527)) (lf 66526426865689)) (node (node (lf 1812127763) (lf 17181941948) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 119307817394325) (lf 141303419248833) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 16912449543) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 141302345490653)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184553) (lf 128654135607336) (lf 136902151184553) (lf 136902151184553)) (lf 62127843434569) (lf 16712016041))) (node (node (node (lf 79791760605864921497911300) (lf 141303419117745) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 3440993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117051) (lf 138552827412566) (lf 140200686117051) (lf 140200686117051)) (lf 123709622493337)) (node (node (lf 99516339626131) (lf 17249067199) (lf 99516339626131) (lf 99516339626131)) (node (lf 846773498580123812) (lf 14630469637) (lf 846773498580123812) (lf 846773498580123812)) (lf 14295802051) (lf 9298154428528259072156)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149973103861782) (lf 13422362641) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129207314784459) (lf 9445746397716005126304)) (node (node (lf 53330676293661) (lf 3375413) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814563866) (lf 136351522422836) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8265082710607389065360) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 2039991) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588751483038) (lf 136354877866086) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909840411)) (node (node (lf 47832446984211) (lf 70927023743073) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 1187847) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 981886983818403986) (lf 3211535) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558569) (lf 16643981329) (lf 35737953558569) (lf 35737953558569)) (lf 630853) (lf 1612345848116068390)) (node (node (lf 8265006124671624741008) (lf 3375425) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860085) (lf 105565599039546) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740) (lf 69826572574823)))) (node (node (node (node (lf 1335431) (lf 140203907735727) (lf 1335431) (lf 1335431)) (node (lf 11611218085) (lf 3195211) (lf 11611218085) (lf 11611218085)) (node (lf 139101174472877) (lf 136352327729216) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882133)) (node (node (lf 927837191354318982) (lf 16711884985) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3473791) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 48932092846103) (lf 141304358904033) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783081) (lf 14630469639) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 9371950412022486253726)) (node (node (lf 14832607389) (lf 3244315) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719529) (lf 138548666662936) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 16175145191))) (node (node (node (lf 73735) (lf 62129856913457) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3539287) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738356211743) (lf 126458065109076) (lf 35738356211743) (lf 35738356211743)) (lf 66526426767385)) (node (node (lf 10403111059) (lf 140754468700348) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 12214255621) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 6789122479188201341064) (lf 9482770506746634698944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 10200743953) (lf 103916265447573) (lf 103916265447573)) (lf 50032947060803) (lf 123710025179297)) (node (node (lf 12819095707) (lf 3408169) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594024) (lf 139649252048936) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192777) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 1153054011731607728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117039) (lf 131956025983066) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930377)) (node (node (lf 117108525703317) (lf 17114718399) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 14295867589) (lf 69825498701915)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 14362001425) (lf 105015777091751) (lf 105015777091751)) (lf 129207314768067) (lf 1900740)) (node (node (lf 87046201075363972919820304) (lf 3408183) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911211163) (lf 105565330604086) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 7584178253))) (node (node (node (lf 918828892453732484) (lf 1892567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356228129) (lf 136355146301546) (lf 35738356228129) (lf 35738356228129)) (lf 1558297154224209946)) (node (node (lf 87421443301523) (lf 70926889590881) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 10201653272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 123710025195727)) (node (node (lf 6241361947) (lf 3326223) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 17046683665) (lf 66524279136297) (lf 66524279136297)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 2886000675) (lf 3506497) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311925) (lf 119859250413626) (lf 68723839311925) (lf 68723839311925)) (lf 52232641372183) (lf 69826572574767)))) (node (node (node (node (lf 1597603) (lf 140203773485263) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3490127) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 117661166649416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348761)) (node (node (lf 401425) (lf 136904835801273) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 1105925) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 84628054252200188107210760) (lf 141304224751841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030833321) (lf 15435874311) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3211553) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 102265856147496) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 111225898279995991730552880) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3490139) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 138552693194836) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764505)) (node (node (lf 29139004465171) (lf 69826438225983) (lf 29139004465171) (lf 29139004465171)) (node (lf 368677) (lf 12885426181) (lf 368677) (lf 368677)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524820) (lf 12080021521) (lf 103366442524820) (lf 103366442524820)) (lf 12175256455500821782594) (lf 141302345474265)) (node (node (lf 14966841503) (lf 3195179) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 7449960523))) (node (node (node (lf 237573) (lf 991317) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582280) (lf 3457383) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (lf 9150593986187843240136)) (node (node (lf 7822122132367603810436) (lf 2105473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 16107044869) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 120409073885339) (lf 3227913) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292327) (lf 15033171985) (lf 12819292327) (lf 12819292327)) (lf 1679437) (lf 15570862244)) (node (node (lf 123708011454623) (lf 3522871) (lf 123708011454623) (lf 123708011454623)) (node (lf 103366643761306) (lf 119858981978166) (lf 103366643761306) (lf 103366643761306)) (lf 121510599237829) (lf 8389533773))) (node (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3424633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 70922862469153) (lf 138554572243056) (lf 70922862469153) (lf 70922862469153)) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 70926889394241) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 12080701492) (lf 62126769446959) (lf 62126769446959)) (lf 8486430125394151096454) (lf 140202833862871)) (node (node (lf 4093878293) (lf 3227925) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023605) (lf 100065759117336) (lf 66524816023605) (lf 66524816023605)) (lf 990906280989769924) (lf 1071984270166769830)) (node (node (lf 11476983971) (lf 3457347) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187765) (lf 131953878499386) (lf 106115557187765) (lf 106115557187765)) (lf 12617996333166656798742) (lf 69826438324303)))) (node (node (node (node (lf 172037) (lf 8855513644349823500462) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3375445) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298010295745849426076) (lf 128656283091016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287332425)) (node (node (lf 1450129) (lf 1024061) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 1089553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 16107044871) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668971721) (lf 106390194929471084095471648)) (node (node (lf 4228112411) (lf 3178789) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 117659019165736) (lf 101716973658265) (lf 101716973658265)) (lf 16040845519) (lf 16712081641))) (node (node (node (lf 1122313) (lf 132507191877809) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 3318163) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 126458199326806) (lf 69823216672799) (lf 69823216672799)) (lf 136903762043081)) (node (node (lf 83418980840616371454885892) (lf 14093889002892771967038) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992683) (lf 14227767301) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 9298167940976811344076)) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499191) (lf 12482723857) (lf 1499191) (lf 1499191)) (lf 120410416455883) (lf 141302345441441)) (node (node (lf 53328528793625) (lf 3522863) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371881812010) (lf 123157382692916) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556937) (lf 1630363545428901930))) (node (node (node (lf 630813) (lf 696373) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 3178861) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187708924056)) (node (node (lf 47830433718291) (lf 70927023841345) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 16912449541) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 69825364451415)) (node (node (lf 120409073868947) (lf 3260685) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558581) (lf 15704342545) (lf 35737953558581) (lf 35737953558581)) (lf 630859) (lf 57731273252903)) (node (node (lf 123708011454617) (lf 3522875) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026797) (lf 131953610063926) (lf 35738222026797) (lf 35738222026797)) (lf 120960776315076) (lf 1957999))) (node (node (node (lf 1433745) (lf 8121032761) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3539321) (lf 58827831894059) (lf 58827831894059)) (node (lf 96718788228421268019740704) (lf 139654889193596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 999920078253801626)) (node (node (lf 7896026205551489900678) (lf 70926084087873) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446953) (lf 12885426183) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3375385) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 116558433779736) (lf 35737953443865) (lf 35737953443865)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 10773132750418740527108) (lf 3342663) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 103916399665325) (lf 109964048269376) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943) (lf 132507192090855))))) (node (node (node (node (node (lf 548869) (lf 132507192058063) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 3490121) (lf 11611185315) (lf 11611185315)) (node (lf 106115557138605) (lf 126456722931776) (lf 106115557138605) (lf 106115557138605)) (lf 1777753)) (node (node (lf 1433759) (lf 17249018041) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 31338296188951) (lf 141304358969585) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 14228185172) (lf 97318524526761) (lf 97318524526761)) (lf 99135754491495030974873608) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3522841) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974313) (lf 128653061865496) (lf 101717107974313) (lf 101717107974313)) (lf 7449862223) (lf 66528037642281))) (node (node (node (lf 1351813) (lf 7584211025) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 3424599) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 117661971955796) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769417)) (node (node (lf 1234000593027235859) (lf 140754468700348) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 139103053766869)) (node (node (lf 101715094446217) (lf 9482770506747171700960) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074917) (lf 16912539772) (lf 4094074917) (lf 4094074917)) (lf 8560262142083443769480) (lf 123710025212065)) (node (node (lf 12819112095) (lf 3227943) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 131952670539816) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 15638012073))) (node (node (node (lf 110512261243017) (lf 1153054011731804368) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 3473761) (lf 1384489) (lf 1384489)) (node (lf 106115691372719) (lf 139652339056726) (lf 106115691372719) (lf 106115691372719)) (lf 136903762026697)) (node (node (lf 117108525670547) (lf 141304358887615) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 14630821978) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396146674501730326) (lf 13422960712) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120410416439491) (lf 9445746397715736690848)) (node (node (lf 53330676293657) (lf 3391797) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559979) (lf 138550545711156) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 15772237994))) (node (node (node (lf 1417373) (lf 2089191) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 3375473) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371810785588483047582) (lf 138553901154406) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1558297154291458122)) (node (node (lf 47832447049751) (lf 70927023743041) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 1105937) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 16644186232) (lf 35737953558553) (lf 35737953558553)) (lf 761933) (lf 13208364209916567142438)) (node (node (lf 1335331) (lf 3408193) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 109963645616186) (lf 68723570860077) (lf 68723570860077)) (lf 1761367) (lf 62129856897103)))) (node (node (node (node (lf 1597575) (lf 140203773485287) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 3260747) (lf 12148088997) (lf 12148088997)) (node (lf 139101174472861) (lf 138551351017536) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603545)) (node (node (lf 1187857) (lf 141303956185305) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3506559) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 84628054144109948558278664) (lf 141304358904001) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849705) (lf 14630838362) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3277083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719513) (lf 139648178307096) (lf 106115288719513) (lf 106115288719513)) (lf 14966989007) (lf 16712016103))) (node (node (node (lf 188423) (lf 62129856716849) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3359067) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956087) (lf 128657088397396) (lf 69823350956087) (lf 69823350956087)) (lf 123709622509781)) (node (node (lf 84672462880915) (lf 2089087) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 12214902838) (lf 4094042157) (lf 4094042157)) (lf 1450199766641705027) (lf 123709890928845)) (node (node (lf 7969714099905612644488) (lf 9482770504547611443392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973625493) (lf 10201735192) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 14966579355) (lf 3424553) (lf 14966579355) (lf 14966579355)) (node (lf 9150418326558640242840) (lf 100067638165556) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 101553310987325458780586000) (lf 136904835670185))) (node (node (node (lf 237585) (lf 9445818464106941382832) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117023) (lf 136354072559706) (lf 140200686117023) (lf 140200686117023)) (lf 123709622395033)) (node (node (lf 117110136316053) (lf 17114587327) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308727) (lf 14362484822) (lf 12819308727) (lf 12819308727)) (lf 981897982156300482) (lf 1900708)) (node (node (lf 123705863954589) (lf 3424567) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466222637226) (lf 109963377180726) (lf 104466222637226) (lf 104466222637226)) (lf 1744981) (lf 7584178221))) (node (node (node (lf 253969) (lf 1892535) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356162593) (lf 138554169589866) (lf 35738356162593) (lf 35738356162593)) (lf 122610379350219)) (node (node (lf 100615582834835) (lf 70926889590849) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 11274616839) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3391763) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136281) (lf 17046839422) (lf 66524279136281) (lf 66524279136281)) (lf 14027432133) (lf 15638257863)) (node (node (lf 1306066984232058915) (lf 3522881) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (lf 1540282755513507910) (lf 69826438324327)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 3178833) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401697964) (lf 119860189937736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526426882121)) (node (node (lf 663569) (lf 1153058409375531192) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 1089543) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695665) (lf 68725987057741)) (node (node (lf 84628054252200188107194376) (lf 141304224751809) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607917) (lf 15436144742) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 53332287299617)) (node (node (lf 4228128799) (lf 3277089) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 141303419363561) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3539291) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 139652204838996) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509769)) (node (node (lf 29139004497941) (lf 1720445434923434078) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 12885991488) (lf 499757) (lf 499757)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 12080783412) (lf 101167217803412) (lf 101167217803412)) (lf 12175328513094859710530) (lf 123709890896033)) (node (node (lf 8191210140627843104918) (lf 3260715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399003) (lf 116560312827956) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573321) (lf 7449960491))) (node (node (node (lf 368645) (lf 991285) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 3506535) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (lf 8265118743802991411352)) (node (node (lf 7822230220957683957892) (lf 70927023841401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 16107217008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292311) (lf 15033573472) (lf 12819292311) (lf 12819292311)) (lf 5436448843) (lf 1892455)) (node (node (lf 106113677893785) (lf 3359035) (lf 106113677893785) (lf 106113677893785)) (node (lf 104466155389082) (lf 123157516910646) (lf 104466155389082) (lf 104466155389082)) (lf 121510599237781) (lf 8389533741))) (node (node (node (lf 647215) (lf 8658034777) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 96718788228421268288241712) (lf 139654083887216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122060556427466)) (node (node (lf 118209782161559) (lf 70926621089889) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 12214255623) (lf 35737416605737) (lf 35737416605737)) (lf 8486466154191170060422) (lf 123710025162911)) (node (node (lf 6241624093) (lf 3162391) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 102264782405656) (lf 31339638497305) (lf 31339638497305)) (lf 1695823) (lf 1908841)) (node (node (lf 93469629776035) (lf 3178821) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187757) (lf 136351925076026) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755446259734) (lf 69826438324271)))) (node (node (node (node (lf 303109) (lf 9372026984762365821102) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3391829) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808193998979228) (lf 131954818023496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769429)) (node (node (lf 1712273) (lf 8389369917) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 1187973) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 119309428007063) (lf 141303956250849) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 16107233392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 106390194929471083827036192)) (node (node (lf 4228112407) (lf 3195173) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 119858042454056) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 16175145161))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 3342687) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405495) (lf 128657222615126) (lf 106115691405495) (lf 106115691405495)) (lf 119311441666201)) (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 14228168788) (lf 11879686309) (lf 11879686309)) (lf 13490495683) (lf 8265136760400524181660)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772698647) (lf 12483436602) (lf 31339772698647) (lf 31339772698647)) (lf 129206509478091) (lf 9445746397716005191888)) (node (node (lf 53330676293663) (lf 3178801) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881811994) (lf 126455917625396) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 2089209) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 3244397) (lf 101716168335497) (lf 101716168335497)) (node (lf 7084410014100092207262) (lf 139653010145376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1794139)) (node (node (lf 30238650343447) (lf 70927023808625) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 16912523388) (lf 16040468655) (lf 16040468655)) (lf 56630151012419) (lf 52232909938719)) (node (node (lf 837756402579759250) (lf 3293453) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813353) (lf 15704662122) (lf 31339772813353) (lf 31339772813353)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 7084274890716363292816) (lf 3277117) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026781) (lf 136351656640566) (lf 35738222026781) (lf 35738222026781)) (lf 120960776315028) (lf 62129856929895))) (node (node (node (lf 1695889) (lf 8120901689) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3187075) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228420168508112928) (lf 120960977551514)) (node (node (lf 7896026205551422750854) (lf 141304359002361) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91880723694654925561987088) (lf 12886007872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 140202699612375)) (node (node (lf 12684861595) (lf 3408153) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 117657945423896) (lf 66524816023593) (lf 66524816023593)) (lf 7449747535) (lf 66527500755017)) (node (node (lf 95119098552483) (lf 3375433) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 116561118134336) (lf 103916399665309) (lf 103916399665309)) (lf 14564384919) (lf 140203907735787))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192058031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148056227) (lf 3539273) (lf 12148056227) (lf 12148056227)) (node (lf 106115557138589) (lf 128655746220096) (lf 106115557138589) (lf 106115557138589)) (lf 53332287348821)) (node (node (lf 1695903) (lf 16712016089) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3408255) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 48930482233367) (lf 141304358969569) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783085) (lf 14362001415) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527523827993837576) (lf 9371954918371161129118)) (node (node (lf 12684861589) (lf 3162395) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 131951596797976) (lf 101717107974297) (lf 101717107974297)) (lf 100949364644900102929465414) (lf 62129453998121))) (node (node (node (lf 1613957) (lf 7584210993) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 3473751) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 119860995244116) (lf 69823350956091) (lf 69823350956091)) (lf 53332287234073)) (node (node (lf 10134659219) (lf 140754468700348) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12080021509) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 119307280490633) (lf 9482770506747171700928) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 17046683655) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 123710025179345)) (node (node (lf 14966595743) (lf 3309863) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 136350717116456) (lf 136901614182553) (lf 136901614182553)) (lf 53331750395977) (lf 136905372803273))) (node (node (node (lf 6198790635083801870468) (lf 1153054011731804336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 3490145) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 123159932829786) (lf 106115691372703) (lf 106115691372703)) (lf 119311307448473)) (node (node (lf 117110136283283) (lf 141304358756543) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 15033171973) (lf 3288719399) (lf 3288719399)) (lf 13758963909) (lf 1826911)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 14227767313) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509461699) (lf 9445746396616225063072)) (node (node (lf 87045020344130017658339344) (lf 3424565) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559963) (lf 139650057355316) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 130857655943338))) (node (node (node (lf 1679517) (lf 2089175) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 3441009) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371806279240076607646) (lf 139653412798566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1558297154291458074)) (node (node (lf 84022336846697872777953286) (lf 70927023611969) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 1187975) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 105784551419033653416149022)) (node (node (lf 2214830107) (lf 3260687) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 16912449553) (lf 66524816023607) (lf 66524816023607)) (lf 14027432139) (lf 1612349146650951718)) (node (node (lf 2617548835) (lf 3440961) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977645) (lf 116560715481146) (lf 35738221977645) (lf 35738221977645)) (lf 52232775721031) (lf 62129856897071)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 3342667) (lf 12148121765) (lf 12148121765)) (node (lf 139100905971885) (lf 139650862661696) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348809)) (node (node (lf 139273) (lf 141303956185273) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 3539327) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 53332555767885)) (node (node (lf 84628054252200188107210772) (lf 141304358772929) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 15033171975) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035271) (lf 53332690051105)) (node (node (lf 1302559) (lf 3522845) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 98967321215016) (lf 136902151184567) (lf 136902151184567)) (lf 16040730831) (lf 15638257865))) (node (node (node (lf 319495) (lf 7584161873) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3391835) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956079) (lf 131955623329876) (lf 69823350956079) (lf 69823350956079)) (lf 119311441764553)) (node (node (lf 1220629) (lf 70927023726655) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 12482723845) (lf 401453) (lf 401453)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 7969822190145161576596) (lf 9482761497348356702400) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 11274616849) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 123710025113761)) (node (node (lf 12819095703) (lf 3457321) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433495704) (lf 102266661453876) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 101553901283135817486237712) (lf 9150666052579047833768))) (node (node (node (lf 368657) (lf 1153054011328954544) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 3408231) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 105015911309487) (lf 138553095848026) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930329)) (node (node (lf 117110136348821) (lf 140203773386943) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 15704342533) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 53332690001999)) (node (node (lf 102814874558611) (lf 3178761) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639127) (lf 14630469649) (lf 12416639127) (lf 12416639127)) (lf 1053955576194228418) (lf 15570862244)) (node (node (lf 106113677910169) (lf 3473719) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466222637210) (lf 116560447045686) (lf 104466222637210) (lf 104466222637210)) (lf 6241820693) (lf 8389484621))) (node (node (node (lf 385041) (lf 1761463) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 3375481) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 70922862583841) (lf 139653681234026) (lf 70922862583841) (lf 70922862583841)) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 70926889525345) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 11275395112) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3178773) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 92369177608216) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 15638257831)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 95509714816837451367415836) (lf 126456320278586) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1540282755513507862) (lf 61030076833871)))) (node (node (node (node (lf 1089541) (lf 9372026984762366017742) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3211601) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697948) (lf 123158724870216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 48934106505241)) (node (node (lf 1187977) (lf 2072701) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 139269) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 141304224686305) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 15704342535) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 106390194929471084095537232)) (node (node (lf 6375612447) (lf 3359011) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703129) (lf 109962437656616) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 132507192074449) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3178845) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705567) (lf 119861129461846) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930391)) (node (node (lf 46731190542357) (lf 1720445434923434046) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 13422362629) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 139103053717709)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 12214255633) (lf 103366241058964) (lf 103366241058964)) (lf 12175328519691929477186) (lf 141302345441489)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 33539064422427) (lf 117659824472116) (lf 33539064422427) (lf 33539064422427)) (lf 132505178595529) (lf 7181262891))) (node (node (node (lf 630789) (lf 1024085) (lf 630789) (lf 630789)) (node (lf 97318121824421) (lf 3539303) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (lf 9150593986187843240088)) (node (node (lf 1237015) (lf 70927023841393) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 16643981317) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3195149) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 15435874321) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 61029942616135)) (node (node (lf 123705863938201) (lf 3391803) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 1639378441197944876))) (node (node (node (lf 9961593105864873607174) (lf 8658034745) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 3473785) (lf 32438747504683) (lf 32438747504683)) (node (lf 96718788228421268288241696) (lf 138555109113976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 999920078253801626)) (node (node (lf 6715326495144419672198) (lf 70926621089857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 12214919222) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489772093574) (lf 140202833862863)) (node (node (lf 85837127663781805736280084) (lf 3211543) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279119913) (lf 105563317338136) (lf 66524279119913) (lf 66524279119913)) (lf 5436465227) (lf 66528037642343)) (node (node (lf 1351717) (lf 3195205) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 138550948364346) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881991) (lf 69826438291535)))) (node (node (node (node (lf 565253) (lf 9372026984762097385646) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 3424597) (lf 56628003266595) (lf 56628003266595)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (lf 53332287332377)) (node (node (lf 1204243) (lf 141304224522429) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 10200743941) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 88520954912905) (lf 141303956250817) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 16643981319) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 106390194929469984315408416)) (node (node (lf 6375596055) (lf 3227941) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 123156577386536) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 16175145129))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 3375457) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405487) (lf 131955757547606) (lf 106115691405487) (lf 106115691405487)) (lf 123709622493385)) (node (node (lf 99516071190675) (lf 17249067247) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 14362001413) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 9298167940976811344028)) (node (node (lf 32437673615379) (lf 3326211) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 12885426193) (lf 34638307581975) (lf 34638307581975)) (lf 120410282221763) (lf 8302034753247350751392)) (node (node (lf 35736342732825) (lf 3211569) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584834534455803985946) (lf 128654940913716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 15973834954))) (node (node (node (lf 1286289) (lf 2040039) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 3309933) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588751548590) (lf 128658296356966) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 52233044189259)) (node (node (lf 47830836387863) (lf 70927023808609) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 17046683653) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 981871590655615122) (lf 3326221) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813337) (lf 16107044881) (lf 31339772813337) (lf 31339772813337)) (lf 6241787981) (lf 1612349146718330950)) (node (node (lf 8264866511433774596240) (lf 3309885) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (lf 118761551593620) (lf 69826572574827))) (node (node (node (lf 1302663) (lf 13872528070709319761976) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3219847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 1253401) (lf 141304359002353) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 13422362631) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 122610245099679)) (node (node (lf 14832345243) (lf 3424537) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 119856968712216) (lf 66524816023577) (lf 66524816023577)) (lf 5302214727) (lf 66527500754985)) (node (node (lf 99517145063587) (lf 3408201) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 117660629778496) (lf 139100906021045) (lf 139100906021045)) (lf 14967038151) (lf 132507192090831))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c4358acb0eea084c07f877d156e35244c88ab29aa3102c0354055957e346455f8005020e04140cc833f00aa11c26a7ca811439353666189fc80ab2afc07f801f003201540e28ac710d6219c5658adf11c221fc5378a77129a251c5418a03116e1d742838d43156d352e26185da9a9307146a3cd43158d351641987dd0fad350e31a885310a22aec56d8d4189921abc2ed4d3f872a08341354d3b91ba1f8c43f88b71a0729bc661ca85150501565598aa3042601544c8ca991526005c429885500ae2aec5538c970091015e42a8aa7041a0e541374055954601540298a971522330c3c88acb044601dc4b08933132226f452d81cb05fa015c02a88511a761f5a661c79115961e9455b84d71a061e7c4fe8ad3129a1f946614d3d8ebe33fc5374d3b8f4a1e7c55b8ad311ea16ac3ee887f106629cc53a8a669a6f214c64b8aba9a3b13243a74d0b94ee21fa683c4d70ebd326e50187ef94d629da002c0050fde03845558d2b15561dfc68d4a11952e000c548807704522594506ca6d13491fbe0028abf049211c64308ad684931dfc68240059a0e03845558d2b020e041400e8019000a09544d7894714ee215443f8aa711a6214c4288abb15b634cc6868ab2800b341c0708aab020e04140db8199026e035c54c8a9300a62a5c001800115220b1c1248aaf028a261c4c48933126e342c4b18977134621fc03b822914de15d44a68a21149a001469087ef038a2b0c5678ac708e20f54149808b0dde06d2238ca9915261144227808a84930b1c68380e11556092408381050332014c54b800300022a44238807712c2258c4b28933126e24ec4c88d0b1312269443f8147045229bc4a689d514422a0c69b8053152e072c36485ed0eba22d449ec86915bd229e42a8aa688e32aac68e8471156600144a6886914de2b7c42a887f11aa237c55388d310a62b6c5638abb0a6f1024239c6af114d11c6236847108e621fc537894d13aa0eea002c2c70332015c02a8053152e00140008a11144229346908147130e26244c68933126e24f44c889bd12ee268c50681cb06021fbc3f28537193534e648188a09a0f2afc6838d189a6f11b423883ba9a6b13242934d298a0e34064a48a0493f3214455983b79a1a2b6a124c213059a09244fc821d15560edc3bf8d2a876f2aac0cc8d01076e041c08280d700a62a5c00e801b00322a4412a89a9135626bc4a68943128e288452689c514ee0c9c553886315ae21fc429885115762b6c6948d2d00ee258449989911a662acc0e5838311be0d5c2248ade9a67234c698c1c5158e34be35788a09a5b13842f685850ebd34a6555886f157d27e656589f910da2aaa68fc8bd1a13289453a8a8893f32b2c070886b157d26d653689f8849306641668d01076e0ee4083810500aa014c54b800300022a4412489b5028e34245558d19157e347468f894d1442348403b8963126e26cc1408d291a57218c56b4d29952e2a4403b89611266347c4a68a831a1621a456f8d278fda22da692c6af1a47245c4504d218db213842f64d1f85da06dc00e801b138629bc1938aa710c62b5c43f88d308e621445598adb0706344268ecaab1a3721b45654d1990de2aaa68bc4cf0ebd345634086649a27200c4264d03803e00646814d118812128a4dac249059a041c0828055152e000c5488987131226344998937127a258c4bb89a3136a01dc1408d0915561fbc526894d14de218c56b8d0b10fd343e4818d0d8812228a685c9bd132201540298a9708e6072c47a83009a130384683c21d157e34164358aca9a07141c2bc850a8fdf000c0008a9101d208a427087ef0ebd340602a8053000600040a2827f131a298c4da4cff950a293267ec5dd0bbe0ccc0c58cfb8ae201aa67cc4cb0bae0cdc2038cf7880a01aa67ac56b114133ce46a88b699e30934677ca4d150a26a2676c28507a133ae22b8455011533a607280e31969339e1a0876119cb273c671ca6b14a533860c583ce99bf056c33c4cdd81c20d0a66dc21d0681286e50d8a2099b322fc4514a1b929a286a66bc7510e961e8c1084cd58d5201aa4abc05d0392255c53f899299a7258c668c05d199f24dc4ab4ccd8fba1d82498c931000d332e2a587c49993001c02e893114fa2552663ca6f198b2a144e44cc3949a1d7a660c401115132fe2a48cbd8e0219d265dc3f3079d32e621988b6996f139c2a284b4996b08841118cb3800e01dc49a8a7f12c532c64b18076995f12c43df4cad83ee1d42655c4c30ea132a64298c28994f0834022826e994b07fc19a4ca389921d2a650c0cd0bbd32766518c0917963274640836b06da0d645ca8b7710a632845fe4ca399462f6c630836710fe1dd43be88530e9630742648c8c994732741ac836706fa0dfc1b98bad17222dcc4298bcf1943083464fc0cd0669327643f87750eee1e0c429874b1856132460c4c9b89c21b3c2d2858699331dd43bb877d0efe30745d28c9789923256106874e99272ef43bb8bc0990b32146414c8b86e62f2a642cc8519160834648cbcb191f0df45c84c8d98561ddc6174c8b990a0dac1b3820d172932263028c7f0bb61324643cc87187218946094c878c22185460b4c8586b20cc4641cc8117960dcc5d64c8186c20d9c5d84c7f98fe320461286111851320630e860b187131fe6188c410c0e316263ec023015205ec0ae807900d5) (ReplayFast.packedGroup 6 0x454888b9116e1b8c36d82cb1b2934ae0708aab0c3234aa02bcabf10de015a6a3c8b519d7330c51f49c5803a006c00c8115064e042c4be497785ca022a49bc9451485242608589e480af2afc09b8aab126e2acc02b886115ae24242758ade9213107c2198aaf10aa32ec55344eb90a213aa2bec8df0daa1c7429bc57d1169042e54089c480af000c0cc80ff00360064484810b067a33ac08a897b130625344a48a8314f2015c4bb44eb95b621546878aa68493007c00c87751b36142c2d58ad280af218456b8d47158e084c54c8a93002e13ac024805711aa14dc56d405790fe1dd412480571545351e46f8dc089d713ac46f8d4689d737046a344718b821eac427410b800611c448480d70216218456b86230c5218ac55d8ac7156e25dc302886115ae21d454c8a93002e21ac5658dab117222dc36387db0fc61fb43018ad3159e13ac27485c10e7a1d1435686b10d36074c2a6806b011636f614387c69b6733144d449098006066400d801911a636fc19e8db3022a25ec4a68a831b7a2b1c4848dc180a62a5c0008a91117222dc36a86cb05a236526dec91b124236f26dfc0031b6611c2484cadf120624246decadb1b77214456b4db9822a36de53c8db59492260a238cd5d06da11c26aec01b003204546ae897a9b67218456b8629158e246c6c44db18fc622da6d7c7750efe325c5514dad8fda1d9a6d5ca89128a27341a04da9898a176a6d3c9c9150a278a49bcabf19d624da6d2c94514e5368e6758abe930f29f44c34da194e629d44f34d9b8f261ea4565821d154533ae67584709b33250c52c87ba99d7181431186290c562aec5638ab71a82362264cc4c90bb524de55583650006006c00c811512f625344e48d99083e24dc1a049898366119249bc41f12fe25144f3897b129a2a0c0cc8c9915b6366c20f8a991526014c54b8001152211dc23d83df058e2abc0a28989126e258c03b857519d62b7c2c2c8b90b0a22da6cfc8f91ade2b1a6cec3d7114536664bd894d139236644338adf1a6f10b41a047ef91a623f447f8ad715a621fc3f787750f0621545518ab71a6e2a9a6ccc199067e326456d8d991b3723b42384d9992fe25144f3813708ee0f5c1ef8d97879e2aba64cc983129229e44bf894513ce25ec4a68a831932219c56f882b08e1365603b814712c6364653f89889057238423d88b710fe0bb43ed87751056211c5694c9991a611ec1638c9915be23f412b88a715ad32664698053152e000454888b9116e161403b8963126e26240a386cb158e244c48b8ad715a620ac43f425791a623f447f8ad715a621fc17d87750f062a8c69b8ab68007035c083800301c2326412b4d8d87f20f3a12bcab3155606dc54c8a931b1a2b1c12b841f089211142238adf011636446954d938f522b4a6c8c6d115322a4c00b88df11722a244a28a2510a6215442885ed15762a9c56d84cf08120e0c1998331018e033c1078207002a01ac26185390969095e5558d2b15662aac12b8d889b070a5c3e042579532215455384090706360c24c833106ae246416c82bd04ae0c6a6c6cab3155634ac6c68d889b1f340c45c4d8d923614de4298855157614dc5534d8b881222926c4c85115b5361e3f488b49b0b253454188b89b0710241c1849c99330714563800301c22aac09b8c991a56107c42a88511ade2a9c56d8adf084e2abc6c0c3ff079d35fe2658d7d8bc235ee19787509af3338c3b14d778b72212a6bac20d0f4a1d326aacce30ec1326600180e11556041c08281371a560714563886915be214c42a885111c22aec5538adb0d5e21b46aa8acb15062534537887f1a4632626b9c4cb00d51fbe00e801905f61e1412587ef10fd35c64a389ae9adf214c4288abb15b635b63578d6b92022282001cabf000611c26b4c91501d30fe445140038006107c55f813710aa21445538adb01d22acc2048d6715be32ec55784331a31359e48188a281d32afc074897790ce2b7a074c19900a600045488427085a0514074898914fe25da6b2c6b71141000e55f800308e1358e66189c280ab110c65d4003957e000c083810500aa34626b0c8df1abf1b2c45c4055803a006402a8aa310d62b2c3bf8251135235764a689c906811fbe3f789ae9ab7238456f4d57841a0cc2699c3ff114501561a089c9129a29bc02a877510aa2a9c68dc20d0e9924ee18b84a280ab215443f8aa710a6214455d8adb041a34cc5598409000b0e5419840038332035c002805501c224ec5558aa30426014c001800115220b3c11289a3126e26240a2841f10d20d5c56f838b084e2aca49dc05501c22aac69580d703320414083800500aa038468d877515562a8c10981b710da21a45658adf0eb21d6c3bb877d15a62adc6ab8ab307160c5c1ab8d3f087a2a9c557893b07ae0f8c251891915b5355e0e288e1158e22dc2e08a89128a289442988510bda2aec56d86c70c7e1abc48b873c9a372aac68d8d2a934b2454451493b80a62a5c00e801b000600045488327138625344ea8a2107760b3411289a3134a24dc49d898912ca051c69080769a37355c68d4d5987fe2b6a6abcaab1546084c20f8855154e0e141ab4d1b9556346c5514d55838a238456388b90d8e1b6c5618d538d3619e268dcd1b10aa2a9c106886915be34ec56989918f3e1d3202ac055157e00144c884709a930e8c18b82709323)) (q (ReplayFast.packedGroup 6 0x126a50ec84f14230b744224a0384021d324e1ca6b14052526103874c905710cc02943b7858201aa12bc42d116d092656b8001153e09241ac83b710c62aac415889504ae2a9c1ae87a31545095e44a877510ba2b7c42f8acb10c22afc00f801904ae1e6c3d08ad3156e1f8c26c88a79a521d7a415c85d15be217c5658861157e007c00d86050c9219443278abb156e2b1c42d8a1109b21b445538ab30bda364c5118d4f0ba11d5e4a68a210bd90ede1248ad710c62aac1db8aa710b20d6c56d891515650ede3ab88631556220c1ac8001153e20ac55d885715b624545598363076d1d5e3ab8aa710b22b6c3d1891515460dbc5594757911a234c4a48abb10ae2b6c48888fd122624543d0878d15a62b7c5638ab3156e2b2c3ab861b1a990ede68d8aa284932b5c0008a9f04922a9c453885b10b22aec56d864913862254431885f10ba1dd43cd87a10f462aac5658adf15a62adc551821d0fc60edc67787609387000454f801d00360e4c1d283a715562acc551885f10ba2b2c56f821d085a0d044e4894d138636741934a1b929a29343b148a795ae0924553885b10b22aec56d891111fa244c48a8ad315be2b1c5598861157e1b44453874b09922adc3078a10914f1e843d1878d156e2a8c565860f09b2229c2f6893d1351250e3688759885a22e21dbc01d003208743c082508493000454f83b70eb2095c12489429423218c42f885d15562b2c56f842d09b2239c4eac6d100a626be68485ec930729d45124943873e007400c889510c6217c3ba8aab15961e8c3d08aa3156e087426c876319de094212bc39f0c0a22544158abb0c12095a3acc88300022a7c1cf8759158e244c56d885710562aea3acc3b71286234c0008a9f1306252455d885715b6244447e89150f421e345698adf0eb22aca4a4c00112922a7a4c1c8d3073e218c42f885d10562aac5658adf15761b4442b8adb122224545698ab30fc610b445a8d4d15062a2455b894d128a26a44e688a706822a8c1098ca69287000454f860512862aec4a4c39f1055250e3038d2a8493000454f839f12861924328864f15762adc56382491b11250e44a885f10ba1924328864f15962b7c55d8ab7158e13646c486d1143617b249eca851441092650e89430492365a453c01d00321dec275482b9532005c0668cfd06660b0419a4759956e2b2c6a68757885a365a275c2fb04a9095e3d08ab6800336fc56b893d1b7e2b5c4538001152e36fc12b80e101be13ac5598aab15ae2a6400b838310a6214455d8adb08120ccc198857d819e083c03586b7115113ae56b88a7155621b4565886915be2b5c429885115762b6c41584eb0eb22a8c5378385041a253419889d507ae0ffc5578427077915ee2cf874289d713ac56386af1142245c2bd878515a513ae470801b00320714368811512f625fc4c08983129a25144a3894914422a0c52189af14f217b402988b50afa21fc21784eb0eae2842698c40f114534663bb8d0589b21d7a12bcdbf15ae215455f82571a3127e610689908eb321fc6cf8d5a8af70dfc00e801b0032234c43f8a7714f2251c4a489af1306095408a82fb038a2b4c48b8ac68a6f15ec29b4257954e36fc56b8a9704ae1d644fc493b872a24ea3accabf10ce2b7c429885115762b6c69888e106da006c00c81150eb2261443f894b14f5095e6df8ad706da2a9c55f8a9711a6095c5598d0515b6240c48c8adf15a621ac56587e30eee21fc69d8a6f067e253452687609a0b36fc6dd47ef87e60cc212bcdbf15ae0db455f8a971b762b6c12b81c5158e35bc48b8d4315be2b4c55b842d0f0634ec682425791a636fc56b836d152e006c00c811512fe260c4a2894913ce29e443f875915be1fbc12b833f08f51d6600c801b022a25ec4a68a83085a357445b87591a0928f651e894180ee25044b54dc3917611ec416871c9b7f36fc1db4dc187c60ef26d7c5ab0e39368e5268a8513f9364e34086911b162b6a6a6c01f003216ac3bc87e31a9a142a6c4c01f00361744340869111422b6a124c9ff1356007c00e80190eea0924128850b154616ac6c94d598fee22d2695cac71226215c56d4a979a56368a4d8ca7b04a226b64a589b0876f218455f40578fc61d9a001ca7513590006001819901ae015c0708aab1a56370456b8001076e24f61c0837906fe2a8c5538ab306b224f24e2c06b09961d421dbc41f0036006408a8981128e26bc1db8ab31b122a8c453801d00320e0c1ab886d04262b2c3bf8250876f006400d81151306252453c89c5154e0edc551886d10d22b2c56f877f11c221fa275c01d003209443ba8789156e214c6518aba876f0e144348adf084e355c55788511ab100060008ab3152e000455984eb0036006408a8983129229e46c48aa3114e21b44348acb15be1dfc1db887e9b13229c1c5893c876f23541db44eb89d62a5e1ac838106f22a8c553893d9aae10246c4482b8efa36bc55b44eb91a6006c00c811512f6253454184eb10a22b7c56d88b912362a5a000c01b00320dfc08a897b12fe260c4a6894512922a0c4f38a79000220ac49e4d9f9b3e21fa000c8d3000224f26e0c0571b7f03846cbc8631555271620f813706e227141eb83b51b2d34a66948a549b3713643f1875e9b2b13643b14d4d9a9a22da54bc6d1158d2a4626c85ec8003000423d40538da222e2000c053152e) (ReplayFast.packedGroup 6 0x20a45b68b2d0ba62d54302809b01321a045058b611b1224ec3178b4d0d92258c42a8a75166a290c38c81c51682240c224840910fe128c3c28395166136263028d88941720a45058b6c9b13362470fc867169936265378a8514421b247018e5e941723fc04e809b12761e74427493b90e6219c32c4829965a174c5aa86050d021b2c46f88290c5e2d145058a7514e6215459a893b148e29245468d889277026c04c8e490e322d840e28b4112321024251893b06b22cc470ec78910fd362646f86cb141629d45398855166a1a0445a88b90fb6107c6c48a41150228bc33285291c3a2d846fb8e1e9c3b38fc3ba887f07021e7c5984d8981360264724871916c207145a089191c39282e46f809d01361a045218a891c921c6445a8b61038a1f6c5a08919109520a65aa88df0d9621cc5968605169a196427d896314ea290c544882892c7027404b8a2514e617b426785210eea21fc1c087a5166120a646f80530d9622d41698ae3011a1c6438b81bb0a6e01dc4b1896114fe29f45058a15105229c45378a81150a28bc51086650bda155425585af1bee14d2414c8df0e3207145a0871700a6107c45a809b0132215473f8b35167210241b6849f10fe24644148b608bfb181403c8ae70d02035c6c48b6d0d9611ac59685fd169a03ec43185ef16ca28845148a85149228fc5468e7e88d71b2c3028ae3011a1a0407f86330c8e19245a68b4516ca237c2f78a23144228a45408a85149228bc51f8a6f151a199c72487190e2e014c45a8b6102ce064429b87db05a638fc03b877512ce21fc531846b132a071a73fc09b0132237c029871910aa107c0e28b35168210241c184989cfb237c04d809912322d843c18e491486291c53a8a4914e62a3443f88b906b2107c24c4e7b99d61c6273bc433117238a41a14d898d0239dc59e85fd1b1137ee0e288f90e3224de49b887e92670e044998b309a271dd43be878316b2344c5b04d8990d22d3436480d70c0a2b8c04d8099011a01e45738a99167203ec3238649023a17bc5a28b65144628845148a81150a29244eb8a2f147e27447248b6111fe37ec5ae8a091cf60eec1a183d706ce362273dc09b0132107c2108e7989422d0273bc07915ce39dc42e886910ce2d9407e80ab1b0239b273bc0d70c0a01e4573841f0886114c5a08b390bfa2d3407d86c90c9217bc5b28a2906ce29244e883429ceb29245234ded8022056c6f64e738a3e2d12738c6a51c4539be2a687be9cdb215459a4e6b920e393a734c099012e0e7c3248e509ccf07147018e659c9a1c62731c85d16c9384e3c6874c9c0f0d9c1bf8e1316722cb407680cd1c0d398646487be9cbf21a459c4e4d927a28fa708ce1116d2393c42e8e5e9c233934708807d00f21a9435787049cbf3934708807d00f21c2434d870a9cbb21847274e5b8fc622d24a6ca6f129a2a0c45a87db1095396671387649c9b39347164e5795062a145324e55903e1efa726c8671c9a394e4288b689ca3033409a4e4f90a22d92726ce1100fa01e435286af0e0d392e3ee875e9c9323d42d586250e2d391e063833681eb026404b835906ce0dfc59c8b2d01ea18cc0994e45875603341d74e43813a026c425494794a6251c4e783409c831e6c70047938f26213a71fc09d0136212271ec79b109d38ee4378b38928b29444a28a89116938e63c6881e9c6f071438c4e35966238ce10e87609c63186c717c5ab0e2d38467088e231c5b21845b24e2b91ca10b46d587589c532a244e6ca751399389e5448e2594ea2942711c853169138863ef8e1f8f7e2d7270ec409093d386e04d809906b20d9c6888b409c232d2403e80791c222d2442e8dfe9c3328a470bca4913a13856094811d0159384e04c809706b20dfc0998b2c8893026c04c835906da112249bc93714e53846384870b0d3e383e42b8b689c1b0874705c2fb04a5382642d8b489c0f026404b807915ce03e407e83870269381649e8a6e9c0703842f74e0190aa2d926ffc85316c937f642d8b349bf7027404d87fd109537e64318b389ba7374c45a4df78fbe22d24a1c8e7128537d635286749be70f5c4544df19a0a2d62499c09b012e0d641b689329bdf018c02f85d50d7937b62a7867e9abf109c6af4deb91fe228a6f4c8ff114127b654784771297252c4f64de78fda1d7a6f2c6d11169378e04d8097046609a26f0c7ed0ec1377e3ed87609bbb03846edc4210685376608989c993922a144bd4dd791fa22826eac6a51141374e3ed8848926b29fc49a4dd18386334e66980769b9f0ac4155847c9b9b03841a24dcb9b4614026e4c7bb0ab614ca12bc7ed04ad371e0de842b08f537161ce82729b7f026c04c837306c211245a04dbb838a1c726cfc3d908ed344e04e809b11fe344a4aac95500b9365e04e809b109d364e36388bc926709c41198b38926324cc498444988922ce26c4c4a31681112622484a09adf14845a24a0984f209f43338665027a050c298852d1991105e53e8a08882b105c03284149acb24646aec8a31aca35426adc5bf109d35462068d509a9b15b43a54d439a861acc4504d439142228c35a8d509a5733d42a64d298ae2133231bc099013a2d345aa86370e8933f65b088e316d933be45088a30816329a66acc450c6230d2653c6ab19a92b4e2ca858910992ace204833295571bc439e4aa3819a190c0974a97862e))) (q (q (ReplayFast.packedGroup 6 0x38be3078e2e9c431f6c7104c9f965a327c59a4e1f825a2cb227fcda510fd112627f8b691cba11226f8c7db0f7d345e3ed88b6944318ac43f44499c220274224809900be018c27f86c10e8a2da45108d139cd62db2510cb51169a384404e84490132017c03184ff0d821d145b486c30db6214442c8b65166a24847348b41165a28845a28a738f4234d2510c6171d0d1e4e3ba87831a6a2d1227fc44916a2384404e809909fe38d45b2879311a6344c5b08e3f1be21e2c3ce879f11fe24643ba8b5516b22d145988b6d16821894365837d10fe29cc5378a75150a2a2451088b91c862a445a64d139c6a2d942358d13168a387c5b68e3516ca11245a8805f00c61a045aa86bd1a6a1dd43c78d1716b1387e3c988d31c6a2d942248b511c22027404c809700be018c70f890316aa1af45a084c91a6a147c3ba87a5099e2cc41be8867169a1b2430885ed1b7f381443f4d139c6a2d943c988d308922d44708809d0132017c0318dbf1c3e240c5aa86bd168218944338d129b7f38d45b288230f26227c5a886811b7e11ac5aa4e43885a38ea6dfcb6d16ca1c3431286cb1cfa24b23c9ce3516ca13fc2248b511c22027404c805f00c61a043a286bd1c862d846df8d35168a1e0c3c98b3110aa1d341068b349a6b027404b8d349b7f1dd46df8b590f1e1e445a28b310f27027404c874516aa189447a809b0f262db43658e491486291c53a8a4914e62a3443f88b906b20df420f8e789b7f027404c874516aa23d43c98b6d1a2f1f8c68b4793813a02643a28b55012e219c4348b4d16721b243088dbf10fe29bc3c98a85168a2884264851f099e17b268bc8f5013a025c36588b515122a0c53a8a8514a228fc7248b450992345c28f4ea195163a7e4198e9794d629a271ac4ff1d2e2d744b58b6108922d44708809d0132025c02f806310ba217c431886116da2d6459c8b4d0fbe1b6c74f874516aa1af467e8df7151229d45008a511d4238d42938b451d471de46824e358eea1e8c71a4ea1896e132474e8b449d3f21745b68b5110c22d3436d885f16b213fc74b8b5d12d62d8402f806311a622044898df70e962d5435e8a89096e132453a8b4514023a763bc8e9b8c1e3a6626c85ab0a013a5e03d8061153a01f403187c10f7e153400984b1052e1d2c66b83ff0a6b220445144ff80f601f429a84ff16ca217431bc85f103d13fe29a8b610fb62d4431b8b5909fe2db471188dd0d021abc5aa86cb116a2a0c5428a3f1c922d1474ac78f194513fe31b84fe9a27344c04c809d1c3e2d545a686c90f2621fc42a8e07166918de29a84491c22027404c807b00be01f40318755103e18dc35e8e1f92021d1231bc07d0a6a01ec3aa881f10362d842248b510d021abc5aa86371c3e2d144338b4d0d921364749ce491d2339342f64e8f841a39b270fc061153a13243a587510f4a387c10885df065e336270fc07d00c6004c0f8854d0f8918de3088e1e8a6b1f6c2248b511c22027404c805f00c61a0431b87b10ffa1fec5b68b5912d62d946f88b550d7a14d43128b451cbf1e746514df1922e1d124b5c09d0136244471e45358d962b8c04d8097011a237c45a8a89150e2a0c53a8a81150a29445398a2f147e1c5c38c8df110fe0d643b0875f0cca199c1098579095615540c88535141e27844b5807704362cc43cf82709be31dd43be874b0e6713245a246378fb611245a8809d0136026404b805f00c61a0431b878b10061d2c4278b6d11a6244448c891716ca2d045aa86bd0d9613242ec88b5168a2a24541862514ea2a145398a3f0e320714596813506b221fc3c4885516620e6c59a46378892384404e809b013201ec03e882111fe1d144278b550f362d94736809d013623fc427879b16ca1e745a286250f3e2cc43ba8deb08122d0447c837d10fe29dc5358a531be2387a224ce1108921c343998e5f0c6e11ac5b24e8d841a1e443a74e89884e22da72fce5f16ca018c02f84490c821b0c3278b2d16921ccc3028b5110b62cd46888b411d123a2e42e8b6c9d131b6c743ce811bf13a163f184d91d0726bc45a4e8181c20d94701842d1cff38641a14d11813602641cc8d109cbf11ac2244e1b868633a41a04dbf86b236fc70d8b3492cb259403b4df18fb6200c6f84def89b217c26c4c78b0e9517f606b812a88d721444298b690d5e2d22224c60516a2026404b805f00c62d5435e86c11bde17f4224812b0c66191c3248359169a2d145b286c908d62db4689879310fe215447c894d966a0e5c5a0479394de2a1451085ed09b213fe4328b5888d719245b28633169a1b243238b4501fe1814340846b11be13fc5b08783126e392227fc8df0d02181436484ff00a6067445a82d30fb62b8c0468e3f0eea21fc5388a6f15022a145178a210cca199c2f6857f014601dc4b3879314c624644bc8b410eb2039a27fca89150629d45428a2514e628fc2f6887f09fe1c5a3c9c8df0c0a027404d8d970eea253443f444996aa181404e809b0d022cb42248b650c8a18c45a28b4d0d9221746c489110f262444302809d01362d6426c85ed14522924546884b12222db404e809b01321f6c45a88bd11ce107c4278b41112612826c4c6c916c233f42d58717148629d45128e031bf1282e26c89638bda289c414ca6b14a61d7a224cb5510522db422488f911ea2d045b08855166a24ee2048dea8893) (ReplayFast.packedGroup 6 0x32a66548c589db300e476c4e07923233ba644c873191103d607a8e0684af238412b4d198fba3462272c3a71e290c0e1d38f0c8603024c18042ff81260bfa17ec0930605071e04881c6839702440e541c98122072205dc01b017507ee04982fc803b00740fd41f9803a07e2073c02d01cd089e0178226844b00bc1124229805e08a2271c03109c912e601884e2803f007c25c45ad812a16b2020c019008100fe00c803e8b6302542d845af812a16ba021c01900853d561cc87ee9ddf026c7aa4d29872a3bba688c9151a21172e0138d288b9302742e444f9807213e2278c03909e113d601c84f489ef00e427b44f3807213ca025c0330095171e04e85ca8b8702742e145c5813a171a068c09d0b89008e01180d081a7008c06940d58046035218dc09b06350c6604d8318863f026c18f432181360c820eec09903b9078e04c81e2808f00cc0234049806601220efc09903bd03de01a80f681f300d407c40fb806a03ea120c037048108ee01b823a81fb00d407e44cd804e133218ec09b0639078604c81e0847f00dc11f4243806e090a11ec0370479084601282109df7026477d4f1380463c4a523c569148d3d5e30c8e029eab0adc18e4f53838a0dc423b4f5183161b147a7c06908393d362a486749e97076c3a34f498a921efa7a3c59b0b1a21327a2c8470b1e213a7a1c7db108d3d062a4880f0f7d3bd61af8cdc94eb3bd461749c794ea271a79fc20b0e9929665408a589e7b05e424e4f3b8da23c7a79cc62916f53cde3df85690e953cd60d683ce9e670a341e6496192c201da798c53d0f7d3cbe2cf871c9e5b21446194f2b85a60b441a04f298dae22e2793c1f10799257602e8a3b12b93c9636d85ec9e471a1c6134f21896e1402534ca6914d62912541ca83150a28fc44c87169e3f03841af83451c3217ca78ec1d9093d3c6e3e48c32926b24d40034ccf85fa017466789be9e330b2416383409e2f0a4c1e649f794fe27da78ac7ad0ca22252789c0a902f60352788c68111513c3e0f983cc9e1b011432881329e1703845bd4f099a12380a783c2b907993c1611087609e07131c3a94f018fda22d277fc29507993bf625e874a9df706840bc81de9df321545da4a2594ea28942f74ef7862e211a77ac7c918593bce2a384b49de3248c2e0884c9ddf08343f74eed898e1d2a775c07712c2253a774c2df0f813b9e21983bc9dcb32e445b8e7f884e2f2a230c0e11cfe3b8222fc461010a117a771c6e511713b8607086170be13b7e41488b694a31d945288a751dbb2a2445b4edb85f6109c23a4ed989e2162c2cc88489daf0b8c14c4ed58d721adc0354ed38d661ad40354ed180ce01a42094ecf866a0cc40c380d29d9b2fc41ef8c069d97009c3a74ec986c63b1e21083409d8b087467348a7807a229a761c7811d7308744a3875e92ef00dc4bb4e91857e104a70fc2db108d37f616d884a9b2f18c42ee4d6f9642022a529c85d149b219c620496194fa2582523c4b10a9d25e603b80e712ce298c4bc4a1f9cd617b2446c88d149a3a1c2248a470d4a2d2434f8b550c0e217c5ac85e5013a025c573807d0d023b0c5a284d910ba2db475c86d11d21223642e86811d0e217c52384490d3e2d543528b49149a294c5b0860700f62a7403e806316da33f440f86d11b2e22346fe8a89150635bc53a8a85096e32bc2668a1f144a28fc2e886510bde1c640808b2c9bfb217c5ac8a4d16c21f8c2248a470d3e2d546f28e869b2f217c5ac8a4d16c22db43f18449148e1a7c5aa8e870da201f403d881f19fa1a043528b4914a6216c45a8b35150e344454088a30f822d044eb83d707fe09d459e84270775294e5b0860716b22d743ee885d16da33f436888b515062a1451f8eb90e322d143288b2d038a37f45a04a4d92d6291e2248b691d621a6c5aa8a4711b23a2a523ca4d16c21124758869b16aa3a1c3408a530c0a1924596879b1c3e2db43688d97123e2d040e28719148e292454687591bf1387e04e809b120a213a529ce8b149a2d8434084491d0e217c758869b16aa1e6c5ac85e514a62d1426c860f013a026c04c80970da2213c424891f0fb62d046f28a8915061d2c53a8a850bb2289451f85f30e32035c0e28e1e94a71e9c72e4a4d90be2d64762885f16b23a1c3408b691d62112434d8b5514a62932739cb590eea1de472e8b4494e7027404b84cf09b239ca526c8ef10b22cd45398e69168a2cb430785ab09b21de4526875e94a7217c5ac8eb10c8a2d143bc8e8709b2112434d8b550b561924596860516d223bc3408a4d0ef21364762875e949b29345298a8514d628fc4fe8a270a1217c4081871e9d8b1f8c7454e3d813a026c71e4ec38f42149c29284bd09f135be04e809715122a0c53a8a85144a28fc2f68e2f099e35ba760c2950f893afe3228a729d67112434f8eb29d7b29d450f4ebb8a961efa75ccb6116da33f43688e309d6f1f245b44e17930617b24bfca7512fd20a64148a8a940b385c5024dfd922a34446fe4e87969a3a1c7164eb590ae2d22759c69b1d63383c5a44a0194ea2802757cb550d362d22756c8350f7d3aae3f68e3293a727bc4e94ea98d4a394a753c20d0ea13a9610682689937326c2804e879ce2394a73ec3a1093139c673884489cf317640964e6b99c6289a72ec09d012e2b9c03e85250a4e12ec27c4e3f9a0622d271ac8611699)) (q (ReplayFast.packedGroup 6 0x1c22817c427204940b63238c98a0571dd43c48ca3176540a63df90278ace170a812c3df2047071423b5021966a0024006800b14513c8e3488f229c2f2a2426c8e16a03f06640518146a03b06740ca8112a037002c4f85019801628ea806d00d17b93ee64dc83bc8d2b1a547dc5017862a128280ac315109d404e3f68c62a023264c65881c7201f168438e500d8da2402e4378c40803718c43248b7c8003006c00c8001022140264318af4a00f32645a15005814617ba801c6e3135e3562800cbc10fc62ef27ffcbbf0fbe2f027fec6d10bdd3fee3f68c549ff3315c3ef8c549fef08747facdab116d3fce0f982969fe3303c2108be09fdf023c04982549fdb1f8c6024fc59f8a1e6c3f18c089fd70a2c3e04fe987b206f423b4fe7834e127a01bc00d001200da7f2c55b0f753f8e55087c09fc300f42854fdf8f161d3251cc05d14721a627eec593148d3f6e7e983bc9fb308747154fd78f1a1d2a7eac7df19713f4e4cb8a8e9fa3314c3f18c569f9f12dc6564fcd8d261a3c6684fcb9f6e21127e4c7e319713f1e3478fb89f8b1e346024fc38b56189c38b44e3894e138a7e0cb571626334a7dfc21b042e32ca7dec6330bb53eee3428fb98b4e1c5a7dbcd4d0b853ed617d84748453095412981e704513ece17d8aa49a5734ac7d8ced511413ebe63485ab183534ae45182c105761d443e087c5098616546954fad8f1a1e6c7c885ab18c13eae3ab8a6e9f5339d438b4fa793b228c47d2ca0907753e8e0c586bc9f4307bc3a64f9f9f3e30a43048c169f3f181c3078c109f3b342445a4f9b80a63d4c7ccc94b151d3e5e3cd874c9f2b10cc66d4f9385f60dbc23a4f918f1a1e8460c4f8f874a22527c6c43306853e2e54388b49f131e843a54f878f1e1d2a7c2c4c309693e0e2e1884e9f030bc44194f7f886e10d46694cc9828633227bec5ab0a113dee04a80910e392d465a8800d0012002c4f04f7985f62a727bbc9d3068136466c881449eeb1a044504f73838e3dc649f8994800f00c42bf84b9000e27ea7b7ca771aab08746aa4f6d97721b245db4d919b2232c27b5cf6b06fa0dcc5c74f6b972a0ddc5d84f699ed20dac1bb8bac9ed32e3c1b08b909ecf3d9c7b48c470db630e27b4c6cb0da230da7b3cc5d188a1b246284f6598b21a1c6264f638b1a165c2924f618b5216946694f5f88420ef27aec0cf080e0cca7adc0e10be53d667ac8b9107022dca7acc36d06d62dba78ac381007a0952786cc5d0d0e3142777c1a703bd3b2e17182e703e939fe14a87c09cdf164c3df4d8d8b2e164c25a4d43836203ea69dc58d0b912ca60e2871a96232c845884b25884e10cc5e54b2191722c2473f4b1d96122f6c6fb8bd8963306b40ae4b1580fa01e43844b1197c61d645e44b0d804a3b2a584c43311712c162cd881f160302143844afd810601fc3844af99c320d12568cad115ef2bdc312862b17012bde60b862916f12b4662c8b890c4e307a562cad11589012e04b804a95e72bcc5c8836516dd2bce1bd836316e52bbe00782df052e01840044aeb90b22eb2573cb7f01c22f4a568cad1187218645c04ae595ba1b042ed4add8bbe06242ed4ad986362b5615b87c095a318443148b7c959b29243088a7e959327843438a48958b3164620861317112af65dd8bb70c222f0a55cc751154307c4550439396e20e4c5d64ab58cda1efa558c42106c611d2556c4c31553152c25a4aa5838a0dec23e4aa18572084254ec42106c608741a08da708e92a6e65784cb1cdd2a561b1821d04a601043098e029527246c6a14a858eee34ea540c8d91bc9005656a801494ff2b045404a7d957a29fa536cab514f929ae5568a6c94c72b745354a499592298a51dcad9149128ce5708a3a945f2b445194a2d957228ba514caa91459284e5508a2893e72b3450949f1954a27ca4f7cab113e1278656289ee93b710f46c649d7953a2782019ca9b13b50086010803280532a540144017802e275a045c2d71ddd012e010804a808f0084023404980420122020c08f008100fe047803e8087023c02140418056010201fc02b007d010e0158042801b0034045400b8016022a004c0090115005658e801495032c2400a4a7f960a005253ecafd002929b657b801494d72c9400a4a6396220052524cb21002928ee594801494672c6400a4a2f96020052516caf3002928a6575801494272c5400a49f395de00524f8caf9002927be586801493c32b9c00a49db95ca0052040c081002901fe03f8014807300e400a4037806e0052019c033002900a6014801493af2a4c00a40838106005201ac035002901764f0805c800f27840034077947601da4adca6312b524fe531893e927329b449c499f94da267a4b9ca6d12e5254e5368952936729fc4d9499d94fe26724b8ca7f12e1268653e89a092eb29f44ba4969950225a20f6ca8103d9029654080a493772a0451749b99502275a4afca8512bd26665428a2c85ab27bc16a417793de05da4cbc9ef13b526164f789848b0f29242c3498f949228ca4b6ca49145112b653584ac8b0f284c2c344ad93e612b24b4c9f109590b564dd82d492cf26e416a41ed933207b24afc99703d905de4c78176814b25b4052407792d201da4adc96700ed01764af805c92b3256402e493f92b60172003c93f000d24e649c800699f3009c67c4ce9805a33a265ac02f1969) (ReplayFast.packedGroup 6 0xa5a8dccd0d123629244818a33122a28ec46991b1002a10241ac8395072e0e0c24489f1142629ac3c2862910fe29bc66191bb13de22a40128d8111a601fc4eb91b902fe057c1e68ca705720cda8ddc43310562a1453f886b13e546e6012807f0312034c35289e102be1b2c6c08b0913dd46de0c0849ea36b05fc0af51b390a629f28d8c9191a193a961ca8ea4a35f1b4438b51ad83ba1d0a8d5c38b06ad46a6070810ea34f1ea444a51a59022446a8d1c1a901f1468636d8df6a33f13648cec6c90bd91a36658868d19a1466e06f86dd0bdd35663718d589dd308f41738ee8a333127424c883f1249465e1768474a32b1b6c2f751938b7221128c8c5370b61463e0de8cd2a31b1b6c45c518b8d9217ba8c4c675230f166c3df5185832a065c45c457b822a14240db857aa3070e2419a47b58f6a0eea8c0c38506690b3e16782c708e945fe6628cdaa2fb2a2407089cd068d45ee1ff8336a2f31834701517785f645d62d58832a2bf035c8af517388aa0f328b8c2ab08e945be31985dea2db0a4c1ea5077a0ee00fa8b5c99f03f145a61748464a2cf0a4c22a83d4a2cb244c84c516386b610ac0728342a2c3368423b44d58dc613542f6515f836e04b26cfc35b0842367a8aec7df116d456e45c85850dcd4566367900ea2af04444e48344a2ab08748a9c4d91e3d454648f87a71129453e3f98960a29b10ec1a1819f1171452e21d914981ba0d0a8a3c79f0ea5451635285e093bb1b2c45c8667083e04dc1e7493f927e277254bc919152d11fe19a847f066d12a62548532a287214451d512993a60d12514d129145145063e48014a27f121c3a0513d81ca17ba89dc85114c544e63818674a26f1364770513587e60f32899c35904d13fa62128fe8a26310dc794512f8d9238ba896c47b02de11d2895cdf308e93a0e3718e82a253216453151278d9243f2892c91b1149448e117844506ad448642a8a28a23f214c51d511d88723cac45b511b85261f0288cc1b3035a0f4288bc2fb1561445626c8e4aa22718347405111826a04c40d181e0a21f2a447268e30a21b33ac71750518a464144293510b90ae298a884c85b1451441e0db8718a20b245445051038b2619f283ad07508ed44060d381e0a1ff239c3688b10a1fb23ec71750fb8c5a177287cc39f21ef033419950f58be243ce7358762a1e3368c284446d843a038426c8781007a3b845138a2b1ae226144e98253022611b41a350ef8f4e149a871c4df09c232ca67dc40f082201aa570c8a31142103c2088cfa940b217c4318861188a22141ac90e321c228145c683a7074a303c57090ed90b630d21dbc8a311421d340c583b695c3319c5f08bab043a2db457090ed184613643c0876314ae274c8778340940b4384871885f18ce218c5f08861188a22141ac8b6d15c22814607885b21da30d461184d908c243be2108bf911463ec62008fb0940b438c5028c2321db216c2648c34a1d7054c33e4a0590c2311442f8c6709b2438c25b886317c20d641d283a3171a2eac0708617043a1e0401e8345140a141a874c5c10a49439e25784f8a1cb17043a350e391121d2a870c85918f5437e1e783d50576107286ec3cf05760f5286dc3df1ef1436616681eb04fd435e17d878510650fb61f681bf08f943561a190cb08562582869c1a703b9434622983cca19f2d540058009149143361cb87ee81ef06a407b50cb86860b3c1a244d189a217c26b9c5dd0bbe062c6b94cf79eba33da864c7a5218f011429150c58e9215ca861c4c520d94306005800d006942fe3ce8d1c955716e455550bd8c56185c62050bb8f361d2a85cc84f057a1d3285bc4cb1b1142d604a808f0a162d0a859c5bf0e8d42c60538022a15f0c544254473922e11ca856c6af0d36313a855c60b0bdd3a0e3f484d51d0542a608989851455429e3e48c6aa14b076c3a050a38b12034251ec69b0bb91b9e51e86e6a14338946824b0d916a37dc3f18c5e952724843258e110f422c34549509f812a024c419509d886a426e3f588b6a1331a7c450509783021d1a84ac0251525384684a8099013a38443a340278d5e1772012c025004e1d4284ac099013a1d12560cac1169a33bc61b50938b3e1d1a848c3d70939423e7cc88b88b07160c284508d86ee0dbc60546358c6a3502845c63f21131a6c64c502f86f640ba271c62709c5421e16582d104a54216129825105560c02841cea1116d42061bd81c508f541fe2198a84a0fb085c3b0507ba0721782811c427204541e626c8500a0ef254c4ac50759296292a839d05b0a0141c626885eca0df1324836c62f0bb541ae35288a8a0d318cc2ee50678592094a832c6a50bb9418e3528c98a07b40f40e450618ad219f282fc74d0ea21e8426648298fee135c4148d58a0bb13242ef4f61812a3d8282dc93d13f9416642f886317ad415e4cc8a3ea0ab109c7c9c3d91f25414e21388b8a0a3162c2e25041a08219d2827c751208b2a843e24f718d1241120e3c7190e2e064c0e385a91ee14136213904b87b23d4a824c60f208f16ac71781710e39411609e8666a08700f42835041835a19f281fc1c7207b256c4ca455f8e3a157c38c503b8a521efa81cc17b0152008a81bc3bd206b26e44f244e3807a1424271850a9efb00c40158f7d15fd3f367e68cb087cb0f9415483ba9f031fac7c05033886e10d46585031834e)))) (q (q (q (ReplayFast.packedGroup 6 0x181c7fe523194ae274c69b4a25944a2a22916c9d70f813ace4e68d369c23221c2ed49d780f2017c4eb800f052a05724ebc07b00c2275c0ad82969bc7239c36587589b8712cc2794d13885a239c51589831296290c5448dc28133378c5a48099168a48d475f8b648893428454440999c2211245b480991a2539ce3218e5081330264759809d1bc62d2491a8b650c821cfc3638e11123a2d84918922d24762d3445a8a8910be2d6473990a0a47748d47165239965a39a491bc859204148c67089231123a2d9491ac4491ca548ce36d8a90a46348c42348e1108922da46898b611c22112445687e3124e217c5ac523188922da47088b411242393a917c81f0f8138466f18b49089238445b4522d9bc62d242248b6911a6384670886411c9d48ae1b3834695c30bcc5705229a0761992913c4d90eae27f2912caa120bd488e1038336a43b1e1c275c03d06f613aa6f1c4491c1d1e4e0fb82508c6b034c19b44499bc6245c4898b651202234c04c8449013a18d4363873f0f2648745a647939bc6234c4898b651202245c31a807900f601f45b686db0f262d42910c54b0ce9487e20487329bc7112445047938132112404e86350d8e1cfc302891b16822db45b088531692190c33c862d165a04dc90f8a7114de26e46618cc50f2622a41eb8de30fb622cc3e0827507920efc59e4de3965a0dfc5a68b6d00f601f47448b3d07921f0440f886d167231f62168cdc8f2719d403e8a4718fa178231ac91b16822db431a8427167a112403d807900fa22a41ff873288931a7c224463596da246c5a08b610136025c03d806100fa1e4c59688b9151238946d2863506b20d9c1be837316722cc459a820d04e6378c19882690eea2d6440f83ff04263fcc6f087c116b918d631a8b4d01ea1814326887f0f062d1231ad221168a18d471152218c721e0c43f862110aa2d2459a80cd004d1e4e48d8b4106fe48845a6921d11722a246d2885316921e4c31a8a211689488648d8b4101ea18646c7921f86fe214c43f8b490f0618fc5a2521d8c5a388a90dc3ff1151486620488a8a42f0abc23a52118d4a1122389d0d705f61c4c23e508982b60f4a757c4491d0e18443058eae9d53178405486789a6b1854505494d8d8e1b244a64c9f838a39ea4a6c67516a11c2e0ad867c88d73c3c11d40f581ea2d64235860b0c2a2d245a2878f1a6911ae07a846b0e151cce42a90208e172d644368b3888d703d45ac8c9f0f162d843c88b310eea1ccc06b870b168a48445718099012e023454c80e101ca038c1b58b2d10fe04cc5378cc3198a24f44a6846b20e2374c7548cb2929b0dac10a8d3710aa2532754c4390fd622ea6e9c93d09a9327e428885310aa2da45a48b350e961d34261820713ae031c2ee906508911cce3998e22926704d409980a701f91cce72e8c9f0e6617bc3858b452422027404d898312da2a2453c89330f06374c5b0493381ea2d649088099012e21fc42a835912662cd47288b2c993f327c4298b491cba176a64fce230e9203d45ac879116621dd49088e5d0e6617bc4b68a7910fe21541ac8381193d397675484488e67027404c86c70da21cfc5aa470b81ea2d643c78d351c4503d62f2921708d603d4537870b14e62d143998e2294e724f454847338eaa179472e879d09922d8453987e323ed1c2e45685e5013a026403c807d0e1503d645685e5013a026403c807d01ea1c2e30586110c2a2d245aa8b4521121c2c224873e81eb11ac2f292172422026c04c887f10a6214442a835916922da459a80f516821024251891916c21f8c4b184d90e6629ca90bc755013a025c03e87750efa484c5a2446b8da22d5404c86c7013a11ac39f4c7d80c2018c454867918fa0ffc81c5215819a1772909c52521ce149a908c8d311be38445aa520f89821efc2cc84b4a41b0e0c199520b87fe0f32904c8dd1169481e5e48bf91d562fc2902c1890b960044069520388422ac4900d035077547fe19891fd87f60ff403551fb852620543e042c98592426a8fcc3cf07aa062c15d806aa3ef33fc3af51f5873a0e7c023498f931e2a328f9c8a11da647c620088a29b2319ac332819b02d636428f7c27b0f7547b62e0863f0e7947ae5ec87c917b547a659c800b0012003453551e792320c5c42751e58d3643ea8f1d1e1181a238463d51e191aa23b460751df981a2fdc7638bdea3bb17044918746a207440c33c4a13965a002c00680091425476e1ad83408d1f16a434791ae8d27070c3498718a3b32ecc5e08bb70ef213644b191d78fba2efa8eacb8f177a2eb45e08bb1175e2eec8e9c2fb11f62a728e8ccdb1875473e28b85ca95c30be46694025804a2b827d8c0251f6133de0128cf699f7009467d50c1804a43026aec0251ab90ede01283b69ae700946b94037804a00da4e2c025138934ae0128d2a810300940404afd804a2bf203fc02500fd00d60128034810700940414039804a00e276ac0251da93b4e0128ed29d9f00947674d65804a3592677c02519dd35460128d509c0f00947034ca7804a329a66bc02519ad01ae012806aa39b062c0bf83d0a3971f7450551c98db622d28e3c647004547162b4854ca3870afc18e51c1a24228ea8dfc17d02b93e964dc89bb1f4946e614f82c28afb00944eb84091a1a245451d91b906620ccc429857d14f946f60c486bd0bb2175428f51bb8572) (ReplayFast.packedGroup 6 0x1f8c59e808d111a2d346bc8a8116ba2da4908806092d7326c5b2494d966a2da2446c5e51d0e017c8378b4481eb10cc1a0409d9b2e2d944308d9716ca217c4bf88631672017c5a28ebf1692223407a8a891b4a344c4c1809916aa027404b8b4d129a2cd42928b690ca225ac5968b6115c63a2a6cbc97f01ea2a246d28d131937017c5a28c9b0e95344e02f8b4501322d543ba87a116ca23e443f4b3d80be326c5a240f5a4c225fc59e8b691a2603d45a44d13a4c237fa64dc4c91c452cf69308e4e966b017c5a2874b10ae13245a44ae381c207143688d131ff92a0e75f8eb092ff017c5a2809916aa25fc5b28ebf1692181c71a497f81322d543148eaf165903d602f8b45099202645aa8b6511f248443a587750f4a1e74926887f16622d845968a7b05f607144a58df308f902367118b6480c7003c1038ece80bf03d45b28df9011a2da403d807900fa48dc0468b691d6a017c5a080f516ca3714598836300c62a244bf809916aa39a459681c5007a365a031c08d16d203d45b280631c7a24145b6809b013a1e6c42487db01322d5402f8b4111e62a0445b8e43169903d6729808d80c625ac5b2808d16da39c46f4408d81322d5402f8b4100c625ac5b288f9011a13ec03d807900fa2b8c5418a6f19862cd407a88a907fe2cf48298e890d8e1b2c3ed8b510cea19e452384b1245903d65b280991d0e48442f280f4966b018c4b58e6d16c92c56216821d23b52b8e031896b16ca01ec03c807d0eea1e245718b30950702645aa805f168223e4312806310fe21541be8b3513f22cc2031c0631936017c04c8a8324222284496885f16c2326c5b68b590fc61de4046809900be2a0c0319211114224b45aa85ab096e2c5471a8d1989b233f628091f713f92c5604c8b550c1e38d2541c06301322d5403d807900fa2da454186250c4e48e45b24a8396c22da464d8b6d15061f8c5ac885f1c9d2a0e64d8b6d16c22da402f809916aa2d0447d85ab10a22d9458a8a8311692c565b6809916aa1b4471a4063811a018c27d84cd096202645aa8b490c36326c5b6805f16822d8447d85ab00f601e403e8e2119fa2d446e88b5d1a322d646ef888d10c22c5433a4ddf96c21f245b48c9b01322d542d5805f011a12dc5b2892d0ac63a1c4504dd180f601f40468c9b16da018c27d84cd195e207c68cc09910be21ac5b28b4d01eb194c07a4cfd8d961a0c6a387169937398c4328b5916c21e0c04c8b550c4a017c5a088fb0b56023425b8867169a21a426c8c9b19392b8e68d873294e706f46e845638f06346426c8dca80bf158c04e809b00be275e3cd891f109d017e2b1888d16c2017c5ae87c9220a2da202fc08d0ac629cc02f806309f6133403e807b15c6207c446809900fa21843e08a9b162a275a571c85f0ac52a6667591ae80bf02342618b490ac6017c48a8e0e80bf29cc2b1808d00f601f471e805f0c6e32ba02fc09916aa158c71e8b610b5602342618b490c3612dc42f8b5900be1de428084d91c69017e5398b6d16ba02645aa8cfd16c227f4661805f1d6d29ce42e856396ca380459a82f790a2214c5b48b4924224862178c6cb0d0e1c5a02fc09916aa2d7402f8d791699091e55083cc811b1d2c3ba8ddf169a29cc5b2879b0f461e345b08b3116b23a2c26c809916aa16ac3078ae3011a2a6447186d10fc647dc51f8a6513fa411c38e88330a12140417882fb05ee158c01e824719a21d948088ce3032a2a2c45d4a738132377c5a684fb00f601e403e887314e621945b680f50ca6196472e924d0e6535e63688df694e71d44539887309f63a3c3d74a739bbe2d345ac84d901322d5430787750f3e2cc47168b3906d629cc5b68e6d1af221fc47588f916d224ec5a04d79843a35e453b4e2d8eea377c5a68b5909f61e7c7168a7310d22db271dc60f152129ce04c8b550c1e237c368887f14e629ba716cb3110e62d3404c835906ee0df41c08b3516822cb44348b6d01ea194c87b88512481377e7168b610f361e7c5b28b311bbe0dac71d4ddf9c5a2d843cd8b650f162d643cf8b310eea390459a8ddf0bca3a1c93285e11c4549960668e229bbf1d440fb809916aa2d943128b2d007a377c10e8e3a9bbf027404d8251135235c467f8a7710fe234c6ef884a9c8338b47208b60a43f003c0114e2da43e38b2931c85b2041487e04c887310461794743921f10ce24b44508e52a43f487c72947e98daa1fa4904521f8bca3a1c03d807900fa487c454405f8bca3a1c69c8b6d01322d5403d807900be01f40318b5d1bee1b2c3638b510cf219d4454854f07f200440ae406180f601843e088a90ea207c41fc8296a4c302645aa885d10c621845b68b3912862d3292fc0d71ff949761ef9116a4b7130c2f04dc58f46026c04b8dc4a4b3033492bc39b066937161068dc4a4ab08340025253885a476a156c2b1055a0932928d12914ad365e04c8b551d7e2d14313888d022a044c05780e11b2e2d3249fc91f1f1d0fbe49f83eea49f3bac01f524d819a1782757c09916aa181430e8eaf242a2d22925c0ab0cf149261be887ea48f240c6c5494d899e02645aa807b00f201f45a684f90bda12cc4a6524593761992921c0dd0225275e4eb8678a48310245b44db3868a36cc128523f8022008a877d0ef21ce149291ec2af056a11f291dc5650ac21c7a807c6d5201d48d64a880409ffb)) (q (ReplayFast.packedGroup 6 0x166c17492ef8012003451942f58b3606cc174800a85630ac417a8254a5db303c47b8c74a5d716fc67d88aaa5d3200c48688d0a5cf152c8d352e5a28228ba971c18303b94b860068009001629fa96fc8f901354b761ee8f60a5b71e145d04043929e010a966c6290f0a4b34954431d84e209bc15e831ca5b301ac26585da9b6f0e0401e887f1b6e04424d8c381007a26c443f52d7857a0c6a96ac58b09e14b4e321920f0bb94b461038334a56b4ad461e52cf841e1d42966cda110fd3fce3778ff2a5972004186884883f3079c16682a503f14b266a3871aa58f1f8c4b1514f8fea453a962c7ed16c94b0e0648332a58320fc16152bf880e10140354e8f8cf219d40a9854300d507e61138e8f03f14af636586131d013cce2008f32a5774aec5bb836716e54aee1bf836d1795434e3a390d30e794ae645188a1256f1adc67d52b58f9230fa959c2bb05354aa647d92a8a563478c45a49458fda25146f052af922a3572956c3bb255709d43e052a985f64202953c859176d0a46148800aa54b3b5445452a39152120c45052a1847208b43d7529f907a1d0294ec3d30356057a94dc68713b90fde1fb83f500d54a66454929788064a56200806aa5271e9468e52918a5a334a947c8ff251b37a4945c8a32513100476a52878662391419b5285922e47ca90bc4d90db630528b8c2b5242d0ac61589170a5070d8c10a8d36a5032a1c4dc8ee6a4ff057c03581ab080249f614483cca4f70d6419a8f68a4f31ffc4008008a3eb31643418c4c80bf017c8fa51f980be47e28ffc05f23fd47ce02f91f2804b017c0124fb180be3ec267bc05f19ed33ee02f8cfa9abb017c6ae43b780be0eda6b9c05f1ae5271602f89c49a57017c695400b80be002a004c05f0011003602f800c9dab017c76a4ed380be3b4a6b2c05f1ac933be02f8ceea12b017c84a4d5180be3542703c05f1c0d329e02f8ca699f3017c67c404780be011a024c05f009101ae02f806aa36b0f4c1e681ab236949de02f86a70d4601aa93ac18321ed49ce1bf861910fd37be30a8deea4cb0334932413992b204e44b2501980be003480c4d6f80be1c043818d6ea4e31b24529526f98ea10b4604526d97aa0874629526b885a0d0a76fc7e30ef23b7a934c7410e8a15bc06852679c9633941a151fd80be47f2932c05f21ee0cd467b82c103161062930c05f00d6329c29f8674a4bb017c2018401078e01ac65385430cf5406e02f800d2035491e02f8eed19f5490692088e911d6315a920cc5911de31c291cc8e911da302279ac1b31e6948b62168433181a3d545fb521189ae16842845073a0e617c2907c05f0d5a1ac403551e39c4e1d828ebc8e5237710b445d51a78f8a1efc1718296a347017c0058009001a27ba8acc8cb0f7d386e21083671c35448e1708296a22b017c3548cfb114543fe8f18c76a1df2f8c4708bf4a1c7017c48a8ceea1af017c77683b6a183215c5da504d94aa25b430786d11521411e3688e84a07f08743c08762a05f0e8c48f91a6a04f136430b8a83204b39ac2f950238b2212cc2a650118026151c14c4ff380be150c03586a1029a19e27e3c2011d953f0600880f89c1306a47044fbf83020772791c1b31e2b06ac33c4ebf82a60f4a75bc28d0f813ad63f68bbe8f571eac6894eb186da2eb2757cceb00a53a3e4d0899a9d172ecc30a8bb69d0f1f245df4e718612212a737c1af015939b6877805f04c6011a734c589204d398e21983489cbb03ac03f4e53884e2ec2727c5550b5d390e0de8f609c8315ac2a74e3d8c0e1b2438b4e3586b6376a716c35b06de2e42711cbb1175e0f7c8ea4e21835e1172707c0650d893826055815c9c030d942108b549bff017c00490c09bf730ac6fcc85b1779377e5e091d717791a2e7918c290d16311a6e8c28f079937162c485670b89370e0db83029b2f07840f18181008a04c26bcc2e10f81043e1ad860701c202e40e28cdd1392043a69ac05f001600340048a629a2701141384d1185ce00de02f803688db185c2364c9b88d243fa63ec36518f92d163148b449033238c6bc481780be05ec03546bf902e022440c46bb8d76019c35f41c79ef6071a236c36308d92db601890e296d300bc7df45638c2a158a5b2c77d1a692d8629c920e96bb239c8174b5991ce408a5aac8f320492d36048903e96932b2c7e04b4586fe37ea5a0c8f124b92cf63079158967323dc86b4b3591ce4132598c61b1f8d001e2558006965b166c7374ae38f123c52541c779222928161c5912292ff18b4013497790ba28124b5c2df1fe525362c88dc2911b07c48dd40f7815603da17bc7c918c1027602f800b001200344f9409b80be002c004800d14d9025e05591a280fb017c4bb4037801600da03dcc3318f63ff4621407980260842030c2110ea1017e03e807b00f20184810805f168a025c5b28ebf1c1102661fc88a4812f01f403d807900c21cca046c4c90bc10186030808d16ca025c598809906fa2d0204cc08d05ee2d9204bc06106b2017c5a2809b012e08343d28272811b017c5a287a1011a2d04688894c811b3714598806110c60d8c59c406180be2d14030809d16823444541406196ca388c04e8b4112d62d943ba897f01322d5402f8b450f3a2d8447a887f14de330c0308e532422491a030cb6500be2d143c78b5901322d543ce8b6111ea01ec03e8b6d103e) (ReplayFast.packedGroup 6 0x4ace0bd815c86a7021c3b580892566119c23182390e92132c9d893b310da0d4c37d85930dd6166c3df938f27771e6c9dc43539e9a021c044846710da003c881815d10c621bc032829b06a54ee69b88859276f2ef45db8bbb178e2f045d9904d27114ed66438c1f1882183c62c538fa71e4d1642c9344a75b4e3463c93ad18f54ebe5dd88d9178d4dae63d8c6d128a3192959c2390ed60224043800f197e440c0ae806502f605f40bc829b2566145c2ee52b38e924acc432885d26d61eba2b1c5ab0ac54e265de8bb7177e2a0c5d9536b83ea21a4461825f04b6128c22e52b38f3e1e2c1a5c1f510d2090211cc76b0112021c00987750e9208e429d854920be133428b85190f1e1e943ce834b276a118a1a5c867069635ac9af526d97422fbc6028f931779412e6168f1b185d0d463e48c768697003c20f8c7f26be22a44508cfb1a72234c22e92b303ea084c1a8834b26c249b46178c3120964e829b0c1310266060406a526da4da412c9d0935d90b62f0a825ca7714f6338c4a5904b199a301c5df8ba31f262fc2825cc5317de30145de904b170549b642d8bc0a20b49b45cf42398e921dac04480870026003c65e846708c608e49ae905f071e019c034815d0cf61b1c37d86eb0b361efc14d81f504260d4488280670f421e8c025879b001e1dd49b8934726d24d8419880d5271204c4302936aa7134d4c9b55361a6e24d1c9b0860526d24dae9b58857185a2514615536ba6d631129aec76b010e022465e846708c61d2420f93af26ba166c3df9389098e4ed69af93b39aa222a29d8d2bf27370e0c19853898026133495093b0a6bb08e404480870026003c437867b02ba019c032817d02f2133428b85150f4a1cfc18d88a918fe24949cc84a327120d649ae8c77150a31ca9aecc7f26ba2a149cd42398e9202240098f410f1e08e426693b183ea01a414d53af810e1dac0448cbd08c61d24009800f083e1dd43ce878b1c0e1334033806902ba19ec36386fb0dd6166c63f933727320a6c9c688b903ea2a2410989832712251460d8a9118794eb64758c5ca757214c61653a990a231e29b0d32d090204cc031476b81121dac88183cb0e921e7c3c59360a74f1224242884aa71b4e9c9c68c76a74f235446f8c5aa74b0e5c87b50ffa3c243fa809d01318d54e8e485873ca7433dac43f539f9842310c9628c6ca73b21449cdc85718614e6663c939790a630d29cacc792727214463d539198d62514631538f98ee21545e2538d91b231629c5c3191252212a1a9c1f506a621c29c4cc63270f214c61553858112021c198833701a643341c384648ed702243b591030796217c9c1c74927031e8c9b2537f843a25129b8cc2126e231ca9bec39d06614dee63d8c430da2316a9bccc530da230ea9bbcc75187e1b4462b537589b230f29b9cc67180a314c61d8ba118be2e0c40c8f9925514dc663d8c4318da316c632904d15054dbe61f8c7518c231a49b3936d8fda258a9b5cc5d184630d46338691221d4da663a8c61128a31a29b3cc6109b230729b2c863048207d29a3d34718ea236462b534791ae4d1a9b1cc5d186a181c622536183ea0d4c120534791de3172999cc7511b630223b5d347010e1d243b591030992132c1e583c702a607d4035876f25424ccc16183110f5d1dae9a3876b0b261bac760935926bd3a1e743935190b2216c6194771a14e31c23b5d34726a21dac28685150f1e1dc42a4935fa6964d7442890a6a6bb30bc4298c708ee33b0435f859c8ed74d743a49347002613343b885691d8219ec35f83cb0ed607d29aec7490112004c43786750cf221ac29d83cb099a07d43d28240a6b731043688c58a6b322a445083f912594d5e19883370736034a9a3c70126a221749a3535591e223bc6015353a6a64d545bd861318514d56303860d17014d4e61c8c250c3e2df29a8d3510a764a629a8c67b269f0f1c45453478e924d1c88184c909960f2c1e3815310ca1ebc0fa806b04b60b0a9a3c7490e02114c0448865268e1e9412081f5079619e29a3c749002613343d785690cf60f2c1e381f504be0cc49a3534d90a62ed2743cbc51d0e2f029a3d34710b24d2e63b934990a630ca9a3cbc5268b21445e147718e92004c26685690ada19ec2ce83cb09ea1dc40fa5241a48231cc63b88f518b54d0e201806aa683214480c533f996a0d0299dc15310c219e437f85f90012406499d88a9267b214469a533b801247f40c390210bba4ce642d8a7ca66f01ac99ac5430f7d3afe8fe8ebea6670b9423240ab835202ac07e53318a9e19d2997c7911a354cb6033806908354cae42c8bc6a65318743058c5d0dd2311219cc20d072a0ce2993c21b0fe21d82977c00b25dd42ce49190b2a64b234c4505323a206291c33e53219096211416b82b70f3e0c628f0d1e11816236c63c531f80d64afc961531d8ae24afa98dc6c90c2217b298cc63324294c5e3199315019a17742b88ed519f6082419c50778386071483b5315819a45ba721ce4308f54c4e3e48bde999304f4664531191ee0df47da530f91fe4ae2986c1ad07aa3cd415d8298a6172fc43e48bf2a613130c3a55307809209a2982c5df15ba008a981c7290e46176a980c6230c422de297fc3eb08ed4bc617a92f0a5fb1f2463d52fb887a0f3a97ccd5111554bde4748c74a5eb06040ef52f38e521c9c42552f18366))) (q (q (ReplayFast.packedGroup 6 0x246c746959b423c8c1a98d79047212dc3a484c30992132c6798b2d2346002451680290066005c363841f0eea231c46786fd0dda21943e08a7f27fe433c04e8275052e136430782a1056e212c00a88ef0b5614044ff89fd138626e449e91f7148a0f0c2f987e50fce1a54824819919a533ce6bc841f0eea19e433a8f4d026e4acc0ae854913de1774032817d02f2181489188a90f82298c3ed8cfd08c6119c5198cf7204237044dc8a8719e628ec972c79b1c7133f63ed8f4d145a19d42a48867118a21943fe8a7f013a034400a84d90e86433c2d58cfc9b430d4c6bc82391b4206cc596800d20c21e8497252a391424ecc95152e58366519a6d0c3531af208e420f87752442418428b850d0f4a131c3d0879d1e2a3d3453e803513e228ec00a860314fe50d430588a911424ecc1eb8cfb11a629b49d08da126213d367a68008a0c3510c83084cca547231c231514399862c22830c069234d0d4e951835311520f1c200840320c201aa1a9c2392546107c3ba835309864c8ca04815b119a363c3cd878d0f46218c9fb4d8fa286298a1a9c2390e924a8ca3183531b1e1e6c3d0944325ca218c232940d9eaa50729fbca6b14c628cc517801513e227cc46b93cda7ea4e167138d26a5cb1c2c65e800d25ca34d26c7c2390e924a8ca318353083e1dd49e6940d087a51a4a0486c727ee5084a08911f001a130433e86eb07960f1c0a98c7f270a01ac161831506224f94a298d8f279551a6a0486fb28cf0034004911ea81b4f341a9940d08c9518e04482e105b6291c385867d01020f1c0a984c1286d5036a06938ea84300242c9870aa81b1d249e694090d8e5174a0684c72841503643794430e1628ec436940ca8bb1304a10c34d23fd50365198a7f145e28b496289f2a813337ca088674a79b0d4c22a93cd0e0235bc006800923654f3622a835319be504465e9340a5475024951940906a61d2411c9421279a130c26484cb28ba218c23380890102291ca2f946310c21c24320940ca8cb4acc99154638f1a502ca30c8610c824eeaa2ed3cd0996130ca10940906a61d2411c945d08ce02049c7945fa57e391aa2ed3cd099650243a49457a71e33de1c18cf70661229e6358c1f18c62e9c6208b890fda1364453542b98362e8c62f8c3d28562e129e6d42128120d4c3a493cd08ce022452394570cf9516e9a3945311722a24712945923d6215c6168c2b1d562e62a2ccc6d17be31947558ba8a8af4acc23f941ca8ab0d7475c541da83a21648605431a86231daa29d41918f5514646a8c6d188631949628c20a89f11fc9c7411b823609a2903cbef240e2e4a9e6d40906a61d24431834d279a131ca26d3b1271d4f36a2193cca7ef4eb437592ef001a00249fb8d34a897216469a544980124d069a08d34a213442453e54478c2a182c6085433a86630d2a22d2f718f631dc46e8c729fff3ffc5e3513f891244faa21c56909621332a20cbef0fc62fcaa10d40906a61d24a1084cb26464acc42e943fa8764e3aa10c85d119a19d42b484b1284147465e891d1173550f662b8c5318aa2f549fa8b9ea8774afc19b543594c6505e42b8a7ca8130d4c20f941708be118c0448a4728121b1ca1a88a1115219f446983d7026e4acc43788810e121ca4832939911722a1c4dc943910a60ef45f35439877a2fd2a1bc2c300d550d61a9941708c60224523845f0e92218c1a693cd8cfa4acc19a938ea6674ccc9e688f1181d29d642b8a74a867308c3048c44a39731bc6118c75188a472c63354318f9231c2796c8531e5950b654f942d269150be06180aca85b214454f542b89b2410aa04c353282e50242314a9f98f231ac60f8c4118c6349c26c8e271bcd00060008a9ea82f2334a0b542997c62fa45e48be517de2e4c2368b74a84f30b46128bcf182230ac5bd9027185d50969728a62a8472ffc5fd8c051506302288fd11f14f90d4e0438a4706a55086266879d26bd507e1ec83bca83b30cc42d8bc4a837215c61a541998de1f2463a541790d219e433a81ab148e022422e5415825a0ec2a09c7ed1179504652384b1010540d61de903516b1502ea0586769d6b3ad45de540f97c20d845e3540da646502e95985dc96bb2d7482954098112501e5238674a80b12bc278540398da1fb46325355a6aa30244798c56a8030e6c19953ff8a2a15b42e153fd87f222a29fdc00900294fe630d8c38a7ef235451d53f5843a3332645cc8b17ba0d6c6054c8b9902322a9f9cbfd06ce2f3a9f8c8df18ad4fbe63a8c5d11ea31e29f6d1bf11514fae0be8e08a7d321bc38452f7a5ee31e446b8c70a56702a495953e798e6303447d8c5aa7cb1dc463b5347a68e31ec63988e318b54f8e033806908314f863a493d2a7bf31ec63988e518194f7610182c2847308e4791800b05c201f43a481f4a7b730846368c65188631cc5c5902717bd45566308ba5183a2f6c5c39155187d4bde46a92f6a04f038481353d990b22f0a2fbc5f709e12d767cc8b5ca7af31e49eac855178d4f4e17293d1851e07d29e7c45508ae002a9e6c8d726654f2e7b4887ea79322e445b93770fc64de29e3ccfb23ab0f5c8ea8855278b216c61853c390b62f9a6bcc2e91af14f069ce934aa77f248c4255329a65230d23b5cb9125522dca1a9c1b3035619da11cc76b04720d4c28b8087001e440c95985dca77b4ec4067820300d5) (ReplayFast.packedGroup 6 0x24b446645198d2a08e467b885d0a3138867118bc499ef19b446787be8a331a543a482390ae20d4c28c869b0d3e172c8e785151af250744348cf708ba4afca43833099ef069446187448a3308e434a83530a321a949c782390d2a0d4c28c92770bb213242b8886910ca33dc3d792671196456267bc6950e921ff43e082bb066d146634a8749047215c42e591cf0a321e943ce8cf71c41460e00591829c4335e42b888691c421134a4086c502fe19fc2a494489c43107c1d5845d1c420694099947f28f2523a8c1d1b3203133de4618f15119b445436243538022152c1a946958e9208e42b88cf70366460c26188cd25ca218434a86eb0d421a7c006806b05c20b6c161941d10c64afc22f469583661a52a27d44f28da315c4728c02a8db238c4738c08a89f317463a88fb181d50b661a941990b62f1a972c8cd2306130c25e801319ee06cc11c87490ae2513c9729419194e1a7c384808908c60a7c6778d51091a0b0aa0cc41f0eea5064a22942ca833107c3ba946d28324e3aa54c6eb0e461c846fe800ca8db06cc22f946308ce1c2417482db0e424efa972c8cd2306130c25e8cf7036608e436387490ae21a0420f86fb0dd200349ff82e105b651b465392e50586111444f8cfb1bfa528c9f794a5294f31c44718c58a94b238446e8c08a94752346188c79183e31c462c88b9294333ac718546da71e08e48c184c30ae233dc37486c50e923c52a27c8cd2306130c11c8cf70e9215c4435944f2921515e677947ea89f06cc436845f28c6119c95f870905c20b6c16193df8d4201aa8c1ccf7036608e43a493df0d3613242ec86a5119a513c3c688610e124eec8c19462a89f233411c93df0d4a1a6c67b81b30e9215c4a2787090112518ca2b8462a89f2334a51823927be1a6c35285d9099233dc3a485710df64ffca5081b3289e51b2a51c8cd04724f7c34d8cf7036621ac384886d28c523364668cf6a7bf33dc0d982390e9215c42e5905f0f3a23349e08ca70d3e4f7ca4852e588be119c6778d51091a4b929efccfb004a24b49d8848d08ce4b9617082c299ef08e49728cf6a6674ccc9ef549d9842310c6328c7328d631eaa4ccc11185e309461a8c2b28d7136476f53c7985a4f1c61a5467866e0cc41c380d2a8334ec487f942ca78f349c6154f158312062c19b4cf78e9208e42b893c70d36132435385d90ba61a9478a9499293a1e3467b845f28c611fc2799467277533de3c6934709921d2420f8cf72776519c2679419184231946398edf18f55066a0c885917822ef476f8bb299ef33dca35549d8d4a176426487490ae25274a50c7af293e525422f5463810e518aa4fd181271d527635285d90e9221b4a4dd44f08bd526678a8239278e1a942ec87490f364e3ca4c847f08bd526635285d9292f4e3c891c34d06693c569e388691e2a219c42e8865047249dc35285d909921a6c3a485710eea1ebc8919495a4ce4e3a9c4d389178152266368c21188631945418c72a4cf4afc19c5123a76a49046d0841f08ba022417082db148e0b0c33f83d7082a04dc19a83590736448c6358c41183e318c5ee8c71171213640709266a2473274538885113720ef45fb4f1584724f1c4348da10d4a176434d87490f363c549ff8089289e117278ad2772912112c8918f14a913368422e82e905b6230c42553c78e9208e42b8841f0eea172c8e7905f0a1a1e3c3d2879d278e4f0434f86ab28ce52246778d510912524e1989491a91a523e9ae8c30a91b21549a6548b90a62f9aa44cc7f125a51fc012939927922a245478da512964e845fa8ba718e2302c7c98bc2a90f121c244874485cb249c3a281a51f7e118c17282e105b60b0c20a80bf290b07d404054778c46182c5be53c78ae2417ca3b8ca70d3e21a4a4093c6a907214c53b8c2d185e30ac5cc8bcf19c64fd2a40c90319dd4f1e6d0845d05c20b6c9e382c2a8ff51ec429947d98b231c447d8c0aa8f730bc61488fb17f951e64298c2f18522e645bd8bfd259b0dfc96654778ae2417c9af5473a8e651d691c8c7111e2302aa39cc0d18ee23dc6395471870e0cd2a37c59b0019474e1ec91d287c70f8c1ef8bb0a2b33fac8ac8d790ce2117471080ad00fd51b623189291bfb0ba46fe546b90c6117aa34d46918b6239c606546991b623646015467a86a21bc3018a47035e518e0448466a86b180c704867ea3a72fdc62d8bdf181a319463991d317514b9600884b106a54a8e62d86111885448e4868809215d3c566d08a4700120d4e1a9867e9b43021c0d58a470cfd1a56384808910c6119a1a9c17f0356057211cc23906a61a543a48d791e2a36842618f230992132c7a691232842020c463879b0f1a034440f87c1051a01ac440933b110e1c2484b85dca2473d346bc8cdf1d1e19e4041828d078e1f0416188390ed2207a7a6c8cd1d1e0a3446587c09e2b22a42008403078a01ac6e0c5690f8936861a98d790d2a08e46e081b3284236843d084bd223d36866e081b306a635e46d0823928861efc2cd800d25ca231a6e0c3531af21d2434a82392442337c33a8f1514fa020c2a1905f10a640626d0c8cd0d2a0d4c11c922119be50d267ed1fd066d33ce42c8bc08d2b0d4c11c84b70e9235e46d084c31e4613242658cf325463684261823909923c8c1a98d79096e1d242658cf3165a0024531869508c6119c67b9236918f)) (q (ReplayFast.packedGroup 6 0x48414d86fd0e0219649ff886911822324055884b29fa05f4a7d93a5271d540626c8a7729ff338c81f54fd938a0c2411c54fb82fa05e419b8f5f875604aa14dc4c90f3e012c3c593232566177430281370e921dd433a8a4729ce21a44338089121a02ac1208659053627140ae81e1001e04ac14f835925820f5ca7d887f10a229c45fb8c0d17be26e47af54fb97ea307c5d38c631882302c5ee84d9084240fc1de899714ad47465f48bd117fe10848e854f9979a2a445eb5079979a41e45eb54f7a19e53d64758d34a9e730ac6128c291c7630428dbc187236d53c6a648238a9df01940a894ed81020a5a7bdcf7b16a553ae5fa8ba718c631c460590db17b939867308674a9d3510c83094db00150a6e523808900ca054414d81f52821539e52394bb0e022342a72d3c3175d5386a708bcea9c7088c0718b6ca9c310845fe54dfa92e1ca445054dd8d22314a33dc15d0522166c33d54afa9b6150ca5987c1050e52baa6dc7bf05c61f12a6cc36106f22dcaa6bd4d70fc62f6c5848bf2a9af2fbc5848bd6a9ab0a1c04094d3845607d2a68c81529660202a67cbf71dca31eaa66c085103e52aaa65c085103d532640a82870f81531e11c94c582ae01faa61cfeb00d5530633d873f03420572a5fc209066152f6493874303420772a5dc595148d52e65f1842d179152de0e991dca96b3f4c1dd54b385221f02a55c14d02ae52ac03554b1981e2ffc6f28c02a95f01ac14b80c5010152b633a945d0cf952ae7f5807ea9534acc19b54a3988631945488c20a93b10cc5e75497a6464194a2ec1ad256551565be861516f1503662c8b890c3e30c2640cc8119162eb29f0c43317b94d7e5fb843317bd49765fb8c2118ca31dc5ef8c43171610cc682836d19ca3372891cbf718ca31b45ef87ed19713eb664d8c42918b2fdc2138c0c8c031fb474443cb97e2109c60342e5861e212a11cc00902b9048611c857105ca04841e5946f1b421d24261886310ba180446284651ad25032634cc690fc61f7c62f4c6998c21fb463448c5a95647f4200941c8c03329ca4e806a8a6b0e6419944f5880214d21e5c12105ca08e42b8879b07961d243c6905f24ee21747a843cb847215c4090879b05ca1a0420f87750e921e343d187a120be1a6c2ec86a524ee368467e885d268e218c27a846507ea0f2c430867126e24edc1e988c505124f249fb8a89151a02b44e68e251cea035ca1e91eb06860d745cd8b97174a1b4471743cb8eea107c3c687a30d4a218c444888124ee11941fa869b268e1e842e38681079621849b893b70c021b1c33783d305120adc9fb84a3015a06dc06b88c5279236145448a3f139a38948f5943d0e360d247d78fad043a1f245d248c598ce308c63a8be1188a31bc5d584d90fba5152300c6bf0b3a37b400593f689eb0b9409082390ae21d2482f885d0bb21a6c300925c8797218427a412185ca08e42b88681083e048425884af28de36843a484bd09864d7c653869f0802228ca5588d3001a4f842e388c5224624b424682c3079619fc36394a2918b525c462859ca7c30484172946f1b421d2411c935f194e1004a55800d1146234c26184bd095e12c420f87750f16381c6f593e108ca1beca2e948d153d4d7e09084c305ca51bca54935ea9570b8416d82c2a9531d24172812128de368425784b1047215c4a5586a100d652a49f0c67f07960f1c161884127c152ae11c857105ca048426187490d8a52760c48cfd283951be25887c51af232bc1e5867f036651baa4dcc7311ee3032a4bc4550e0200329f4c28d0f894f8696082c31bfa20e49e6c59d0019180617282390ae202249f0808102b602b43008deca5cb30f43688c549b4306cc6d0525d811202149f087091bda020207bc0f70c05048611c81210d4a176417285710e9233f49c7435586aa316c63b88f91819117e6218bc517be3bd45c5435586aa302c4798c5886ab23ac4768c02824308e48e782e50eea172c3a4850d0f1e1e943ce812108be0d527a8cd79051a23363e087c50a92207a22fc69f27810d562b89123119a35e4a3c835508be15243e283cb0cfd117e6bc88710c0606bc6ff435588a210f418f835508be1b147a88153031219fc1e980ad0a920a548f8d33d1475233667b841f119a52348a9cc7918d62e9c6318c71279a2f72891c5711e2a47fc3628025091224b2466c43d125a4d7c34ad1f1194d048611c85cb0f4a14543a491cf02420b9222fcca724ba0a3416141218ae2117c376869f02411466144911e82435074221845323fa47fc19b83af118604843a2447f851228ea22fc45f283a329c20088c31145117e2b88f150d8a230c01242e5847215c420f87490d2a35e428c88cd05ca1e6c3c687a120be1a6c2ec86a5268e218c22f886108fe388c42c949c9c472f1c5e08bbd176651ac5db4b2d97da2f245c98bf9175e2f945f78be916ea0874368860f22a523361a98b2d03660032172c2390a321a546bc82e50d364b940d98ab508ce166c9f442e58472473c28c86951af21d242b885cb0a1a14543c7879d28f22334350869f00d6388ca0e93b105ca448aa3cc66d0f7e166c40f51cf8ba6473a972c5190d2a35e43a48239119a17643529497293545665408be8919b1d242b885cb239e14343c7879d119a388e23381af0c0621c2466c8cd292133de46993ad19de513a466d3b11e2a) (q (ReplayFast.packedGroup 6 0x47c2463c26527824624045822f0e92231c9ff94b084cb3bbc9e091890996022c117878b0e92048413293ff27d62814a559502940b410441c8835140a19e40d38fad093d28167d68a04a7d71e7c3c5808504820994820892927d61ef4a6a95038cf21bfc43854d582ae07d403f4eefa7824624265808b045e1d2477794d527fe5134a58d4b112524faaa6ad44d118d52f6397849e918f4624a5887c1296652f433c94d50bba52bc46354d58e521c9c9f554bda9de27141438238a963200493c93409ddf4f048c484cb011608bc3a4886f04ca4ffca2682650f161e743ba89291dde4fae99087c09ddf43fc9da90410fb61ef49f586790d8e4e547778a8913063894a518851183e318c6828c40a7d743fc0ab807f03ea084c9ca8eef151238943b08c6322b321446324eefa9623a245fb915917d9099637786792956068441a88370e8508be3a4822f2a0609943c893c109964fac7a08eef0ed250dea599437271d517e0c6806aa86f517c6c753eb8e92022c117950304ca1e4409093c109963bbc9f589250ed20214a558ad91fce19e29f5c6ef0cf21da4a554eefa50e4e3a502d4ab029a1ef4a1b42658116540c1178749024247543d7867b099646249f58a05297a2494132887129aa19e42fc85dd030201ac77783110742126aa6ad2b320d23bea132d19904ca127aa5ed18927d62814a5e95190cf152f69599494a7d72814a5e94d50e124fac2fc80090bba536c06294af00d61ef416e82c2a9ab281433c93eb00120544a6a53eba90a4faaa5ed4ed01a252f4a8cc6e910e152f649394bd0c861cf2502ca0510e146262a49188aa2f0c1c161551586d641faa42c2912909540e4369502a30f15248c3551397da54463688be89fdb3fb460454cda99a4acaa81d1d5045e1d243d794cf271d53560358287060a0b0a8d1c09b2346414c97754bd924e19e43a181792979533e1c28330845f08bca6793c088370afc20d54cf89963eb2917cfd319713eb695f938e993b1ba4316922e8cf7510c26690610f7e1f14a6d8067001e19ec043881e845f022c11783d7288a1d243ba93e3082a32743c78791099a533c4358769276a1f0413a82bb00d6033c19a83591f5a2fd45d38c7118162f7417d92029f5b21fc5378cc310a2316c6068fad18f5533e3b487c1057601ac0678335260f4b4c1d74c9da7c608bc045874923aa1ebc2669307082a4f8c1eb944510e22814a6a80c724ae177456885f90cf204dc0be841905761f043ed8c9d17ea31e45ee92811dc9327664e8a6f19862144a6754d5a37e440ca6a5307882a4f8ca769507260d4fae0409340a60f535443880c723c948be33c93eb0c05281604394cd0dfe19e2117c86d245e022c3a48121140a47543d7838b2a064cb4983886f045e15243df8b050ce94c1e0438085299a207c33c87c103620aec4b58356940b48bc045874923aa1ebca81932d29da541c117d4d5071600241178a05061603b49835507a9da1bbca668678aa074afc8c08569295953b62a486eb0ce95356a428291057653b2a42c7c11a22521440f522f90da10549f1808b0e92475426687af230252b40c380c70a92106415d94d5245d475626493c08117022ca4088a1115237a46b588d32a0e21a4a848867118219d42b48cfb10ca04dc1eb84b70eea4754a81550f98e2543642a8bc0aa074ed4a818c9d2a1729dc671937590aa4e227d7cc5f18363ebc9ba8500a3ab13243d291d4aa1319e433e8701148d541e04588a11182022c45488a10cf219d40be856900d60aeca82c8bf0f81540e9da8bf5183e31646318c4118e2302c5ee85ab09b2108428089ff137250e2a7ecc531a0a305aa7bcbb317763a645de54f19876380c5c154d1987a380c5c2547790aa2eeaa03c4c719f65242157c2af106544e67308c41186218345c44e61a8ee309430c8b7a84b70534035408b8242022c3818aef1cc2219404280870e9212dc3ba91390cf215a40d08157295601fc3ed87bd10d2219c45f81f50696084c12f825b0f4a12840688743276a4904a038c9d10a229dc6398c5b18ca310c61089c31d31501e9da8c1f18b2318c6208c710b5613646e587649cc31c0c043940695df1c0c04391390cf215a452387fd2955022e3a481212782132c264808b0dda19e49598a3d23ca190c5778cbf29a238560048151299201aa577c6ed0cea4acca73886510d2243c9c7833506b238545fb8c65188630846068bdf15de2e2a70ac85117ea307c6318c4118162f745c48aef89b21084230429b8dda242ca73811b8ffa2342045d3c10992132c3a48121053632fca78886510ce39843d7808b1c2a002440a94c9295e0c2c3e0806b0bba2bbc0a8811a9c2b04843a493c109920a6ca78886910ce398443287af011632fc07e8e150cf22324a598d8e9c2b4acc0ae85dd02fa05e4a7b8658811732fc49794d100122054a6494af0f8223444b585dd011619cc08dc6591c2a046c05654d1a9a24d0283ccbcd17aa2f442d590789a7b136469e54f1a7820a6c65f93ff0e921ff4a5987c129e219e4460884b26420c541878296a9e31ff43e094b329de53c44e2429ba78213243a493232566177414d886510ce1ebca7dc65924ae4e3a79ec17d1e7953de1d0812b04ce126214dc1210536234c1aa94e70cea1c049ff88c910960c3ca7b8d6e85374f04264879f00964c8c95985dd0e92) (ReplayFast.packedGroup 6 0x22c2c893c10992219c9da92770bb215c43408749096e3a645fa8c1f18ee318c62084d924721e7c5d3886917ba502c605922f23e24afc9ec540b9d9253fc4e74ec9843a3b2291ccc63183e136462c8c770eea1ebc63885ab0a02270c52293d90e3e499c60581c524ae2e2274cc5912782132443393b50eea3a643cf8eeea3e30c54486849f09360b0ca1d886923e2073c1d6522f921a42bc468858d27fd47c640587fd1012002c14f4eef90a221a46328c4317522f7c610950123e13a6604585912782132443385d90ae212dc3ba87af292a4ed44288869181a2f7c33d83671a33270c685467b98ca310c6398c5b1d3230822c8c08b0d364f02279d239293508be4298b988117022c11788a1115216443c584f3125a4ecc20484cb292113ce2c887910f16022c279822f114222a41eb88d30eea246c68c84cb2646537c4368cfb026e19d49eb8a47010e4acc83286050cf62fd46358c7117ba2c941de87df245d19ee9e588551ffe19ea68cc7910f160f5c68c8bf518d631e46388ba718161f7c7448a8f1296445c4368bdc9a33522c9cb8853185a2ff46178b99084e1f7c9888c9d9f323a222c8c08b09e608bc45088a91dde0f5c46987750b222fd46358c6318f21fb464e8c591a32132c9918d51026e502c6054d1998f231ac63187ed183e2fd425b8775288630c430d8d190f3e381c5d38c0b29ae3a245448e251d56428e4378bdc9a33318c3f68c1f17ea0f5c3ba8c710b563464620867d0cea04dc363886f1bee4a045ee4c9d98f2234c48d94d720c2291ca2180872145164604584f3045e228445483d711a6164464e84cb264633ec6a8813727aa21545d78bb11d6a502e2138fdb1d11327677788d30eea32743cf8e07272e214c5f38c11173230a45fe842706fa1894a8c93c6a80f2ffc602940b17f5327649684092919164604584f3045e22844548eef11a6245c48d87af280e132ca6f8cfb0cea291c2c88c9d2961501e3a49443099a3b44830940710a62f9ca709498a80f52b48c050618dd219d2279c08b045e22a4279878b0f2241845d38c71280e4ecc20484cb291d501e63c8bf511520f5c45088d318160bec436940717b9418627987910f16022c11788a111523bbc3ba9061125a4ecc20484cb2919418645483d71142234c48d9061099633ec9eb886d10aa2f045d78bb1171e2eb417d9407a22e480c4f1827519861f043ed8ee4a7e7109c98850619e82510c266906110da53a43df80670ada003c37787db298218149cb867b10a64fcc43f467b94de29ec661894b1dca2e4c5f98be3179210b498844f3811608bc45088a91dde234ca03879f0cf6132c8c48d5109e624b464e950317ea307c6318c7918e2302c620842728d5540e45088a91aa224b48c484f3193a33ec46994b1a7aa50dc42a8bb1084e388aa1bc855175d3fb68298fed1169501e45088a91dde0f5c46987490eea1ebc70388351d5a1f042b4944304ea0aec67d89c502fa061c33c90650d8e501c5fa8c791816109ca5a9052a80f181436393a114de330c42a9393978e49765d7905317613bbe2649406892f3a245d8422f811612dc3ba822f2962125c3ce878b0f3e4e4c9e08eef21464eb49ca9455096e3bbc85193ad272a2144849d4591c4e448a777d39521264e34a1b8eeea1274e5492e8bf518d6307c5d38c6317ba310477784d90fda10cc46990ff1d72424c1ae83690c0a2f0c90a8b88a4bb4e549c78851163a319463687ed24b9527e0708f8ca8ab2fd46358ba718c62f743f6944d9d56389c65c539390de4e4a300cc5317da180460153938116125c3c5879d045e1d243ba93c109964e4ca2693ad28aa5196a6b8c78a8ab4e54a1bc85118b631946218c2118da502e36892c4a12731ac6318c41183e13646f38a551a02229c280864303b6424a9c9c7750e921e743c584cb27264e3a9f5c84109414e4e9d890ff272a535c58e8851181a31946218c2118da2e2c93987ed1a794cc6a2a90bd0c32304a8f2cbe5084e2fea58ec64324290f2e45c8b1d079533e601b8dff06ad2c763f694d4892f52c4117808b293e475424b93c1271e2c742658749000a33e2851d46523c92c76a228775124e33e43c89395271e428c58e93e523d74c6495d8ad110fd2c766348b1ca1474794066950299f321ac3d74b1d94de330c8918ee5116e4fac8f54497a3aa51143ba93c12a3e125a002d2bf0009125e8ea8775092e4f94a2993b5288a50da24bd1d527261d243ba93e5288a514c9c78851092e310c61086c70c2a099468191f0892f132c67c92bf2816428c99885890e7e125c1984265963a09945f85393a3aa51143ba93932a3f1e449ca8eef2a3b2144a8dcc7318ca310c610935f28d5428e39e90a328154e4e9c9944517ea31ac5d38c7718f231c46058bdd0fbe3a247cc8b40a72751149c9885117ee31cc6068c431752308463687df1d120df430a951989fe2a229f0ce090cf1454e5fa93e122a5540e8f286e90c5a3efe7df8740a93f1d2411794b12a064c8c959949eaa07475443687ae9fe33fc45fc54d797ea2a7c2138c0aa9ab2fbc2138c04a96308bc0438a47208150de42891f118b6310c9af8a6f0da236129f5c42d17c549e69ad8c78a3e3214443f8ba906d62f7a777cbf527c22a7a463d4d7116909966fb8bf2845f1d2411793c10996462413288c7286e200493c8a058016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2a916c08b0242522c3858749295e1e6c3c687a30f42417c7aa804b00ce029c91688630cea41044308889220224cc767522d9eaa1c2c90d885d20c2526c431867d07921dd4a29922d042607d453693d127ed52c69898c69293222dc42b8a891c4a5222a0dcbcf10ae2f7a989d41b18f548b63ba945318d24ccc528931305ee22dc93787c924590bde5448e252912378417b5313a6262f6a528cc071836317c61e8bd909b22942a57c08b24364f029e8c42d14d543369e8800a8c6b0fcc8668634a7471bb49d1549b9d82020ca4ac7bf29b6207aa45c56923fa1d241e683cf19fa056c40b828d051250428f8ca891c4a481a580c0891601353ea5685dc87c749dc4448d4f05820cca045c08b07c647c49f1c8811ba947c61f1808b0f42172c83cc88111413ebe5008e25287a3ebc6f38de120f24d9c61f50799c4a280483c91f1043a13645cd535597f2319c63a8bab181e3de45f043e381161e843c6879b0e924d549f183e30bb21a6c6a7886310c2411a6d5cbf718ca31cc5d48bc517be4d7c10e87e319720d746d553e790b22f045de8b8f16e22eb410e87e306d24c2e2198dab1971411e9a390a12a364a9c42c930b1766183c5dd4e2190b22fda528c42d14a1353e444833487c74f8c265808b0f421e8c3c6879b26aa1dd49f383e31a9e3884a3585dc9a9f353c30286310c824d1c850930b18b631946108c73208e310a985d2a710b22ecc5e08bbd208e2eea850d32b18f5353e431918901a2177405794cd0cf21b1c85088d3268e1d1c37481db2616455446b8c6518422ea46218bc517be353c5c55155983a30fc5e08b870c2e4552985d30b1889428643090a0a6532e3c7198baca1434624a6686790d8e02bc02590a10e12069c0d89329074a04ca994d3292916316c6328c211886520c63d548ba6524a9c42c930b17662ef45dd94838c1e3a12850d189299a19e436380af01a22484a83874703b2076c0118009295e1f6c8508c6518422ea46218c7b178a2f7c9af8b8b09b20d7423050a1a54e4c2c45a8a8910b22ecc8508bbca617319c5d58c23178e2f845c68d4f843a00f41ae80e1165b185c8ab43e3a7ce4f8c265808b0f421e8c3c6879b0e924d543ba9333165a353c1f1909318f50f8e985885907c62f045de8b8f17623de45d6546ba95a4c8c5239461810e4aca710c7a10f1a51826a7c86301152cb6430886328d619243208b2d1a9e3882a3fcb8f17623b245d6546ba3121774a66867910c603440258881111251ac7108709034e06c40998b2d1a9f21646a7546ba312541c3a3818103ba0304a428a28a7cf4f8c265808b0e924f9c9fcc399257e0cc29f3d3e301161e343cd935527ce39549fc543f980e2f6462f8f7917454fe682093f89cab536c8c48e54a7cf022c9aa87490f361e343d093e309964f9c523808727f34c8c95988870bb94f9e2a480d1110e218444088890bba485419880cf299a1064869867905762c143e053e381161d2482f87a12886172c3a493e3283a1e84a218749073252b419a53e3a7c65074a568336a6ab21740455329983a315c61f8bc10c1e45528f8cc1b27ea2e5a8f1c8591c41474e5fb8859175d473e42c8bbc83bf126c24f83a503bd3e7e9aa93e69e733e7c60993f91849353e8e98c0c8b23537463240a7866e0cc41cf80d281171dd43a4808b239e1644352869f0b9614343c787a50f3a353c67b80a718624d746388c7918c61f8c5d38bf50d3e15c4012892d27622f7410e91e31971029e35294910d3e1aac65386a50ae20094207892d276247c4a1d833106b20e5c06980a70c061bec37f866d0012536ca1f86c7265209945448e2510a63ce4a1e543fa90621fa8f8d3b118fe522c4298c35185630bc5cc9515179d353e04585910d4a172c3ce87a50f1e13ec34f8749096e1dd4a40886718fe51fc6a78b1f16c62fd46318c71174e31646058c4123e248e64348bdca3e30bec10e836308423b244e789d1139a35c4671896d13ce094c6e39081008234b43b0894f0fce25826a7d481194e1a943408e99291608bca46840f10d20cdc0578d4e845f49241174d4f94e229bc6a78cc50ba230ac8eacb991d922f3a2c8c08b0ae21d242c8878b0f1e172c2ec869b23aa47c4a1f8c1f18e231642d58c7917ea49043408c0b084e21ac757522f92963e4a757cc59276a310475791aea3e347542c8808b0f1e172c2ec85710e9250fc34d878f0f161a044359241272a21446218c7318b6308460688c50da23abc87e51d590ca1642502c00914091646045859123aa4eb4a22869b0f3a172a8eac591011615c43a4877523aa1e743cf85cb0bb249dc34d91f117ea318c63c8ba7271e50ec60584271c2e0cdc15d886f17ba087476489cf19c61d843ed87c11bc231aa70bcc59183e31e49da8c4124f2385c02951f18d3649dc9c7939510a250ec5fb8c651752316c6108c0d118a0cdc312837d057621fc5378cc31d12349c3ed87c118d947562c8808b0ae21d248f88bf518ee318c63c8c710fc647542e587af0bb21a6c62c938f24ce46046058ee5066a495c1ef8a8f06b22e244a58b58a3e3164404585710e9247542e587af0bb21a6ca4a938f272a21448c08c6518e6303462d8c21118a2f7c312836715093eb63f18e889d33214c5fe4591811615c43a481210b224f042ec92771d3249041aa879f245e3eb48f84e998242) (ReplayFast.packedGroup 6 0x15c409091f901152bbe14483d485ef0bdc2588aef20f22c6433a4e878c92485258ccaef10ba3e7ca5486c705ee12c45148aef024254bc044808509862c6438487750e921e343d184c11d0e4fe44379453268e09945448e25240e2c94a2d4b19898654bc04484b1002212f426080d128d24ccc58c867ca8d31ba436387750f1a37448848a891c4a29d4a444b1992422c64a34817911261d1aa97c6c71f5e130c7c895278df61bfc0064f918f464d1c7c8543d8b3620727d7c6eb0dde00327cfd4a905ee12c433e904102a654bc7d793471f3e1c04a93800c9f5f2bbc42e8faea847508c6034fafaa5e0bdc2589041295228a45778faf011221843844faf8d8e12c4820800d0df6130c3d18f9190c6217ca29910915122a3473a87751c4a50f425b84bd1e723ebc6308f9118561644718553187e60e64a94552f85ee12c4514812115de52a43d184b120821bac006885d0cfa054ca96c0130f1a130443186bf047e01ac14282eb2a570afc1e65529879a0b5c24d55278e9213049c1c3f7270601aaa92c30f093d52a63cd8aeea8d33cf458c53eda8d231ec62e88f3181d4e46304860d16f146fe95f91bf066e0cc40a6839701a546fe8df94a8a53f4a7c39f4aef85ee12c4008939115de19f482093eca8a351446358c63183e30c462087ed284d546e6088625185150ce661893d0796308c6228c6728662a426e6cbcf1b9a2dea1e5c3cb1169545e9768c79294b31c44728c0aa5db529497654c1a98231e460588e718b15306a6088e111be300aa60cc5d11f2303aa42cc311882509e26c860912c54a5645484bf25294e4617b84b10cfa054c57784c1252a22a271cc8b91c7237dca745383850a545a9c0cbdd085a302a9b9c621182d2bbe57782f6992332449b2c36706d62e5277fc58d0b36212a71ccc070eb22f62577c4c3278128a6820918929b6003217bc08b15de0bdc46988a11452337c33a952110ba38e4a048a4710be0a2404493829c73022c146879b02424ccc71c83f51dfd28a6577885d1451472e5e0885b185d28a60458aef05ee234c45093911fba19f40a990410e161b1c28b81211452217ca609333268e1bac374800b051e0f341fb87750f461e8426588630096221c44480d5015604c48aa93db11ae3746a1991ca9453298c51988d70f36005217bcaef011628a46e882f70cea19e4a049521148e0f2442f82c101124e0217bcaef20f20bda750cea1116949f662f8c6f183630f462a8c692283413468242f795de21740458aef1ba228a47ee867d0242145c8a083c92082530436387750e921e343d187a11102218c0fa936510c22224109808905b21c2452882f707ee128426581db10b6509a528cbc7177a25145df42f7a6d2514c6348b0d05ee29428a0cfdd0e1645026e8ca2915de022c28b812111523744a04927d2a4137467ee870b20824dcc38091411ba2002a8a0ca2f14c61e6c8a053739fba19f40a990410e161b1c3cd9485079a0a24147800b0df61bac42f888100d612dc3ba87a30f42132c431831b0096514c06a8f3901fa221c4448c690262126c45a951b26e552167ee870b284928a6577808b1452549466f86750cf23a3c0ac83c9058221743cd8549011638e486694849c731e6c2a480811c721f02a92caef20f24e469c88a28aa47061c86f53918242022c57785170f424e44a2185690ce60f541fb828d110e437c0c38d729453022c28b81211dfe22a4a918cdf1451548e577885d2a45286e50d89fcaa475304090808b15de1e3472a8673079d53063cd8aeea6735114376924095df53040458aef0a2e4ce2a60c51727a322a49c75339a72215a499c53918cfa0f243e25339a52e4e3a8e0c70302b6459ca10422b84560baa884cc6911690b96405890d05c92bbe884808b0a2e1dd43a491c126721e7c3ce8aef245a228445488d30802100c4e29521288619f41e481f504261b1ca16948d27212bbe0458aef27a21c0437688c127fe53029e8c6752a42291c144808906954ce604591c10e92442428b9339271e4d6445484012a421bac37486ef27a221c2a90c6750cf215a40a9806aaa132f642168c06a673022c8e0851702424ce433a88c111424e3a99cd50902a615a40358289079a10049c751c18116145ca048fdd0e164702884d10901164ce43b48e7ea673442404591a510ca1e2c7a08517245a22a49ac840108063a3c03586ef0996508499c9020a19b433411b800aa213022c28b91092646132c0a9806b19824e3aa8fc28903e944263c7808b0e92145ca21870b0cfa1dbc9c788a9079207d48845373a6e6319aa8dcfaf15114dce63094df26e554566338bab184631145f08c0f08da2e32a83cc6111ae319aa81c67b1b465222a74d26f17b5537e602842d17ad5376a7c8bd0a91701ac1fa927ca45b145c9c74519852a0f5228bc08b0242145c28c85710bb249dc783d1fd1e0e33f228cc5170a32022c3a484cb111247fa767c3f32749146628b808b0a32175c3a484cb19f9363e93e806a8a33048404585172436177406380cf099647f403583cd0512363a28bc08b0242145c2b885cb23fa1d243d083cd079e0cdc0ad8519102d145e0458121291648b428b94af1d9e221c32954af8bf219d2767d22d0e92022c090948b0e1652bc449864f1d9d533619b81290661530600590cd1d960b6442553d1801608d4866538b9042)) (q (ReplayFast.packedGroup 6 0x127415f84a084cf4ccc18f82c307ae218c9aa90932962215c5928be6821f221c440926881ab12bc17b9465194e13d404580d5195e332c15d8cd881ab12bc43484f5011612f409082f70672145ca3286ab0d3e12c433f8e09002205740d08867290214543d78653010a021c65380130e920a7c40d88d1113e4d5c16180d504ce04b4a468c3114a62fd46058bdd17122f0c62c8421021d145647f8b30895f13d4045801105ee519435584b1067219fc0ae8085010e1a7c65384bd00261d2428b85710d0212dc8dc94c1095e1454a4a892d19da0094a4692788a2b145c17b94650d3e13d404584bd095e194c2b88749002612c465380110d560ce433f815d010e02148dc81a11c1204843cf804b047a21c41ab851501aa505228accfb28cd12be17b85710e9213d40458013096212f4a328ca700221aac19c867f02ba021c04291b90342382409b869f095e145ca1a886f0cb6145406a8f5ea373381c6a887af292a0c448dc4f5fa98216743cf892d11460f5ca468c6318f231c45fa8c0b17ba1f8c9408e8895df2c947f845c797e22fe45f78be304ae2f222cec04b1ebd145667d94cc8a1b2e6c61d8e3317a113d627a885d05ee0484a328ca71e66048417b9465194e437433884f50b8e519428b85150a1a0bdc6538401067215c40908cd9079a16741428aee8b8f519417b8ca709ea1a7ca348517067215c40909443099a171c257867f02b24f32a19c853185d4f362008cd9279a0f328c1cc290b56304227ac7490a2e0ce417b857123061e8482f9443002219fc0bf806b270613d4a0e5383a3fa029a8c1d4690e92145c19c82f70ae20484a328ca70d561a7c20088a3125a4e0ca19850d0a2a515c35f918315df12f46f68aeea867510c26685c727d212bc35f867f0b3a05640065183a8661672577d18302b22bbc03f54698f361d2428b833905ee15c43ce9443099a12bc33f817f02b201aca328401114620f441a93cd2581519628b93c0a6d32e6410e8bce8a2f4da442e936905ee1a6ca3286a524ee04843d084c30116145ca2b8861277151963cd9368a8b71ff46575457a7d250ce33890dca7ff306c3128c54a7f330346328c6d04ae2f7a9e6c28527994fc601c80350c054da617b922d8d4a130c91651d98d4a4e3a7cfc31507ee0b0a19cc22f0f1a0ce442e822e9633216c5dd4339845e0ce417b85711f3e1e6c83c81210e921e8c58c905ea0f34d1c871944e9633004c469866d0d3e1a8437587251f5e4ccc03594950d7e2c62818c2bb0f890ce61178861067140966338bab18de303c5f08bf927ea33947644f91974a31845ed821d26d133ae1fb83d0867308bc42e8338892b1dd43d187a11e7233ac24a94f310b63a968ec8bbc892b3ce424a8a271306270c6718a4329ee508ca7e885b21fa3042675cc3f184a30e46098b9b17fe38c42d582fb1d3e2912654cd0509b2409224acc6126ce258a19cc2f7092a1a7c6538ca900262c043528339045e1b1c2b887750e921e343d187a128f237446348ceb053e22d4544898321c60c7c1618cfb276e216ca794ceb85ee1254653866f02424372654c2f70cde04846544495867208bc17b866d0d8e15c43c687a1092a2c143df8f9f1f221332654d0dd0115125611787a10f461e3419c82f70cda1b1c2b881210eea1a6c35086eb0dde1c8c39284cd00d6525400680131ba21afc8848a891c4a522424a8b1910c652c442b94e1240d2c661838863093e08fc15d82ea892b1e8ca9643398f3608ba182cbe5172e30645e68ec917f508be17b90790d3e125437e822f11a64fc2117cca9092a1bf409082f720f2329c58c9527045e1a7c3558f9f0d8e15c43408011097a21ac3a487af060a523462c8c3118e2307c63c8e3119d64422182c305125a0092182c3051aa20b0c16f8339072a3a94069811f0931125611790791f3e40c424a53f199de53028c7c8dd27e140c646982f70d3e515a74cd47d28ee23e4738c8f51811125611782f720f21a7c7cf8ca916321b1c34084b7097a12544328ced98fe33b462c8c311882318c638910f183d33b64298c2f185a30446148c250ac630aa24ac2f720f21a7c7cf822f092a24b4598c0252921125665482f720f21a7c58081210ae22c640098f9f16620a7c3a48ca71aa233bc161849529252cc633791f8845f0bdc83c869f1ce208bc70394c0845f32a4738812105ee19bc83c8ca7163208bca938ced058a0a8434f8f9f0d8e1a043ba84bd0f16381c74c8ad7163e2d8c62c8c3118f2318c60f8c0b0796186c4148a8d1cea2cc4349918f0e313a663c590791c0e1e7c58c84bd1952048417b866f194e08bca938ced0d3e3e7c36387751d320f2c54488531b4a2e646088c2917fa18949244e999ce23e7c9cb4ced880233b2117ce7105ee41e434f8ca71f3e32a458c866f0ae2048411788d32982354418a849f1dfe40c2738c2f720f21a7c6538b190e021c0c47f93ff001a202c738422f98fe1b1c3ba84bd0f3e1e2c70390dd286629bca32822f1d314e6609683aea0f33e7c9e04cf78c4a3082654cb1900260bdc33686c70ae21a040908caf1996461ca6d87db1f5e549c0068703034e3e7c83c91a700ca0aec15b86c527f231fc3ba84bd114633dc496849906b24e6445a8a89151a369473a887f19521c5c63885ab183d4fe675688a2a0f30a3465393c09f3f130c58cc2f70cde) (ReplayFast.packedGroup 6 0x1afe8908c6b18c603e40458751223e0f1c35f87750f5e2a8441f9359194e0b0410288a3211224b49728a3a907f2e9c88f8aa117861a7c45088a91236100c2008321181642340358211107e16ec0f78bdd0ae614ec9c58451089e002a890c0f901161d4488f83c7239a08041058ca711424d64454840300d64cec8908cdf2606523299dd42b0a7e1cb486251cd81f2022c3a8911f078e1ebc8e68205194e4d64845948ca5cb2a8410882c1211232dc2578441087e00321e3c3c7246303e463c808b0ea2447c9ea43c781f2022c3a8911f250a381ca60879d0f3e1dd41e38c6318d62e9c60f8c0b17861fb4846883f17ba21bc9ad8c410893112445a483f843a48c475543c78f3e022c07c8751223e2a84942933b040a07bc65388a1115220f441a883f080601ac2b9853b27160f1c33c81b30e1217e42ed948c9b0b330c6c293791a4e4b929c5c3d505d60564005533b8f3e03e404591cd8ea2447c10882c11152461e352948ca23f486c1078ca6895f0844160824681f3022c07c84af2676447c8e69187292a150c339938b29274e3ca1ad1fd079d4e2e6bc81b320314cee7608295286a150c2a487c1040a01ac40f81531af214628e6d465271628ea88fc4af01f2022c9c78751041a083c10387af1dd251948e69187292a150c33691fd00d63c5c79a933b28422bf4845911ea39b2144a32938b2936298c2a18549052a07d410287c11d1e01ac40f8d7923994e2e0ad941519be19fc7a88d790a861524035938b001151962a584b50f7e1664a4a54359d820a540fa85490f820b9c40f44af895e03e4a2944afa71e03e4a2284af0d8e44245448da527ca03e40458751041a1ebc10794450eea3cb484592770bc241b40668c8909e912be9c7808b0ea203e49f2820d0f5e081c1078c69288a1dd4a32841f116e2a246d284af286a13d479680cd28d349dc2f044af82b612bc66f54358c0a50d433c867502a601ac29f85670072008428f54358c0a12bc3389277245a50d2a32c207041e5054796885124ee178453186790cea14fc40b543598fe4fc427484b4a85719e433a81530a7e01aaa0ac15b19be43741e7867f24ee48b40c5856b0d894f7e93b91c78bc2471c2ed4cb7996e020a9e6c3f51e1e547a07cc0f9223646643cf808b279a4f7c80c8159036606c437f8519047a4e3c1e794150ea10bde55082f704214f7e9e680f922361e7c045938f0ea2081c11e93df036606c437f8f35282b0ca41ab8870a63f0e5c98f538b835e4e2a80cc00920314f3607c808b271e1d4410793cca7bf446c8cc933ca79b3a3c9cfd27727814e2e0c480aca6e7002c006800925c21854516511b9002446a78bcd791e2d48b634e93dea33315243ff87be81f34e5407c86c70f3a022c3ba9199271e48b46318c1f18d631043f68d0519c62a2c45a88bd11a64eb487f9451083e1a6c37586ef07e632ec2ed815b0e56549480c5281887e5492916c6c722b246fe428939ea3731a6c2ed519981f21b1c3ce879f01161dd437493ad271e4f0498a8ad12332318c5d38c6b128a08748515199a62a1b1c27a8a6f198622d48cc87ed22b146664288c6c89eb21fc4288ba907022e2a07cd39501f24f043ce808b09ea33b69c78ced2323176c2f080cd0cb138262248a8089eb4f04045938f1ebe33b470486790cea178427a8cd89ebf003c0ad8cdf018e12bc3518e0f841e33f2704cced0cf219d42f08751041e081c40b853f13e533b6967927689eb03e49d6879d2782022c9c7931515a21dd4437879f1eb221fc27a8c1b17462f645c2821d195a26c227aca6f19864e3c07c93ad1a4e107c27a800f02b6337c86e84ae89eb4f04045931501f21e7c3a8820f24ee19e433a85e102a63bec27a832d065e46622bdd0dd24ed0c064b089bd06010cae160927681f34f04045869b1aa6337c33a85db0bc2056429486050c8618b407c903919b24e54057879d0f3e1dd419588d311aa31946368ba91842310c5c587ed09b20e0401e8d0514aa36d4680857a99b31d441078207102e14fc51d432b8e1a1e743cf88230eea21c44288c65175230845c5832b07022882195ca791b6a29bc6618a7719c6270c057832b16b62c5c60d8c3d174650ac5c28d5909b200f43ab85090aba464450a83810222067c4b087f90ebd0cae5378cc314ee338c5388a590fda378469387bb0426107c13a835706560f32598c5450105224e2a2800c8d5701a4707465baa3618749b94635973e31547558bd48a2f3c54a3345159dae4c8227ac20f040e01ac29d853f0ace02049c544af8cfe15ac8fe8495879e0f4c170829886732354a2c431f8582107217bc2c107a10a7e6318de718d5022e06a885f01aa21940454267801a056433f408b85ee099c352869f01aa0a7c0458339096219fc00885710e921e2ca488025237e24b214fc2f704ce329c20086a50d3e1aac06a85710e921e2c3c788a3099a24b400886352921099e17b922d2781048640588d081ab035442e82f702421a7c28b84f5011612f419c80d50d5612c433f88610ae21e6c87187a300220574042831f0026021c65387490d0212dc83c9495053e0b0c67d93b7285a31a424a885b18521b44612412181aa217417b85710672145c3a484f5011612c425e80d50f3621843d18013002204843ba867f02fe057403586c5010e02140d09495053e099c49092691126))) (q (q (ReplayFast.packedGroup 6 0x4fe1118bf516c62c7c56b8bc3107e302c677891b18b216ac41982af03f626f44df89611262334409f83e1287120fea0f8e350332028c65a45c781aa20fc75385c6964b22a4451869f1259171e41f83cb01f20ce406a87750f5e31a483388a111520f5c204892d1db6171c8458b2515122a3c4e6894b24964d941a0885326d247aa925cbdb17224c445e55067a59e329a41fc339079603e441f87a518d203543ba91871142419c48d948d10aa176c5d78bc1177a2eb49db8605086618cc542907f86da2dc2833cc810b8e2a246d2887f291a331e30285da8b8f3b942e3483f8f5e3da4a46885520c62ebc5e08bbd175a181483f43cb8672035407c883f07961d4452dc20f040e329c8d388a90a8633ea1e5c83f0672233407c8e070f3a1e7c06a877528d2214c8f58cc724960f2c3f68c2d0d4a21bc8c843cb8eea1e7c3ce8e0727fe0cec4668823112e0354833887f10de1d441078ca7114222a441e8cfb0aa6431429483cb17460df460343cb87962a245438e2514b21d843dd82a904f609f43ec8a5b134208941be940718050f2e1e58e890c021b445ff53ff97262f8ca2a9248998f331c76d51eb985635f63528d7d1151331e8f587ed17462f6460393ff26ca3b24663887ea3d73b9454489cd1c4a36941828d050ec214349b486a523d551a619c80f91c0e1e743cf877518c62fd45d38c0b18d6535c2138d271512273476490a2a49721bc9da506794de330c74483cb18061b444378bfe9db7481c71385c6907f0ce446680f91c0e1e743cf80d50eea20fc4fb8c6317ea302c5e18c6b18b2535c213885b0fda22dc6188a8f0d4a176c319894b166a2e224fbcf6b291a215435285db175e2ec475a86052a323a2241fc751107e228445182c1194d233634f8d2286734e5406a83391d4e4e3a19cd06701f227dc5fa8c77067231c4a228ba710b22f0c4668a8f1296492c1ac838318160f7c76d524b919a2a3c4a5906713ee0ce4a228c7701f22fd442c8bc3174e51a463880d528ca1d441078207234e28ec2a1806b0186054419980ad07ae101c0768c0b17120bec213837b08e92336833946913ee0ce4a228c7701f22fd442c8bc310de318c63887e301aa22dc74488b5083e302c3639279070651943a888cd041e081c1ab922d249628eaa34c9f706724f92a2bc5ef01b62db2833c9f701aa419c7539451a7b231da833c9f717ba318c19c8c710fc61dd407c8bf5288a32e45448e251c662e9a4fbc0d5271e3a9c4288c65067231cc3f18f2d13ee4e3ca2280d50eea1ebc8458c5b23de42445378cc320ce22d28f7c647194142465c5862909e9419e437937a9dd303b401a49f7a71e0ce4a2280f901aa1dd4796885118ca2fdc6398bdf0fc632e45448e251b4a1d8410e8ba90f4a5474610931517160db451048cd9dd227dc11a88cc9a7b1f8c69e4f778a2a49dc83d4cd997660d845e6433981aa4e3c19c8751041e03e410391a70a8601ac9e08aa3819e51a21a4c6050c1246e4618419f928228641a44197833e065a4fbc1f31dd115761bb838116e112a610d9066867303e49c78cd9275a43fc19c9394832f065c08943498a0e14242ae85b08673234c3ce879f01aa1dd41a48c6518ee2fdc6368c210fda0ce41c1886f188618546828a4f14aa26e44b68f2d29461a6c36388b10cf2178409b92b3077a06ac0d0909086732ea4632833917be4d7c52b836b043a3dda1a4c70d0f3a1e7c41180d50eea197446a8c6318d6307c5fa87ed069221bc6208d0519c62a2c4538aa313ee22f49e086e5284212a2551cc1f114e318c63587ed1882341452a896d09a9229e62090bd0c122e24a108c308953307c6318c6b0fda31046828a551a02293c52c84d9174e2d8c58f8b89114e00f4284855d0b62285420b8961095247ba4fbc8d5183e318c63587ed1882341452a896d17ea2d8c58f88b1206651444fb85cd0d362c742ed8605114e41c43e7801e86932fd45d38c6b18c62f74755821d0866295c4e9834106920d641b480d71712076c55193c099b333649ca51bf8c2a037c6db5093837e334a66cd38f01f21e743cf877519b2319463b8c6d1842424c3f6886f1886341430a8ce3237e29dc796937b09ea508634d8b1c99b34e3c07c879d0f3e03543ba942110a2318c6358c1f0fda21bc6208d0519c62a2c45a86c726b64f0434d8d530bc219d40638cd8a8ab29dc6718be517de2fc43f68d0510de2fa2a10c85128a94e7e45c88b529d21f8ca6f538b8cde17e42ed538198d222da9a0d38118f1145693b8678878f0f1c07c808b0ea24e3c103851508aa115c9a0942119bd4d0659893408a2b022c3a8938f040e083c1e3879d01f24e2c8fe83f30a2a20f42b9939f118219e29cfd1fd0a76081c0ad815907924e7a28ac0f928ae0f5428a85670cf9515e0ad815907922cc49cfc8690f3e08fc9a0880b01020bac29f884121894e2e24a83cd02b6054c14c8b3100d6020429f84b510ce13da598cb3119794cee4e691daa5cb002c14c52319842136462151cd9012212a1e3c08b0ea24e3c107939e81f3022c07c83c70ea2447c35f883f28ca448465388a9080601ac2a1870b293544861608f5128ae22a241fc79f106a3f8a35fc69511410f1e91883c718d203e404587750ea2448463186bf0f4a08041058c1f194e22849ac88a9080601ac99d8a3b19be4c0c36386e92909) (ReplayFast.packedGroup 6 0x55ee07c894718c62fd43ce8c1f0f3e2e9c48695739816219c62084d910d2502c5ee494781f2251c34a957b278203e434a879d0f3e0354ab983c6aaf7251cabd93c0aafb115ca0a807eaaf703e434a80f9078e55e63fe95778f820a34925494781f2251cabac8ff1baa3bbe6f48deb194e103ca46494781f2251c3ce879f0eea1bb437e8c871ddd342e6718d0aaae71bb437e87fd0f822ad48c88ab8928f035407c89471bd237acab6cca72ad70b043a849478f3a035407c894710ce55b446888372ad64f02ab8c6790e8608e60d08179047155ae3a8956b2adf1a6c6a985e10e860684959556da782035407c87511216219c3ce956ba71e55a610792772321559e2b5867eaacb4da41a08bce928f03e4433841f0f3a1e7c4288c651752308462184d910d22f7c10e836b128e40faab0c7fd2ac1558e33c85e103564acaab0cd792abf1f04aaec88d0ea11a5647f86951bd14706091812909413aee6b7880b08aa3aec2bd91c0a5830fec960555b9d922f72aaccb5728aa2d0a2bdc66f0af555564349554aaaf2fbc5f48a9117c9555604380891012117446855539126153aaa8c1d90e85553e73f8080aa9b19e495985e0aa935524aa5cca71bd128a62a58a28aa931ff43e082bb1bd52a8e0328aa2aa8f33141a3554581925002aa1c44d0e062342077c457279e00340048a7c806b03bc01a55419512273463e49ed93da349aa9fc5dd0bb640e499146238c52188c614553d9b8a17142c787beaa772eec3148b7085bf2ebc1bc8b7483e70b7c0f98242aa73191c2ed426985820afc1345537980a0dcc5de5511925a2282300d5110c0154d62e2851eaa674454450552f98b618a45c5552da4ee176aa93c3610685549614a81f49f5b31cc6068fad17ed54760c081830665546e34e85bb0e7953de48c88aaa9af191c90a52c18512080c9604fe783663f9aa66c2e1079d52c64e98346a9530a141e654a58a52521613a87baa19f0034867546987ee10fc24f54578e1629f2a2ac095011e2d2c26c8508a80f0fdc6f053ff87362e229f9c1d125654f861fd94bea5cf004c97353df8742076c2514ec18a863b029eec18900d539bea0a8e6f00114dd62a591992236099a75fcebf00d54d9680c935b82b2437428a4ebb9cfe3aec51d53438fee13843af530188a2113c80c524ba4ee3a3a917c28b27b947ae8fe8de0a3730244049847aa037002480d51ab8b7a15ca8a9cde11e664d0a76dccfb115137861e783cd02a62682592cf33092d2686146806a8a6700c40178762892f329c74744178a8615ca1e5c63f23710d260d0833982f2077214fc5e10c8e40e212cd30116f618ac60842258a864eca09cc0c70bc103e607c8c7906724f5406a813911521d4419785e1272d04e606a906681f30ce407c88d319de530446692ed294903e619c80d5079603e409c875104b2318c6388bf50fc608943d282010416307c8d38ca70a8622a445093b300d624b4605817d1d1219e454486c70dd2260c6208349152108965d38225082e2f0c550885b0f8a30c42a186a5276508965fa8c7118162c947448427044a2a3c9178bc284b3035419c81390ea203e412c820d0402082c8d38ca71152150c0358187194e1784a46425981aa0ce409c8751079603e43d78259053e105e2048a50853f2a843e28543230e4eca12ccb250582329c450892d21165234112c2c1040e33ec09fc543234d04e607c83cb06721dd432e8c69027e0cec12c8c6318e22fd4635813908d233bc48d8c59092e09143d28c1f0b563b6c5448a871516389452c8e97053e37843e58833055e134c26b82c703f626f44d08417044a14cc13e87ba9db733bc48d910910de49e224bc259067204fc09c8edb178633bc48d8c6b18c62d8c56b83cb18d203543ba87af174e216c61886a520c641b42f086050c8e4d6c6209039171244244a289630cf2440c544821704361c244c1818f28ad04e612c8c6b01f22fd41e58c7118c604fc19d8c690eea302c2138e8915122a1c5458a8f1c4a26e474b894b053e378409c8bc3092e1e944378a9e892f302c638833901aa1dd43d78ba705f620cc2cf8b2507ae33ec23a84790d5215cc1ac837b036e228429f8751171224b4103832f0c9a04bc0768a3a82732d8c58f8ad7283e0f647c983bb174e0b340f582790f4a089460f8a0d0f96135c09c4259827e0ce406a82591db63a9c24b4edb87061024754c33114a3083c2e3cca71151125e12c8497151e252c1e587af01f20ce459283d719f61aa4450892d2116214c5cc8c2f17ce4fcc5fe449781f20f2c3d7825918d20ce45928cfb0d522284496908b10a62f9c7448bfc84b3171c3d283cb0672125c677891b01f204fc3ba948d0d4a03542ed8855276e22a424182590d8e294410985fb2355096606a8ea91152103476d82590ea13b6e9f091aa9d53329c4fbc20b0ea1125e2e387a507960ce406a89f71512125a4fbce25291a21543528dd52712176c316892c937f38949ba4497879631a407c8855092e2eba2e3c3cb01f20ce406a87750f5e171c5448da5291a418c302864710fe157642a855d171d171e4fb91090d8e461c454840d0816523475493de827f0f2c63480f9067203543ba85c718c631c45fa915318d62f7421982450f4a32e460f8a89150e2a2c4e68e2513723a5c14f87611e0a1f2c26984d71d4e04fa1f0d06118b1)) (q (ReplayFast.packedGroup 6 0x19d4ad6c73d0b12159c068555f90ae30baa32c29d2b462184a324e6b9cd61d92a4cc857293a5262a32c29d10c61e8c3d0804b01aa22244439465259e1d4410391a70a92150caaf806b010a0204a8e80c302a224ccad5c0fb0159557e40f955eab5338946828c24ab4f0af415f8336ab4b150c34e867491df30a44778c2ea1b730bc5cc8bcf21b62ff2ad1c79b053944a652b836901c244a21f1c0cd0c920f8c90a54b19dc203841b494b114554fae48e87a70f52012c1d281db0c9e04cc3a28933035e4faaacdc6090c2e2dea4eac4d913a956563688f5aab2713643078962ab0b1a6c320808b0bb55276a4e8be6ab073ad45e3556d98361fb46115543985a1fb461a5099939a389484c513397ee30845d48c0d2b0a2f7a84ccd05060927de5fe8c11179e56145cc429d81f20a7446989f722664264aa4954318e2316447d94811815550eaa4956f290239c2899c9f7053a550c8999240aac7112c22695730016002400688e90029550e4fb829d11a603e43fe88d123323a649e080d52ac53a6646988d106aa561caa19573001600240068a4911d640624fbc29d11a603e44fb8e9901f20a7446989f701aa228cab68de8aadf23dc47c8c569ce339c46014e99a87e33bc4518ced19f63a62676c6a9114127de4fb879d278203e414e89f711a6219c06a8ced298e20dcab754c7aac623424fbc29d248227dc9e054b3ab2a550a8c3c35d178527de14e88d301f20354ab195932b2a234214ec3c7053a31c44fb8c6b230e0d42930c0e106d20d127e6c61b0b56318c3ee8b63163e2b5c6208d0509b2295471289631a0239d453386d30d9e142441987cb055e41dc1798fcd0e3d461e14e80f9078e27dca1f8c5918e249843d28c1f0b560914a408c0b18c631ac3ee8bf516c62b5c3ba91872b0631049da8d0509b2293c52a8e251372340473a8a670a121f2c15790770e3e1a0433c88a9026e0f5ca1c5261853a2e9c1e380f92902302c4fb8bf518d631c43ba88691903318c5ee955b19ca4fd24fbc0d5053a2fd41e38c7118c603e464094810ea2302c52d8bc307b227dc5d38f79247127de3a889f70402329c8d385432b19320614e80d501f252cc9108cbf0cf219d42a18c81102a40640ab814d24c1320607c94b30cea150c33c8cbf24420a7464054b3853a035463b93c124ee1d449ecc20f27b1498651d82eb00d5461e6058f6f884248e2640d4ab1c2a4062190c44b089a4062175c2050ea10a767b780f9053a461c45f88a0853f16542a7429d9ede03e41e394b3290203548c388a10cf219d464087af2b360a7c46188a902fa103c67d87510642498429d8207047e0a7417594c6ab4335ec454559f98c2301e6048bdb1d922e925d1cc5f180e2f647648ba2853f19e406a829f2919567645487510582104aacdc86901f1320607c91871ede0f1ca59943f2b063224a4080d50eea1e944348ea71902542c43f5181841a46028c3cf6f01aa329c96791871edd5666352954cab2f0dfc5b854b39ede52cc06a875114b62a843e28543230e56364548679058205f403554b381aa52cc3a8820d291950fe34f8d6a853f0a7c2ed4f6f878e3dbcac687af21164f02766cecd287d56560438085103556363d2958d1ede0f1c07c885118ca3084434886717be52246218a5509b225b49c78f2d1dc250845c555938d365532ab1c69b2ac556367b783c7226744cc9e054fba45a19e29a5d22d1fe619d2899c0d5211652cc3d74f6fa7824d2c1e391330f5e1f6c06a80f90eea219c4288c6518b62ea46218611271e47bc43484f51ede2f7a899d3c126960f1cac694fb10360b7417380850f4a03543ba954d24ee082cac18c8710a231cc6328c5b1842310ca4485ab09b229546718d0114ee142443f803b226553ee9e0934b01f2165443380870f4a0354aa6867f24ee4acc10594fb0bbd5636ac687a5269603e43ed877510ce21446218c6518b62ea4308886917be0dac7b7887eab230ae4665558d81aa0f1c3d793c1296727dc93b85150bc219d42a18816a69703541e380f90eea21a44288bdf18e6319462d94b318da56343d2934b17524fd4671938f14ee47bc848558da7820f1c4288c5b184218943d794b318ca03e44348bdf01aa1dd4ac18c432912136452a8ce3271e25b453b91911dc221fc3518b8b06ce03349338c0ca96703541e394b30f5e4f04ac795912a9952ce42883c701aa1e947a485c92b0613dc9a4958f0cf25634aa64e15a96638540405591ab1e326433c851b0a225632ac7d2770ea20ae43e0558d955a105ca55558b90263d22ac4c7c105761062abdc1a5035e04caab9c44b089a34d28fdc3110931251e2a194aa878f03e44a395730d2a47ec6b7911b078d47ee07c95730d2a251cabd83c70d2a1ff48fd557b81f255ecab951fba3f64dd43e09019052a55f2abdc69523320f1aab9c79d128e307c63180f92ae61bf462084d90dda4ed4363879f174e21a45ee957b207d56063b1957b94aa25b45485573928e2fd43ce8c1f0f3e2e9c63180f92af65204ab9557baaf64f02aadd55b18c555ee07c957b2aff23fc6ea557b928e318c07c80d517ea1e7460f879f174e31dcac0886917ba55ec4338c4109b2502c60595872032550c41b956f2afd561e405844b11a1561626c940aab07219c07c5581928e31dc07c80d50f3a021c433954d0d3655fe3a8956927b1) (q (ReplayFast.packedGroup 6 0x53ba1a9c3532441467e307919e95df0ecc5775587921a561aab7c6a50bb539c6ab78e7099170c8c645533187062aca978c873266117de2cb85f6a023022480852058bb24812467c8cf25e1471625891c4a9cb33444aa8cb129ca24c2b03c091012611f2b00c6d3037a1c62a72c7e7043f087c3b053798fca32c28e5c7f11fa7088c3b046c58da23c02300c6c522ca180414e95df0c021b1414e947f26f22174362860121c65804a27829d0e9a3f4c8e58aa10f821f6c431926ca6f30a74362860126f251fe52d874ca6f32174a164fd38e961d34263820b194e5632300c86110c6180271ac4271d123f4ca0f460190ba51fc3629607122624544699601053a38d4a728c690c022fbc5658b1316ae30ac6298c0518763184a6a937918be2f5c772860715122a1c5468983137239d47fe85ed0d1e1a4c07280e30cf204dc1de83c307b609ec13e960b92b22d2426d89388c030a743628e3528fe582414e86c510ba5804b038915122638d4a72947f2c160834ad18600ac1719d4a218752ac133bb476d51d5939a47545fe55d39a362e62a72cc751a36409663390250ef62eaa71ad4e52c0e234c362891510ba5804a168aef28fe31a4ae98ee49c5b27345fe8bb5179e38b484c8e351b3e304406b8dc2aba72a1c4dc8679026e37cc1de537d841a4df22e7cbbb16e22eb40708ffc816f07146ee836513a227346da896d1cea279c8d48e0308ee11ec2e780b70da60f6c17995d2a9e353c45eb547fa8fe1b14653829d2acb083c3a6547f90c61b146539607122a234cb00885d053a3cfca1691cb18d249b6a728aef1dca2a2454789cd129649b4716885b28fd38b65fe8bb51c5a5592b03c6c511421b1414e86a9076d581615f9603909e3d142e156018d8a244414e8986abff1b44889498799da0eda0a3c987028d3c2e7858c248d8b218436255a3ab461e043bc8ba4ab4730743bd8b96a9f72524106827304de0c2c121542997be3b245d451f197aa3b245cf4bf197e22fe45f78d1b17922e4c216878123e2349a362c29d285250741cc86c512423e3c44a864b29f64afc34e95a2a9f70cc4199820f2b8e53eaaf0cc2b184a30d45bd8bcf293a30445cc936909b252c2362c29d283a217436293472bfe319463d937b2b6622d45448e252bf631cc68d95e1175157fe14e941d0d8a215cad4c85d268e30ac6148c25186a30bc36887e3116a2a2471295a92bfb218ca0d55c9841a533aad4cd1b2bc22e6284cc7e30ef256a2362c29d285250741cc885d2b92426436295f78ae21d2aad1d5e30ce950a614e95a328522fdc6328c0d283a217463d95f72b664ccc7448a89139a57e4afdc86317bd57e67648d1b175157de6068c4318ca2474af588632be230845ef8b8b1a3611b45d455f58c9e57baa14c863285157ce7128d1b172657863bd8e32a8530a74ad1941d10ba50a499988572bc230aaa14c29d123a57ac43195f11a3650a44fbc8631a36215c61589f7184957c6327839f11290ce63a183390ced41163a5874d28864112af7c3a7112957b6af1867eabd7247432585c10e7a42e491655a3ab462fdc6328c3318b6310c6068607283a21749f68c7b26f6231482989d5151230844e6886317be444c76495eb17162ea449584e4abd73b244fc8ba8abd30874aecc9cf1ae20932ad1d5d92b45579e9f68f39185230945fe8c351822109c4ea55e58e961d34a21820f040e469aaf1d4430e95578668d90daabbf1d343a594432bbb536caedc88d0f89576614e885d283a215c9f68be7185230945fe8c35084e014c54489cd10c6475668d91d4abaf30a46128bfd186a2ed45bd8427166a3e6402955d590ae2f9aae9cf610e3d078e0d281e296ab53845e78bfd16f60d946148c2517fa2f3c5bd8b552ba3369c6ee4f8f9242193c7c74ddd86ca377228ec4cf0b3e1472736c91d0b821d1439e818503ba021c736884eab9f087487a55cd858201aaae5c5891089572648f829d0732218444a86790cea572cae292bf0a86159cae455cb8caa571c19992bf0a8616f4ae4c53b108a213c16e8820ab8f02a40bd80d2ab8b0ccc09192b3035612729f1c56f109d426620381890665411e9bd94a2853b0a7482393e3053a217484c55c190b630aa8fbcc5311f6301288ac8fd222a375a84cc29d208e4594823829d10c237ee871879b289e1e8c3d087752132472c6fd942d0fc657045f48b9317ca2fb45f184d90b560bec8fb8a651065570679c927d2b82570e5db885b1849570674284d90da23b7c2138c02a4fb57046085099910254ca300cc69289e49f484c8a891c723b9430055c190b62ecaadfcf99166956f661a8c2911ce2ff2addc4171db556e61b18e2aab6f2444a9955b598ca568e42b8c2aa08f0a7442e9046a8cb37fc0049360a08f0a74430829d0f420354a3295a32b6a557c4319046ab6b5194a0e52699242193c0ed83a524d2021c499483f884220faad9cc730fc631eaa65c0872995426671290990a1954b65f98c3f174a30749b38bdb28163022a32c0d528ca0a7444392cf2a5954d601c80832a6956c663487dd18dd557e34d86410bb5519614e885d28c952661038750a1b7436c5f353fb80164feaa32c29d10c25192766c7c91d9a2fc2878d0f10ebd5196a32829d0f420354ad194992b5e4dc2a4cc29d0f42568c43193132abe235ca4c55af8f42220444392cf245a) (ReplayFast.packedGroup 6 0x244ca9949f790c627dc30086c719021bb49998fed1512273470b8ea917fe2f447648c0717353aa69998fed1512260c4e6960d10ae506c6068c210f4257e270bcc33180e436a4fbc6010dd61e6c4318cb513ee346c8ea4cb5923a192c2e0889500be484a640c6010dda4c4a603c7a31a3502de8b2941c80f701ec6038c791882318c6188bf518fe57bc5e180b71902400c93c80f918b24f04703840928fe31c463591091d0a2a2460f89cd130638947fe8cb507063aa265acc630bda137c5b18ad717ba10cc70193f519d20d045c48ba706b20114a7d4c8198f231649d688e31c0e31c2603c0b700f652049e040b780f657bc5fa80b71786302c63c80f918c630c4a6084271c2e215c63b9533125a29463a6924714a12e8e2138c3118c62d8c56b8bdd2ab6444c99f8ba717120d640228a95841a25245d1426b94b651fc06a8750816f01ec6058c7f2bde2f0c618826b18ee2abc4348c5918e223ec6208bf518c62c7c5b18bdd016e1dd414e80d50d8e35bc1628a95174e1e9460f8d3b20ce3f34add8c6a816f2fd45ee842111f6310458f8ad728fe31ac6408ba7180e02dc5c44c8198c61dec6404c0791f6318c122820d073625245d18045183e1de47e64ba384e609bc16c8242964307141b28ddd139246a2557c8ff1a62552a135d39d00f709ac03d8c2b21c62aba03dd61d21c62e8c43190e310ba2c849a386010d8e301c6218c3318b62b6c5b38c7b18e656cc5ef935f0c0e22d44ea9003151230844c18e2500f6380c2f680e501c62e2c26f8cb52c461d843bd8ba8980f301c6fdc8571849301e42e8b2110ae438c9a38c29186a30bc5e795a910561e84544909918212e8eb128be69643180442e8b210e1216342cd8b558f36247c4224b21923e0e6430081b3034e127495f879b0e96131ca21857120811dae80f8ee684d7180436395ef0ed62c4c6298c2b15962d5c61d8bef180a2ef43038b2118c247dc5aa8c6710ae109c8298c6515122a3454789cd130639d44a58ffd0bda1a3c349886317ae0394071826b17420d8c941911706820f6c10c960a96ab30ac5de8857222a3192590cbbd185656dc557c85718c91daeaf7876b175e218c5f48be717da181c5f18b3b155e18043638bc916422fcc47d885d17f21f8c21688bb1512260c7128ffd1c06555c2f68b7509c2137cb118ce917261dec3b04b2197ce56dcb12476b90c61daa57eca8913063ff23b5d5ef16aa2c8442e944f0c021b1cade876b176e31145ff8bd1273e2a244e68ec904d62e6a3b5cb5510ba2c8430086c723861dac62e8c0317aa315c5cf91052b711dae8e195ef0c022d54590885d24da56f4577944f0d8e181c6fd947f180e40949cf89d520062a245468a8f139a260c7128e7512960c145d18ffd0bda3dec06b824909be579c3b5839f0ca2252488080bf1dfa2bf2880c333025e104488055e7972a4fd45e5476b95e64cfc3b54c0798ea301c714939ea38757bc3008b551642217493695bd04d70e743008b011bf608344a4824304d6470c198526d95de513c3638bc717762ec48008bc1175a27543038e8117662dc4b11926cab7b2c8442e86010d8e24aca0e95bd2bce58c61cf8eeb8ca2371e3d088949a5b380c70c8ddc952b1dec17d8ec906c6273c4e889cd1ae2338c4b689e71a5a2a546e38eea9643180442e961b10c64fb436395bd2bce588c42b8c7b181a2f7c5d48b211c523b22af3caef27da215c6218c5b18f6275461055bda6a6215c6218c7b181a2f7c7408b8aa3ab44cc6214b558c021b1caf78bfd176a2174ade8c3520a62a245aa8dfb10c647525aac60110c630cc5fe8c350d8e56f48298a89139a2d545e78ec91732588caf355ef9c5a4f1250ec3a30f5a2252130c64b123a1e9c44a85c1143a213c3a6800b057a098410853518f5257ba716ce2d22ca4d421d4c89510c60ea2872c64b21c958be62288d7187d58b632585c1205e58ae0239212ac5325dc44a4a1d923a1e9c2e08a1cac2b0c34b0a56279c323bd2b10c74d2b8322343e04e2dab825884716562590ae2fdab10c3232c3b438ca0e5611874a19448a853c380120034b104e2da7865874b08885b1c59588e32880450f5a3d8c38481b1034e0c0aaebc009001a002c5164e2d8d8e0c8c5fe8c2f28f6217461a84271fda575c5448a8f1296218c7165621801629f2b0fc7dd1859587642d88591866586e488879b130d58663d18894ac2f3d8438e56158f52211ab09c91b19dd4aae3ed92aaac2318049e253bb8f1a4eea9e4c8ad2791058e0078162ac1f244c69754978d4a525a83bc09120ed4b3647a92cc9b6f18ac6db49b18f1226c2986c1b32619435e3ce90d6a48f1e74923468f91c61a3a82ac8e520a94fd63bd93f4a62f0e6c98b55b1904656c2695cdd51a55571648b95639a623b4c450533f86860394071933e952b38ec54a53bb8f424eea71cc8ad1c7139be0ad8e6eaa6b0e5cae249d58c1e275293fc0212a692d7646c8b5c82c749fc0b1510f8c36443a801c4e120054fae9f58f8e8603024c18051bf8f1246faa94c43f2a51525ea4b956ea0ef006483b4db78f1236da4d8c62b13614c36042930c8d1f181c347555591fe5552279d56309e554c621f95309f3f01a47cf4f0780d23c1aa35c5d928d50bc646c82f09c7b1a0c71e4c9b8766326ab06c6091521553e40a954eab631d54ad854ef82a6))))) (q (q (q (ReplayFast.packedGroup 6 0x83c19b55e792261afaaf2c30f108d4dfe02284cf28f133e66bc8498949328cc51689f1145e298c4f98a6b149223643c0937e959f2b3c58b8b5b19a5118e2318cf8a3e32fb48f88c02a8532fdca148c0cab87029c0a994cda99a0f4a58acc65178a30345d48b1517bd56e62b7959f909e211416e83188c6b314c5cf87810c6954961098ff4a8f31494291856d0b8951beacf8bf2a8af2ff45bd8365179d2a563d1839d15294f765fe88bb17694e1601b831c898321842605371ab4631845d087871831491e2168ff49c8319fc7208678a2eb10b4825d3851bcd3cd61ad8363171d28964548573252d22ee1ad83428b9f22eca6f88bb1e0254222c8c53f252d0f461e893e8898303ac2c890e31bf6310a075c59110e601ec87185cf1eaa0fcc1cc8207041e28943cd8863123e2174a9880eb092a43240ad8d4d0e9621142608083104103ae1078207233242ec79a904b10ae29f407593c2a097298c0758d34944b21742c885cf073221cc03d83f306663d5410790e322ea412c2c890e310e601ec2e78d291eaa081c107839907e60ccc8ba849502b6215c9a38c651866316c56d8c7b26f62d9c6398c6d1752298c3039003144a1dec25295fb19d225128bac3f3223e37840358817088210fc0c4917522fb34d442b93c2a2eb152433e4a25944a3c02844c85b2785173eb0e85918b2230942e7887300f6445442b8c429e6b1304a3791ea917731a445d43c5852a446c3e087ff001605641e98ec123f903ae0ad808701d645d419790891e6a0f128bac15b015a350c73740eb817e03ac056512b873a1eb418e43c582b63a3ca0a867f078a150c9ee83329d7f2214198459190ba16426e3c2072a491646439807b0b9e44546e385910f362524ab28ebf219347f4035815309293afe3a58ebf2191442e8fe91ff0666083cae38494a19315a4260857128ad423e3f6878114153afe3a58569098215c4385910a94eb16f429045919b8e56e4439807b0b9e44544319453209629d4603859118062f542168af3225516463688e391512260c53a86d126a6506c2c88e0321922dda53ac92b073e3bac53a93709b8f56e4439807b0b9e44544318dc70f36466485d911b0e9a081c1078ebf23d647f4035946f08ca3cd403f80c31cdd3afe2638543098215c43858a6d149229ac5198a2d13e610b44ea4dc78b9e21cc03d8c07222a218cadc941b223e47ac20f91211b8e0d648958ebf17fa30bc61a8b9916f61b4484792a8a25731748828b8122fa4f2275fc6070b223afc6028c6717061b447334ebf9d7e215c6064ebfa19231d45c68bab01c208749548da7068d371e8fe91eb23fe0ccc10795c71d7e01ac1498189018611946e3867ca2430e7c823511f8a86536ca4a8e5528f22d8433f815b2935432630386d11cce215c5c55047a3fa47fc199820f019201aa2c8c607125616443488c0d2b664dec8648a89130645e482396311715445688f90998ea237e6045874c8b9f173cae143d18ce20f426f2c77922e9173e84c85cf1bf12c66340912a8b9f21cc03d85cf283a1f6cb0d92471bca31d458c8c689bcb491cb0d87db2b622c6688a87bf0f82510c146829519ad173e439807b0b9e2a2458c8c031bca3034540885d181d37966019247181e56e46f25115a48e1e843a6874b098e448494b85c69633426488a8b18a9f7437414c511590e601ec88a85cf151256e4a7d8bc7237656f64318bacab734fb4b0d944eab5310a4179847aaa972164639526d8b5649b28ddc6d1237549b65708832a19331ec9bd91ba8b9f260c84c954b104649b4a7d8bbb178e181c3688ffd1c7617b406b8bb3099e1e84864877b0b9e2e3a864c8231c4a43244319328a193260c5dd86d11c762ecc3d086070bda133c7fe80d70b9f432443185cea1930e9c0228651060643242928d97098e021c2e2554f89be1d7a021c0430225552e84c94fb1782586c42b8bc4a9f7216c84c526d90e601ec88ad24728394266439807b185653ec84c8a892a962ff461494fb24da445284cd4fb213221cc03d8c2b2a971f8c88ad115186942664e6887300f630aca7d8823176a2ff4614954b186a426460887a12a9e1dec5cc95a90c0a4d4c1d38863008a2f3c1ad8d3724d6084c06b831d060656d60428d96ab531b444c189cd11f62d1c55d85ed2006137c431939d179d49b6368926caafb2e641b78bcf26d234daaa7c87300f6552c5fe8c351c4a27346158bb5168e2aec4318bcf26861d7c26f939caa9753ec88ad24718661f2461691132b1603bc88a93c299db33b494b54fb985e586ca0e41c183821c62a71c1bd0e394e76216835b267d49b68eb8863179d491e47e86bea3ef00c4016802f21e9470e69a916788ae4452889d11302b6459a88ac1590a320214381957d04cf152c1335113902a0a4caa7854b0f8d03be22a80eea2030d6c4e6898322c6476c1a194e30bd9436e45a87db1cfd371e2a5829500fd2d563258dc693ef1804375839912421bb43cd89f7112a5794395872716aa0c3c25082e910992d564108b549f9b182460e4ea98c9e24ca5f8d61d016f180437680b717de2ebc5f38be317f232045fb8bf110c61b1c5f48be311b62fcc3f188b51512260cb068be50f4257cc5e44e1786c634da5f8c6010dda2fe46408bf711b61bac3cd89f710c62f94af28bf093ef1e9c65a40b7816e32044fb95b49903) (ReplayFast.packedGroup 6 0x2122736c9cd117537b60428dec9c5b30342168bde9bdb53ec1ea4dd1988a2f1c5f08ef5171928ce5198c2e9b9b37346124bf182b62fc466f4d5580ce3d3a689cc0317aa476c5dd4ced90b22eea675c28907a52fc6ab38dec962b217c4bb4b0d984a30a45fe8943179d2b666098c17183a206460d4a7f9dda01aa519c7df185928467fc8c5c87a31aa494b8ca7051a0f424fbc6d1135e46ea4bbc85d016d22963d683a71a251306ab68c1884c324743d495f4827f01141d39360816f2184031c4c110e6018c09f8e2d016e2fc449088a4827f1304031864b04c204fc8a896110f4e17041cc962d0dd6521c4bb413f898209844908063027e22961cc8b54827f1304130806310c6229421f8441083e24843258a1d21c62d541ac89f70dd63ebc977800b0012406c04e8d3523d2005410e88d7027d27de21f8441083e521c89f85b51466003400580092036027400a877b27ed27ce490864b143a3e3cb1548a58982098449080630c9628743d08f8f008e22944bb86eb0dde484c2dd872f07ee127c1e682d7056e4b924bbc64b12421e8450e951b07ee1d2c1e684bd2449229688f940684c31304031864b114a24743d3889504c232d4af886eb1cd909862608063114a1e9caf586eb0dde0982452c8a510c627cc4bb80630f4227da4bbc977098127ce45280630f4227cc4fbc74d0e96081c10784c7219127ce88f91ea92ef35e47a88465245a1bbc74748a58982579ca0e484d98ca31ec6398bdf162a2ea4ad989cf0ef63552398cbcb11ca2f6a300cbff179645e45bb446d843a04fe3f18ff480c713044398063027e38b405b89f717e104fe2608063027e11b41f98399066624741cc8601087a11047aa8ced041e571c916867d288642ea300c3f3197612740ed95c688db018c260928528390ce62dc86eb109a0c54245922d0e850b6616c8846863f2b6418c430da3f219e2123c977178d04fe2608063123a1e6c43183390dd61bbc186813f08da091c18f860102a6571c783806b0b7e28446ad4601879e0f548fe82d71ab5091e377879b123a0ea4393824722d20b6c426413f861a130419c86ef0dd61b1c43180630f362474af89045027e091c18fd1691c3d091e942860102a61d3418f82468c03437c35095e30cf904fe97095d72786182409f430d80c61304942886306721bbc375891d22fa0c348b49614861b018c2609285067224743cd95f500921bbc375917d061a356c4528153123a585417183d48673218c031879b098224743008339011216e423289f314fe1cc49168f4515b30adca9549f38b721e6c48e95f50e6248b41898f448e631d0c1a486788673130403186010672218c94289f314fe1cc42368ad90d3a1a849168ded27052b6648e8cdf15b2570c103820f1619317e66f828f050a2c36a15808095b347f41fe85bf235911b604d92e12bae02748f48a1308da406a398ca7f0f364a1448e917d075257b40a9874d0e960c7c5509443079a19d43988dfc94ff012c3cd9285123a193caf895ed02a602ac789874d025a1d2c18f8aa128860f3433a916908ca0b6c39a884c93e713043cd891d2bea01248be830d1ab6229435081530cf12296186879b00d658541058d1104d90ce648e90bb28864dd42e584cd0b7e1cf432783388c031e6c0ac95ec827f4bbc006800900164b84aeb809d2036423c5174063914a218c26088731c5a02dc5f883991242180437786eb0d8e438c676804900c62a549b895e1027e4f6c95a8ceb27224dbc46b8b0d15121f244c18c5e827f04fc4f98d7909360b7416b87c093e7119c40f8ad9093504fe95f8405027d229626089f30dd61bbc452892114fe1c9434e869f245a45f4183946894ff13044528921013227cc377886314fe33b46e895312839374637786eb0d8e3ebc004800b25c2575c04e91e9142600548138a2e99db3e3c1d281db0c9e24cc3d1804a99af0e940ed8ea894ff13044528921223e0fdc53f8f55073234a4a98820f25ae0ccc0358181094529fe26088a512420264a0e48a58982229434f89f30d3a19bc37786eb283a586c8fe94cd001122964f986c709822294999886319ae29fc6758c69273e50745448c07130638949b88f910a1a1f2462fcc2d18be583460d4ceb98ce308c63a87791ba1335e43184c113e61bbc88f8e55288619cc66b48a5922633b445249f399d613044f989212bce218c8ba869d245a49a4025910aa4d30e8c3d1831104163e3c0248272a2eb19d4a21874b110e56b2885d269283a0e64031910a99d713044f98921223e28cc91084cd19d61524068873d110e1d2a675d22119be526a519d11f245a0a347a893e90ce233aa4f9c8632c161304af38a3313e600440ad941519be19fc232869d0112153a4f9c4c12bce586c33a944313e6507410395af0e9927ce26095e710c6582c519961b01fa4ccc8ba89f2ac37130434e86a1245a50749c1c20f270545d633c86752812054c2a2874b0f46043cad78889110e012c0ee8f13026129fe9998c4318ca31ec6398c21181a31b48ba8bde9467586c5194a6da45a3a3a519d11f23d65072516c779209527ce5178a2d002a27cc53f8a6d146629ac8bac4d90ef245d266bccd72c3735e42324cd78a3247ac86e8cd6ac17130404381590cf219fc34e91f928860694087874aabf3310c6328c2117162ea42368bde84cf02140438266abe7)) (q (ReplayFast.packedGroup 6 0x291a464c6432149206e221829b0e95121e00280d508a6243c34d80238cea3a4c6a9886510ba52cc01192b3271e55342b494e7148e4afc2c48333090e1d0a2a7c7770efa3072011c90f0d3619d46a9844302b62344a7385951036176c2f08c5f05ba190c1e683f30045114e06a80050d3619d46a981371d2621742298c6b18ee310460587c918e2242c1a4812110d216e45fa8bdd148e0f7c21094c7077a202c4ec8239139a1d046ee86431711114e06a80050d3619d4749886511920a7422994210a9e0d242df85b9148e2a8cab2806a9b431df468248c990ca03540028e930242114ca10854f90a231946108c0d188652245c5877d19c629dc93941219aa6056434d867512160d242df85b90a9e224c22a81208693242c6a9869b27461d0c321834888a72174002841b9d264e3a002c867000a2174432845327ca232448683c708360c2693b86a30611106e42e800501aa219422993e5119235544869587078e19d420d94bb2b96291a6aac85d121a561c22188d110124d92464c86510ba001422993e5078e23246aa8da12aca49da766cbdd2ab637749ff8ba69b43035442e8675232246b452394bb0b1236826aac85d08a64e3a464c00510ba219422993e5078e232493b8b3daaca4e3a464c00510ba219422993e5078e0354464874a88a7001406a886510ba1a946ea88ff0cf246dc6058867183e318c638877918d61f7462c85ab0d4a2d8c58f93b51882136454187cd0f9643c452a8e251a0239d453385011bca45dc25b82f320ee46448a2871d167a40e436980ff249d0016433800484570c4c1048272800b21941159277000a035414e95651aa90c2618a9602800b217411586a324ee0354432830908860fd42298d551e0e0f342ec82b9000a1ebc3a9445388860f1c486831511a220247c1430984561a8c93b86a710ba0c242e985d91aaa47f4783917519fa0ccc22b8453015608240f0804b27313556115892f90ba476222ed5690ea50c2642e822b24ee1a94967938e8457219c432885d06120f1c11580d50cf219d4497845d121a21a4569c0ab083651ac52394e715a61774242831709161964025812a8837035433c885d232204a40d5954c82532434abf867911a2202411c954d0bc2176c0a690390252106a22ec86510ba0c241e3822b01aa19d422e94bb148e16246aa8da1aaca346c7544d5590ba0c245f8d57f271d24be432885d06120f1c06a845d11935024934952088bb2174184957f23a90c26433822b01aa19e433a885d061246dc22e88c928d615a42ee8659271e158e95f93a488bb110c66f815302b2224ca12800b0a76522a184c22b01aa19d442e8309125e158c46494e71b4221a422e48c990ca03542b18591853a1d2a2b1c30910ba08ac06a86750cf2337c0a9815911265094005853b00d6475404592688613035433a886506120a743a584b70ad23b6c42a947717662edc5df8bc10ac62ef220ec06b079322a4160874c8613035411586790cea0564183934f24160f3494b853b0e650c1e1e488a88457219c06a86750112291c042954d01aa19d40448a4710ba464418491b70896561c33c886517e2317c2f085db0e9640e43d7812902460c2c183942b284a3f1c115430990ce1644432885d078e55fc06a86750112291c042867923225534405808908aa054c62f83cd083a3554184459190ce21742c880d50cea022452391d48b2302242e480d50cea291c042867910ca21748a2954d0152164404087510e9608043d740d590ba1c0438186ed01aa55fc76686a30b8623241aa82e51ff13b3606a957f0dda1c0c380885d11923fe406a957f0dda2174464835511a63b34380880b061e159a8e0cdcb26793b3606a957f0dda1c0c380885d11923b347fccfcb1add3b3606a957f0dda2174464835511a61bf46e5808b1d993f2ea7a90ce9d9b110c42e830f0bc2176c8e086589b97202c48695e491930354432885d078e232446080d50dda1c047e5470b80160a3c9e783cc81ab217437e86ed276a219436380d50d021a949f2849990a231946218c2109b2126206ac85d0dfa1bb4432870b1b964ce491284b728d6035426593230bba196446088691d9a4e3c95f95349d9b4ed49c78d1b26e23fe47669502a44b217437e86ed1b96475220dc49d083612826e5c70b10ba1bf437693b510ca525ca408659244a12dc95a8c1f188231ac62c8c7118c613643bc85ab1b962a0a95ac85d0dfa1bb43859481292e196491284cb1db6217437e86ed276a1b1c43288551d4948968c885e101965672385c8652376489406a8fdd0986132c991870b02a601aca129269840a1d32912c85d23761bf437691d5a3224e3a8ddc8c11ba946de4818dd49ce339c4a3e4e4182ae39028d6c67501120214523954c9d2724046ea449998e6316c6218e9318410c1e1fa8307093116464548591144939f60e78e7c86130c242e18848a2fb070c23b517599fa0fec15c83d2926744fc49950e7a1ce51e289fc1e1030206142ee51298182177a88fc85917613806ae88e00a2173d5450950c99eaa2dd2847c39d27c1369e1a18da725fd41167aa901a8acf211c425808b0b8617842b394aca04f47546324ff9aa5a31827d7c0af02213e467aa8b8a804746dc0114f5589b240fc10e91289ea32fa45f38bc922f22dd2300c60117f93d3e40887c69e2715bc2e24ea98632) (ReplayFast.packedGroup 6 0x16462c8800527822304a99470b968e2aec63f8a7714de338c49e8ccd0bde33a4381c869179d1c0600293c48cdb523403d4591800a523c2a7c005291911768c18c2e8837153c60c878318c10d2e6298c29182e583461c429b97ea3b34605425b86260b0a090c647218d00160908e5f0009048620d8005099204820aec25b0a2904e6035834902b90486090829b02721a94432845d0696031c2c891132b1639ba1a5c45d053604e4432834b0b21121e42a901888bb24bc09cc29b024232fc91086750cf2150c22e8aa3027201ac243866d2a9a01fc10187508cdb21740ac83492891121e042911302b9117614d845d00090a6e090829b090e19b4ac78751102a576a37ecc8b19062f0a243c29b0242121c55185e1295a150c376d2cf00d5121e42e8487271d13cea6c8eb116e10a6e24387030e02048442e91131ade0a6c090448782421a948a28487295a150c76d83092b3a12660c388a8890f230435f4121800a217409088d31baa4ce4920869b0c7e19d439e85b5148e0f2a090c1210837422c0024121800a132420d812110ca164222ed5390931106e090885d08ba3d7c24384f306961bb49f2434b800a132493b86a3041e0fec20d867b069633f4385800d0baa49fa376c12108ba001426484f3090e3d7c33a867902b21bb403483fb0cf60d2caa946eda93250ac89d467b88aa52a22b3cc5f22e513ce352921a88bb048400284c9125e11721a5c089000a132465b874b040a0a243d2834a890f3a54002445d8cf2337c0a991c68837115c0ac90dc86a307141b291a8824321740908c7118d646ec1a84121800a13240909277259e24bc09043538e9614447c24121800a132437e86c719323224323812106a621a43a587750f4a13d4537893d078f21446218b8b1eae2f7a1a9c005099235f214fd523079d055e0dd8f6082531d3442480d585ae2232002c85d02520d4c43280d5053a001414f815724ee1a9463b93d90e99055e91086750cf2150c0a6815700d649a451d429f800a562c002885d0252219480c886709ee2ab414f886501aa0d4c14e800510ba04a480c88151e6e385433c435382520354002885d2496444cac583490473459c80c412981aa0014432885d0252234c6ea82390ffa23448cc95771d320a74ad283530d36354c79183c68473035409488d31baa001442e924128e61a6c6a98cbf0cea13cc2a188d101a220543a1940704710f1e70a96208253001406a81290d3648846a98865078e117414e841b0d36001406a86750a86488465f8d53090e205470a4487800a1a6c65f80d524423a4c42e8a0488bb001406a86750a863d348f5441ba696055c934807e878f217420d8128867b30846ca8c4282530354002886510ba04a43fe83c7067a117424391990e96559479b874d0f82516c28a8e151119121e043848724ee1a8c7f585c310920adc15f82bd1996391c03f4487a442121a22ec85d000a04a4aa4938e867b001406a95788253219c094886501aa21442b3829d000a21749da947f10d22f7c22e8c2118e6316c2d58c65188613642a7867b20e627f44e18cff14ee1d8c19e887e825321442b3885d02524e3a2b3c0d5000a492c889958b0692470a22ec4b708b9126683d8678890f19d44a386788253219406a829d000a1a946ea8679244219d40948543117e52aa1a4c6a519810a7ea64927682531a94acc84cb2b1a1d3206ac85d0e021c0c376829f061203547fc800501aa217414f830926721ff446986ed0e02444c1878ab50acd035614f886510ba03546b7812918e20f1c6e5412990ba035460f886518c61bf462084d9000a35bc40a86ed18b20a7c18493b50d8e1de42d5938f1522289c55a812881ab0a7c184885d10ca1c0c38080d5078e4702184c9031ab90a7e376885d053e234c6ea8354853f217437e86ed276a1b1c0028865053e55fc1e38309183e3aec6318c4118162fd49c78a911a3628ac4348ba713a6556a184c005053e219442e83c72afe1bf4184834910a2346c229cc65188621a489943498e061c0414d433990d247a2184c29f10ba2fc214fc85d0dfa1bb49da88650e0213dc363800501aa307c6b78c5918c631046389113102a13643bc85ab244e140425b829f28a2464493b866d1b790a7e35291452ade2aa4a5686590a86030406594c30101035642e86fd0dda4ed4363886523760354340849881ab219442e86fd0dda4ed48dd812122b203543be86c7232212dc42894a320b619ea14dd113267904a64e18f212321048642e91bb271d03564288c20804721545d9400590ce035400288d310ca0c2409080230d3619d46a9958705360a74094429bab0e1a6c46486751aa6110c0ac88d10536224c404829f001617840348299226a40e2011c0d506121a6c00288d30046048606a83090d3619d400288d31baa219442e9473069204842dc829d148e1d2a184c85d10ca035400288d31baa49041aa83391aaa0a74184848686730354002833908a6121e43280d5053a00144698dd510ba0d5443492412b0e19d4569867888a7217406a800511a637541aa833910ca0a7418492408673234c6ea885d06aa4904ac3844311a220249ad8fca800b219c0028453121e035434d86751aa6219442e8487078e561c40d812986722024a5d82392ae255342df883b029a1134035849f080a04a219cc90f0d3619d4a6388d10672))) (q (q (ReplayFast.packedGroup 6 0x1b1c002823118ea31cc2e78a891c4a00144298855185e20bc4968dd48463001403a80f9046231ec6368bdf181a31949fc842d06ce1ddc544904b150a27349e0926b0bd2310c3748c5b194633da118c2310eee1e0c60c872321164e1a391c005125a37549c342318d8e08c4374885310aa1c8c63485cf15122a2c4e68e251d2e427c4178abb17fa2f3c6158c25085a0d9caa79343267d20be34f86e91baa422c39493892436525a391c00518ce311461a95b116ca422c6114231800a24b46ea872280eb01d46388c73196e50ca03ac6c7000a01d463d8c7717be303471c8a891306369411886e910a630cc137d38f28420f1a118c367000a31ec2168c6d0fbe3fd4109886b18b60d9c63d8b0118864a8ca1e89f7140a21fa03ac6c7000a32dc65e8075046230c46358c7918161f7c1328a8b1d2e216c5e1932f174e0bec4178bf0846301d43ba8005196e1b1c3c28783114e1ba437586ef10a621e461a8bfd179e30947408b7b27862e646088231008a21545da820d073609ba453c005196e24b4391d533291901d60028cb70d8e32fc6188c6b18f22f749a08c0b17ea1f7c1328a8915162a3c4e689831d2e252c660892d0e461c343748c4118fa322469b834301ca216c5e180750bda229c60f8d75174e37cc88b407596c62c7c9978ba705f644b4419857900e932266058c8917b93306a99935c997f32dc3638005291a54cc49687230dd232fc1328a891b4a214c5fe8bcf184a0d9c43f861518221e3cb044cbf800a4e5a65eccb7000a1afc49687232436524265bc0051baa1a9449687292606525c26593230116054c20e4b31925a1afa56ac4c5253123c65fb8bf311e22f8a002c85d00092b4e1b28b88955f2b544234aa3801a4fea517cd1b1665261e0c8816720791aae3e787d112b119b60068009001628ba03ac2fb043240f423d4005800a4f04a1f80748a9f57bc5e1407590ce21742a7807511a6001433686ab12ed19b6a4080751ce22abc002898710ca19b2507c79d0b85281626787750ee5261e03a88d30d7d230680c92df219d01d642e8074814f3c5405346ab8f1a261a311cc05183245dc5d04591a7ba2f3a270c4b70ba10f468e78c64853b188c5bd861d170108e60e282ed08f503be8f88c5280eb219c077800500ea219403d4075800a01d49e0411b921a046a03ac07501de001411c880d04d65232133d54f19d108e607780750b222194270829d2c4103be03a84e10b22001407782670472204c2a48cbd0cfe1aac0a9933681df153c03a885301dd099e35f849711863cca077c4e10b220014460881301de4f0c13381590a3201fc1e88cde918313842c88005196e3d249e1475b8eee1d82380c1ef04851a565ed83611781153e00293c080eb00149e0948110d201d223fd12d1c850d4615c829880eb2194002807500f60d4434a8c7086a32194002807500f62f7460584e10b22153c1a8835919160d941b18bc317122e9c1ff9401017e0cc410481ff194e2cc21a8c59109c2219403a800500f6153c6208c6317ba302c6358c5918fe11fc4be8a4f27ea2e9c3808bc307fe0d422f8c3e708e911fe2ba800500f6318c6058c4118b231fc52c870117860ffc23f8a271456338c4c293f5174e0d46106917b066202bc1cd8351171111fe5e183ff000a318c6058c590cf611fc3bd8ba7041a45ec19880af07362e24ae380e106a236042f8897b083e1d6caa3447f8fba0ecc5b18b1f0cba11fc4e78ce30f9a33348e5954f128201dc50789b721b2372223fcbc307fe1f74605847f19ba0d045c4821d174e206e106839b066111fe5b18b1f0cba107c214920b1b02250413a815b2436283c6e48ca7094a11fa2a7ccb7203101d603a8853000a3bbc6174075800a4eac432800518fe153c460885310462aec5a38b03185230ac5f38bfd179e32343ee8a0500ea1b3c551454f800a23044118865000a206c2a783ff10ca001463f8c8510fe29dc53c8ce31b6a214c1ff8c2918562ff45e78ccd26d208345694cb782b2115c18686a90cf1323e018802d0be22c1a644cc8b06c62f0c9978ba697e320cc3ba87870e96307c3a684c7041e2fc262fc7830f0a2e5a569d17b066202bc1cd835116f5138642e84e115a6294a5f8cca71db52b4e43384e1000a2302554c74d041601aa33dc6d32279138600284e12781159e1b38c8e89c313842f28865000a159c429807a8acf13842c8867b0ace4d72385c7cb24d919ee42984e1800a1c2c43285910cf60a74270880b11fe387c56944e1800a19ec4328591053a30a427086cf18622aa4002947f1df12aa60028c2f186232345f38c2b16062d1c55d85e518fe30b43ee8703140b0d9c43f8a7714de338c662954f1c3519ee0028c310b2252342b3c3ff0ace19ec65344e1800a1384385d48117f913862708865000a30ac61885e518fe0b14234957510d22aa2270c0050b22444c22a8ad309c228145fe44e190ca001461585e518fe30c42c8845515a632346179113185a1f744b184df09c211a4a46870b07fe21fc4348c8495a7202c47f88d0956b46e45708cd107b611d2556c3db19a125e60168978955330946468be715472ff45a38abb179e53841b3887f14de331449e83410686088407180e516da17b2502c005185a30bca408f1a928f314c3be8c16925f2dbc6968b908b2321742c848c190a6309240dc8531919) (ReplayFast.packedGroup 6 0x352a7e3d31d0bbd3d8e2b883371e2a176435e410f90c2218c7c781db27d6335c043810e925f3f1c4978f630c1a2e646158fd9185d3d8e5c18f6316dd3f1e5cd8c3b1fb230fa497ce81125e2e0c7b1cfd9170d32d65f08c45186a2e346078bf90c1a34b20eed213010e3d8c39e8745030a07722ccc86110be192c3d085c1123a32d45aa805f108a16642924a1d9242192c50e4fc583161d442b884b11f5340c40354f83969e00145b54f5f8da21b245f0800517a53d362b38f498c4a21fa79dcfa915193c8e3f187791c113c8636d8e849e3706c40994f0d8f3624fa77cc5710d8128f63208a3c955b0f745564eef98f61b2c6274e939d262e2a766cc0317aa2e046ee8bec9d2730347498bde9d773c3463d4eb19872310c3438c369d2731ec9bd8e929d3355044a14e93aa821d62746cb8b1752316c6068bdf189e308462181c519e200f407090a89cf72e2c6068bdf186631ec62781c50c3e1b2c73d8de2993734b45e781c51a5a2f845e988e7193639be3418e7a9cdb416c2834e5b87a60f340d591689c87107c1e68aef9fe22bbca5c4e1f97c6236c5fb4e1b96fa30e471b8bfe9c2b310c46d8bfe9bcf022418c4dd1829250ba6e7cc7b2b6622d26e5c6eb0b6a1cf26deca3117620cec58888b50d0e199c09b885110ae302c5fe8fc51b7a47f46e4c4cb0e9536f619d8b111172365620f83ce9afb1d642168e6d151135566aa8bd49adf3b94a5c88b69aab2eb45b98bcb166a2f2269fcbbb18062f5421688ba99ef52fc0354cf181c2184c8c54cef8c9244a266fc983226d3306107806a85f334b45f040b987ce1eb41b8847d1b9e0be41938c75017230d432296291222438226bc4d309ae32ca0e0c689038132fe8fa8c30997b315c6298e5b18b91a2e3458c4f18b61a0c6194cb7922647ca644d0f9019a227c67d8bf1898a178a5d1cbf917d22f245f68baf1e762dd2598c47508ee0bbc849470983621c1638280050e112c866388c63199a31aa56ac857189d2a7e00280f88b1f163c2cd874494730e647ae4a058f42328a4fbc0cf073e192493a81348a27217c430951485bb269c3a5808905ba144c42249a78e963d1442785138a263eda4d1c911004924d61b1821d19e238ca453c70d188a3d9c887487988122692417c9132ac51d9e3598cfa8da71eb468d40eb8e1a2cc438685e501d61a943228ad52add153e5f08bf9178e17941ec842110b6153c61a88d31ba91b3e5f08c0f171a0d940e2870d16d62c9c56f95b718ea513c3b3872317f237745908d2d13a2273436786d31cea279cad48477196205cc91d8ab48ecf3fc4391c3ff20d62c522e7c70d0bca31447b386871ccd089e11389a3134e24d403b86cf09b617b22a7cbc71ba22e344e689e71ea50c2e3a8820f040e469c2b5806a84df175cadd90388463564497341198232180a03ac00500ea51141188c7918e2238c4728c592c26302a118c00500ea51144698cef25d905c68c793ee80eb1b1c002807504de31ac63c8bdd18ee31c43ef8df72c262a2462c8e2502e230c411887750a9e31fc30f861b0dfe1bec5c48c1f203221ac63193f5174e0c2c391454f846230c40028c7918e21b1c6358df7151238944c1961317ba153c2e747238c7a01141d0947904e2133c10987668b9f1dd46188c71183e1e1c5d3885b1a362f0a118cc31000a31e463886c718d637dc5448e252c2631645ee82310c0a31fc30f861b0df62e2460f886b01f2318c9fa8de726fe2e9a118c00518f231c43638c6b1bee2a3473a8a891c4a260cb098bdd0462307c2a7c85b178610242a78c6327ea49545d3454f8d8e00143c7886b16023104a1e85ed099e1dcc6ba8949047508c662c8c711c621a04454840926b905c60028c7918e21b1c6358df71512260c63b96130b9a08c430281710c5e191c6208e03171105c6302800518f231c43638c6b1bee2a3473a8c5916c62b5c32e8c1f0b5605c2118c6a5000a08c20b8c1710e2d09be137943304de01d463987232a1909be03a86c70b9e1ba41379613278109be002854f18f631b46fb8a89130609ba2e7c5cf10a6523441787750f0a574a417c5cf000a01d44298c350d8e30b46fb8a8d1cea2a246d28b47157630a4a46865d10f23044417887f18fe1bfc37d886b278603e4615894504264da41858d3e905f2f3c1b58d75173117a60ca81930685173e36380050bd231ec6368bdf18b637dc5448a8d1b4a39d49c785cf0eee1e143c18c65175230842648e8c8b9f2b6c5b385cd0cba21e461084c923de2e2c31485ce8bd301d42f488550e46229c3c1882f1925229e3918bad0b9a1b1c32e88a718d244245448a8b151a369474b8e7513ee2ecc83186050c8e41fc43f49f7a13e2efc55388791775229e2e686c70cba1c8c5df8aa716662eec6fb8a8d1cea20bc43cc6250b5605c4724482f9d2a2eca2f4c00500ea1c8c9ea41718e3a05c42f447238d4a48622f4c7cb0f9a28e22e7c36d10fd153e48d8dd484634d64a4b40758d8e001403a80f9046231ac63c8bdd18ee31c463185cf1512260c71293f5174e1c8c3bc8c1f0bd21ba4375908b188230c48bc8b890c9a0114909872d0d7e54cc2a74723800a1b1c63c85cf151238944e68c6b18c6302c9a08bdd16c62b5c07c904b0bd21ba434f8a9f1882422c9a184df273a2f0c90d8ba317e917a6002892d1baa54cca47423180ea)) (q (ReplayFast.packedGroup 6 0x1c841f1809b219e29f454c86511492284a54cc00b001a002453e8039004227c4aeb8721219e1e9c1f1809b10c647a409f852510be167c4bb885d16a24bbc34188e71532378a524d5ff1c5527c61f18863001a002c00480211492218473c8a130c923d0c4f882611a913d0e5248e7914261924004800b001a2184970885f013a136443191e907c6026c42e92ef085a0874a05903f13de295c4e991db2042328426591209cf3217c04e886125c2218c8f4904510ba4bbc52483e30136218c8f4813f001a002c00480e11cf2298c4888dd516a21b6c8ca8d2d130627bc54492851bc6433a73cc7a910ba4bbc52483e30136218c8f48e99219e24743208895073a48da6a4c3a712652926005800d001229f427d83e3211240843cd8d1b1492215c69a4a498f3624443a584cd0ada1c96034959e87c7217401b800d001600240108a3b2036218c8f487252042217c52487a72bae44cc04e8775043a4bbc09f800d0016002426c876314aa25b491989e1016e0f8c8854a49806e00340058009004228ec39290210732217c04e857d25de406c48f8863112a21849708e792bae352418a8f43016e49dc3208f5d219e1c1403586d10cea150c5244f43abae13643c0886323d2087409f8b5121e648ca73cc00d0016002439290210732247c44a857d1a6a1914a0b4d49806e00340058009004228ec392902110c24b841cc891f112a217c04e92ef2036218c8f4813f0f0213646a48a5512da48cc4f080b70c9219045099595219d352610e8f430ec928ee3d48d488e4b42246b2944a8e43192c51d413f827e218c39287209c57217497747259cf2284c3928aa30012002c006813f10c24b84010961119ae575c30790ce8e430024005800d0c0a04fc390886125c21c945518039004238ac867860f2bae1e9c7ccc4c90a4538ae09f8e2b1cf2284c1cf90210012002c00687210e4a2a8c48e88591a5e298a715ce7914261c9455187210c0a00340058009004237fc09981311c5606045318d2503c139e63928aa30012002c0068605027e218497080390042185c30995d71476433a715c7210c0a00340058009004237fc09880cd246d1c9639295d7027e003400580090042218c42f885d10c247a404e92ef25c213643078617219e284c66b809b11ca10b476f4725827e2814390c13f0c0a002c0068009007200846ff803714fa1c9497086070c12183486795d7142628ec00a8721026651940db81db10c644ac42f809b23d225dc42e901b05f62d4497783630db6239421687591f3211ea390c00b0012003409f8a7d0e4a4b843068720959b1b6c7154a3b8f4e43a2392c861027d1c86509839f24c5075e06581d7025904fe80c800b001200343908015027e181439293f110d621bc363809d10ce47a497787e310a22154429920914c6408453e8a89199a3894aeb8e330c5627c498b8a128e4b40640058009001a181497093730c16186453e8a130e66033482e4721a032002c006800923664064302872110d64292390c72120321814006800b00122a7c3928acd27e2219c38347258e4a284c315879d2bad1c9639286af26791c963028e788e434064302800b001a00240108dff1476575c9b986210c4a18ac9f88a7d219e284c43787210e4a39e690a87328e4b1c9473c47218bb6177c9818725241e1c84099884f06260c547224a3ba0321814005800d001200e401090d8827f1814005800d001200e401087751476027409f90190efa1ddc889413f947602743ba8605001600340048039004237fc89480150ef21decaeb89f10a46218c2648a9514fa04fc509860d226721849705129a252575c302800b001a002401c8775004214942e090cf0a4628ec6ff84c910ba25dc53e87070c0e180c970512994760274006800b00121e044f8886125c2183c30b90cf04c2284a51dc00b001a0024894885f147544a6004800b001a00e4302877510d64b8401093730c16148c2648a7ca2272a8caeb90d98a46149426485c114fa187486750a580160034004803900424dcc56685c10f2a1492849cf8f124240e41cc8894a0ef01fc041808111c223b49778de914c533366a08e5f010601fc04084c921264b8400a90cf214a3334033806914fe3a543a887750f4a1e8404e8a9f2036084480c8b510afa486c47a8acd0d92026c4f7837d20ee21fc5448a6f2346331476490c790d229aa666d0a5010601fc04084c921264b8400a90cf007200cc01080170b8a49fc29086050c8a191c3ba878f0f4a4064509809d153e406c47a838116a2153443f8a7714de338c49e931b2316348426f80db01be2da4666866d0ea22894aee50a5810601fc04084c91daa1d2c3d087512032083c3995093a0da18bc35b927e9a8318fc6a0507fa116278283dcd030d8941de6d2885314fa260c03f8083010218448cf887f2bae1ddc72f8aa2a0c70034004800b14d62d446ff8037231a22d420f87db06ae3adc436809d0fc62a8c3df91c50a9a1d2c3a880670f3e057c1088329079d416e94289eea07b0024005800d085a29ac4318486a063214480c4ff980a63fc643792e09cf7406404d8367000a4bbc21690cf11ce1a9445483d708ee071450993190e65210e9f68c5b0d1639ea3d5c649008a13941d38933010e021490988430f561c0638082729d27310c9f68e929fd7062c3614fd98ada15c43a14fcb8c86) (q (ReplayFast.packedGroup 6 0x190c33a902103ae150c42c813914c529260068009001623044378a6a943f00f40cf48c1802e40641c8901b08da026c1be877f027e0ce497788e110fe29bc662821d1a6d20761b58f948ecf18fc8744733920235ac3b388a28673005c80c800d001600248d9801720320ce499e4463843a29dc671877f0ec10ce623183912036005c80c877f027e0034005800908da026c1be887f14ee29bc6718cc506723b244f787331a5619b49fa928d15451cce00680090016118c1c8901b002e40643bf813f08da026c1be887f14de24f466695d7000a2d4448090cf233e219c970446388c6121e236809a88c7005c80c800d0016002423488ed11ee23045318aa320ee121c357948c8723118c40e800b001a00243998a7d07224bbc00b9019027e40841068a1f23d22924432886724b202749708a1301c229b494995d694db1df46df8dee949311b42434a1f872221a4977481d87224bbc236809b002e4064006800b00120d9c8634733802e214c80c44878136005c80c800d0016002447688c111ee298cae28aa288c7005c2434391802e406499e846d013637fc006800b006e00243998a6b0722107c1ab8385207a40821c8c00b0012003423180150e6629ac1c88a6f1986005c80c846d013623844368db10139118e1c88a6f198608e48678017203211b404d88e1001a002c00487971a2e118a3cbc42720b5118e11c90cf001a0024005873314d60e4453d894b14de330c00b901908da026c47088ad08c657148108373143e2d448c68ff08e6708e48678017203211b43cb809d103a2a8cae28732943f245c34f80f91156211c1eb9196903b026c216801720320d9c09f8a848f2f11b4456833b08ca026c216839114de330c11c90cf08c61e4400b901901362384456800b001a002401c80370ee61f6c40e886b1d12287c97089ef0d8e1b6c7998a6d13c1118e1c88a6f1986005c80c846d01362384005800d001200e401b87971a2e1dca1c8c017203211b404d88e1027e0e441b3887f10aa1dd468d90208723002c0068009002e4064236809b11c204fc4288a630472433c456802114d62924231886d10de027494292e1002a4e1454f87a516a23c84aeb4239802e4064236809b11c204fc005800d001200e401b82390fb60e444288a6315920d9c429887f14fa1dd43b98ccd013a1df4aeb439194de330c00b9019115a11b404d88e11a6a468c11c8b2514f239d449e870d027e00340058009006600a46ff80370eb222e4535841f086210bc1ab886f10da0e449708705013a284c3628d590fc6071433689610abe1c747998a150b5e125c8cf8b509a6b11b411c8b2514de330c3ed80172032026c47088ad001a002c0048021006e1b4436588b325c227847fc886b01f247a4232809d04ae19b43df87c10a86454c14b888d056e09b2592c57d1a6908e600b9019267a11b44f880172032026c470813f001a002c0048021006e287c5448a8f1b4a252c5648367085a214c43f885514fa1dd4810820d24b209b411c8a129593005c80c846d115a0034005800914d62924231885520420ffcae44a49802e40641c28732943f005c80c809b11c222d24f8c0172032026c47088ad001a002c00486c70da21b2c97089e110de21ac8f48465013a15f453189f11d12095c4f78b250cd927c600b90190e1a00340058009151e252c4298e7b14f915f600b903088e323d46d7446d802e4064006800b0012214442a8a630afa40821f1ced311550e3e18b892308e1005e0058009001a0f8c00a801710ba4bbc46b8a6311c6433c47290950135005e42e92ef071e026c43191e9085a002c004800d07c6005400b901b06c611b200bc01720420e3c1f1800d00160024010839d0f464e1200bc017219e27c4489944a93e3002c004800d13e20e3c04d8a1f20360dbc42e92ef071e026c216901b0016002400683e3002a11b642f846d0139287e42e92ef002e433c0058009001a0f8c00a886323d2217c04e87e3143e284c3d195f4943f2174977838f013610b443092e1002e433c09f800d001600240708ef510b227444e68a6312da2a248ca8cb913c2579c4f74721943e1d921c7c85d1492005c867892110c24b840058009001a04fc97787211f1e2254509835907460e3c1cc901b23d24084070885f013a3d5410e95d7068a27444b6885b232a41fc53e4a99a32a1b6c7ce472190be1c843d095d68e4302749778017219e2184970800b001200341f18015027e1c84790958513c11c8604e886125c2002c004800d07c6005409f872094932174977885f10c24b84005800d0012005c86786410c96575c1f18015027e0274390c9771e422d4200bc85d0016002400683e3002a4bbc42f809d0fc6218438692ef0012002c00683e30e42575c42f809d25c21b4409f80390042005c45a8775151251e44c1865110c6284c70191e8802f218497092ef0da222d45448e25002d0d2635283491d1d005e43092e12a9e1b440058009001a04fc0198017116a400c54489830bde1d8467489f190c629aa390c86125c2002c004800d07c6005442f809d0ef21c8497787e322811c860058009001a0f8c00a885f013a16ac430870d25c204fc0028b510d92467c4c18a430e2e1a045648dd714c50f8e430800d001600241f189f12bae1e9c01080390c8a3e621f1c86323d24b84005800d001200e401089f12bae) (ReplayFast.packedGroup 6 0x2a2454689831cea17bc87e871901ae370c5d9431d90be218c58a86bb1bde23f448888d31a921a0442d831c9c7f0f4c1e681ab08c9373e7899212863b0e9c7b38bfd184e30bc5e78c25186a30ac1ad8dcf159a35f43d680450ca2084c06b81332b6a0c72715c7e3239137fe42e8bc69bdf2c5435d8de18f4604e222ac45708aa00226e7cc11184e30a46128f39224e39345484dbf90ba30d26d8c8fb0b56002a6a4cb151ad21aea69ac6a712ed34c60bf806a9a2f190453e85dd1a960316062807e99ef373c6324ccd852a0f4a5a8cbd516122fb2592c9232aa12b2624092e295474bc46208b890c2e307a535c9e114d62e2474a8c1f10d642f2535ca6b0f1e21ac9784a7da41e4b62535c9e10c0a3a545688a6393e229263a6874b041e284e265806a93e3033c35885dc93df2e343ef8b8493c321ac89c429d853a50321f0cc1f0c12186c1f08c40936b11041e64811902200224d7c4410011262e63c8c4115323132040c7df18e101fe03f808081070e547ae92bf19ed020604180810011230663c8b89189a2f745fa8c410db63c245844891829a19f2403c3f70882127a380c7a90c92218c024870104e1201640388050011223e36d8c4e8f2f2fbc6028bd71bba2e0a15bc2b70635071e8d08a8d1cea1b6c54389bb1ee229644dc87df08660f0c0e386610f75071e3e681c68ecf2f3c6138be7184a376c38fce2923191bce31f8c988d27242c37988d08cdb340c70e45c5a12e434a291c0e119ba38648ca423b83de08ea273c0cd0973190c0134487a31a34248ca446d8db626bc8c6445b92da46521d8ceab19ca20721c8c02d005e0d1457a42d3916a0b4c45c43398c221c6218fc7a519450c3636d942683af1b6c9b641458732248444a413f915a241cb14413991421d2c07cc571076d00de22d80088067587c6174017802e1d54952806921f2171401994bf008e228c440921280671d5495280690b8a017c4449212802f1d5401992a5018e00dc00b820306622214451409da04a31d201bd0f90976139c2ed8ed5006e52fc02388a31102148a01bc4bb00be148c44788a2806743e400a8333066e41942ee85df00be3b5435c84bb1a62080c447801721ce021c0b095aa804302242324015806e1d5401080111a66244447e8915122600541ff937d013a011c4308033299a0f3c45488631102220c232874b010e439c2e540339a660ffc01080a90065034e1ff849500ca034a01bc861006d034e03486bd243500de01b885f187500de6998915013a00dc053c85f180902760108d3307fe031c7238333041e224476a85dc806f0ffc00a8d33122623f401087231ece027404f891111a60ecc05383332b8e0f3c20f8036814f2214699409d90be319a01bc86326a600dc6238b8117aa3c248c64037806e2dfc61395ff17a5026e3098e66806f46345448a87151a260c4dd8e750bda17bc01b8f0b185600e64368bce806f1a4c3418e3d2c02199c33287190af2051425581c513162e1c4da912709710086010921a8053309c6178bcf1e161f8c54c40219a6600541ff8021236a00a476a82b91d7d00a605382b900520624019c885066500a6069806b066615c4447874a80431a9458a401587fe228c1ff839f0666032487b8b15017e005419881f10572245447e88630042021414c801700d6021c48885410c6e1efa010c15f299a11941e740178106020403f8016802b0ffc94e920a801b290451f89bb19862772005c1c50c4e1c7a004c015013a002443292ee8013005c80c800911c2121a004c01720324cf424388ad002a02741c8901b002e4064005800d001211a41be803314de330c010803700521f6c436886b0f821194970918d13c2426499a9153111900a600a809d002e40641c8901b06fa00cc5378cc3001a002c0048028806f002401b800b001a005404e801720320e4480d837d006629bc66180390cda00a43ed87df0ee61e2c55140338722406c00b9019027e003400580091c3a575c4298ccd14f900a645b8021885a21b453540158722406c00b9019027e00340058009006600a43bf833925de11b404d837d11c221fc53b8e9719c6230453580f9086210bc43792e1004204e44f886e3219e250450c857d14c61e5c00a8b390ac234142d641398042005c80c8391203611b404d837d0efe04fc19c92ef11c238fc43f4021801a002400588c114d603e4236809b06724bbc21389ef10de4b8400b90190722406c1be877f027e238443f8a6f19861fb4459866d20c600dc00680090016230453580f9083e37fc236809b06724bbc21389ef0fda19b43ed87e315463adc3e08391063e21bc1ab801700424cdc03394ef23d6454c6f0829f061a0ec40c1870525e604b207cc00d0012002c4608a6b002e40641c8901b08da026c1be877f027e0ce497788e110fe29bc6618755007200845428ff91546433c52492e1231a278407c813909b2075a09cc7550672005c004800b001a40641c8901b08da026c1be877f027e4bbc470887f14de330c54288c114d63fe452492e1231a278407c90cf154600e4010813903af575c3b391b282730ce4977801720320e4480d846d01360df43bf813f11c221fc5378cc3116e1fe42c2800d00160024014803311722a144608a6b1ff2292497086e51a4e19b48c689e1219e1b1c53b89c3004237fc50f8a1310a629f46a9869b2842))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x301ca0e81e30052244413183170746454454989a684c7078c603941d005224442728861179e1e8c4bb8c2717fa099c32585c116aa213c13181dc84cf2dec612891118524af461a8def1bd100a60f18c07176a50745e78977184e30bc0148bfd0b2251ec1c48c07283a2ed40f18c2f00522ff42c8826710c24d4a2c8cbcf06b61e8c4898e4723e657d421688e50ecd099e603941d03c600a45fe8bb5179e25dc613947b04ce0e261d38eeb10c20c0c47e8d4901ae35f461a4267980e50740f1802928f630a45e78bfd12ee309c5bd8ea10d924af47338c350d02375a014cc2f185625dc1d18915152621744308eeb18524d4c61a8c2511c600a20f1cc07176a50745e78c1103c62dec1af8b7b18222f3c4bb8c27185621744308c35184a1b6c26c959b08c23a04a4e8d6917f9078e603941d0f4625dc6138c2b001a0e9c4308c2510ba30d4aa181e3112a234c4888e8f0ef230ba0f1c7a310c230944bb8c271856136442e8c350db6003461686051106193c2f681d713061de45448c2f161a0c5c4d3400d84ce507400681e3257e2ff48fe8be71866301c5cc885d10c2217c4318c3515de30944bb8c2b179e236c613871f1d91078e133941d26fa078c133859107121e84325885d186a50744318bcf028a515c5fe8b15184e218442f8599184a30ac6179369159923beaa088b68ecf2f3c430885f1e1625dc3b3459184ce5074006839f1f323304198438984ce50749be8f9483c7099ca0e8f89041a217c7898267283a00347c4820f00d6081c0f190bb1f32217c4bb8c271856083461484bd00fe030c199835907124da443085908d774da45e783690b232f3c5bd8c251b9a386467841e3801a099ca0e8f89041e01ac103820d1866226c594874b0b222c5435d81e300fe12f47ca41e39f32030c0a78333079e06341cc81e28b23083c03582070e9623bc617820d17322f9c7e2807f01860ccc1c48399179e2ff47bc85909f8b12c4aee4b2984ce50747c4820d16513e661cf92c29f13099ca0e8c070e9a2ca63d0878d1e250c6e24e84a305b60c6a133c00d04ce229645188a1031601ac1608fc520bd099e47e8911186a30bc13387e30b23217c615426791fa099c05bc85f016d099e13387751f1223f461a891311a600346138d49116a16443a6874b165212f48e28f9901121654ae04267922a2ff447e8c3511a6099c00a8be71d12164654389bb001a3b6c34080151f121e843a6947f2bba309c2948d490cc9099e4898c29122230bc45285a51f1224545fe88fd186a234c0068abb168e1e843a6874b097a3e645f384271d122a24430885f10c627347128c2518562f3c2c882670ec13e665948b15252e15344548595063a3f8a452c91517fa244461788fd186a244c469800d1f322ed442f88a496531f14aee8aa1252e0c7445448a59f12244c614891517fa244461788fd186a234c00689771856309c6a488b515122a2c5468a8f1c4a3a5c73a894b0ec220cc10982ed05f62e644528b7b166a2ca45f3868125313e66614801519f63b6c5f386811d122a2c5468e971cea20cc17d8b9910c230948d7935310be55144bb86bc9f13217c4888c11185e23f461a88d312ee30ac61387e30ef23a3c750c8611849003642f89771856309c7cc8f89182221744308c35184a00344698911122630bc79c8f20801b3a8442e8c3510be25dc6138861184a1b6c4318f891f3201a44508cf511463b4c00687c507ae53cc5f3949d04ea288c4dc83ba9d43217461a8f891f32217c4bb8c2718562e647898ea12037228480cccf50ae2413a750cc110f02234c488891512263524617845d17fa0bec3f18ea09ff341d46d84ff397fa2e6417d8abb168e2f3c9b494e11d920d8c7bc89cf139a0f6c1ee8d7113ce334412992a924693fc63d08a7e9f333e647c4c4c71f113e66a0e8c071f2b217c7894f438df20022789c04b18222e644bb8c27185621744308863186a30945e7936909b21b6c7aa903f16f6295452b839f12da274c91985f529e6181406b813303b6385c5fe4ebf8d9619944c788b49d1f341471391c89cf71d2c3a695dd154239e68e285950f81173e47986130b9d02860898115014202ea06ac845108e16e48e280d50f85373e3ff88010011365e7f99040934b269420494188043021c0104ce599ca38ca65ac7c10b2a1f1256fc5710bbd229e227916c8f5b032c0c585dc8da719241cf80cd02611b3e411870d181e513c8bb454f988a00543868cb50d9e3d9a27cc8a70d063142075ce550ad2107205cc7ad0da62f1c72384f9186a218443186452c52244448a8adf10be02e40228933010e373c87385da817313e461a86450f5a217c3698bc72c522454607891118ea234c4318be110c231147238c5d171a02e4075854e95bf1b4c12340b998ba071462280e10c260d6c5938adf18a23d9c6788e67144628ac4c186890216274c4a58a432196458c05c961689f31734369942c8607194402287ad26c20c0c0088d97010e13e4a3c4e479226192cb144d49922623f461486cb18690c76430800d962a1aec6f7889f11fa234c6a480150d023d9c18e9353285a370c42d8bfd1852309c0068b7a9b874d4c5b88bbb17722ec4006c1c5001a1c6218ecb150d7637bc47e8f671222234c6a480150d020c745da8bc117762ee45d88bb7178e181c6e18de323922eb443690009b87) (ReplayFast.packedGroup 6 0xef4157875f1e0a134c664463b801a09646148f2d291a10245fe88f919f6154c1ff8be704ce1dd401c8c2b09f61e943ce8c2f10d23fca12cc00d1e5a52343998039001a21cc1338a9f184e1dd46158f2d291a2aec5a38b03186a18ec12c83d707fe10245f38bfd084e238445b8a89150e2a3c71289b912961d843af83bd0776050c0a082cd03d6135c60887a50f3a2e649888c2e84b3003479688a3001a5234796825907c62ff4328833706620e1cae38039185630d448b8c2f070e0d641a6886f079e39845f3842715091946006948d1e5a083c76988a887c7246c1c18331041e0f8a12cc00d291a3cb401c8c2b0c7630d484a82588c7730d43f195c5185d09665e78bfd085a00344708c8504ce1dd401c8c2b291a3fd445b9369151208343d28da5066221fc1cd82588b2303244f042678b222ff401c8c2b001a3cb4a4695651a361d2c5cc877f0c762b3461a8b0d185219445f383ff24361a046538571184e01ac365818902fe2d141998d8116f6107c1c38d611c52099a328c00d1e5a00e46158bfd291a346c5cc9565159a2c3461a837d0efe1d34103874b0766109c328947f2bbe577477684bd0a9a16540448d828ca32ff40068c3511c200e4796948d0ca24f1c76d8a89098e369432d887e961b245c76992eb2b3d18ee006948d1a362e643a595650b222c3461a8bfd001a3cb4a468873004a24b4769921b0c752c362c88bfd001a523468d8b99185e0bec1be803918561dfc3a681f7161a21a45e793692bb2336a586c00d291a559468d8b990e9a07dc2c88869083e2ff461782fb001a00e4615877f1e5a52345e794e1126a2f9c3ed803307fe486c1e78f371a612b366f58de911fe33ec2b8856f0ea60834acf4ab39da635aa549c2fb126928ce05f89e1870e0cca3eccf6311511c5609e805d0def29843ec4651985200e46158c2d0fda2ff400688e1115a3cb4a46885110e62aec5a38b030d02329c61386cb116a2a1c4dc89bb0cca199c296813701a62f9c2138f7114120eec1eb83db114601744968a6110461f622c8c00d10e652347968039185646c461784091146240c61a87e311a6323445490951852559468d874b194e2e642b88c27263e1b2c5bd829d24120e04a8c40398072003438a8f8718223cb4a4686f717fa10242c88c2f0ca230a453c8e75114622a4481868120ce30d472486cb184d1d9e3658df680730034a468591185e194461488f5265e2e643c287151f0e196c43f836b00711c562c88c2f001a523479686f717fa19449978b990f0a102461488f510e6228c45489030ae230d438a878f2aca01ac653818902fe309c99886cb179e4c7c559836b13c2122443f8d8114de450c5f347158d021e1461488f52306196c4368bcf06d621fc53c8e75235e21ac61246f78dee219461a46f788d21644617800d0ca230a447a88731e5a5234456892d1a6654cc5f38c27084e357c5448a8b151e369474b894b0ece1c5437b8b988e2b23d43c2837d05f62ce443f871508f50c2e69988a1114600940c5830a8ecf54cc3ed8a330f7e2284451856b1f4519462c88c2f001a3cb4a4686510f222e643b383d707fe10242078be717fa3b4c47b8d6b186a109c98889e513c626e466183bb1d1209d43ed87c114651d9e00686510f222e643c787750b2230bc796948d212a2ff41be88f71146240461a88a90d3e3b4c35a8c27041e1d442e5801128ce21ac5e78c25085a511c38fd51923191946006948d0ca24cbc5cc46f7801a4cbca4640c3818601fa328c00d1e5a5234ab28ed30ca22ff435dc409224919462c8800d1e5a52343a58d6b243630d431dcbe71152109c617800d11ee3cb4a4683d719f64c442b489e513c626e466183bb1d1209d43ed87c3146516460068f2d291a1e2c4fc95650b22245c76988ab081233ec2cccd4d2b3d16460068873291a1e2c3a6820713f22e643a59565185216445fe837d10ca21ac4368c35184a31fc5868bcf0da22a244e689831b4a49ac69b85ed0b32035c10984cf18221dcc25e8a7f100a374403f459991f21e247a64591801a52348d88f2c84c71bdc7a140298f0e45da006cc3110be30c40068c2d12ee30ac0148263185e16442cc8c2917321dec42e886110c630d47b3936911c625122cccc2b00522e641318c2f0ef600340198977184e217461a909512425074619839910c2235c5aa8c251d1e30422c8cc3104c630bc0148b99185600346168bfd0b222f3c9fa8a5713a6099c6df459190c630c21c4c59b0e09098e0148977184e30ac0068c2d04c6234c482891f123a30d45fe8c290d963c0454489cd10c6099e5cc8bcf26d2385a131c029185600341318863179e4da4133941d18661e6c44a885d06b20e6461a954317fa10b446d8ff484cf098c43180290712099c1cc91511e25099e1318863071200a46159369179e21846128b9912ee309c0068bb50f360d74b14885d127e35a46e6949d04cd0e265fe8861184a098c0148977184e30ac0068bcf07122ed43cd962910ba55f421682679c52099a1c4cbfd00522e645e7836318564da44308c2512ee309c006801517ce538476389cd15122174133cc352a861b6c45e426390c200346168977184e18146128029173230ac1318c110f0213640eb8dbe84c700a44bb8c271856192c328863b1852218c5bd86bb1731078e6d881c50cbe1c72014c8630f46)) (q (ReplayFast.packedGroup 6 0xe6019885710a6216c01c8c71178231cc00a8bf300be315c64089130e66312c1858c7510c230fc36d82672be2218c5c38bdb0c1a34b484a8c0884cf30fc3ba878d0f423f349b7405f806600e44298c7100be2c541338c4a84d7218461f42678d96077642e8c7480bf00cc01c885318e2217c01c803310a631c442d8bc110ae31cc02f8b870c3e217463a801517e625dc625868310f251b46048c9f20a5017e01c803310ae31cc42d8bc110a631c400a8bf300be234c48a88fd181231d48298a89139a218c42f8c0728dd017e019885b00722f044298c71073e1c3442b8c73061621847758f3910ba217c603936f2b46318201cc03310ae214c01c8c77283a217c3cd826704d624744308b550b82192caf8839900be0772135c2670066215ca0e885318ee217c4bb8c4f18ca316c135941b059a2184b088c0718862e2c5d4831d81c233c41b4821d15f10b36019885710a631dc42e82cc85ab038457c8cf0859b00cc42b8c0d04d6506c62d8267283a214c63b885f12ee313c632879b2626210c6f18a89180e27347769121285109ae019885710a6218c63b42678066215c4298c7710be3194610826711a6247448f890518b6218c989803310ae30344298c77283610b443089d51885099e0198857184250744298c7710be31944bb879b10c6506c12c8b8b00922a545d48f5510c2310a12cc8612be2310c42e8c071ece583426c8ba929fe289a01cc0390066216c4298bc30f36244445088a304b257dc6a842599222228c450879b04b24a142009297063a56e212cc9110f363b441db40d385ba0af418c407b84360bbc16a403980721e6c4d1874a807300cc429807b0072362463140398eaa00cc4298259040e08345d3807b04ce31ac8d88c0b2b8a316458f8ad716c61d2c3ba8a9f0f3a313465f8c1f01a623fc6f58d3307ae2fd4434955b17ba272c21080391372050c1de40d38066214c6058c792982034a133d1b10066214cae28c5906161d2c46988ff0f162a7c3ce8ead18f2318c6268cbf183e14a413386cb0c36199451889832466402a03dc259041e083401988530e9201ec63182cd0ff609aa166c03310a646c41078749159a31e41068ba718165714635845d10da2f749a082cd194e3b6c2b6886b208219d44028b011d510b361b1803310a6316458f8ad716c6313465f86cb1bc62a2454389cd13764a0c69b83430cca199c10c8199014614c42978cb280f700cc42991b104b2083c3a48acd18f20094469820d174e302cae28c59040e1d5413382cd01a6329c437921b00f5034e019885318d6316458f8ad716c6215c6268cbf0d963c0454389b913761994333852d026e034c5fa842714120eec1ed871488bb15a4a2184b114a21542166c749041e083413587ff059a51fc8e295dc859b0ffc90d9301079e15c4698426ba3623cdc65787bf1db6172c65391c5011216dc75442678eaa31e46058bdd268208741b18d371fea27343f68a8918d6378c626911504d5096612c879d0e9909663a894430e9a00cc42987511346009447f8c7911a63f7c63191b11816571462c8b1f15ae2d8c54f8ead189a32fc3ec8c6b0d960f5c1ff8f0117ea2a1c2138fa480731084764940b1396273c4e689b919c63e9c1dd91cb0d9a09f426b4033807200344398f2d291a099c3ba8a9f184e09646148033186a1b2c46f845d07fe10245f38bfd20a62a246d282cd185e1e7c3ce8b990cb64922166c039001a21cc1338a9f184e5234796845d07fe2f9c0198c3508122ff421383d704b230a436588df20a62a1c4dc83bd028605041dd8a8f12962a24712877518562aec5a38b030fc64c443af876117320b340f587a509ae304222ec259185200340198c3511be00e44398267153e309c365877518563cb4a46845d185e1f8c45a8a89150e38944dd8761114624b431d8be71a524da44ed81371152194634086668c770034439845d006609647968267007230ac3ba8c35185e1f8c61488df153e309c36588b5151238943b0875f151a39d454389bb15762d1c45486810cce19947248141028615fc2558c1116d21e945cc43f199a240cc4ae89df07e20ef40a0895512ba3dfc4b089df04f60fc41dd445d801a096413388730f3a196c608879f173230a40198c3511be00e454f8c271e5a52348d888a917fa1a041be8e1d14e229bc4dd8cc31abe27745f34033801a3cb422e88a311fe117412c8c29001a099c3ba8f2d291a30bc47a8d6717fa00cc10694cf0f4a0cc46428c110cb60e6c43f8b7b14f239d47888db08067003479688730072099c12c845d1ace2ff46178a9f18562e643d78869179e4da417d88a90c761af4263856b0ea230bc17d877503ee24d43ed87bf006518ee006836b04ce1dd401c8c2b1e5a523478a817f03ee09344d48cc51d92336c5f3841f1b0111760068f2d04b230a41338039185652341eb83ff081233ec5f38bfd11f211743ed863b185e00cc3df85690ea208345cc8f790e0518ee5fe879f1bd223fc5cc856f10960bb454e870288bb003412c8c291e5a52342048bfd11f2099c3ba8039185618ec608865b08ba1e7c5cc837d1c3a29dc671876110d24da222ec00d04b218ec32d8c1118523cb4a46840917fa23e467d855307fe2f9c1eb803910e6099c54f8c270eea30ac55d8b47160630bc22e8869179e53841b3887f14e229dc4dc8e9719c6) (ReplayFast.packedGroup 6 0x103c107806500d212dc01c873318f203b463587df212a302c02f8a89150e3af44e689bb0f9614345d381010f1e556c28b8337146621bc05791390ba104060198853013a2e9c340885b17864f04207820f00d20a8458f8ad716c600e441184cd0f5e0044252851710d62f7462092830db6332433340ed8066214c04e885b17864f043998c7900721ec4185909511a6302c07688a90d3e1ad476986b3189a0a8410795650ea21dd408084e117ea11745d3850d8f4a1334008935689c34fa475b85952389117601c82fb0066214c04e8ad716c6215c213805f150e2a2c4dc8e97106615843eb8a5f12ba0f7409e83bc82031f6c3f187bf18c61e3ca2140ed813a00cc42993c1212a302c42d8bc30616234c3998c7900720f5c1ff8bf5084e03b45c48101174e0bec1bd847513ca278c4dc8cc307e30eec9558e88820300cc429809d10b62f0c9e083ff17ea109c1eb8039041a4cbc68d875118c61e9422e40ed813a00cc42993c1212a302c42d8bc30e6631e41ff8bf5084e0c2c44f83d711a600e4076810117ba0fc45d3820d265e1d44631845da8861f8c3e2805f04ea52d21f8c3d705f6445c90189e304ea330c3e087db1d11040604e803310a6040412cc86d18c50406019885310b602745e193c107fe00e43998c790616234c84a8c0b113e03b460f8bf5084e3b7c26c900a81db0ffc5fa842719f6104420783d70c9a29fc26385bb1aea1e3c3a88573174e318c1038329065e150417d8f790fc601fc5ee805f01da2a3c097894b036e11e205bcf3b20a50276430809d283a00e4019885b176e02dc5b8860d04b22e3c22e8bbb0a9e04040e388d3122a23f45d88bc705f607141f8894b162a4aa45528bb9084e0f5c3418dc3175d0fc652587190d062c545dc410190ba00cc42d809d08ba2eec2a7850d177e02dc12c8047176e2dc43068039178e238c40c83f115122a3475e89831cea17b42678b1517721a0c71e8fc30e32167c93e810109c214822a7cbb71eda1b440028bc688bb217422e450d8066216c04e8bb7016e2dc430680391046143222ec09d283a00cc42d8bb7178e1174019885b013a2edc05b8b710c1a09645c7941d122647cc5d78bc709ca56f2286c78d0f423a92272c0e106d2380c70c8f8c88bb1b6c8b28bb884b3027412c8de128390fc657e881884b300cc42d809d176e02dc5b8860d283a00e441188d3122a244c47e8bb117762f1c0e295ff0da22eb4436897720022ee473788b4816f0274a0e803310b602dc5c787a304ce2eec6f088fd178e217c12c4267922657d212cc03310b62edc4bb8bb90db600e44119001177a0e9ca0e870d0c0e238c54c8e8501ae49f4181891509c902de019885b013a02dcade41c7a036229205bc03310b602746ff8039013a00cc42d8bb7016e49f43c3882310be2ef44bb9001061a2ee205bc09d0066216c3d0885d178e217c12280390066216c5de877b0066216c4bb8bb9177a0cec01c882320021b6c9948ce3151622d48eb88e317623e3c5dd409d8072208c0198857013a071c6038ba9016e0e7c775886110be57ec42e88d3188631944bb93132b661dec62791c91c4e38ca05bc861013a00cc42b8b8b188609640198857013a3034306886310ba506c9898e810db602dc6274259813a00cc42b8b8b038e0e6412c892116a9096604e885d262600cc42b8c430c1a00e4411934710be218c6328977283656cc62780e11531071e42f803310ae02744308c43038e3084632897704ce218ca0d8259171601247aa8a951751099e019885712ee313c63286090072234c7909313120e316c34586c9221d071e0198857013a1e343d18ba918ca30844308c430c1213640e38a2719c640fcafe41c78066215c4bb8c4f1e4a2174989409d90c20272053c98f0cc90276431887904ce071c124809d115a20bc01c8823289e2ffc60180a717f509263d08248814f00cc30386d100723a140534267813a22b400a8aef105e00e4411944f0066217c4bb93c91ece2a2454689cd130639d413387a10f463ce4a6e834b2aae0c147188683173a3b246244267905e027445680391046513c00a8aef27922a2c74b8a891c4a260c4e689771ece071c13382492bbe0d2c6348c070072208c9b883050c46282c28642679e720926ab28ff108223e620e3c85f013a117401c8015105e4d4c0e382490da222b4411944f15de014c54489831ea218044bb8c9b16e6301c1334249915a2bbc411944f1d9a2734544885f2791071e22e882f26a6027445680150072208c48a90e306163d9c0e38a1117022f545f684331a3e380a0e3c8ad1ece11a49a98039104600cc42b885310b6238c1328a89150e2a344c189b9137639d46478ffd1ea21a3c7bd824915ce1a0c7b88e3d0b4a071c5ec87cd07e1071e4718e0329a228240e3445d813a22b44178015007200cc42b885b160e2d2c55f8c3917d22f44471845d08d22454871830b15823d9c61e86831bee13e654389b913763dc433287cd0f9614bc1f8445d802a2fa404e8433007220bc61c88e326a622b4411803310be25dc9e48f67186e2a343418e751c35027642f882f0072208c019886308ba0c2c42e809c896306cc382409d802a2694603809c88bb25dc00a882311a6245447e8c5d26c6319c27c854f18461e8405c93552aca0f5c7cc8ff0859b13640eb426795e624ba02fc8e51d11))) (q (q (ReplayFast.packedGroup 6 0x329238ac18705820cbc20946bd8d7a375438a946b1106419238acdd5110655ba35ec6a50d7a192438146bd8e461af444186a52a7d1c0e2ed84cb25311af66ea8b148d6b1c747268e028d674a2c450469f8fc6491a347c75517622e3c5e390010d1b10b47fb468b937648a2341d50718c9196e4098815001118ee3658f008c4714bc948461f89b2560230dcb9d0db62eaa303cd65000d180695c80068ba33d545db45c78b9a001a2ddcdd512ed0be65fc8b8d05f2303a2d4c087010a20822c8cc01084e2faa056c0ad00fd15466aa8be08a2f2edc5dd8f6d176234b45b8450d889a127a27cc433282513ae357800689b730ec36d8c4888f31e6c488813881f303e4450445d8c82001a1edcbc716e22ec45dc8baf176e2eb436d8d2c85b30b9c16c40d3934e034c3a640ed8f3a3bb204ec72f05c900ce76986ba804b108c21283db25b9001e04e93c10066214c42d8bc3004a102400380ed07c71d4484c87d8876b1f643a84039838a0d947fc4029817e495a012c09d0066214c42d8bc30072208c9e080ed0052001c65f8823005231347388c590ea21f640128cfb125a131c5298865183e1b248878c62805300144969532800f0274019885301da316458f8ad716c6216c5e193c10072208c0fb820d041e2e9c1f18bf508ba00146268cbf08f213ac6208c7f0d92136c3aa83b517ba343c7388c0b1cce10841b18029183e1e3c53f816509f2331449e89991d8e0d0c2f68665042a038c00344f986c6108417d8a3f1352278c71e96010b4a16a455a89511962010410c824a876b02749e0845d0066214c42d8bc31a1e00cc429885b013a2f0c26d80ed18b211740028c4d09d631043648c7f08f232fc1f18bf5041a2e9c10793c10072208c7388c0b05f600a460f878f14fe10442c88b89038a1c645208a4b1376252c3338aa5076a4202014d12714d200a226dc45d10d2136a275c86708b9136e0198853013a216c5e1820d174e00e4631877b08f211749e083e317ea2f747198a5713a6556c6878c0a88f3027422e803310a600e43ed847918d61f744328c6288f302749e0845d000a00cc42983e317ea216c5e1820d174e081c10781f700720c2caee87c112060a5c605808905f647143a5877510d22f741b1886518c657a4aad445d87c60274019885310b62f0c103820f01da31649e0803918f2238c22e87db0fc61f7c6318c6b14b657743e08c4d197e14a414b86cb0cca02244dd91c514823e1c7188c1e88bb00e404e803310a603b462c8c7911c60f8c42d8bc3278211746358a5b2bba313465f85291d7d117604e803310a631e41f18bf508ba00cc429809d18f203b462c8b1f15ae2d8c42d8bc3278200e44118c0b125a109c02f9533150e313465f89b913761b2c5048d9d0775117604e803310a60f8c42d8bc3041e4f04234840908ba171c62641578e32055c38b445d80720274019885301da31644718bf5163e2b5c5b1885710b61a0c36584f911690f8e04e803310a607dc42d8bc3041a083c9e08d33007203b41f18c0b104624b45d382fb08ba486c0bf806b0ad615c43a5877508f231ac432886918c62f743ee893488f322fc3df445d813a00e441193c10066214c42d8bc31a6603b41f1892d118636021f1c03310a600e404e93c110b62f0c0768d33041e486c6538c4d0d02234c1ff820d174e081c62c890318f21b2c1f18d81092a107c24488b906662a2454681891c4a39d40358e310ae215ac60f874b0f7e1e3c3ba87db18c638cc4ed8bdc87c70274019885301da31649e0885b1786486c6538c4d0d961a0469988d3007204dc0bf866700d626ec2b58a87116a37dc1f0c7db02031efc63540ed813a00cc42993c110b62f0c0808bf51a66246c60588d307fe00e439980ed18d62b5c5b1885724363b4c150820f2aca1d4419b833106b211745d382fb07c22a3c4a587cb07c611d489683ee87c70ffc19b841f26823604054851687c300cc429885b013a2f0c9e0810117ea486c34f8c4d1a66246c46980ed18d61ccc63c803922ba468480593408203040401c803310a6027442d8bc327821ccc63c80ed18d61c343a883e3041a083c5d38ed30a1a2a1c54789b912961f3435d8c0b11ca1f2c6f9803905f600cc429809d15ae2d8c1de847508f20dec0b3819112ad0406275809d0066214c1f08c4d2782040476984b710b62f0c26d86bb1815136e01c803310a6027442d8bc327821ccc63c80ed18d61f7c58f8ad716c6017c54387cd0f9626ec52c87bb04f6136c33586690dc21b7c34644db813a00cc42980ed18d600e442d8bc327821ccc63c87df14b21eec13d827d163e2b5c5b18141027a33244aa896912c2136c26e8c4110d6318a275c09d0066214c0768c6b27820404769803910b62f0c3998c7907c6143454389b90f6e13aa286c7df00be457460588d31b150f8e3998c79084e10cc6058bdd08120f8a275c09d278237cc1dd43e1807200cc429809d10b62f0c9e0873318f203b463587df2c26302c02f8a8f12962a1c4dc8a890006109ca9988d301160404769870d163e2d8c76d88a91a361d34263856907ae2e9c0fb8c1f07c241841de83bb05f61e1c2758c4104f611e47418986820300cc429885b013a2f0cab2810101163132080c03310a6216c04e8bc32782103c08088a888bb1e941cd920482031a04019885310b602745e193c12aca) (ReplayFast.packedGroup 6 0x2f9e32691dc97cb1114223800897c7248c95f849d0936076418a806a9793098c4684ba383a61432539c7170e3215845394b938f222a7a5bacbaf049221545fa49078fee341a482c6e1086222e2477d015241d1b8e3a68a49041e081c4f0442b885606e423d424990be0922181c6d729c5099e3718d868493001c431824917262f24133890517dd099e5f7824917262f241338bf3175e21745fc868d17c60c0c5ba8a0517ca3d544774303849219241818a0517ce2fb2346c7e311ca1a32133c267175e2fbc1248b93179224164308a0517d22f940d190c891e3192449f4249849223be4308be88493218c124839d175e0e9c5ba83a317c62fbc5e4826717e621745fc8aef11ca1f8c477426788f23882124c86317de28145f28ba311a621845f48249120a247c48e8bf915de27545f6424990c22fa45d188d3140a2f945f7886317922fcc1248bed120e24841338bf916ea1f8c6b78cdf151109265028863179221742f28bf317de2fe44788be304923a645ba4ba3940a2f944318bc90f462fbc44a886110ba301c30286410c922fa45fc8bed16ea012426c8e9917462f8c10988f114762fca6aac6871a5d3526726919e9a5f1b24732919e994f1904817961117cf012c0874303860611e43cd8bf7127e1924aea430386062fcc5f7885d140a21844784969abba4262478cbf911c62f943868be912d2183c5fb8f2121c62faa124c8f110ba0922478c8f110ba2fe2478c267074e22b46aa86490607171c5f3424997c62fe4653826717da35245f58bef08f234bc544898310c22fa48cf8be5140a092418142679a922fac5f788f117ee1e8c13348f1912e001c13088f117e621745fc87e3140a21845f28be91ad31de47474d4997de25dc6998d4923a6357e324906b2ade419438a8df89aab24acb0c4d498c920014871902f17ee2fcc3d18a0510c23e3c4b44d33865625da698c0d1010e16347df468d86de1a32697c6cb15750c0e5f3870d10c20e9c42e8be90606497c5fc44a183b60e342504d1f8f3a211268bc729004d09be35291452ade4c0c321873704de19e267bc6a527665442679c00710a221545fb84e7175d33be2188ee299af1fac21788b6997f1b5c8c28718994f11a470f90ef11ca11e45f94ca597862f746be8c0a993f009c35780cb1a9629f493480c09937190c2ee8d4b0181323662d85ab18e5321629994e496630dec598470b91f61c2a640c60f244d30c647d926c963323ec58c4c2d8da236f223fc8fb08fd30a64ef8e8c8f5758443d5498f931e31ea608c8ad273d27de2f289f68d6b184c35a469f91ca1a7a05bc8e7016d00e647d803884df1a941374bfda8ea53aa5ccc0051ca9173e74c85ce94db185453643b18efe0ec25cac8e71abd11c63128470901b05546f64063800a018a0b8c00520f1057e40687be818f21cc0b8407f818e01fa0a7c14f00fd05260a4807e82ab055403f40bd817a01fa060c0c100fd02fe05f807e82b7056c03f40a9815201fa04fc09f00fd0046008815e801f003c0af40fd801e03f24d8cba9136230825bdcb8b175236dc6104b5590d25112594c6dd01ca42aa58acc4b189e235c6284b0d989e316c3648c4295fb3bbc67b4af3989631446248c151e4630da573cc7318f631946278c211716310c566c6171e412b063d18ca2957722d47f6944081d703ac5c34ab5a392136472c4a959c5a31ea409c813175929a662d8c0d038a2e2a528d5f9181928ce0658649025927dea7894f90bde2a440708b7893c31ac468b49df95e62ddc5ca83691795277610381f4934b1f8c719499998f62fdc5ef8c43175213945c5413f894604fc24e445fa6be117a4c7c7e318b6310c610904d1d4525a65fc8be517da3c8c5f44951a45a365a0a8c15100fd23f64a480c306651b4e10094d2897f1dcc438426b8bca1c3436484bf26ed04fe16d92d681d7001c369813f1896022c0148bc12a96192409f8c4b0e460014369885f0d7a1a94075413f80522f044318bdb11fa30241ad885f0c92263c1358c57027e31d44308c3f0db625a44a88ba504ce552a4b4c8d3133109ae4c780291782218c5ed88fd181219244978c1d10be31844b4919f04d525a64c18a891bc631d44b4962893471b2430f498f83ba23f4014886310be22b44c788d3289e26666979332931f30245ed88ad17820d6c4308c3f0db625443d18ba491fb00a45e092af2a951c8e06586a70bb9043e43083a5021d1b4e3918c73255e1c8c63986d3174a00a45e0886317b624bc60e885f18c223f44e78ce3207e4d9c13548fd98122f6c5d28c61043a51bc8ed926f11fa1aca087c1db19ae3c6c0874723805233ca369c7a30e9512fe0028c4a8053192406685df125e218c0d18029019a0e7c324925921ee1c8c104807f097e1eb40354029841a00a20d1c0cd073e012c4fb81a3099643dcae6833483471b4c1cf86491ca2068c677931501f925a647e954a92af0334a38495198ea31845ed94e9273e24d67148cda925f2814003491188861272452c649000d21e693b85db0bba4c8c26288168a2700144bb8c070096144c4fb864928420334888484398a63fec62e48198f522062417c1c30e39206648f8ef686570e7432480cd242a50041958334902b20143b94813976210b45e347d997aa3d7c5e8472f8e5e19fca0893048e5f00440438e408d7b1af40034723873a)) (q (ReplayFast.packedGroup 6 0x12ec0ad81fd2a3e09cc109803b1bb20d12115c7a906560124115424786ba0e741234ff782b60f4a7f9c0051fee3fcc63d4ff79fee3fec80d89771ffa49da80dc00527513fee00288971ff53fde42f8ff31fed40568d280089ffb082c84c4ffb86ba4e527fcc5d90ba639927fbc00527293fce35280069fe31e2c54f4fed8382036c64245018c5e4c5483685df15ba011c03f806b09d214027f1c03501593f3621f94db0a86501a7e2cf9521313efe82087050ce93ed63c78a9e9f4b4e5463c9397125a4ae49eb4d7b9c2e4932598c4c91c2e259e2f08d7b11551f8653d894b1b4a0bcc16784230fc209ec4b3499d8d66001a448c18b030e22442a580ac886b001c9c786430d5e352a0cbc69b02b205ce377867880b71e2443f8a7b129629bc6618a771ae200f46da817300b6016421a88b71172065c598908714ee35c401e878900b20c044ce8cb0886b1e2443f8a771ae200f421b8427086a40cc180899d933a2b8c12981e7003905ce0b7817302293e8e8e48cb91f332edc4378bac9ef303042ef423180263b2a0b8c00502e23de411886bd27713de6002835d0492438c431892ba7ce36aa31bc2c1030e01aa118d09910c60014118863712561a948328715115118de84c95dd10c608c442f88610a8600146ea8f7924ee177431b88170a293de6105820f23c62132118c6311106375484c95dd046219242a180051d2618dc7ca88590a2e083c1038f789f2b08041058f7980d6054428a4637a13257742a480051602223431b87c09eb720043e08287266d3cb6216918c8c97192c0a24b87970e30245ed8ddd187d39e6446808923892eae3a68aa10e9639e43e246cf8e9a57743a591c5098e12f4044888d1d950d76497835c85f32e346228be1181e31747b385cf05f2005463d45018ade147a1aec35d171a308c4308bab10be319c3c088631e590d76003835d10c6068c7af435d9eb6218c5f0800703462f1c5d5835d10c231746118c450c1e31d405c87870b563de442f8c67043a13643678751213212dc7b38c810a011b3e5d58c0f05f61e1c0fb8aa1049a1f0400187db14ce1b3a7c4c5dd0bb6032c94a4f7990c6001c0d192af21413d8e7b193ec9edb03347324f6388f2513a6d7cc5d18ea513c6d74f5b975624bc611800710be319c3c08f5b10c6068c5c688611e593d7e23c90a09eb72f1c0e38c751ea311e48704f4d9e2e207a7a1c751098601fa79dc0c10bb9071e431892f1846001c42f8c6710c2208c05c81c718f62eac3c38f2d171a068c9954f358c823adc4f08a7c9e5b311430b8c4517c2038426c95ce838f244c69581c6900f074c4034f25864621646d54ecb8f821f142ca854c9baf3b2c40f4c359bae20ca227c3cd08a2113c0044935915a0cec5d88bbd176e2ee44098b8f11b624d48c640b98b8e30d405c960f28a502e62e38c6f18ea4bf462e8c3518ea3bac35e885f18ce3c945d580b910c2308c6228f671e531de4ac94f2598ce1af462e8c751dd61dec4308c451ece2814ac98c229e37037c06d8cb29e270224a0242f9971a184c17c4f0b9d2a001a776c5970ee53bae42f81dc81371b2404d4ee381ae04dc05647b593721ed2769d5bf17293b1e85491949d4b3a9442f8c689d4b21747524ebf81d6312c62b8c3f17822f6cb138cf09d7b192489f80c102593a9663a878d1d493aa630b848683bb31a40ee885d1d4b56c463341dd98d20772750cc6518e61f746364e8dab6631925ebcbdb17b2392c5eb4e6f97aa31745088cb88187030c0564e67a0720a7a732c335041e35cc1994e6190a221546068e411761396636c86dd12c9395690a8e5190de320a726c61511ba3a12723c4d90c2e3d6a1e2d1eb078a150c351867d1452056a720ce311c2f3b542078e169c6338b470c95a09c5b178470cc4cb1db5385e76a820f066e3b5410785d90ea10ed690d8ed50d4a083c1da406180d2018228bce411c622f145c78e1f1786385c5de877f17622eb40038e19178e145c7198a5719c6274c53b8ec9175e1acc46989012a764e8228bcbc517861f6c7168ddf11fe1acc6b68baf2a76219c28b4e2d9a5623fc3e08aa10ea21d3426487ae9c33001c7208bb91c622f1470b8e1f17862dc45d68bb11e6a2e3c70c8e2d200234945dd4e419c2e387c5e18bad17623cd45c78005153e2f1c70c8eb50fb63f8c3a64e319c3e4d1270bce171c3e2f0c5b88bb1175a21ac5db861901c221945e3881311c2121a716cbb111c22e3c31488531bc62ed45448da51c4340ac9d04e179c3e2f0c5b88bad17623cd45c78bb9000a2f1c4708e170c323a645dd8e2113a629ec4298e1d176a422c5d94e21975a2dc40028bc718fa2ec270fc85f000e2e3c5d68bbd16e228145d98f5510c22eda70ccb71115a204c5d88bad11c23fdc5de88b71512273466e8e1790d62eda347cbb1115a2f044728bb1177a2eb479a868e9bff273466d4df990b217426f7c7e726f117465d68bb316e217445c74de183a60022185c37b1f69071e18581c69baf395c8e44dd1923a190444a4dcd88623ca26e1c76305a21d7a6dfc38721ed36f643188f10f52068a6ced0af241d362e2dc8d8a9a0f1be46834d97900a01f43b94d8b921a47326c3c6ff0df60022410c8471e8a20826c1d49f1c5220aa6c0cd09150115f64918805232615f2683c44d25d12fbe49186f10dea15f640295e50af9) (ReplayFast.packedGroup 6 0x2cec6618b9521322d3a4f4c06d00de013c038804d00a21b3c5a48093011e092c5b1877f04a6087459b8fef03ee180446f809106620cdc1c380af165618a46dc887e8e6710249cd460184962d8c43c8b6b0e662d7c4f48b6711fe18024f4c24b1ebd1cce1258b630c622dac4f48733049636ba4f4cb6b04962d8c4f48b3f1a1e21e24f4c24b16c62d4c47a88cf166629741258b6306fa35c44f49031000e319e70b88a894bb2ccc1258b6306fa2d4c47a889700da01bc0278071009a01443678b490efe024c047809504a63fbc10b81f7003a267c52e83e3206227a474b8d44919f092c467464b8612001a125c24b1bb1141667a87be849714145a9824b16ce11e45af88e30c951e9e36591088c9701b4037804f00e2013402886cf1692092c5b3847916be1f8c3bd909f14ce38947198ace8a0b317442e8b6b04962d9c48986cf0b762d3c036806f009e01c40268051169211e45af87e30ef6024c04a8c3511ca425459f424b8496281477c424b90c22d2c1258b5f1ff601b4037804f00e2013402886cf16921dec0488b430a0a2d4c3258f231aaa3e0a282c06d00de013c038804d00a22d2426c8093011e025442e8b6b0fc6427c61a8a67169e28044bb955f096e1412325cc671685093e3f18c34849738041258b3f048a218c59b864b1686012c127860518ce21840878b4b0c2e2caa127c06d00de013c038804d00a21b3c5a4824b167e218c59b864b16860874036806f009e01c402680510d9e2d243c08093011e2184a2a8a07135a3e5c0fb824e8c97024404a87a70c965844430885d16a62cac5a58b6b0da2236435a424b84960d8c567424ba04a092c8dc8863166e10b46ec424b80da01bc0278071009a01443678b490126023c4f380031f2e218c0fb8b37043a092a567c863166d2b06481891916d62d7c3ef915d1cae427a3e4c4bb0bb51b3e66a86cf11d22d7c4298b47216e2b0446988e111be235459f8b5316ce1abc97c46cf95823c2c5a187890f9207dc027807100a201bc026806d0d9e2b3c7098b5f0fbe427c53380031fde0dac4368b369c27001c4288855216e2d9c5998e171db523a647488f711ea40cc5b347c98f922ccc70988cea0672cfc84a8b52a04b236c6ec47c98f92335253fc8e51bb11f2653f8b67009e01c4028806f009a01b436787c894ff29fc4698ff31a1a2cfa810ce17115529fe8128a7f204140c61eb84092c0e2cfa812c35906fa0cc42048b3ea043408453b89c30ea21d3425b87750f1e42d2810c87f1c3a1e140038b431cbe2d7a7f9c8ed20422d9a53fc8731fe61eb45a18a6b0f1e0324ab28a7e8f5b188431587aca04323e447b8b532b8a2d7a7f9c6050d9e3fcc5b38337081e35cc0034ff3809e01c4028806f009a01b43e4cacf0f923f7c5af4bf1a57e1ab45f84fcf896e42d2367c6cf16ce217c7afc85116c53d461e6829302b23d040044ef990ae2d1a75dc85916cd3a6e5b38e0190b22cca3c6c7fb0f811b3e3c6885f16c63804367921b1c2e144a367c74d14b655943a595dd0d9e15a4a218ed51db5296e88a8a5a9c03217c6d7c87916c5335642f8b6298cf2d4c3078c5d90c22d2a611c0cd000d2b064328b6a93c3186430587ad968e0334595478d8eea1e343c5878f16c62d0c436886b166e2d2c1b5861516be2d8c04780950f5a29dc6b889c31fde3f3c28548cf90aa2d8a43cc85516651eb670e88d311d2001c6958b668c6321445b3451390a62d1a0fdc2c903f505cea62817286bb0a341e94349872a1fba195cfb5194507f6035920f1b5102e600380b906ba07f444082478e961d3426582010416278403541fd817219041ae82472c3102e642f800703fa31d405c8c5d06ba319c4308c450f46301c560874d0e962f1c6118201041612dc26184cb2c521de40358e9b11a603144e185dd148a3fcc76a8eba83fb001c1ae80b908f231ec0fe932b05f30e9c06690f7242a0cac115c5df0f5a3be20fec1fd06ba02e48178c0f08f231ec62e8b8d1ebe217c1ce886110c608ac6228be10a26380443c93e117f107f60fe82f903fa0d2423c835d017231ec1d385dd0bbe15c436087ad10b20ccc5e3434988f231ec17c80cd26550be623c8c7b265608ae1ae80b9205e218443182f883fb0d7405c8ff30bba0d246a785431ea22f1c067806b10be0e7443181fd04550d267f980b90bba0d7423c8c7b10b22f1c067908f078a492c46793368173217c1ae80b9180e2f1a05cd025000e19241a48bc710c602e21a4c0070692220c95c434998f6218c1ae80070c8a19241ce8c5d0c0a173466a8c231ec62e3460781c518ce35542898c508173319c5c68be10c0a31742e686310c8a33546119021147e278c8128c0f1ec6071442c8d9f18f62fe423c80b91b5e1b1c1a48f669d7731746288ebb225d40968768859255e31ea810c4d9127a3b826d3c7811b4d406e2dc859b1089128649184a09fb3202c131880900121d347ec875099672c7c56b8cb29a0f341c2be4feb8ffa1f027ecc90b03a63f640028839106e2e8c3a187450ba63faa77bc79f1ded3ff62c991c50ea139de1af8e769ff7235c6ecc85d16d5369e26c87ed21e11eae0028b0a8d87246c6ae427380d2019436141fd800a11e41ae8645205e4fb46078c5d062631ec3d48be110c231143d58b8d0c2603841b28e01038a2fe48478bc71b4e107c86f90390bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x125c1098239166e00cc4678eb313cd18c647589190c6123ae318824b165e1e7c8f38d4d04962cbc18b8c952c050de61258b2f0f3e234c47c88df11d62cfc5b58b6706f20c5c9f18d511bd524ee35690b2919f08e459b803301260244216847a8d9f190c64f46019c2e17842658cfb066d17ae3d28c96892f125c59d85eb0d9e24ec036806f009e01c40268051169208e459b824b165e18045a5886716d610cc67a89e88f3327e4599460180da01bc0278071009a01445a4877d04722cdc439824b165e023c04a85e509b2215430a88710a122ccc45689fd1f0624f48cf8ee116a6180459546cf8d9e2cfc7f988788d9f23a45ad8b5e8bd721945b585eb11ba2a5a2f5c86b1696125c59d8c95168618542f58a6f130117ae4328b6b04722cdc4358b4b0c2a2974544882b16a610cc04880930066279c23d8b3f1172092c597808f012a33147c685eb130229dc4e185090eea346c84a8e9a892f092c59786cf083e233c5f88b3f087e1104221800916d6308c24b8b431a1a2d7c67a8b570f3213b43b98a5d0fb63b72686c6cf119e107c5f88b3f16b721443038b66892f107c5f88b3f08862dac611843f0882002411c8873092e2d2c4388a5d151246345a78b5b16be381c3184b5ba2ba3d045ad449798462fc459f803304962cbc038806f00da0144026804f10d62d243be8cf510fe2d7c5378a79062e330c73a8d2716b6373c75b84970b724efa24bcc2316a63dec4288d610d8e125c5b34bf180662fc48dc8a5d13cd2fc647c88ed11ee2fc2467c007119e2d4c312893b992a2d0a467c24b165e32545a1862b119d1b3e367893a99eb024c04a87770fc6420a49dc93b192b092c5978ac1863e001a24bc497169d29766d28980927700cc5a1893b16a6189452e8b3f11f246e44f38da510fe1df43c18b57152f384c5af4a5d92762d4c5a1862510a22d9c01983f9079e03a4469891912062d7c5b58a5d0f062d5c560887f16b629bc7a88cc31ac22d3a52ec033012602543be887f14ee1f8c74f493b9686325449d8a5d11da23dc54b4a5d806646e44f38da510a221fc5b3878314b932561258b2f0c4218ac67a48cf992a2caa367c239166e21cc4678d0d085a2cfc0038d45168618943158b5316561b3c767938e9a8b092c18f8b2e9a1b092c5978b6b10ce2d2c30886190c162d4c67acb2b168e32561bb88789847237c46a88dd17e32d4c54bcb6714bb4a145af48cf919e29e41258b2f130223a44f4cb5f13f221e24f0c14f00d52606019824b165e21fc42a8775145d233e680824b165e233c106887892772cfc3678630919f092c597874d0ea21dd43d28fce8e67190c96980cb14f91b3e48d91f2847308e443c437991d6237c5b38d3916d508e611c824b165e001c10689568473092c5978d7500662cac048808f0472092c5979181015e04544c089c300e201bc0368051009a02540278b4306f221ac5a4877d0a1612dc75344478d921b447c14379965621b45a182390066092c597808f00e201bc0368051012201340278b490efa55645038985022a02bc8c0423984722cac30c89e88473092c597886f169618443058b5306ee2d1a019c03316a608e459f8367166e0de430889e886f30de45af8239167e0dcc599824b13f22cba1bcc239167e0d9c59b89e906f208e459f837316660d9c59b803316a623e41258b2f01220254368871d148a111c3c18d7516850de611c8b3f06ce2cdc4348b6a8473092c597823916be21445b386cf12062dac3998b3706c20db45998b2b06f21f8c9978b568e67092c59788551666083439944479d2e111a367c8551a1a2cca223c8cf213d08e643c8239127618c211cc24b165e0d64019823916560db459b8631062e4cc42048919152e128c22392f4847308e459b885116ce308c998423996d600cc5a986cf04962cbc6ba83590676278495f8631062e246454b84a328c6073c2e1823893c32dac0198b530d9e0cec1258b2f062e0d644288b670812246424d84a329ee518c0e7856f047337f411c46cf849634a4597403380662cdc1b38b3f212a18c21bcc8dd04962cbc6ba8b430f06024c04a883314ca330c65c80071d9e2cea019c24b165e1b3c595837906fe2ccc0198b3e84131e7c6ad40338c621ccc10480328d9f1b3c43c48cf8fc621b45ab46cf84962cbc300c377000d179e3d28c9486ef033492c820925a5092e1258b630bce0ddc1b5837d07022ccc59b8b3f1656233c5a586010c0a182c30a861113c22d1c5a18b5317e236fa300c8cf1696092c5b185e706fa2cfc3008091012a29745a988df0da21c745228e9710a61b3c5a3885116be35945b34a5d84962d8c2f3838116560ddc5998853168e21442738b668d9f1804036806f009e01c402680510d9e2d241258b630efe024c04a87e31065233e1258b630bce0dac4378b368bcf092c5b185e7119e18c22f3c60100da01bc0278071009a01443678b4904962d8c3bf8093011e2d7c46e87e3213e299c53280031c4a3694661825310fe087459b92090ebe179c4f4c86f1695233e4678b3313d257145a949e9919e2ccc300806d00de013c038804d00a21b3c5a4824b16c61dfc46f89e91ae229dc43f80070c0a189470b900693d318041258b6311be233c599806d00de013c038804d00a21b3c5a4877f0126023c1298fef043a07dc59b8733167e27a481883ff13c6) (ReplayFast.packedGroup 6 0xbc016803109ce4c5c5878b0715f24c6a125c007061a2bc4066837915ea043458f802f005a10b491589d1139a25b4544839d161e378c585818116464c5c8328b070c0a092a0c0c10d03010e76003830d06ee2bc21bcc05710da2c4a186c10d0619092e01680310be6462c36887ab164d043602b885f1625015e086824b00ae2c1c0158031163e001c428885516462bc470b8b3126322bfc574877d0c5614cc52a8d010a0e12dc4b3432b8b82347a125c10d163e0de4125891b049d092e587824b06562bc40868b1f00ae2c1c4298b030c5e326470b824e84970e9c1ce810d163e2bfc3128f7d049627f21d3c10d163e0de458d8919049d0e761bc832b15e2043458f87750efa1dfc57f8aed041a0e546ab8f03257d0de61958af1021a2c7c1bc87750efa1dfc57f8aed041a3474003437995f6043458f837915ea0d9c017802d006249443b1437980ae21bc583432b821a0c3642a8b1e849733fc299410d80ae2184583405780ae2c9c42e8b1f049e04343be8aff0eee2c6c02b8b2711fe435a0e3cd1d04163b5202bc10d00ae2c7c3bb877d16362bfc0a5ce5f000d015e0a58b0b005a00c436d85f5144e338c02b8b1b08f22c8c086800710b228145788aff180e1e04576410d82962c2c017802d0062043458f81c721e617d20a5c14b163e092c587861123ee052c58f877d15fe0cac003424f90a22c8a125c14b163e092c591824f061a2bfc30a91f6861b052c58f885321162c0a16cc96d0bd9093e3bb88cd1635092e0a5818190a22c7a0a5c005164e052c3aa802f005600c44bb824b0c82557c34d84b703022c6c3f1824f15d20b643b28a551a02326457f86170a0d0be648985ba85b31de464c8afe849f052c0178b1d10c63e3c5788af515f60d6c34f418192ee1a6c23c8b2303022c7442c8af0830325dc4318af51ba20d6451e80af0bca00bc015802d15d206045968afe830324744bb869b147a19042e090e51b9606044f990d284971d544bb8005164e052c0178031161e1b441258a271456260c67189d3151236b458b8057163611e4591824f11b22ba40298613083e40240028b27005e00b40188f1f1cc62bc41e28248849f19244318af5127e250c57d4057805e00c402b424b800a2c9c58786d1005a00c42fa41c78db6217405c414b82962c7c3ba802f00621e6c3d08b1b038e2c3c50d824e838f052c58f87a115fe1e6c58d87a30eea00bc016803110ba071c3f1876514aa25b41258b032b0a2c2c36d85f4849f2bfc3078f7c849717943048c8e82971dd4086c02f005a00c487a860b16061864574861515fe1814264885519422bc204ac1510159024ea238c130c423092048c54f1775023e3ba874a80e30a54146815502961504035406f810a021c2278e3e80db3574003404f8492013c54489cd10b2117a028c88f1885013e65c87d91169013636486131e3d006601980190056334a019c03316c60b640498b4f12ee092c026908b168501360498b4f00662d8c16c89770496557c25b8a3d015e093c1bc8b4b00da01bc0278071009a01445a4808f0122025426c86170a06281c4c2810d01c22b3a125c03316c60b64049851316ce3e0c127837916960c34036806f009e01c402680511692092c5978b53088e184c7bd8a3f19862a043ed87e316be20643188b3e8127093c1bc8b4b061a00cc5b18091012a024c5a984470d6a2b3a049c03316c611740198b6310ba2dac049824b165e0be45a383a716be37441ce8798874f00cc24b8b62812700cc5b1824b165e1dd43d4809285f300cc5b18acf049e0de45a5860d00662d8c42e8b6b061a038442d8487166610b40a28b3e849f2cac003803316c637643d6803316c619241258b2f0a260e9c1278b5f123a0be43cc424f80da01bc0278071009a014416c8b490066093c5b143a78f5a00cc5b1864904962cbc1d3889526a21dd4049c09316bd1eb616c803316c6092c5978b4f1a661e665998ebb0a2700cc5b180070a262d3c87186bd0d4a1e64595906b0c92357c94b90651f123b04060479986f22d2c0198b630a262d3c0038dd512262d4c8718b3f1f0618c674c8ace8a27001c0198b6308f22d7c24bc06d00de013c038804d00a20b645a4849716d6093e0498779140a2d0a049c37916960c34036806f009e01c4026805105b22d240498095049d0de6019886116c50c360198b6318ba01b4037804f00e2013402882d9169200cc5b1837916ce11e45af8a7f167e125c5b588e316a6092c5978a1d16861de43f190e3169e0c34b078b46892f00cc42e8b6286f300cc5b1837916a623646ec437980662d8c1258b2f204a2cfc7fd8b5f0f520e8c6e8800685b33354019c24b165e2b0401942399946001a019c24b165e2d0c42a8b33041a08e45af806d00de013c038804d00a20de45a4877711d2125c0198d1b0ea2097c25b82d91a3242d21bcc24b165e4cbc43c42d984962cbc10687ad066908e65ad8631167e0de41258b2f0f3e125c1098239166e00cc04980910a262dac16c841f08f6279c4e691db0f31144e5ad8631167e092c597879f0a2628ba16cc90b05b22f244018fa10485233e6a884728c63234c1bc824b165e1e7c24b8239167e23844768b6b16ce0b64559886524d2090a289c497042608e459b88cf085a4cec4f343798a262d4c1bc8631167e23ac5b5885110aa2d9c9878b3291d7)) (q (ReplayFast.packedGroup 6 0x132c77d82730e9a01ac15e960284e705f40a9814d1e7a128c16d8466834f05cc35e804f10ba05749a3879b10c2217c03185d70e9505ce35e804f10ba05749a3879b10c2217c0318f6311e2234c2ed85dd112a4c8c1cc903882bb218442f8063147a557c320958502e64c8a027c86110be018c027955f0b7605749918641147a56140b9c17b1a9629f493480a882e3217c43085bb29da018c0cb80090526034c51e82f910ba28a45cc8d791e2e3f343e08543053e18dc6eb80a882bb013c069885f10c216eca7680630c82557c51e82f910ba02e44318a052b0a132c12390990dc6012c55086370f82207c78b82491b562164495810f0d1d034e430885f00c61904aaf85bb2b0a352c2658f97048e1b8c550817281572814031404f90be21840318a0501a6013c35e886110ba426410780ab27761d2a055c15d01a64264105804b0582081415c82bd041e01a402786bd10c2217c031885d0172218c04584c30ba6176405583d3015a05c4b018885034e350c39780fa834f21844318e5d11e224ca0b8cf25276d02ae0ae886110be018c2ec85d30986022c06990990416012c10282bd041e01a402786bd10ba218c05594c502b605c475e83a5026105c60b89603123e3a4c42c8e1e82bb034c84c8205057a083c105804f0d7a218442f806310ba02e4431815d01164c8c26180a902b6177412488830c92269c49540d3809e1af4430885f00c6217405c886324ee069c84c815d01164c8c26584c300d6205c0a88153029a177410082491106222c324892b05ba034c2338f3c834f218442f806324ee218442f80632132081c0ae808b2646130c0a88a4882bb38443a5404f90c2217c031909904e649dc51491891f7e150c035804f019e081c04a81510e121452027c86110be018c139927723123efc2a18a29213217cc025806b10ba02e44318aa104221f041c98249009e14540ae958d015605e46e78a331255013e05c87db00962c143828709034e11e4519804f0ba22ef21c9d24b02a612c428c427390c2217c031909901d22174431820b041e0af415c820505821f043e28ccb20d61f6c7348ff701720924219827313ae3c947114273a04e0e4c42c827306c62ec21cecbfb1d322de2074c85d01722184431885f20b2125c5ef847917b61f8c0748249081e018c87186bd05f237541ce8ee511022a3c4a5947f21c6357c2a8440f90ba02e4431849717be11e45ed840f0e62238c84a8bd4881f218c4308bd110ba02e45e986db01d2416424b8bdf08f22f6c42f88c71512260c71285cb17aa244c4978bcd09b21de4b068bd71a562f3a00bc0170c8a103c67d8ed51b51005e32280168b97218c5e9886117a2125c5ef847910ba02e436d885f01d2231c544898320b2467c4978bcc81d3218c24b8bdf10ba02e423c85cb11a603a439845cb90c6125c5ef847917b621845e8905910ba02e40038a05196e2f345ea87d92905163e40c902f07460c5c40086450e01125e43188610b1e1f645ea849717b6001c42e80b917a241645028bcd0c1e172c5ec85f523321ffc5e987bf24661a1c2949245144517d643185cb17b2125c5ed90bb000e28145e6879b0b1e2f544308bd120b2217405c8fb70c1617d460385032aca033c3538a392b3e220c2ee460b8c1e2f4c54d92330fb636022fac86315d517ce7e2820b04021c24339806b018a02b22e5c8630b1e2f544308bd1000e28145e6905910ba02e43f68e090f022e446038aea82e7218442f8ecb0f8216ec6e7817324d225422c7c86315d6218c24b8bdb000e144e32089f10a071e6c5244497800e218c4308bd120b2217405c88d7140a2f347918bd50c8221645d68c0713e2068c53e8b73041e2b3484c8bd2873f1e04682427381722bbc1c98aeb04e621645d9439390b22e3a139d1cf0f02087475c8ff509b2385203cc91d0f3601e439a81850e4a42e40354079923a1e6c1d4839f112a11e42c7800905c61d2c3a6839304e601e42e5439390ba02e428980ff06b221843ed920f0582390c1c98ba917be31949188ec287270d6442c893507250e7e327804b123a218423c885d010e16a40e8839f092e222428187410b763e5c3a58aa1238a1f122ddc69b00c514ce42c8c428a272ecc42c8c208a0721c4327804b021e074437781b3036206b4096829f1cf5125e0e8891d0c9e04cc24b8894873f074448e864f073e57c40998497906e06c43a2445f87e626d222eceff0e79111e10e8ba8878b483c87d43a78db613921c4c1ad07110e765ea8bcb11f623cc5ed847917bd0e463bf8c6086f3073c079812e861b0fcca9442b785ae0ada127c3f31221060612784050301093e0038647019a4c7c26285de8497004c8d3416987760f0c0b4901e83034e940034149814e2c22086c6f10dea002202bc1db17cd00ae0868b1f0056093a018c0c502920632017d60311560c5476a402b821a2c7c003802b15f62154578802d8812319a015c10d163e0de457a83670722001c018810d163e0de457a836700ae2c4c017802b005a273c6b8818116363f7c72f81f715fe1e246d941818062043458f837915ea0d9c017802b0f0a382a018c00703022c8c576803115d2043458f837915ea0d9c02b8b13005e00ac0168855068a2bc44e88a6b041a36d408880af0c0100c60868b1f049e092c593800516160c34578810d163e0de457a8367000e) (ReplayFast.packedGroup 6 0x2afc61d8bff187e2edc502842d24a61a346098b9b0ef23b7c3d1890709a61bc412482438e961d34265820b252e4a920eeca0517f5073e71d8bb282e70fa48be4171922a01b20aec2ab0601051612182e7108d0146028800681a7172c16d4079843a0d8c34f4051809e218c42f864100a22474502879b01a605140ae82610e661d2c3a6926909860af4060884700f217720aec14501a601443cd891d0c82091c1d44145828a281402884790c8203a44308863194e40bc0ae810f821e2ea20aec64100a240bc4318ca7028a034c50288611bf10516069805108f2217c1e840d38a260142055c2032a3d0146b0780510f46091a028c85f00a2217405c8863028a05c40554063940a217c9b8885d009e03a405c886100c60574069417180a22174999804f140a190407480b910c627c40d18e6514fa277c03492cf041e130c8ff833100fe292457782bb13ba3b2c1098ea51fe9051602886411112298c0a2415d843a05720a2c85f10ba02e443180ab8d1e21644264051809e03a442e80b910c2218c42f960f00a20e641d183a5140a02ac3418c65039e4f9c3ed81dd049239fc79a40ab90be218442e80b9009e2814031937101d2043c0b980ab0fc630fc0758f551839043e6218f91184102ae42f886110ba02e40278a0500c603a410e937115ce02ac0ae92a680c72e6c0a28b9d17422e945b78acd172d01460318eeb0c82248444a877510ba013cb0780e901722184431885f140a1e8c025810f00a205cc0e78171172e2e945cd8b9d159a2dba0e7cc19187631245c180e10c2e2a620b8c85f10c22174074804f2c1e190449088950eea28143d188630172018c025810f00a205c40b9c0b9162a1a0c0e7814480a301449ed40638c82248444a87752c1e013c074885d01722184431885f00c609140b98b150d060874502804b021e073c62180511d1a30849188b8b0c2e1c820e7c21d017258bc46b86db01d630749b38617296222bc390417380c6091442e804f1242190407480b910c2218c42f8a050096043c0b88c191876312426d8b8301c2185c8ca84e51532260c12487db1512436c79a4171940a22543ba804f01d2217405c8861043a034c0ae8c3f18262df43f18369007a1d84074885d0172295c67189ad13a62a2c128825301ea22dc0fb82ed0492107c3a8849b09960fda0aec6db242e30546258b7f1dc21f8c73540d3940a0914074885d01722184431885f01561f8c61f80eb183a45549b380e106d200f430b87571cca25ec7d740ab843a4ac2031d60f0c82013c074885d01722184431885f00c62e945cd8145173a2e8430d8e2b151228144c1804b172e391c0878b6e80c719044909618809f217405c886110be018c02788d302ba37540b9864101a64ccc055814507460fd444a4145974a235c5d440ab82e6218442f80632b0a05740b980d3009e234c430885f00c6375442e8683048a02acad19333039e190451e80e90172218c44a9093028a0d646a986c722aa05c446b87e326be48c475c43f590be2184031958502e5073eac28f8e82e7013c469886110be018c0ae8dd510ba02e49a38f630b1e077c0b98649074a23c4b088723009646647ad808b0012176c0e7957b202e49da0efcba911b22e7a0b9c85f10c2018c027885d017205cc46c8b81110203a44308c3910be3d54629417390ba013c469886110be018c6ea80e918ca310c9bd8b8b043a02ac61087811c8e289c671833c8157217c43080aa82bb013c430885f00c603a442e80b90d7a05742dd93471ec621e481781df1886316c9bd8ba907ea2e2c3098a0518ca30843c0817283bf1af4027885d10be21840ae85bb268e3d8c43c902f00c603a405c886311b230e45cf91050c6a295c4e981df11620d1c5c083f58f3623c21a3c0e106d20d1a0efc63519c62a2c42f886102ba16ec027885d0172236462a884318a61af49a3806324ee3d8c18a86a31a6a234c07488bd09f2107c12491f902b20fd40ef4635809e217405c88d910be21840ae85bb0d7a4d1c7b18879205e018c43186351103281460b48798d7a013c42e885f10c205742dd934700c649dc7b183150d46234c44386452c0500ce0198cb2907f00cc7f6405b80663dca015c02b0066016a40cc02b00663962401c02b00663c6a400c02b0066456a3ffc02b006629ca3d6c02b006637ba311c0330056188a3d5c03315590096015802482af00ac0ab44d7805600cc26b4227805600cc11347a9805600cc50f47a1805600cc4c3447f805611fa355c0330d551c2e01580330e151e66019933e8e8b00cc4bc473580664402398c02b006630c2392c03319091c260198cce8e0300ac0198ae0860300ac18046f1806620fa373c03300561b9a0cfc0330056067a371c02b00663322368c02b0066453a1f7c03307dd193e01580331b2118c6019802b21a918860198b6c8c1b00cc0158f7e8c1700ac5a645f580563d822f9c03300563e9a2e8c02b1271172e01589308aa300ac0198cb0896300ac0198964892f00cc015896088cf00ac0198940881f00ac019895a80ef00ac0198076872700cc4ae405d8066017217cc03312b10b760198cd085b700cc4aa429f80662da2139c02b006628220d3c03319d105ce6328c431842500c5c580e11951057635e804f11a6218442f806310ba218c502815d268e3d8c3cd88f102e6222c0d385e12646))) (q (q (ReplayFast.packedGroup 6 0x6f40a382da802b001c00a802910be31940288c5b0036217405c801727da218c54a89d5140a3082014c05100c6001c0148cec80c7001c00b80630052447a031c01b10ba03a405c885f12862a244c180070052018c42c8bbd233e28145d940638052013c42c8bb8805300a4003886300a2217400b8861002a3a4c00d804f01d203ac0318ced0b9e447a075c05110ba005c00a801b27da03a405c885f16ee2e0c5c0842d13aa28141ce40638646006c028885d002a005c9f6804f01d202e40708063140a03ac2e786132316260c5448c2c81d703846018c17085a3aa2031cc470b9e300200dc05110ba005400b93ed009e21847b380e9017230e47588bff0eb22a3473a801b16fa386c9a98627140a304a00dc861002a310c027805110b22edc07f8007003643e4066822b1d0d005e003801510c2005c621806301fe0e9400d81a3254d018e00b806310c22df400a8c4310ba02e40288c3911b2013c758885f18763d9c61f804d125e304a031c861002e005462180eb00c619146fd406381d6218400b8063176e0144130865481d7247c430801700c62edc1cc817080c7005c43080150a6501363f18d471f85005e42e804f002a218402880e910be005c03180eb18ca316c0ef88a517160bc49188049021e01341098a3b268e2b9a0efc051002a03ac031885d009e2184074885f03be24bc61042f1802a216c5028c3283bf316c63284fb233e260c54482f1021e0e8c81781df15f90bc662d83a503be3c3457e41df91a64d1c0b8c79b1129048e145806a81d7216400b4063802e013c00a8859189d005e02780171772018c130804f002e309c00a8ad480c700540278c4f10be0144623885d10c224bc5794017802a0144074885d0172217c00b812302e23a3400381df1fa233c407580630fc619245c141df80a2005442e9347009e21847b380b910c6217c511898313762a244638cbd07e64a6a0b8c85d009e005405c805102464d1c4308f67116a2a244c180e902e21814003806319e2185c440406380a2005442e93470732217c0d18b83180e018a0d1d2151d9e033456f926482e32174027801501720144091934710c23d9c45a8a89130605c400390f9019a19247e38e8682e32174430804f00a23d9c431885f125e27da091c3990246454432280068247247c1cc885d009e005443080511ece02e4431885f02e2068c46c8c65184238ec4c18a8903be22f420f935f0f360fcc1e788950a6a12740918efa83bf2174430804f00a23d9c42f80150172068c46c8c65184238ec5138ce301d2500c17881df0f02087419e42f190be163c00341a3802a2174430804f00a23d9c07480b910be305c0d18a2719c6301c62984d9207e077a0d1cc1705e2314a0b8c85d009e21840288f6701d202e442f817118a6305c0d188b51512260c178ce47069636f45c041a390ba013c43080511ece03a405c886310be1f6c42181a313062a245a888b907e63adc86d841f0a6a0f3c40b80a90a821efa0d1cc1718a6391c1a58b810b1e068a0b8c17110be005463288571856098651c850282e32174027886100a23d9c07480b902e222d454489831c7633c45bc8dbd000d05c648f839910ba013c00a886100a23d9c07480b910be1f6c0b88c2109821a1c1308a2314822a1c678882b00a62de4124841f1d9e0fcc24e8f39220d0986343885d009e21840288f670d1505c648f839910ba013c43080511ece03a405c8e3b13aa288c20f84331376092465d830d0fde0fcc09b83cd0cd607c415c903b0531005e42e804f002a21840288f6701d202e442f8bc517762ef49d78687002e05c45d98e3b1446260c4dd8a890cca18ec540852903bb37c45df417190461a1c27d961116e2038467886131446260c54c8487200626ec52187f90876119c33282f11432393a00bc05110ba00545e2885f177a2eec05c8bc11e462ecc50290c0802b001c431847902e22174430804f00a23d9c05c885f1ec6304454489cd03ba00541308247002e3b3461c42478f2e30ea00bca891306091c23c89cd002a0924431886104c22e1c547894b1c4a217407480b9002e1f8c1ad87791c2e34145be88a906ca0f5c5ac435b873a304a130ce87256e43e200bc47900a221844318016848f013c074886110be2ffc6008c05233e33c45fd8b770c8a322495c41dd90c611e40b8885d10c2013c0288f670172217c7b18c111512260c074824704c210b4a6f8c031c760772130c171048e218c23c885d10c2013c0288f670172217c7b18c11151227340748ebf04c22b1c6298bbb180634fc689916301c608841118621140a3b7c60b426182e2091c431847910ba218402780511ece02e442f8f6318222a244c18261180230148cf81dc84c3218c430804f00a211e475f8171048e21747b380b910be3d8c6088a8f12962a3473a8a89139a03a41308acb18922ef48b1835b02e6281460c860f224e3a0c7dd8701163109864318861009e014423c8ebf10ba02e43f18f6702e2217c7b18c111512260c1238e3b01d22734547894b151a2a2c5028c151c462adc929916311760d6c34682210446038c0b98b970c421e8c3a584b704c21e6424b84ad0a560b6c38085f084c3013c60a885d10c201447b3885f0aea16942c391c50a5e525460d424790c611e442e8861009e01447b380b910be3d8c6088a8713722a2471289cd01d2) (ReplayFast.packedGroup 6 0x4e849398bb309921e940908b70846b21cc43f886d0df906c629480130d922a2400381b11cc208bc52189d910aa08d41eb83f91aa22ebc26586b70ae634e42cf8bc711be46bc45a86610fb60f0413a87b90f862efa11ac0131512001c0d88e61045e290c42a8607178208d447a8bb31d2a2ef47158d67178d08d642a8bc111ea3c44897422f805a001a0d8c529000e08d411781b119f508be11a8013045e1a0447c846915121b2442a8529000e0a3c6f49393178e4a5c45a90b70fb61efcac1428f845e15640098689046a1b2442a8529000e2f041478bb31d2a324c17a8ddf10aa001c74a8bbd09920f5c34088f908d2290c4b184cf061a02343d28d1d02421c545b88a25038a3cba186c8f908d2299c4f38b8f1ed61c4a17ac4c9063e413a178c5810afe258a147ca8900261b2442a852904ba16043f4852f16ca2f1c5df815f177909765218471037a1e0c5538a670a521cc43ed87b30f7e2efa11acf11045f23e452180130d92215429480070e321c5c0e2859f0aaa15dc1178b711c2e08dc76d422f91f2290c36487170b3e1c640e181b71462199c09b960110aa08bc11a825d000e3b542348a8914860a3c5e3925d252e132c512428f800e3b542348de9178243f45d984c90c8e28942f18187082509761eb8aa70542100415d82dd175e154421185f30f8a2efa11ac855148623e438c81b7045e2a9c38b859f038658045448007046a0a8416e855105a62f1c6f58bc121fa2ecc2648e950c8e0bac5de8c930fce3de44b184cf1f0908d676a823500d608de2658572846b032c0c6422f800e385c6bd80cd0996180467d820f28bd055e5378a79198639d416981c102ad08ae47a8e490c4a24da101c05d0ded07fe1dd866104e500a60e2837f22c22882009c8550a52004c01480070d4a19f409b86750d8e410445081df03fe132c2b991452ade4c0c2c690390c661c120ffc005178e001c35288a111a641ac1eb93b3252e2ec492e8baf084e3f6a0efc0071db606c6265811c8053004c42a8529177200a408ec0071c2e176c2f080cf14921d441078207065e01ac03f88ab0ae63e1441e850f0e6e162c2e44029802621545dc80071c2e3862009c8510a52313c0d8867500262144439938f000e1b1c0d881df213208345d4811d03fe033c01441ff90e600149ca800710a24e3c2ee85e10c0a13242658c2100d63d7487f8c0d11720df4336411d840e001c19683290bba178426484cb098601ac0a88095031a17ec08e872b0cb1077e0d88873271e019401441b190e64e3c0d88006802721cc002939510a24e3c003841f03be004c462935f07063d7401486a324ee083c9d84029800e4264524820f01163fc47da806b0bb615cc3938d3a802700a4009857b29b6462400441df800e19d40d8d277041e42620cbcc430c5a316a00fc557003d013e775804e815721b4634407d8f4a071c0464029815600a426591fc805301f40cb80ab03624c8c0ad815300520f341448a1280530d34014407d832e02ac0d8932302b6081c1984029832e02ac0d8932302b600a40ef80050d8e004c03e820303fe08ac866833101121bac2cd8597275a08bc3b9821308d6107c24284891e8e4e5403a88b9151227344288b8918822e9c1a38bdc845707bc0f883cd05ea10fc0458eed001107fe0ff8348840700a4002887080fb065c05581b12646056c014800502a608d414783cd1cb60224009807d000a21c49e9820300d61314278822a846b004c002800908ca166c2cb8f0f10e208ae045877283bf001476780cd284236fc19b8b0103e238fa014cd87032e02ac0d8932302b60a3c1e686fb002600a20d8d2770d4619bc1fd81de8157065c00981b1046a1bac37d859b0b1a164c11b80ab24ee1a8c33781dfa2ea33ac03f40ab8112065c00291030bc246440ef80cd04ba2a7c3ca876f045602ac40b425d8a42011c0ff8331299e097425f4237846a164c2c683fb23fa49dc2b942358026002411a938b0bf253342ed83fb24ed08d60098009032e0014580869b0bc201fc14789dd046a08dc43841b1800a165c2ff800909e20f2c58041978026065c2618d8d00120bc425a81b10e950bc6339853f04c347f4a664197832e130c3a58f8503631db454f4197832e15143388a47259e50aa0cbc0130a2a19fc1fd94cd112502066358bbf06c22f62027c08118d5004e0ac804f032e004c86e83d524ee145482081b104c220340f8909884c305641e790dd0a861464448806a8027004c6658a29051a49da009c013009e065c0ac8dec832f0bc419e874b153e06cc0ac851505e20cf43a58b930bbe1144220867904c206bc0d2819710d63e1c2ce830c867b05640d98515035e022c261926901590c362e98f870cb10bc60ac8451088206cc33c851504c217542ec874b153e1e3c1788b9300960eacabd42f182b219e42ec874b0baa1a9c90f872f0ed2563a130c6a322ea083c8ff8e450bb22e4c3a7422b8cea41042b980090b6634ea0d1c3ff000e068c0b741df82b619f20d1cff102e3372494b416f800a001c9c781470d4a1afc9ac8403252e100453e84cb0e52190c7bb4147800e41ac9c7410f8fa21f3c16d40eb98b2310493c86c9000a3132074c3c1078605bc30640639ed22e9c8c38bdc80a3358c1934029801201f417089dc80372e244358c4101c23bd44e8896d232a3a5455140178386)) (q (ReplayFast.packedGroup 6 0x35c44e18ae310620d362858509096e133c2f08f8500fd057e0038751099621cc074938f10a2001c0d8815f257e4ec4a1d93a517be02bc0678b8b16f62924070835b0f5d057e074885118e62ea460682fb06fa001c43981b10ea2130c610938f0a521d343d7834d1c3a29ac066895719fa0cdc5ef8bf707ae480c55887b713c631b4661815f1ade4e521a6c0e900262144439852914de330c1a68c6d02be4e548e4835b90d6310a1a6ca791b6a29dc6b8837d0ab603a442881b118422b6c439938f10aa001c3e687b7069a02bc066807f171629ac0f2803d243a045400e81bf133e0be21a6ca7113720df442880e915b621cc9c7801319fa0cdc5fb83d7023a1f841e0834b827a188a1a4cce314ee2882069c4cb098601ac04f816501a5073e1068ba8836303a400384c910e64e3c0d881cf04ba0c3606786ec84bb001c26485df0c7e397c92041cf80d2001c2648e5f248218fc90785da8363214407480071d2a3194439938f0bd62ea43bf84c9002614a40e7806700d209741038501188606c4066807f1716328c7c28619099e144427a8a7d14de316c49e931a83632144439938f00d2001c2f584c90cba0974103850118863a546328ba90efe17842ef86810d5a18143238c5b161a13d45388a6f137624f4333931b231604dc0d8425d800e13243a841cf81d2001c26480130a521d4442880071d2a3194439938f0bd62ea43bf84c9041e081c0358501019e2b7462185e10c0a18fc323817f18b613d4537893d2636462c0d8c4cf01ae055e7c280ac823b10940a09037262103a642a8529000e03a40ab84c9023a35045dd415782ae064e00385290325055e0748855000e2eec35788a910aa073c5d9815710aa001c0748bbb1ada2f1c5b886af002621cc29490951a4a22845d88bc12a2e0dfc3c1887f14e229bc4dc8cc304ba4a5c5d781b124b9097600384cb0ae61cdc003823580d2019c53e41b18cc606c20efc6af1151073e42a80e91776001c35788a9000e21540748bbb0d5e190c2ed84cb097235b45e381df019601ac439843502ae004c2948d51252e0aec1a586630f8a073a0efc00711a623844558d511cc1073e6798855000e1b3c6b681cf178e1abc32185db09961dd47d18a89150e38946d289b910fe06c4455891b274239543c88473271106c61eb8d511ca60ef20abc0e910aa001c302887510fa04845d98bbb0c2a18ac3578bb716e2352c2ed85dd0d9e030426580cb1ada1d240358bc7115221bc4358d25212a0aec5d68813200254940fa41218c0a001c70b8e190bb503a642a88730a52001c38680e90c22189409093b515ee2ecc70b93188243001c3028855099232642ef8ed51c2e0baca9d8bb703be0302074c01310aa14a4003812103322edc0d880e9099218bc8378e950bbe3b545de82eb03be055c72f8bc082af215400380c116e23b54150868111a62a9c4118777046a39844818bc70d96055c43f886f09e508d6386887308d2219c49641df89d23e12074c855024214a40098199176e03a436581de81d321542948013024206645d981b111a62edc0748bbf0f7e1f6c11a8bc111fe246472887fb178e2ef445a877d2a3108d642a8bb311a62a9c42881dd116a077e4338bc683bb16ac3c18a8b151a3a5c73a82af1c923eec3eb868900ba2982074c8550a52004c0908199176606c44698bb7154e1c34439852f0a5a07745e381df12322f046fb87cd0f6e2a1c54689b91cea392423886810cc24d640748bae83bf21545e38bb311a639440ef886b1779077e3be95191e01077642a8529002604840cc8bb30362234c5db864b11fe2ec45e08e510f0614b4297887f04563694344825c836306c445141cf978e3ffc3c58eb483632154090852903322edc00381b1099635445d888f9114221540038fb1175e132c6a883d71a562efc34083b70eea21bc42a8bb1154e004c5d68c83084221fc5388da5137217cc33183bc8363001c450956b1da9069e38a87508333064c00341218a52001c09081939c2e077a090c529000e004c36481b1130617b4255857f0bde36947128855154e0c345e388df039e2f0409084690332069c74a81dd17661564344878310fe064c3ed87bf1ffd064e2d5878311be22d45458a8d1d2e39d415784710326041402d41a790aa2a9c06b8007177a324c800887f0ec20d6410981a7175a0d5c45484831ab9066642a81cf1782004c36481b1130636941868bc711be2a9c29480070bda133c7c284ab0afe17bc71286811daa0a840ee8bbd192638ec7158bb3150e2a3426489bb1cea0bac33387190e2e027c0cc81670aaa1c920eec6c9000e3a545d9912f147e330c6fb81dd1169073e0038d6510aa004c36481b1130636941868bc711be14a400385ed099e3e140e788a91daa08d45de8e3b17661e740e38e21171d08d642a80071fbe08d4105902b171d073e42a8bc711be004c3648529000e0d241a584cb0ae642dc2de81cf17790d2e1eb885517622f1c55380130cba4a5c5d79393084e2a1c4dc89bb077a0eec330827504e63b2c5df434987ae2ec45e38aa7000e1a0435b889f252e34ac5d79393177e109c5438347937226ec19ec27307750c3642a80070c9604845e08deb1bd23b541608fdf177a38ec85f8bb2824323d442a800702423a5411a828f8f062eca090c855176223d441185ed099e001c5de8c931c76) (q (ReplayFast.packedGroup 6 0x50c3a2918a82bf33049d8411d90a2316c610865d023a21a4428800710e64e3c066865d10da21bc573411d90a221cc9c78007019a42dc4fc8c65212229bc434886f127a3bbc71d8c4280cf00ac0748873275a21a4015887301d221440d88c2118b61894009865d023a2f7c1aa93ad248230849c7800710ce310c5868067028a178436090b718ca27e4223861e828b0514003406798862f7c1aa93ad18424e3c033806524ce2ea498f8b8b10ca3d54632414589964afcaf9806a823b21440748bdf005621cc9d69241036230849c78007019a2e2c4fc8865175231947aa80a590ce310a015c0e910a206c46108873271e004c003802b10ea21dc08e8ba9028a2f7c0af84cb098608a405780cd019e01fc5c5806b03ca00f40528c4310ce43fc95f82ee814b21440748b8b17be0384052811085df21cc9c78851040e4e54a228315245e0b0c7ef8c6d051231941d88bf6845308a49c780070986132c5ef8ba9184243ec62182ef28764afc1078207274a01ac5c581d9031a3d540a78c6510ca4e5436d899885df08a400390fb271e43fc58e886514a108a69c7800709961764907820f19fa50ec87f94731fbe219c813415f82be03a411440a592fa02944bd422990e64e3c1148006856350ec1d7415f90a203a408e8ba910ee21d4074870d056221445ef81b1184221cc9c78007163a17845c580af007a0384088915712fa25ec10a80a5998a24f40524145805603a44398b5510e603a49c78851005604745d48875036214a4003814505de0e0c7ae806b0996057a177c87301d200ac43490fe836f001c0db85e0828b4e3c4698c21000e01a4032820f12ae4ec47ef8b8b21fe319401e8751096e0514177884b2b4e17642eb90d285df30842cf85b90a1627f449e80370d26234436394a2806f116401b414597161f6c4338c21188648c41cf8da3208504760748873271e047468d879f16a9047643980e9271e214410688750362004c0038bdf028a483c1bb8b8b05de0474265806b0106033c606833721f633f41eb8c4317ee0d3469684211396198c7dc42ef90e64e3c003947304bf020c2658ea6828b01a49c7820d11a6001c041837728e601243cf83131fbe49a40a2826c80571c34074885103623084439938f0026001c015820d05de132c2618083181a0ddc5c580490c560dfc43f8a7114de26e46618cc5127a0e740cb8c4313e229f412f9181066e33f4ad38bdf07ae2fdc8ef842104260ef4136866310ce1e443cf88c72729097e15080e910a221cc9c78007010630341068adb002601fc0f2839917be0e8c12f89dd2a3e09d41458bf718da1084298852d0dc60f0a12fc00704be29221d1d1ff297e477c1098268873b03a44288873271e001c0418c0d17160dfc0d88049041a0d3405780cf00fe01ac0f280a50733533c1c2822d845a09a2052c5e501d221440d88c21171618ac56d801317be0f1c07086632196134405285d110310d36106918119fa2f7c6ee8bf685df21cc074938f1d4e00aa158c851000e065c2ed411d841a451a015c0e910e64e3c294811d005606dc0038873271e1784114d2cf241d057e356815e836f001c0678751041e483c035815f8b7e15ca015c11d10a203a45d481b1184221cc9c78529000e12dc26584c302be00ac05780cd0bb2033c2eb807f171613d40358a49040e00f41c08a7714de29e47ef89c3198636d46328fe120860454918859f036e219c4378747272a3ab49609122805704740af887301d24e3c4288007099612dc41181b100962ea43868c2115b6004c42a8229171613d401e838114ee29bc53c8a7b1ae2270c49e894b1fc2410c2aa85770b62285450b8a1912e20bbc67e943b17ee303415882a105ba3f7c0158c65272a219c91842b195b6001c1e2806b188605948cd805d092e108c15842ef90a2001c26184cb17523084439938f10aa17340fb820f040e26c457183c500d6027c1638c4302ca02ec8df8496845321cc9c780070c8608a410792d2845321445d48873271e001c4ab8cfd066e50ec5ef927b17ee0f5c6068e1d084229bc53d8cc51296376c8af847682bf21cc074938f10a2001c2658ba90e1a06c4610860510fa18ac5c592151eda03341c38397241e2f7c606820f1fbe33f419b8c6517ee0f5ca14940b08422a744e589cd0afe0bbc4dc89e7077a1e8423b411d90a203a45d481b1184221cc9c78529000e31cc0af87db069a0e64265811d0c0a18ac5c592151eda03344ab8397241e33f419b8bdf181a2fdc1eb82bb05f61f0c90187b918d9047643980e9271e214400383990986132c25b8529036230845d48c7302be0d342c08adb0026047405780cd019e01fc5bd8b8b09ea079401e838114ee35c44e18a49210e410c3d784ab10d6200c621411d90a221cc9c78007066a33f4a1d833706b22fdc60683d71c3a047417d8a7714f635c44e1894b222e4c445ef842312ae12c45c58a0d007a410c114875d1c150e6642880e9036214a46108ba918e6057c1a68750803f03a442881b1184200f41ac858110e64e3c00385cd105a0bec28585091cc2129c00f838313ea2f7c24b901d22910d364288873271e001c0fb820f040e483c58e8b8b0c5600f41c08a2114ee35c44e18ae3105a0d320afc0e910a231cc5d481b1184221cc9c78529000e057c0fb820f040e483c58e8b8b0c5600f41c08a2114ee) (ReplayFast.packedGroup 6 0x234c45492971aa2061c0be81831ae64d041d5867d0c0a313446085fd090d04e600a8949271d034e003817b24b6053a015c02b0eea04e4009801502e22fd4003802b01a61abc62c86a5189a227c76a81cd17861dd42948ca30e9a307caee820b18d62e9c3c38c711aca37ac6058c7907b2073a0b8c0070eea00ac0698ed524d2004c00a86a5189a227c35786b9039a2f0c651874d0e96307c10582b90986174c2ec8ba700960f4c1e687810f0e055420f88c318c631c463c886d1aca2f741d581e1026a006a069c02b0eea001c06981711151034e3ba852901a657743a640d3800e00ac009801518d622a41eb8bf511a607345e18ad70eea328c3a6874b183e132c20e8d510c6e0b040b2817d18164c8c62680d318b235b44bf891718f23104638804f084e1b6c8d08e35150e19841a340d38a5a14bc2988013002a302c0038bf511a607345e18ad70056073c63c88ff18e21de43c38c63174e08044368bdd1916108406983bb1372279423a8fe90e01034e13c827d01a5073e009801517ea2b5c2138b950d962a1c4dc89bb03fe50e20e6c1930055010e0098c4117120384605836518b203ac7388ac5038a33c435a8a2b0aee26144e986310085061635b84c52355019e62c86c70d9637d4626402b80561dd400a93451a3600540338013174e061460f878104b104765218a41130626ec2f78ee30ccd019e0158015268a1dd40038067036208e408e41b1819a0e6c1068334823b004c00a8c1f00564d140038067019a1dd45d387870f0231c463190b72aca4b4c98f80fb10ca24a207dd59f2c06379c2e1409586820d0c10a821901c6039401940678026005401593450eea001c08e8ba7030a307c3c3878118e2318c85b956500d6033c01882b1066900c69a28007216e559403580cf14d6004c294820700ce130c0e785dd036218b44329395012a41040e68031080e47f48f088c0812b2f745c48c4101c215f407d934123c202542438c4c839f001c1038067098642dcab2806b019e29ac358927702fe02b443293ad10d603ec46081af2869019e00390b72aca01ac06780670bc21ac40d8c86b0cb106163ba8238823b005401587750239057626c8460823b346c9a240e993f24d12050cde31c5234da033c00715ba2922015c013003f005463b401390e62144074938f0362308400987890f061df45d48c7318ca08347ef401381d22144439938f003e2ea4997885101d2007c5d480130056316c08e8b8b01422f7c0d88c210c4a019c1b6887f14de24f46788c43198621cc9c7865d18b627e44338afc814b3cac7e9401f803e02bc0748851036230840158c5b0c4a019c0508bdf023a2e2c1b6887f14f236d45378cc514ee338c4e18d7115b621cc9c780130a52001c01e8db70452045406e80d9038a0294632903f19b6133c2548f8509ae079403f40a581ba214462d8c210c4a0db443f8a6f127a33c466188730eaa0574052833f1ac24e520aec851184200f4122862506da21fc5378cc514ee270c6b889b104a63c641558467060227ec2d584e2803f004c07488510056316c08e8b8b01422f7c0d88c210c4a019c1b6887f14de24f46788185039e05745d4801f06b63192114c57f0aee14220aec85110e64e3c003820d072a30345a286810bc2132c67e8bf7066e10841eb8028803f03a442881b1184200ac62d862500ce02845ef811d17160db443f8a791b6a29bc6628a7719c6270c6b88873048a00f410e8cdb1c660ebc90889b1068a094c0ce84a9003e11a40ae41cf81d22144009802b18b604745c580a117be06c4610862500ce0db443f8a6f127a33c4621865d10ce3bba0c2c0e910a2004c0158c5b023a2e2c0508bdf03623084312806706da21fc537893d19e2310c439938f066a07dc10689b1175208744358c64823b214407480a117be21cc9c78007019a04741ac836b039e0cd208ec02b002619740748851036206145868c4310e64e3c00380cd00ce308462d86250a5221fc5388a6f137624f48c5931b023a035c2678e611f0a0e5c7ae92d1028a02b42f081370ca104760748851036230840158c5b0c4a019c43f8a6f127a330c009865d030a02845ef88731bc64e5408e886529450616439938f000e03348b786332632132c2618e650d820e6c78a81850096081c01a812c823b214432e88671619028603380e910a206c4610802b18b61894439938f00261974003811d181a02846398229019a06548c08b0d17520df443f8a6f127a21b4a514229981a316c3128b8b14d20dfc43f8a791cea36c432f8470814321a40504195819a0e1c3198e64814303a442881b1184200ac62d862500ce004c08e8c0d000e21cc9c789f917520df443f8a791cea36d4537893d1986197442a85cd272a3bbc48282d3172a22d45fb8581092e25bc0508387000e21bc82390b72945028662d8b8b14d200f40e080a0823b21cc9c788511842316c312865d000e11a41c18f5d02be132c08e920d07e62fdc73285e10d0208a485b8869272a3bbc0ca82ef90de19620cacc2118ca20a400380ff262a310ca518e8f1a5e275451187f9032a26ec7b8860a845321cc9c78851000e0e0c7ae815f023a132c2f08681241a0fcc5fb918117520cec6108c5b0c4a19746398c8d10d24e54777822b1c920e045218a41148a28fc5c5898313763a5c66193150cce3e043f491311886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31aa06ec007040e083c907820d014a01d4009803118c600ac2948501188203ac06e80cd019e01fc562806b10d203b47c28c7918e2133c96340dd800e083c9078013041a081c03a850101d6310427d8c59174e1a04294819918ee00e4626803118c62b5c01585df0c0a191c1788b89008e097406e82170436040c8c589831486070438b87190aaa06ec24b8a1505b61f542d74103802600c4631802b05e200e46268ad70a52037c06d88030c4214c41f0896281bb004c00385df0c8e2e2430281f7007231340188c63005614a406e80d702ae46742678f85023a02b438c8137020a040c3338251135a28d20abc007005614a45118a271376338c3338763026e133c0ab40dd802600e4626803118c600ac294918b21ea289c4c184cf19c6290c3b087170fb6167c290879d0f7e2c82052c075002600e4626803118c6001c5ee80a5183e35d45d3821d0ea2083c103920f0a02316462080d90bbe191c5c4836905a903660098c41005614a400380cd00fe2e245628f8501c2133c87a40a580262f7403a8039189a00c463180a501b23a9c5d340d989b2001c7aa903f17122954066896d233e316432185de814b004c5ee80750a5200c46318ad70056001c620931517123a9c5d38369043a00f40bd875103ee36cc12880dd01b226a467f8cc5207e38cc05287db09ae1f1c13a895e82f700c403a8013000e4c545c48ba718c62b5c6358cad02bb00f410e8369005636cc12880dd01b226ac4d48cff198a40fc71980a50f7207b426b41478f5e1d2a03ac013000e132426584c30bb23fe460f835900ea3c5467e943b066e01ac5fa83d705760a8409cc5290332004c01c8c4d0062318c0158ecb18d614c4296809517ba21a44378c7921fe31043f68e8e812b302c56b84210116294c63c90ff1a4e1fb45438ff51372088404a408b89b2001c210815d28162e240d88ba680eb001c7fc83590986004c2648c1f0bb2132c01c8c4d0062318c01581f7041e0834103920f00d62e9c62c817f015a035c1a78bdd043a0d146d989d1007a25b45c4919f006a310201cc039000e01d493b8031153e2cf203ac039271e004c0028c7900622a7c0038c63005614a433a86c700ea353ca5686050bc2132460f896918d61fb450594af188101d68758a48807314a400386a50cfa00c454f81990072178426580070d4a051c0be841c80731a94a5681a320d500c60098529000e00c409c8015271e4d143c8878b00723134352808b0cea413c436807480732194003803902f6004c00a803102721e2c6388791174e2f0c9c7802b0a5231e40278193212a4c9460582fb10d6310461a859f046e05c44544193802600c409c80150f1605ec63c804f000e00e4635852d0a5e31c43c88ba70f1e307c9c78ad7005614a462c80670b56238c6fb8a87151626e474b82af032622a49ac86890cc20f5c5fa860d2871073600a864b271d064e0098c5918d631c456b802b0a52001c0278067259222d45438a8b13763a5c3338f810322073201cc01302720054018878f0f221e2c01c88d318e2307c003938f0d5e31642d58ed505421a040bd8c6b174e2b5c015852910da2f740318193120631e40278067259222d45448a87151627344dd8e970bd2199c7c081cd82ce188a0c9c865125900e6003938f0d5e316435c8ed50d0231c40258c1f0d6601b44518bf518160f5c16087510ba617644368bdd075610848888039171105ee01885290ed21efa0b8cd51252e302c5fa8427193a3e4a09cc1930271051603f85dc8273004c00a80310f1631c463b85290ed21efc85340f99cba02b2069c26b187d025637183bc8063004c003801510ca21ac4368c7918822f740bd8c77271e00c404a8d1b174e034c07580f9072e3fe43a540f9800e2e24535836909ca380c5fa8a2b13a6337420f8cbb02fe2922069c0070d621d2c2ec8144812b004c00a886d17ba21ac620886518f2001c60591e1268202545c48a6b01c23a642438c590d36313204ac681002a004c00381b119462e9c06993b50129034e00386b1149102561b18013183e310462c80eb1d5e250c2bb8a89139a260c04a4031802a05ec9c7801318ee21b45ee886b1882219463c8529000e00c460591e1268205c454489cd130631f45c481b119462c745d38c1f276a03ac1b18138806300540bd938f002631dc07c886d10d6219400381cd14d607fc3a584c9098601fc2ee8337028a196401881d9288a06340698151118107fe00392bf09961d3c19785e0839b001c06693a50bc2132c95f417b800e07340bd874b03c322a40e7c4cb1aa105ee0e68013002a21b45ee886b1882219463c80071816073c5c48e9902f6349462c41cf8026005460581cd0a5203e40cc8bc310da2f744358c4110ca31e40038ca30d9e4ed462c80672982250c6528a8901ae27344c192530bda084c2678f850ee6030405687db0bc204dc2658e35083a053c5fa41cd8026005429480f903322f0c4368bdd10d631044328c79000e1a0435b86a50d723b543578c4d0e9631640338e950e9a0edc26185d30bb2307c9da820b11a60474717804b18e235949a083ab2222006a0bdc01317ba31e42948c0b268231f44e68a892a2e05c63ac918d0d8e19d4626413989aa0256838809481f314a409c819914060054009886b1882219463c886d000e3a543a592690096132c07c8ed500d6) (ReplayFast.packedGroup 6 0x1acc5fa8ad7137201f603e83bb07821094211834a80fb26ec938827280cf01d49c7806700db234c00388a100da1abca604067802631e403a8bc3271e00e4626803118c600ac294800700fa2e9c06e8c1f02023a3c62080df0206338c54588b500ce1abc692862d18e2176c26581708207004c5d3803118c600ac71990a281bf001c009803118c6037460f8c79005600e4626852900ea01f45d381011d1e31045e1938f114622a434086af18b2040c6b28c0b211a020c85140dd802601f45d38c7900ea4e3c01c8c4d0062318c29480070992413c63580dd11521fb4296852f0a62004c56b802b0a52001c3408ed50d5e0a841758c590d9618ec4a28a89150e085c71289bb0ebe199c2678f85013e0a7c2e5813b05b503760038e5f002600c403a938f178631e4631852900fa001c264904f18d61fb45d38c7102e21adc11b8ca30a36326203ec01318f201d49c78039189a00c46318ad7005614a400380dd0202041426487a5014a036403e82f50bb635040338d1d188231ac302864718b222d431b85310a5e14b44c58b8915122a2c5468237030a037c7128e971cea167c63882af107d04160098c1f01ba31e403a8bc3271e00e4626803118c62b5c0158529000e04047478c41020a4254692897f0c5a302c638818714fa0a842008bf5084e017c71a8141028604f476f8a890afe12ac712855b0e49041629480130062318c03a8c79020203741eb938f0072313456b800718b21b2c45a8a87137226ec08286810d6e227c6a892971a56302c5fa8c6b084e0cf2082c529002600c4631807518f204040158039189a316436588b5151238943b08a8b1d2e307c06e8245271e2b5c45081050f3e31c449681030b56379423485590d120abc1638708820b00ac009803118c600e462686cb116a2a2471287610426001c03a938f020a302c6a884910926132c13885db0bc2049c02441018fb61fb40804105802600e462686cb183e01d45e1938f0062318c0158529000e3a3c45a8c41151a39d41e48105099608dc2ed859f0c0a18cc38e81c517110416003929700d62fd40c38ed31ae618cc5c440e98d6e3b5444f960481bb004c03a938f007231340188c63000e037460f80e90d023b54357820b11462644081c02b002631e462c86cb105231c449687e30b56013423488b525922a245438a8b1c4a26ec74b87610cce37940c88167058e182a074c07527a1037603a938f000e22a406cc7a5038d02963d281c720dd02868cf8a52812b16ac0f1408b9ada3162041c21d014101d6009803118c600ac294800700ea02945ee80d901ba307c58e8b8901062e9c10e8f5506d2310487d862d019e352c53e807f041e219c63c808b012a295c4e98cdb01ea107c9e68bf4812b38cc75583e0811703640038075002600c463180a517ba2c745c480dd183e020c5d38f55188243ec067862d14fa083c15085db0996352c1b483af250e47fc1eb82bb02722fd2041c013006201d40528bdd01b2037460f8c63000e083404185e1066a43ec2658359072a310467e8c0b01162fd2041c20d006201d400980a517ba036406e8007163a2e2460f8529033231dc01c8c4d18c6033c0818c410c5a352c2ed8a7d00fe132c433808318f2302c1b2809504261a7c0748c70812b004c60582a118ee547c4ee8bf505160f7c63585310a5a0252081c007019e08340098b1d17122f7406e8c1f18c600ac26c80e10c2e3b8487a8a2b0426274c3a884cb00d6130c03f808313ba0a2415d829b06610376379800681b3004c0528bdd00ea00c4631800701ba08341038ba7043a040c60f84c920da03642f04103802602945ee80dd041a2e9c0188c6300ea08740818b8906d207dc56b802b0a52057401e8c6b04a226a467f8df11c65040e0158013000e535c90a8c1f0c0a18cc62080eb0c3d037600980a517ba01d40188c63000e1d4426484cb183e03740668335287633f41ac8c0b17ea022c8348c4081bb001c3a880130992307c25b8c59014a2f740188c6300562e2456880dd1882038426c8f5520e62e9c2d5899118e103763a680070ea2130c00984c9183e132c01c8529033231dc7b28c59014a2f74626803118c600ac4338c79275a1b2c0268c710f3e2e9c10e8369128a02846358c0b0f7e50ec95f8839019e01fc917806a814b004c01880390a52066406e80a50ea2001c4ab8b8918ee3d9462c8c4d18c613242658c1f15a24ec46058355038a34bc80540a581ba004c01c8c4d0062318c0158007041e083410381050992132c26180a50206012c0358ee9070e36fc0c1812a820b001c103820f01ba01d429485e10bb6040c1a9807e81bb01d40098039189a00c4631802b0a52001c06e820d0de62c7408280a5841a2e9c5c48c1f007a0292082c0070de606dc0a340dd80ea001c37980070a52066400980dd2302533c4fc80cf020a31ac75384cb1f510416009943081bb004c5d387510026307c0038957171200f401c8c4d0062318c01580a5896e307c434886f18f23104551923309b239b203ac0a500ea1d42052c0a500ea14a40cc8013007231340188c630056001c1078207241e316406e8c1f0206177c30282ef0c663104075919f1416260c3ed8a8910d21efc63c93ad1e0231aa081c007002600e4626803118c600ac29480cd019e01fc568806b10d23e144378c79099e13dc62081d716c2)) (q (ReplayFast.packedGroup 6 0x2545448da5279602863c8874d0e96082c2658ed52765025642a8873271e42545dd8bc1178e02545d7935902de3b545dc8eb70d961f6c9044095a12a2eec2198cb91ac21f6c5dc86a5266a4eca017ce5f005d01b6454865d115a01b4003808b18821b6c00d8c63012a1bcc60f40958fc635a2045c00721f618b40c385db1a9629f426582bb1d95021e00388a9252e100420184cb216e176c3a587510bc24d643c882110c86487a00dc65d115a004c003801b1712021c5fa808b00da21b45ee843316122a2454389c7137226ec332868111520f5c1dd82750f821f142ca91c51af61d2c3a885e117861e440fb80af00c60c9a045c08717ea006c5c4865d115a004c0038c77271e022c436809502922f72043c01b171219744568013000e21b45ee808718ee4e3c04a8ecf0cca302c87f89bb150e1d62043c8ad0026001c03680870d023b543328eb713761f6c7c54087800e22a406a84010806190c53e4075815e0c9a00dc8ad0cba03fc0438c7701662f0c0368013000e21b4050801b18b203543408ed50cca13844dd874b148201d206ac00726b222a485b929680372f7445690952682006a050c08718ee22b4036865d01fe02cc4368bdd1786001c74a8bf5014239dc5848ad1020e2a3c84a894b1b3e302a050c8ad0cba03fc0438c7700da0282059c06d000e29ac70b921b10da028643588c0810f225c32e88ad01424bdc9d690ff0f161fec2be87bf0e96021c8e240a1a68a21b407f8a6b10d62f7407f865d115a004c62088c11c063a040708a231816121c4dd841f0cd604dc65d40958d022c747b2408b91a64bdc9d6878b0ff63f7c06a874a80fb1cdc39c813e80eb1e2c3c78c711f86307a039c9bb1445019e6a89124805f246485b878b1aa2233c01740439f8201fa009c015002500e66a4912e803b07a400e4031a9fa30e2015d1190e0d004e01880130a52001c6318039189a01d49c78067008629544b6802b18d60bd46b68c1f18b2467c526402b802601d49c78067000e022c009803118c601d49c780670086192c6058039189a29544b6802b0142307a015c013000e01d4039906f188213240218a5713a6019c5e18039189a01f433086890056458c91c402b80e601d49c788a907ae004c0188c6300ce37a463887dd016600ac0218e2514ce00e4626852d0a5e293c4dc8ad70a521c0441987b70b3e0f045128bf480fb001c0398075271e22a41eb80130062318c0338de918e21f74059802b0086389453387cd0e1a41bc07584c914aa39d452789bb0072313456b85290cce01f45fa8a250b3e20cc38d82f3038606f4311407d828204f406e85f280e7010c7128a6714ae252c4d68a5512da293c4dd80b300ce004c03a8bc3271e00e4626803118c62b5c01580070d023b5435782a118b2192c605809518d601f463887dd0142307c06c8ba7211a0bec419810101be01cc366847f0336199a050c013014104063578c5903860fa46f2847d183e0dbc06c8ba681bf1f74296852f0026302c00386af18b23b541508ad700560be438587010c46254c60f80d9174e423410d8253049a01041928fb280fb004c01c8c4d012a31ac03a938f00ce001c3258c0b0d5e316476a82a10d02010c52789b915ae23fc45186b307ae01f45fa40dd8846188a04ac01300ea4e3c03380070c96302c3578c590d02010c52a8e75007231342948d2b05ea23fc60f8c71224e2932021c067002601d49c78039189a00c46318ad7005614a4003804317ea025406e8ed50542037c08140dd8026010c5fa8039189a02540338075271e00c46318ad7020a31ac06f8de90f9a31c2021c067002601d49c78039189a00c4631802b000e1acc480890311fe31c40828c6b164203744338c411506307c4348c9917ba191c10e804281bb01d49c7800700261acc44f803118c6019c47f8c710056041463587dd10ce31045418c1f099203643a88ba7154238cc8688bdc812b019c009807517864e3c01c8c4d17ea040448089031816025434080dc8207040c63540dd80260374333886701d50256009806700ea4e3c08088ff18e2240c605890117ea2f0c01c8c4d0062318c0038095020a31ac06e866701d604748378c1e823b004c08e409580ea4e3c08088a9002600e4626806700ea4e3c4808c590d12156447f8c7112062fd40598bc30062318c56b802b0a52001c0828c6b0a621f747258095099e104c7c282a105820b6c0938c1f0992347417587a5013e2e9c83e85ca824f004c03a803118c6019c9c788ff18e20414635811d9506294a082c067002601d40188c63005614a4003810385ea1efc60f87db1a0a293204ac1870026302c01580070a5e1f747258095011a307a04ac18700ca1a242ac8ad709b231046b986050c662e2404a8371148a292c74b894b1fd21cc2080c01317ea019c03a8bc3271e00e4626864b181603740808f750ccd037651a899700263dbca0f40b380ce004c03a8bc3271e00e4626803118c62b5c00388d30d6634ac5fa8c6b0a6214bc451864b11420f5c60586811daa0a8406e8a4f01be04043338a35132e0f041de827d04f6109423780330c4602cc0bb4101800e019c03a938f1ada004c62c803924e2313206fc52d0a6200ac0a086e3027a188c3f8821e81bb001c03a938f11a6004c4508ed505421a04033864b1816228c1eb8d6d18b200e46268d2b18d6) (ReplayFast.packedGroup 6 0x7446008015189a0dcc0e3412182c22f4c436822503a2300400a8c4d11c2085c62487e3024229dc5378cc3116a338c11888b68243305400a8c4d0f062384428887f10aa313c0908bb88463089462487e3046200546268217182a07446008431085e1c3474b8b390b460e7c3734231842e305400a8c4d044a1e0c613816117a6074460088e1173a06dc5dc8d1b043e46041c2879116fe033c624862b14422a1453b859119c6366c9f08c37045318b453e4225989600546268c271a4a06ea10fc643070e3db20b0c015189a070c00a8c4d10a2085c60a8015189a087c3c181d118020d9c4708c270e1a313c85684e716fe2884537921b02c1087e62581a3189e06dcae28bb884330cdc199820d260d085e00a8c4d10a2085a0a2c7c90289085e00390ad0de5071e0e38bb8842b3e240604209908e1cb442441ff802636620f7c1b71771074600a8c4d03a2070a0f6c317041101c6149828d00e2002429e901113c107a621f89ae83cf248c2dc85bf00124afcac3844b061e52f20f1c015189a1e243bf8c151d2a31220eec317072a126a0e8c1a3189e246c2048015189a40840de4161998a330c00a8c4d223a05820e7c6ad1b82176a0e4c1db0c8624ec2b141c7802a31341be837f173a0ddc5bf41c390aa2ee20dec853184d06ee4288c4e836f005442a8c4c8367313c0d1c01510a231320cdc7c50f82532c2ca8d10833321545d641938bba176c06584cb083906162658d7a8207234c1aa8e712982001c08188a102f74ae40bd8bf51da23b5415f82c1032221a40c241919dfe55520c2cc0b10ca42fc6318bdd2c06170c3ba879f10962e9c3ed8ce52ab505ee9448de882e3088c214834082df0be40f3916a82c7113408d416196fe2fac1b6949f0866452c400415d8b4e1c443d5847682af1b2419c4155889611340aa80090916362a0aac44b089a00242dc880904c6242c3a18d9d000d052603b89c0828f18fc9078c98827f29e473a8a6f198632fa09dc3830b7e16e45f28be282730c5c9ef41319cce17742ef85710d8205fc67040f183a203c4099412f847e09041738e7e824b17142b68d3082230d0c4e48110823f05541e74117822e072208cc7eb04323fd208bc40f132901762d6805d14310416305871c81e7263c63940d383de08f2059c0d318ad00b60168117020a357446992af01661b0c6b288970f62046408f812501e62f02092c7b11aca4abc6ae86c30166041408b811910aa047e469889715ae31646388c1f18c62e2462686cb0b561f8c02688b50d121a145458e97055e0e4c52f87d682334abc6b28a9f0259045e18492af27ad041618492af1aca543c9eb8d6500561b0c957810517862eec5d98bbd176e153c72641059aca00ac08292af022e046442a8c1e8233357446992af1aca21546208f21025a2a7c6264117a55e215463141058d864abc6b28ad100564ed2079c855154e2eec5d98bb92002189436581dd116902ce6b28775025900ae6ae83090c6600ac0798ed50d6e1a9444f81050166045a082c28d27d23adc765854710d63d32015cd5d0c660c2436192af023e4d641fc8ed50d6e1a94082828d0056030401a83cd091e1224097402b8c6612ec274813122de54f401581190a3d047e319811e822f0c24957801b0f5e04b2059c0b301e722a40e785da81670e8409c83090d86357435c8ed50d6e041444f8311024a17640608131016600243838d7929b647ec81181170c0502ce0798e7d0366180c43580b2826313bc7794125874245bc1bc816109863f8a08fc1390d86047c1d08045024a22a48618d50824b1adc082953d024a45bc09884bb0069049606084e92379047e1848d5d0d8641bc17a84c91d2a3b54082889f0ea237142ef8f7901660af455085470a3e1f04092811f19f2207a09cc6a5044a353a096c3090d864abc3a6874b0996130c6a88cf71d9622a415c8ed4824f40048e4411d91a6228a083c6b71daa1a9494b816319d5041635b8ed50d4a0a2c118410391a6228c1aa410189da16dc29240df90e631fc5628c870c0a13242ef80cd10aa2af206ed3bf0b7216fc4038008807f16ac30784d90e3a320428481bd007e254c25840d58872426a059c4b30165031e7128ea2816713bca4a409581120214382408ba7de031ca534087974e2f745c48a531eaa307a036c1d11cba04b200dc01b212a1abc718806c803734ac00d8e171db622a426590b708123f5c496401b810e34ac469806d122a006c4368094803731e462c8c4d0d96006a043ce950d4a42647a08a5b00da00bc9d985c90996105a036c06d002a021a036c6af115201b4034806508020b0415d959d2132130c765406d8d5e22a4692960f1a56022c3c880b30e9a1d2c42a84cb098601b431b8d171f29022e35788a91a4a583c69588d31d2a03543ba80df0ea24264265808b252e01b442a8e61178e2ecc5dc8bb7175e1b6c30a80dd20a5037e3ba86af11523494b078d2b11a61d24550826f0f82022c3ed80df10aa01b66268c7100da31e206fcbc3178e2ee45db8cc72392037668193a081ab1d345d58aa10f823d044a8881081671abc4548d2b0f221d343a584cb09864a5c31b886d0d9e009c1e286050e523e541ed4087a71e3a54695892d0f163f7c3fd878d0f7e2a8415c8e691daa4b2c043888c812b2154439938f1d2a2ecc5d6802f212a2f045dd87830c4a))) (q (q (ReplayFast.packedGroup 6 0x2ecc3be861e876b3dac5d8837f16e2036600382cb0c8e03621d7c67f002d0eb65da83ab9cbe2eca05ec1ef05e203f46f28162806b00d405e43a990b204c200ac0152025040e00a810282f700540bd4219802a0862040c01501010e9600a86fc80c7005403140eb802a03aa043c015010d0e8e00a8fa48067005401943a1802a545a1cec01515450e6e00a8a6a853b005414e4399802a556a190c01506410e5600a859c872700549a04379802a51ca1b7c01523210d6e00a94c086ab0054a224353802a4eb21a8c0152871022e00a808a869f00549a2434d802a2ff21a5c015250d0d0e00a938c867f0054920433d802a4ed219cc01526b10cc600a92a08653005487f4325802a42f2189c01520190c4600a8ad0860b005456242f7802a0eba179c015174d0bc600a8c5885df005456b42eb802a302a172c01512590b8600a865685ab00546354297802a0eaa123c015075908be00a8bdc83df005463841e3802a24920e8c0151251058e00a8c1e82ab005432c4133802a3102098c015178504ae00a8b8882530054438411b802a1eba07ec01518c503be00a92bb17ba2b4c60540718ffa00147f587bf00e2242c0778ef701fa046c5e485930df20b948e281e7157103f6038815501df01c448587fd0f7e3fac00293210b7247140778d790012115cab040ef80e2242c3fe8feb264216e43df80050b7e15344688bc90e4e0a1c0f7800680e303bc0948feb05261ff43df807108ae00242c488c3264101c600a80ef025203f47f587fd1cfe1efc038886702561d2c3a8879d0f3e012c17b83cf065247f41fe832f0ad644440ae865282570054077822f1fd61ff473f87bf00e215a4a4941299fd61ff473f87bf00e20014221890d1dee015408d82f71ff903f600380151fd61ff40778e7f0f7e01c41178867000a397c09086591186078c1e781310ad247f2077c01505d61ff43df8feb000a04a43ce8e69025622343a88569288603bc08d890d215e4e9c184806b1eba4e3a077c7fd0f7e00147f5812b111a1d448e281290f3a39a43cf878b0eea03f417582d510ce037c00b93212aaa234c27a8a6f198a24f443492bb060a03bc123919f23a104ae3fe87bf000a3fac094879d1cd203f4433879f05aa037c170886905ae0b940e88851185103f63fe87bf1fd6001407e879d02531d3473c874a81fb1ff43df8feb1cd204a43fe87bf1cd20bac4338feb0f3e012c177811b121a21a41728163215e4e9c425888d052e122c3a880fd0266510c2eb812a85df1e7c3fe87bf10ce219473482d51fd64c8447f885108a50bae43387fd0f7e3fac0028593012a4714aae42d582961ff43df8e6905aa219c00a8c1f18b214a462080eb10ca318c71d807305a50b567f587fd11fe181c99042d3802a001400b80eb18ee3d9433242cb802a4e3a163c0150ee105860b087c0817b02f405642bf92161d0a158c01513f24e3a155c0151816398400342a384023ba2150c8552b2e2ec214dc3ff076909e69ea80b8824b0054493812484e7005462090bd1c0509c645a868704790136471804c818f1f8c06340d981b23262113c9830e6a089a137c4271f3509ae371866a84bb23ec7d94259800a005a12ac9e7151244b423d8585120a045a124c03d210909068cf8217842e288a0f8c1f106a108fe45a823d950e085e4dd81bc842b012c88841ef8f7e32bc2a08add00d5078e2ed8ae50ad61efa0e1c5290cc906f6009866483773cc403541b784922fd205cc0b918f106ce10a85dc83473c5c3e287c11c7e1654227415d9cfe1f040e387bf00e20f3a09fc7170bda15e43ff41218f82397c3df8e692641005e0f7801717d6048411e81b2802f005462681c3180206dc5dc801706fa0dfc5ce8b7f027e4964003413f836e08345dc40178346313c00a8c4d0242311c0db8bb9002e18743128629184e30545bf8e1729ad005e00381bd0346313c0e18c01002a31340908c4711f206dc5dc8017084e22b456181bb10fe385c5378a7914f604fc6618e7512963a2482985851ece41bc98c8c1516fe0714005847b02ba0b2c2a841bd8346313c0e18c01002a31340908c4711f206dc5dc8017084e1a040038217037621fc5378a7b1986252c829870f1be611da0ddc0070eea078c68d8b9c802f0054626801703750616317905c802f06dc5dc823f17d6095467d855308220f5c6288015189a048462381c3180223e4561818516fe18a41bf81bd002e09020dec015189a048462381c3180223e4429887f184e1dd45244185836e2ee411f8beb04aa33ec00a8c4d030a06f200bc42114e229bc53d89b9198a252c6ed83bb077a11dc23a82a30146005a12acc511bd6312c00a8c4d0242311c0e18c0111f209545bf881b173a0df43c2825910a621fc6138e17042d0966628825516fe206c5ce81c3180229bc662825917a63b244328c4884b300546268dbf037909566f58c4b024209545ce820d07c509560e18c010242311c00a8c4d259a1084120c86917a508fe0db8bb9024208f61ff83b5000d08e63c28254846322a41e6828d1da908be3fe88ff1bd6141494b41d18ffa23fc468884b1dfe40a20e1c015189a07440e142258f960b6a10bc121188e0054626862501be41bc60a41d1802a313411781ba82c301c43df41078d72041a090c015189a214c6138161024231440d18d6d189d071e6bf91fc82c3) (ReplayFast.packedGroup 6 0xace4f6813310d603f20c8c2eb06e20bc40e28103115a208c17286b3036e2cd421383d913d627b473a80fd1b623a540b140b187d6007c4568681016205d617288a081630bac16a83eb02ea04c41b8856505e2071400f81030b9a0bbc41183e70322080c154923d056627944f180b113762964661801307a21eec3fa87f30da228dc34c86cb172a193c45c419185d604c41b8868105e2071407f810305aa22b40b2816b0d1222a40c89297099642dc2f080fd2072487c4f68483002e0e4c986859310de1c120c8c131036e2cd4213819113c905d62b2801f05d622b4178829b036e109c95c82e509560ad40b5817520690ad641182ef086a0ad4101443585d6109c17788230956080c5ac82a924010fae44c82c7086a04ac1f5834e8927349c780842d06250fae72f8163115a225c0e882eb05e206c41f582f301fa00543c08e0902660654117839306c63b1221ac2d5058e10d41a784ab1136124a255c2eb06f627e41794493915a225c0e883eb01fa0bac17881c50206124c4f644a790de04ca1f5ce95265e0faa249c2eb05e2071445681030726124c38c8a3f19863c040ab4493915a0e4c43780ea886b03fc72f831087d73f7c85b878b08690fa61eb83eb1152007a1f3c3e707d2080a248c5530ac215942ad87cf003e4a5c454846f0d961c6c82b866485670acc15a923d12120c9a233c62f099241b4a4c8add1c2e1404034848e88cb1b146848e3a886b083c07d441184ea4a5c1e642258f9a0892144c47908e201ac1078f9f05123d0c67e43ef87063d740af84cb0bb6397c170429d8c0a0a7464c8310868f40e42f085dd09920b864378154855b0f4ca6681f0853f02140f8806e8133246404c425b88ca10d40044239914622842338d5083831214a2e8016833b3f745239461090506464dc83508317191c6d4417b90de0bc416a81330d8a055e43680fc827f109c1a38a8717290456451817b1bd1024e06f839d043e024a06dc90b1791023662f8ba50f12307201dc411171500964328bbd004a023401d80da81d3082c12d40db975e01c45df8259039a2ec40988aa7000a2eec47c800700260b2c47f8deb1bd20eb4768868103163b5474882c1032242fc5d980e90b861df43cf884b10fe2e3c3ed880b14e229dc00489bb19c6063c33493270ebe41f40a184d6811b0094165928f000d01163a587510f4a2a82012c025177600ee0038d6d0595009612c802517662ef41198131039a2ec45e088f70e1a0014312887f14de24f48cf8867176d00960e681310e1a00145d88bc111ee08cc5de8aa704b2036c01d8025008a2e3c17d8867176e037c048887f14ee29bc53c8a7b1d2e35c449e8e751296094c11c931b2316086c3ae8b39056604fc23f8689033a17d2022c25909220734098870d000a2ec402287a516e20ed40e2887f14de29e449e8e7510ce1c340988bb701224c6c28e871c804b036c01d8259046604c40e68bb1178223dc38680050c0a009443f804514f22dc46da8e75038a04540578867176e0b840ab86810119036e12c8233026207345d88bc111ee124438680050926181443f80250f4a036c317934c81b729e473a8a6f127a18143868131176e024498d8853099e2ed429086470b3e36ec5b84025846604c40e68bb1178223dc38680050c0a21fc53d894b14f239d4537893d14ee35c45de8aa704b22e3c17d84a7176e024498d918b1a42137c255864716e207149668aa523362d140e080db0e3a157c012829f0d0e0ab41f744aba69a04c2253c1cd0c7a21a428b449390ce09641198131039a2ec45e088f70922124c5c7870d176e037c9d08a7714de29e474b893d1cea4c6c267851f0b3e371459c8e3d1bbe0bd45da44938e1a1e9482885270ade32640034491826213249a643ad977604c430e862507590d8e2b3822f06c60bca227c56110650bf6149844e83f707ec17e41619cfe0582247c65d0d81003e32e800e8023197400844898cba153200bc67d002d121633a8016890719e400b415b82b6005a0a8c151002d11e6351801688e31a9c00b414d829a005a0a9c153002d05660ac801688df1a9400b446b8a7e005a233c6a9002d119637f801688c31bbc00b44598dd6005a229c6e9002d1136350801688971a7400b44478d36005a21dc549002d10d637d8016885714ec00b44298a96005a1dbc543002d00c61db8030823310e408c442591ce3e6a211d0951fb1064647f819081070d8c041402991f200a220bc08b1cdd10464d8801e87eb2dec00f43e386f23eb20fec63f03f90f863cf8aa887b7385c716422b8f0608aa037c9b500dd0f464738dcc86cb0d9421543cb91ca335a181c8e706050f269a4801e82031e54080411d823a0cfa00dc01b000d0f1e4878ba2878754bc00f42a58d6e430a00ec2a500390f06951801e876f251c17842df85be06da1dad53b02610b4666c81628547503c05c4233992604c20d2c1a5159100fe33b8016800b21547b58bb106fe2dc400280d9176500161da8bb70466024406f8bb106fe2eec47c8f6b048a001c165887b05462f1c002801710ca54dc30f8a0b1c760b4451189831376290c0de86811bd22f043f2803e85472ec41bf8b7111f23dac1d28359076e21b4a9b900113aa1e7c20f874b0e9a0d5c26182a2876f2d944368bbc876b21bc1d242338bca024406f8f6b074a084c1199537076a)) (q (ReplayFast.packedGroup 6 0x98c0ec874081bb248c6c583c706420024211849f013a2342036c4cb119e007c03680fd1246058c11782d5115a00540bb813905e61e0410e8eab14ae338c4e98a8b0e9a05ec0c5806b058603742ec943b00c6336c20f849f0936076c12340dd9246060c0e981db02560da407a81b7050a0374004883708b9062e0ec86b10307127c3a0841f1b2505ee49183151082483c4e281d90e8d04e649181390f3e0c5c77b804910420b9c1364177915a132c491874902ee0c5c77b83e110420ba478e41778e9207dc45680fd0996130c491822f05aa0bcc3c0821d1d56295c4d68177108e2084174849f093607640ed8a49048d05de1768315049a01ac1ac88fd00c501b626584c312461e2c7ef857d03a605dc358920f0bb20f84524831524d2012c251806d048d05de2be81d3010a248c3a087471fce2fbc41d831725aa08ec3b9417380a2132c0b8c8cf003e4afc1d440b1a57e0b2a047c78b1a0d01ce0288e5f058e350400f405185aa014405c80b101fa01cc16381ef003e1f74003830905d605c40b18869045e13240f780fd063e1d4404782f303ee2a4a0b8c0b100a202e403982d501fa07bc3ee886705e204cc0758f28827f1c542f0411d90b604c2039c007023a014405c80b101fa0c240098e5f02c6219c12c82f102660b4c039919e823b02c407e8051017209641788007016a007c343813f026603ac17881bd1462260c8cf811c827f014443380b8806b4c542618633262a48542b8848f1e2a05fc1038034822b0ccc19b820d05ed02d647f81148163014443280b880a30144003406185e622b41178393043a08bc175810306c63fd2028c2f105aa02c4028801f06860b1c03081b7027e03f400a8e5f02e6058c3ba879f02e20bcc099944d016905ce07e801f1cbe058c0b982f305961e045248f5d06b205dc1c1822e82ef10cc762417393f20ea20b8c0fd1c121e040b5c85905e627e4098413f9fbe04fc10382ca827f1e2c98490b7036e0d0c178886b02660b2c524956500fe4afc7ae931f241a0d640958d83045d0186028801f058e02c4030886b01ca34a41d440e59d2a42dc3c5930910da0fdc7ef80e5088210fc402823b102a4b5476c848d108903963c58fdf1e4e4c2425783cf029e2922030c051003e0b1c1a180b105e20b5407e801500c2039409986c5151227341a78ecf1a520a2409582f301d20fbc11740e9843a4982072c0fd003e03a417980e5023b397c0b140e993f20d3a072c78101ca293c6718a591516349c20f801305961eec13a913481cb38cc05ac86f045d018607e8343003e0bc43658687047a18ea028c0b100a20fe435988a912321a04237804f05e21b2c35988d3047d014605882d5115a02d403080fd005e022c01781ef036e22a41eb84091aa204c426585e10e961d44057879103ee21b4117806300a23f52030c2d5016a06dc44b80b105e20bbc03080e5264a038a072c2f10472234c4548d510996062c7de8163026603ac232406185aa02d40db889701620bc4177932501c622a42048d51081a132c2f085db2072487c2418061063e17e40aa40e381c62a1c31d40e38d96004c3f689bb14b206f43358f710f7615940a0827b055209f41dc820305ba17d413588bd0aa22a3426e8586816b02c405a82d4816f1e4479f40b585e211bc3658ed508161a046b281ef023a08f46fb40b185aa0fac05880b501fa005417882eb0206124c547894b151a39d45438a59137626e45448983139a04ac00f88ad01c60cec18980b7036e1acc1728e5f02c60394454929709963ef4232813281cb058c237919f094d02de00f80b70d0206f423740b785d6109c00f8103115a0bc417788a911420f5c17283bd0776208c72f827b0552058c05b886f067902de05b85610b42080c0b587fe816f20bc05b85650405038e00f810305d622b417882ef045e0e4c07181b71d920bcc0d88131074a38d48ed88bb02e60f640b891711fd2028c110847507761edc07288a105ca208c72f820305fe058c2b089bd09ae125c36a858681cb1a0423786cb0379038e4568393045e007c08182eb05e20bbc14d86b302620e94172817322e2336c411820305e6154c7f2929704ea22a40748ed4816b02c409583eb003e22b416a8e95016a1acc43682e51fbe42dc3c592970e9622a42618ed510d60af415c8e3f053e0f3476c80891b2d02d605a813105d60bc417781b707b2038c340846f0d9604fa071c2eb036e02d409883d9084e3a5408188ad05e20bbc45088a905ca3b447ef878b0c6e10748348183026603ac19e886d00a608bc1d28a89150e2a3c6be80e501c627344dc894b01ae476c1dd8395059e09f41228226816b03341ed40b187d6007c08188ad05e20b5407f80b102620a6c70b92b9036e0a7417280b501fa42dc76d40b589560bac21381c513da349c1ee8a8d056a39d491d40b181620bac17881c507d6007c08182d5115a0bbc1b8819104de06dc159923d07a23d4c20f839302f621b45438a8f002a29641f38203016a05dc09b8013290a0f521f3c55308223f921e8c3eb003e09bc0db82d50162064417582f1038a040c177849107cd0ace16a83eb003e02c40c882eb05e2071407f810305de278c4f58cc31cea05ec69382b301fa0f9c74a8311247505ee08188ad02f60e4a159c371038a1094159426f85aa0bac1b882f1038a040c21383d904de) (q (ReplayFast.packedGroup 6 0x5415882f3013e001c0db81331cbe058c26c8781209601ec0a3841f0c0a0e742ed85dd1a96132c0658d8f0181027e09980fd1d122a24712839f013d00de04482d500a2009c02180871a46007c3e88037017606dc087813990d202e2087c13301fa0bac00a88db1d122a24712885902625724179839f021e058a05dc0370266348c00f82d501fa21a405c8329002a052c0b184d90176053436d91c91512260c712960d1a0a04e4006414d85aa12140a686430bb61cf42dc8a46829b120c0a9848502c6136400694430c12051c3ba87810ea60bcc105820100d611ac08840bb8266058c26c839d028e04e405d41478ebe412c0eb8a4f083e29641e694a5090900de0998d2301fa00dc43480b9065200540a384d902c6170419587430e7a16a432692e2828f06dc099801f05d60b5403d800702731dd40998e5f2612058c3c082f31406044436d91c9151a0b643028f3b073904460ad848280f706dc3af904b149e338c217843114b22a2c6ac91c910ae15442428483001a26cc294817d0f7609fc0f2815b08d6573465540378266348c16a80fd05d6208c38683b3082a036c0068e5f13f22c740b182f302560e7426c8781095600f40888259006e23443ed839f12c6295452b86dd0db234044d6819f04f612a403d4037806e06942dc82be82230bac05c8329084e412a06dcd2301b5043e4fc85c10f3a5594acf409f8296058a044c86d004d021e02884eb004e21b404380430172009c02880fd002a022204cc387208d022600f83290172001c2238e5f10de058c09991c90db62a244c18a9110b20e7410f8130810f21a401340438b8e003402880430d5e009c35886ad02be0b2a021c5c7001a021c02880270222010c2228be50902122c2dc93bf0b2a08dc09c404380a2171c0068d25004e21bc04c80510222074c491802700860024187849b013e0e0c09840438132014408881d3003e043c2e3800d010e248c46480270112027c09883832736077490680d3040e010c1ab4099804e21bc04c41118b8e003404380511246009c3a0862d0132248c3a185b917ca16fc24f830f027103c6225844d00d5036e42b801e8133171c099808700a2248c01382d5001a21a405c809901b604ec0e492bf080a051c1ce86ad13f242dc26581630e860bcc07e81d30f02178416692b30905036e00680510262036c357809e81b704c4006809900a2036c033809e81b73494996409980a20fdc3568098813f216400f408780a242540138869004e007c06d87750f3a1e2c07e879f05e6012c078886f0172021c0b18051004e111418784a1025600f416a86c7124604cc1ce8da71952167c06b8111013e0d5a078c2d502c61b1c0288923004e098c08680b90266021ca13800d01e200242dc84590b3642bc166920f0c0a3d2c1ce40f188c20b34302839d071a03c206dc0511246009c16a886d01fa406c5f2814d0fb61fb410480b9061e036a0a6c02700a2248c80d886d029a0024187884f02760b2a0a6c2d501fa1b1c49180850df2118437a85a9104202e40998ef706560c5417981630f020b34a13839d0e66003209cc9231156007c09c814d17c904e649188ab003e04e4004814d8b722c940af83a88273248c0e9849d013f0e0c1d44099804e014404c809f0595044618782e71095043e3c5857c81bb0c3c171884a8177215c00640b18b8e003204fc43d12460e0c1f987ef0936083c103830f053244d2047c03d06d2094a043c2c700a2248c16a82ef0fb600543c5857d108e21140c783150b7e1b440358165021d009e013800680e70d7c095406d8d8e120a01fc453026e120a013c22f00a20b5417785cd00e6058c01f82eb004e349400f806d0646021c85b878b1fbe4cbc9848a492aca081c179836300fe059404f83c504324b4c3558133073a47f4095897301c206dc01e80bb08420442043c2d500da014401f80271a4a007c175807302c6021c0db83df13f208bc21080fd05e60d8c1cc8781043a272c3da8ce6810f03f41758163045e27e417983630f0208740478087163a033439986ad1c1d023e07e822f01720e4c00a8ce680db01440138d250595009e01f82eb045e014416a82c703de007c6b686af01720e4c1d0915d1512273403685db09963b6c01f82c7003e014435782d51ada02e40f783930742457454489c7045e0bac4e6806d0bb6132c547894b150e26e43e587cd02620e949298027015e22a409882ef07ae4a5c23b847506a20c9c17d816702dd01b6357862d0c8604cc0958ddd1dea06dc90d8130807f014401f82c7212a007a01fc05100da08d4036803f00a2233c2ef830d059501b601f8d8900e6058c11780510c5a190c099812b00da11cc07e8f5505620bca036c643025618b4099892302e242dc07e8f5503da0bca01fc07300a20b5426588cf003e1f443e7806d0162175c26588cf02c600fca1d82ca807f190c095862d0266174c2eb86050996233c00f822f05de1d2401f8317062a0bcc0358369007a05940ec818d05ba264c06e80b9011e3d5407e40dd82ca1d2411780e10996233c00f84690e1a05dc2be818f029a072c763403f81c218144918f45108e213c52387270e72127c251832103d20ba41ac80b9036e0024a4f81ab13a2116c01f406d89960144491807302e601b405c81391b160f1c06e80090e92202c423413992460c54187920f00d6) (ReplayFast.packedGroup 6 0x252c19383bb20aa34140fc40d18c861abc38140b38002190c357817b016641a406581ad1152060c768841305763f2c3e28cb509120344229873f27e6120a0d6c17b27aa000432186af03662bbc0bd80b320d2016c7e580db018208140d68a89150e273452c801310aa0aac5df8fff175a34dc3dd821304ea07d20d9c6af000206463218702816705ec9ea86af0002190c059870302f61abc4548ed11f96190c02d84b902b6030414588550f822ecc5db87db0c2a35bc0c3cd030381060e35788a9252e190c0d98295039d02ce000864302f61abc9ea817b00b61c0c0ce8183151236940e088551d1500066a086af1a461abc0bd8001072602e4059862d0386176c6a584cb004e22a40dc815a816705ec098822f03de04ac17586af073a04cc77a80e11396273424389b91512457416a88a907ae072c1f881b680031abc0598191000225fc31685db1152352c265818700d606e615d87c502cf32d42444001832202cc0bd86af11524f541eb817b00b60e740e08a6f198629c44dc800115de35bc8c687db255a2fa2000c3d700b60e740e08a791b6a000453d894b14de330c94b855310aa204c0dc918d037a16140b38bfe832302cc0bd86af032225fc31685db0996077c0c3929715de10743ba81d710aa29bc5e38cc30359075e02d8855176628845b841ad90d64e020c8c17b00b60e740e08a6f1986060c13c40b382f6016c35781c3073a07045378cc3198a02cc45481cb035a2c446b786c70fb6120c3e0817d0576104a059c17b00b6070c1ce81c114e226e453786af03be0f5c0e58aef1142075c09b81910165070642a887f051e2f020c8caef198633140d6819122ba07020eec18702fa062c2f041d78906062c98141cb8d5e4a5c0b28fb083871abc4bf84532072120a0e0cbbf170a2f6463780e12a12549a0dfcc75084e2fca0b3c47502ce11da0dccb7d231a2e320b3c1b902cd06f663a918d187d05ee6338cfb0d6e05ea0d6cc0f171a06b45f0419d833a17720d6cbf91bba31120d5d1c9116a1b2c61c418b802e3f7424141838316060c5ff41a780a60e8a0cec1c1033a176a0d2c9bb0385067e22b801083331b243658c4483232e1c5f9418b8db638e20c1cc3d17a230fc216915c82f733ec1ff84cb02ef069c2f04175884e121a0b9c1550bb905c6357932482df11ac03f416b86c632441754167837e1c020b2c1652072005c2418569260505962ee85e10e5215a4242416190aa00920adc06b1daa12642ee40b3877a2fa2029d18f1ac211bc0ad81611aa222e445b80530d8e12141db8c6910d602ca0b0cd6102c102ce059915d1879058623788a882b711bc4568174829b15a49d941498876121208ec3b70f8904160b08cba81130fcc04091a503d200240ac83ce80cf018c73f815a80b70e9402d86070595018e21487be80b7018c56080670596016c1789095074901ce04083b7234e005c24281ad0299016e165806700e60e94386811d001a059402d88a91aa2059c16a802b076e1efc00b83890909016e0a482a300ce1c34165811d001a059419c81b7011201cc1d2802703de238c3658b09151a39d454389b91512260c21981630b561c3417780ff08d200ac4548133067a0f5c824867b09aa1c747dd83bb020a09dc02d41658596019c08e800d02ca018c05b8ed4823b019c08e41658596059400341678f62009a0b2c067074a00b40134149839a0e9209ec687007104e63bc8141027a050c16e82f90f5a3c142e884d30ebd0366a6d800908c21212053c43b27d204e2040c80f0291019e033806301120d840128bc701021e7c3c890008103001c033808906c200941d280811ffe04b4165408180c6019c3ed83a5062e211c48c82ca80cf21ec00382cb074a3594044836100e6018c1d2869501b200ac0408025178e23740098067177605945de81670d0211bc36580a70c75059e0f08fbc82cb18cc05b87911daa064a06cc0d905a202241b08025178e1a5446e8aa700e603fc1d28469176e18540338bbb012216ac79488b5177a2a245458a8d0036260c74b8e75010219ec157871d20921f2c02d40678d5e190c2ed84cb00cd036603180d900e7022427980730261053600482911e9d04163868133067a19ec082414988761efa0a3c8a9090a0edc6a8413981e2043e21d84590909036e53e80cb078902ee36b86d5116620cc15782c9029207ea04fc3b7090902260cc822e810f2154013405188de0ce2027c4470de5010e0458233177a2efc5e38bb7177641ec43f403790aa06f43658bba804f01440138037058e007c2e3800d0d5e35b405c909511520e84436804310de03f484a82eb009e0b5435781ef026635040b187791a0a13646718a2d1516109c88491c9036e1b1c94b8485090610ac2358159060e056c3698008808701440138037058e007c2e3800d05aa21b435788a907ae35b484a83a105d602e4027886f026607bc17982fb01fa1dec6b680b90d5e0bbc6a081630236341426c86cf14ae338c516812b12962a2c2178431008611f41338497037e089203dc07f13e227741418a7c80870dec1ba82eb0d7604c201bc02710de01440138043010e022401b807b001a04e409980fd1cbe058c3638d23003e0b54175801511b63c045448e25073e05aa03dc051010e036a01bc08905aa014402180871a46007c3e880fd05d600dc469890b0172))))) (q (q (q (ReplayFast.packedGroup 6 0x338c66181650196481c42a809080eb00c40118f5900de022c0ad8a89150e36944dd804520de1a0401b404586220702018c02300de022c000812d0eea00c406f93cb14de330c00d802d099201143e087db160a06ac23781468063000400d802d20de13240c282a505ea11bc35c8045247e059a011c075000e0294037802301be016c122808b000211a418f81c114ee29bc74b8ce319862b643c1815718d236140b28031023e37da052c0070143000418f80a10059008e011800680a700040a68484804705240b0813f00b60914037808b000211a405283110836070453b8a6f1d2e330c02981651bee02ec2d5802282cb021c5df416182ae001a0adc85500d9055e05080008293006c0038001014a00b209fc06f28ed02d6000843d07f20e2c8fd80b4818b031423786330339047e2d580ba8217096c081410788de032a081c1490906056400440f7890a120c4a680f681974ff400040c580de022c13280c50fb2544c2198052818b105c5f640b59daa0ce2048cfd5175901d6000840924a901be84a80018002001a036cbbf0ece2eea030c46b0ae501760ac846109050086227802080731184004402582a2120a010c05d1065001614a811e800300040bd8005004a008442a8102804305c4000400580020e84692835a800305ec0028021000213240138d2b008a5412000c00502f600041758021016a219443380fd02c607bc12c82f1026204cc0758e3b0072288c51386810216270c1f48e9d096e1d440fb886900b601d42f04021800200840368d2b1cbe0b92010c00501720004178817b02620bac0368d2b05ca00840db83d9084e01845ca8a8713720eec13a87c50f8232d441a93090e96132c244406182f6001409882eb004206dc1ec800100da34ac17280b908de056c45480fd1da205dc261806f012221bc17980fd05d6109c1cc8061016f272c3ed89b9255902463cf83e10e9a280c0a895dd090639a4965825a80df02e40db842702c60bc44ea8132804300040368d2b05ca001405c82f105d6008407e80cb00de21bc117808305e61e7c121406f8002001417880b900da032c3658d2b05ca008407e816302f604cc19e84d9233e11b44c1841f151206ac06890db1e661f6c94b8403138a08443cf8f3680db009c002c17b02c20aac42a8004805304dc0364005816e01bc0bd8001000a2f1c5dd8bbd075a03145d78029172a2a246d2887f0efa0eaa014c0c5000202dc0bd83ad00de11bc45483d70052132409f90be80532f1c5d78427177a2eec0028bb30efa21fc0148a6f16e2330c9c986c70122120c242863320d24acc0d4894d0c05031600080b702f60eb45dd806f000a03141d58bc7177a1df443f8a6f198624f46f1919f1f31031600080b702f60eb40378bbd000a032cac183ab178e1df443f8a7714de338c6618da1116e2edc4378812816f01bc0bd800107460b940ab86b3063e21540028bc1177a1a3c5d78427150a21bc06f406f90aa0312010c78b26123f7c85b8e9502f621b494b88a91daa041c05b82bd057221ac257806f1db200846cb40c59d2a055c6c490b702f600040028bc717662eec1d68165175e109c0ad86cb1ac22a2454389cd1b4a26ec70e8013171e19ac09b886d0f16280c98490b707c203140bd8baf178e2eb47c680d70159056e3c593091fbe42dc74a846f1152107416081dd02fa056c3c687fb090617dc4b5877282cb3a54000817b10da4a5c4548ed50d72174c2ec80b70a2e0a5c10a415782f600041d182e50d6650dc213885502f600040028bb3177618940c381a6824f01c401340d19172107c11840cb88de1acc17288a9252e031e1db801700cf019c0ac8dce8183055481c818b0bb502ce81c83d280031abc6b58d25000102be42a8bbf17662edc5de86db25890006000886f1a8205ec05780b905d6000405981b7026607bc0b180c1151221b406380fc818307bc02f87e302ad02ce09981ef0172058c357886d01fa06441ce8f21024d02be00086af015e190c7e584b90326176c06080cb0e920cc453e81f5057622a2057c0af02f60e740b28a6f198600044368855016502be0bd839d02ca29bc66180af01a1059615081c081a305ec9ea40af8002034435780af1a5621b40bd8165115201241ce8abb0d8e120c0be841d00d61dd408d82bb03361f0413487db06b222dc0e091e529aa060c5ff8d3d1811060e74481bf1a7a2fa2068c39d015e00040bd886d27aa03445448e251b4a508c9c48373038103461ce8c6901a2542c0e040d185563a2416f40af8d5e0644000886d0d5e05ec09380af1152100494b8403099629f406885e0815f02bc4df8a88815f215405741278d5e072c45440d18d661abc39d87370e5222a420192972072175c85888a7144a14f40048451036902ce5e38127176d02be5db8bc7177e46845e040018d5e35ac692800102f602bc175822f017207bc0988e95063e03f434682f2815f05ec9ea800102f63a5418f88550d1d00066928000807f2dd45c78bbd177e0ec45d64001800205ec35780b305d602e4098802701a206dc057813320d2032c45484131da20aec7e587c1196a1f143ed8489007e38d2057c17b016604c41758001072602e4117802701a206dc0f7816302f61abc4548ed11f960f64321805b0972064c0ad80af01821dd414587c10fb635bc7fa8a89150e2a3c4e38e251372) (ReplayFast.packedGroup 6 0x76420380cf031a1784911804283c32924068416f81a204ec1c18f5d088e057c26594990ae605bc2f041d181a207440af41df81a20e0c7ae815f099611e472f836e83af0e445d241d588520542032c0d107060194203951d2b920c6a0e8c069076e469a086d4430496133203dc0d10c5a27c453e806902be10141078923062a32ac16181f3287601ec186810d0e9a17645558de1253d073e23380d0839b097c06841cb81a207041c18f5d02be11e41f741c380fe50ea0e0c0d1072e18cc7b6418581a213240c281c106190516068863f0289070623c90c2813f11e412d809e81b30c8c06840a788960edc05380d8837f461492141bd8a6e160a02ec05d021e00220ddc4470de603de437862d088e03da0dcc6e5086e22e20cdc31f010106263ce862f030a132483781890a4e16f40cd41b391aa06ca0dac0e3231a01d20d9c08701ce235403a80a50a4602ba0d6c853014106ae046808100ea04fc6d040f788a603da0d4c7fb0061069e238806a834b047c04681411e0202ea0ceceb7037500d63688497087222da000c001006900ee000803a83370004247419780020f0a0c9c00105610496000812481e7000407941918002065a0c3c0012461060e0008e8c82fb0004750417b80020fd20bbc0011d2505c60008a9482cf00041e0416580024daa0b0c001204d056e000942882af0004ab9414d80020f8a0a4c0012b11051e00083788287000427a414180024dea09fc001280504c600083c8825b00041aa411f80020d4a088c0012945041e000945882030004a4440e780024d7a071c0011189034600082ca819700041a140c780020cfa062c001065103060008ada8177000463640b58002078a059c00103a102be0008bde803f000400f40ab80023032052c001171502860008c3281230004639408d80023192045c00118b5021e0008c7a8103000461040758002310a037c001083101b60008ba880b700045fb405780ce0f3ca6681e904b610ec1d7405388f2031a028c62d088e114c46491ed10de03da01fc6db1ead00de040901480631f04557884705ae0c62017c9230f2a00bc2e088ee805f1e5431f8057296e011c40281011de200ae1878008804712142148110800301bc0188000803721ac09940018002001c184800700560bc402d82f3004608bc00080b9005e181c096803703de022c3ba86cb007e06dc584801b151203f471289a4807f041c00083f9115203443408ed5150e06949f4402f804e00ae011805b0002014448c802b133a001c184802f10aa00fc5e340238046181c000402b8002246402d88a3114240646a840238062008c000813100da008c01380230172022c098805b05e607bc000802b026603ac0438053036e001c009801b025a01d407e877515421f8c71587c1196a2a24543881f1c4a26ec162907d2a9e4d0c3358143028200ca029c02300020fe421e8f3311523b540294087806e001a036c30900a5016e003805b1aca000202dc00700460284013402b90de001c011822f00b60294179808b01720bc401b86cb005606dc2198b0900362a246ff80fc8057008c05c82f1006e1b2c000802b0256022c0f783f9067203443408ed5151a0a3473a80b31f8606140b1405390b60032011c0010046343c028c001039a008e0118006808b0e5c0ea80c90269008e72080228087130c0a84023a7aa00c4011402d8362001a011c007004600b4237902d008621bc037803710da21549db4043805a11bc01b806f004601440ce86050116016c0c380c4806f11bc00080a11152354426583b7209d00b6003950d004603fc037808b0002014c19d802d28ee1b2c0098855154e2efc7ff806d15122a1c4c189bb006e19ac3448137044a21bc4ed897501be2edc5d78a99200a0504073402d8002008c029804300de022c03a8aa10f821f6c0228a87137600dc00d8681205a00b2029c04300de022c0298855175a2e3c7ff806d0f0a2a247128da51c664f2c5de886b01bd014e021802300de022c000802b025a037c3ba93cb14de330c0d587db0f822a843a884c9003600b2021c04301420c7c436886f015d011643781aa8087016c050831f00de022c09f885500da2ecc54486251b4a0702018ce41000d008e011803110a639046174031aa1a008e0038e41006201bc045808708de02342ae802318d2014c36388b51512369402284c920da010a029c46f090640e402985e0804721b4011408d80de008c043808d08de00041a389da811b021c0378031063e008c23782e10339021e018806f011604fc043855d011a3a54264804320da1e9c3408a87137600da046c0870aba00c4037808b062207045378cc302b5021e09f86cb0062008c037808b112e0c7c05588b515123694022808705be21b442a8aa7177e038c5de4087804601bc00089db1df602d2018c023000202847208075154200c408e846f276500c60508e41004601d455087c10fb6000409687750aba01bc04580310d9622d442a8a89076a13fa03ac0010ea21324436802c8063390409f4023800e3904a8680071c82008c7ac806f011600c403a80df00860704681808c8087037c74a80870085023603a803100de037c0118f59011607040aa8a6f127a023423780c10bb9023604581ab14221f7c4f78bd919e230f203ac03100463d64037808b10d601d4237829d20de02340e08a7714de)) (q (ReplayFast.packedGroup 6 0x20430a81e303e603dc0d9402f80b204b4062811f001200bc003405b90d6002202cc00910ca214402d8009010e05d404881cf01021e0c0f180e700b221ac03a86150e3d01660578783010e21ac03a861510fe29c453789b9198633146e9909d0372457407a8f8d081e01dc4c689b702d207ac14082a700b21daa0bac851010e00240e7808103ba078c05780e70322001c06888510156016c004886b00ea06d430a817501c22a240528da5036238740364191810203a4036804b0f1206b43c580e3216e06440358a6f008a21fa0eec1cf000e034400481570f16038c85b806b019e11c42f084c302a2077491141f382b6001a0f1c86d0011073e78580088323330c8c6818f90d601d207dc0b30b3203ea0c5c0b301f505460a8818a80fb0344a4c874b0ea24b3c90785e10bb601fc186832d065e150403e417381a20e5c3218f6c80fb01f4862407381a22924039818100d6070c145876f13b9048e0688073257e05cc0c081c324461dbc067812313b9060606892cf061a069c2f0417381a21d349848a492aca081c03f847110d64c7c0b9404581a21814022839a82b7034485b92bf0f16038c03580cf2446078c23883330bba0e5c435815482af1e2c07187fb0f1a3f7c3a5896b111a21ac7898772824b0344316931921f604942ed413590ca04b2074d32f01a101ce034847900e5038eab280d0805f0e3c0174009800e063c428808d01d2020409a80a500ea0024071815b028e29b4070815682b70234040807510d202bc7aa81cd00d903a64288135031e01d400480e300b6060405280e90156024404687770c32051c43f8a6f198a37740abc869015d03a6003890f014a1864048808d0eee18fc43480af01c20c7c264806d008e03a410e89cf13a243d4671896d099e1d6c2f7851f0fb61b1c2da815711a104d60718851012202343bb8181026a051c0c7807502c2020430a887f14de331400380d10362087c0ad418f90ce002209ac021000e034432180cd072e076c09a837700950606428818f0012038c0528197000e02340488777018e21fc537893d011609640c8818101010646045825910d202bc678819100e9072606895c92736483408d8207261201fa0c8c31f039d063e07180c700120964428808d0122022c3bb81610102189443f8a6f127a06068cf814c82c3052c003410da34e1d2c2b4810c82970344066864720b9038e004885101c6064c0a5886910ce0582016c02d01a1038e428808d0012038c43480af030202940c9806d029602047aa8007031301ec03a418181a203de0e4800681c70344428808d0012022c071808113f201b407b80a510d202bc7aa814d90ce01d207bc0810c4a1df412c8869015e087400381c1134601d2071c0d10116023412c8021014a27e4036804710d202bc0038189063a01d2031cd1b01a100860c080d08013034407b80c510a2023402d808701c600240c18091029a1ddc5428a8915162a3c0038e251b4a3a5c4a5875b0ebe07ec0488777015603040368b3926220bec10d91710af213f41ee847f004100260688851010e03dc07180ab00b602340628009000e052c040877d00c602bc0c9806d02b6058410e83b10106274c2f28ff50176022c0c88a7b0fb627c453e8a21041e02940668149066d018e06889f900da03443bf8087018a018c51081ed043e0292031ca6f198621bc0da400981a2214404680090efa1dfc0408d7500d90026068885100c602bc003808701ee016c04680c5001204fc05d8d6f076207f4544400981a2018c0038851010e03dc071808d018a27e472f815b010205844e689d3151229ec00481ec80c7001c428808701ee038c02d80c501a202344fc806d0efe208c4378e5f00ea02040c3809313aa3874801808b14ee29bc10f89c319c6330c0528dc303721ea2012c0d1043e08346ba91810ea2175c092400988a617943868d6f162216143ed87f900c61f043df86e7076e10ec0c7800905220a1c078802500d503de00380d110a202340f980910eee060c096808700b603dc05780e71f923fd4544821d03fb369403681fb863e06c40408a21014903de0688851010e03dc0f9812d03060234048877703f2087c052886f00ea38ac30c951883f3022c36588b5151236940fc887e83e7001c068885113f201b404681f300f6397c0e4802b00ea02040528f55015d07ce068885113f201b407b808700b6023408f808b0d9607cc057881d1c522c220f9c0d110a2021c07b808b0d96047c04689f900da1dfc43781671cbe21fc702811081ef001c0688851011a07cc048808703f6013c2238081163a029407b8325150a072c07341fb90a207cc0488087011a07d40738a8503f3059c0e0819683eb034405a808d01221ddc0c1812d010e01940af84cb08f2176c302887f14de330c45a886f028107ce428805b000e034404689f900da1dfc043816f015e20744e98a7b1cbe02040f6807b025107b608f8f490115072e06883831eba07940af416f82de072c0ef41e5899601a40fe813a83a7131c2f380d0827703445248751041a046a030c0d1099611e42f085db1946526428d806100fd00ae0688923070604ec7ae815f09961ab4a4c85e10ae601fc29c875117ca0cbc24e849b03a600aa0f1c04303c2078c0e1c0d10996130c3a481c283c7034422387510bc20c3403f85bf08d64312021c0d1088e) (ReplayFast.packedGroup 6 0xb400481b902d205d40fa8059039103b6428802d001206e40b4806d011a021c07680f5015e087407f813f02ca07e436d818881ff023400481b900da02bc10e8175005a04bc72f8201007607dc09d81b081eb03b4428802d001206e40b48087087a00ac0fc87db020a04fa076c851005a00240dc8169010e05bc04c804100f6041c0cb8d0a81cb21ac07240df8f16064c04480b30351034e0ee83cf079a054c4d0405b814e111c0ee805a80cf446c0c98067011203b4085825b075e15ac0ee40bf8c5a081c114406980d203ec0e9405380ce022402980b30242080c2288dce814318b4103820b027603ec114409982de04a204bc009037204a4004802f02ea00b410a81b5087a4bec069809706ad022605f81a300ce0d7405f405da41e051202dc10f05fa017200bc103002e26241db82028083014c03381dd299a0f4c085828d034d00160ba821108820012017c43f052608ca016c02f10a20244016805b0f0a03a4036402d90a2045c06f8041005a0582020c85100ea022404c8111005e051c098402d90a2045c03a802d00da03d404c80af011204440178091015603fc53b8a6f2a02118c6b8893d01021f9c3f28e0d02960104050894f1652125a06fc851022e01d4016806d01ea022404c8111005e051c06f8131835a21fc0a586150101045e428802d00da03d400480070193032400040f581122144055802f01220bec04c8111028e03fc12c8117011a21ac03a80f5026221fc08e816681eb05c40438a6f14f6330c4a5858501e9045e4288089010e02bc017809100f202aa07ac0af0156021c0b883cb19de250c896811708f5037e5378cc31b4a21440578089022200bc04880ab028e03fc04381710796378c45b882704a90266003802f10a202440448009009203640ca820f0132052c07a808b038e21a404081990d0208aa066c0cd01be01a407d81ec81bf086490781c680b700bc20d8ac100b6075a018c47908e207b407d806a805f002401780df0062001a06fc851005e037c0b0c8650119037e017825910a2087c03a808b0d92037c0c9806d10d202bc3bf821d0c3e0584040421f90ce00ba068d49901a1041608280d0822b0454068400180020342049c09301a105760ae80d0838f071c0684219843203420f3c1e701a1036610f80d0803b036400e4235a59e03420afc15f01a108ce89a80d084634834068422da44603420cac19501a1089e28080d0844b093c068422191fa034210dcff901a108569cd80d08423117c068420f9b7e0342106c33501a1082e73280d080ab0154068407f80fe0342104c9dd01a1081e4f880d0840b0e6c0684203a86a0342100cdc701a107f675380d083f73c1c06841f39d9e03420f6ccfd01a107ae1a580d083c74afc06841dfa63e03420eed1fd01a1074e8ff80d0839f252406841cd9eba03420dccd2901a106d61c180d0819f033c06840cd819a03420d8c33701a1068e1fd80d083230ff4068417587e6034207dc20f01a103e610380d081ef083406840f3870a034206dc39701a100c6068890b019a4b4c78395a708aa232c6bb402f81120024428802f0062036c0d6403181a200c40178851010e0224062808d02c202040798075030e1854003846d043e05c2079c02f001203240034031805e0474003402f90a2064c04480f500da00bc018808d0f16038c0b080fa80630344045877f000e052c000808100ea07b4702919e805f00240c98089005e03cc00481930112214407a806d005e02043c481ed14de330c53b8ce30062026400340318166021c0628171020e22dc3ed803081e71e2c07180fa81db02cc033911b0062068c12d87bd075d036e068886d0f16559406690b723fa0862064c0d10c72033498a80db0996383a04cc0d1013236fc23c81c6817f03c407b402f81a202cc6ba80c901e6019c0178031017e03e46e740c981a21e74076956523fa01ac0a980c92446125208ec0d1088e2c7207bc0d100ce005c02e83b704c103ce0688067052a333408e91fc80430084094408981a20024767800680af0224068402181a20fcc02b40098012008407b80f310d203ba09dcf4301a103ce01680f281ef01bc079c0210012214443481b480df0734003404983620342010c009004203dc00380d10012008401680ef06b208348c08d752b9232ac067804900fe08b403740218042001a02dc77725b50086004813b02ea04ec02d800906b200840258191038221440da80f310da02320c8c0d103b639ca09dc0d1265e001c09d8191001206e41bb80d08277001c06895c9257e101c02d831f02750646068932f001200b40c881b990a206ca0c8c0d100b602d40c895c900ca4afc003813b899604ea0c8c0d12b92074c95f40c38186034202dc1910012016c42881b580da0dac05741b3815e0db4052405b81d2016a0c8c86d00b505d6428816980da0e04052411181560d9c057405b80b600240c980f790a203d6055837d00d900c63df87c100620edc21d8a0f2641016e004885100b602941c080e7832601b202dc0d110a2002402d80af06d627e4036405b81a203dc4288021000e0344040808b0c4a21bc6df8141257e004c08881df0996288c1b789bb1a29016606884470c7e05142ed85dd098a4ef201cc459007101464918050805f1e7477e400980122194068805910a2002409680c5010e047c02d8075005e))) (q (q (ReplayFast.packedGroup 6 0x14099815501c20e9c2ee8487036e05fc6ca400590d6000600481270001000e00480eb05e204ac1828e368003001c00480270012000c062800103260bcc01080b901fa397c0b18781000a04cc36d84d9002a00a43ed8448805300240998e5f1d6e39fc9078c9b02ba0e7420f846c802b002405c86db1cbe058c06282f10082467c3ed8f9c800b002407e800103260bcc00182eb004202e4064886f045e04bc17b82010142020c17840038012009c0048021017203f472f802b001200040c982f303e604ac72f8163007a03f43c08021017201ec43782f1023e08bc365821d06d200543ed8dcf116a00145448cab00061e4a00ac7bf020a39a40f493a7039a0672000c007001206dc05c80fd000200a417580c51d122a244e68e25008e04cc00482eb03260bcc4378398800300240db8021017203f40c98e5f05e6058c01482eb018a109c000813309b246342368a89067a0e744e680d90731000600480b9002a00a4175819305e61f6c0db8021000218b405f820701f621bc0a481ea8003004c00482f100021b2c5ae812a8053002472f8021017203f4014802b826600ec0048e5f02c6064c1798173005604ac7aa822e8077002400981330db6058c1788687048100a600481b710de01ec0e0822f05e2047c01d812a8043001c00480270052008404c8053025100a60038009017206dc01f82eb018a008409980fd00523a245448e25008f00240c98e5f05e60e7c0b140298026002405c81b7007e0bac21383df004204cc07e87db002a064c3e087bf1cbe0bcc13a83b702c606043c084d9096e010408e844702560e7482189ff13fa26e43ab8029077d01060598120807f001c04c80218012008401f8067004d00fe00480270026002405c802105d606dc21383df018a03f40c9886f05e608bc0b58399043a02dc7fa4021800e002402881c105e2047c010812a807700240c982f306d203f410e84690172208c21983411fea273c4e687f70ff235c454491311cbe01dc0b189c10f020922010c00902de00ec01080268077004c004819305e608bc1b480fd043a11a405c8823036e10cc1a08ff51396273c4e687f70ff226e46b88a8907ca44c472f830102c61e04047402d8012009a00fc00905dd004e00f800980121dd4428801301221e14031806c8027001c428801300123a540c980810f1201b2009c00910a202343bb877f01ce0242008c0cf03c1003e0d780c28013004c432800710a2004c0a68851007e00240be800f028e004c43480af005a0294055837f011a49cc070846314da00ea004c85100260534004800f007e064c00881dd09962144046801310d202bc036821d005a011c052861901c23d5487a8081099e1e7453a403f805a2144052800f01560234009825900e2219c0a3807524e629bc49e8869015e44dc67880810116007626480d1046a0172007c851011a002400984430372003c119806d04ea0adc00e80bb10d205f40578e3303fe293a008c009002621a401682f700d2096408a81eb019e03e400882ad033e02a2008c259079a0f3c14c80a9010a004201ac1dd0322079200ec44300aa05d4082865b117e0684286400f8012004c221823300aa05d4016807110ce243400795c7045a06c40fd8ed703e22344940809d0129003e009890d00e20024221823300aa0964016801d02f2068477d800f0022079c06e829900fe07ea00ec175093e4a0418a81f10362033c4e24013800e2144043802d014a004c102801d015e06cc01a80ab018a21fc5378cc510d631f403a403590a200b400e81b3015e004c74a8081040a021c05280c1001206e4036803d006a0244096887f14ee29bc53c89c3198624f46da80d5037e00fc05d8df70f9a1f2c0de849705b60104070818e80830204052806d007a044c0b6817a807f002401680a510d601d401f8056806b00240dc80e4803b21b4009c851010e00b4052808d002602ac1bf801d012200d40578171150a01e4315803b833601b201ac013003a2144048802d014a02ac062808d010e00d4437807524e6340c7154035806a00740168851014a004c055837f018a00ec02781bb01020d24080403b90a200d401680a5002602ac1bf80c5010e065c43f8a6f198621bc0d2403590a200740c18013018a02ac043802d014a0024437807524e629bc66191c9116a016c0a0401d8026031442880ab011a021c0168193003a02bc17b8041011a00240c9806d015e0874016812f1cbe080401d81f70276083200ec01d10a2004c06280ab011a021c01680a510de397c03a8187012649cc36d8faa803b064c428801301560234043801d015e00d4020c0bb020e389c12b4035805a0024020808902ed00760048013018a21440558087005a0294029886f00ea49cc53b8ce31cbe06aa009c851011a021c01680a5001206e40368013019604b40158e5f00f602bc0408f5500e9004e428802d001206e40b4806d011a021c05280ed030601640fc809f015e087404b80bb020e05945278a5719c61b8436f8a59135a274c53b8a8b006a004c0a1899b068a1eec00e810904a1025e00481b9012e04bc03e80bf0402070c071409f90a2021c0768183005a00240dc816900b2072c0fc405981da21440168009037205a404380a500b2027c0838ce314ee050c5108197009e020204fc009005e025c085809f006300c42ec818080b3) (ReplayFast.packedGroup 5 0x1d4425b80630eea2b040b18011002a0124077812b01fa0bc4188800b04b2219c01481328017000400480050026004417581c50b561f4c3ea8015045e051c07e80b907261f8c45b8a89151a2a3c5008e751296142c0058303201e56a434b8018802b21a400380010026002405c8021036e0b1c00080130012001400a81630022051c07e886f02663c8c17880d900b60e7479040218026001400480fd01721f8c00882eb07be109c02f8a8f1296008406c812b004e009417940278002002400282eb028e0c2a012c00101e6009410d81fc804300140048013017203f400a816305e23c8c253401590d2001c00e8007000a002407e80b90fc600445608003800200240028013029604ac17984c905e20bac0a380d1046a089c0998a81151a2a3c73a894b0006227412e40118002004c00482c700020024008825901fa0054117806f05e6009c099802102c6046c7aa80e30256036c0e78029121e05cc0ed8225021900a600480010026001417880c702790086004822f04b2001c0048013026600840a582f101d604ac1828687042e380a013c867002100564348011800200140048027045e005407e801102c61de405c87e3025a01bc179821d00522ad409940298002002400880fd02c60054037811b01c602e40038009002600140e080bf02560bc436586870099009e000801100de046c00381b5039a078200ac0090002004c163802702520014004800101fa01bc1798027045e0874008811b01721f8c0968007001208bc0e081e1025611c41b48015005e042a013c01300020024002801100de046c0718163025a02e407e886f039e04cc79182f101e2072c00686091d0a1b1c0118483090a07540e840118002002400982c70022001c010c001063e132403e401180020014009800901fa02e43f1812d05e200443658270802300440034015801208bc98581b6802300140098009002208bc17880fd01721f8c0a5812b030a04cc07583051e122a02008c001016a01940af8061000d0016000800903dd0006003800110ca0024000878b01c6005405f8133004200141758e9502c6004405c80c50db6009c1178f2d1512260c13992d30255009e4368000804300043c580e3002a483c85b806b0022096401085e10986073c0a840158002219400a4021800a000474a80df02ad005600280010f16038c85b8e9501d2062a002c009000242dc3c580e300d6004474a80e902b6078c179804b045a08c40228865045e02e40028173017e483c0ec812b026617840c683a70986053c0db40058012000474a878b002242dc0f18865017208c411780e300d603a4025804505e6056c08f81df0256)) (q (ReplayFast.packedGroup 4 0x8bc219801505d605ac1ef82fb1682046490189e713ca278c13a89cd1372330c9418ddb1a6e3b9c2c2914d01ae084c09b80a310ae0824019800d094a01fc0564015801202e40db8019045e005400e80070012000c00582f302e604ac10283a70035007600480150162000c0218072802b000400180130012006411780b9036e04d417880150d0e1b2c11e8b08802b00040018013001200141788019045e02e40db8135002a058c00e800d0d22007c09980eb221a20aa00fc86b000500760918002803321b400140159e16000a008c0f10045002e0748003800e00240098001002a0044005834d00060074066803502360bdc0f093090441000e000801300120054117801105d6051c07e82f1000609645298687013600a4095814b02c5000e00280010012004417582f305f600540b580fd045e051c05c83930fc6000c8bf8a650179002e0008009000a004c3e987d5002a08bc00882eb028e03f407b80491582018c3a8812b01de058c3ba84b70016007c4338133073a038426c8cdf1dc241cc4f38a27106220942d189c319c60d941f685070eca088c00c401f80260004004801f000a132c0b1812b0fa61f5400a822f0022051c07e80b907261f8c45b8a89150e389466f89b90266049422385d9022a07b41eb81b702723b9a005c00901ee) (q (ReplayFast.packedGroup 3 0xbec00f8133001a08bc7968a8f129611d41eb8a8d1cea2a244c186db1d2a07ac0b180fb04e604ac39982f10d0e449a006c0010006002400b800d002a21b4117801f0172006c1758135006e46940ac800f02c60074053803903ba38fc666828d002100760048013000a04cc17880eb12861a44a50400f8006005401b81590f1e3e1c071874d098e12f403580f9001e034a00bc0090006005443680b9003600dc8d28159002e11e4018401b800e0004004800300360064117801f0266005409a81f30256081407084871532107c3ed81048037000c02b8015800621940008003000a004c00481b700160bcc09a80b90032) (ReplayFast.packedGroup 1 0x2d0006219400380010006002400980050172006c175813500320e4c005816b05e6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  intro h54 h58 h59 h114 h123
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2836,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z875 114),Z3654,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1516,Z4093,Z1516,Z1516⟩,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z309 71),(R u123 Z3083 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2329⟩,⟨⟨Z528,Z3293,Z528,Z528⟩,⟨Z1187,Z3956,Z1187,Z1187⟩,Z1820,Z2422⟩,⟨⟨(R u70 Z670 70),Z3436,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4024,Z1395,Z1395⟩,(R u7 Z1974 7),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2858,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3716,Z913,Z913⟩,⟨Z1535,Z4111,Z1535,Z1535⟩,Z2237⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,Z1638,Z2359⟩,⟨⟨Z565,Z3309,Z565,Z565⟩,⟨Z1215,Z3974,Z1215,Z1215⟩,Z1848,Z2463⟩,⟨⟨(R u71 Z714 71),Z3498,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4042,Z1418,Z1418⟩,Z2016,(R u114 Z2687 114)⟩⟩,⟨⟨⟨Z163,Z2904,Z163,Z163⟩,⟨Z949,Z3759,Z949,Z949⟩,⟨Z1563,Z4129,Z1563,Z1563⟩,Z2261⟩,⟨⟨Z451,(R u123 Z3243 123),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3920,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1725 114),Z2379⟩,⟨⟨Z596,Z3328,Z596,Z596⟩,⟨(R (R Z1344 u25 25) u59 59),Z3990,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1884,Z2484⟩,⟨⟨Z752,Z3550,Z752,Z752⟩,⟨(R (R Z1453 u25 25) u61 61),Z4059,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2054,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3028 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z3817,Z988,Z988⟩,⟨Z1583,Z4154,Z1583,Z1583⟩,Z2285⟩,⟨⟨Z484,Z3271,Z484,Z484⟩,⟨(R u71 Z1150 71),Z3938,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2398⟩,⟨⟨(R Z630 u69 69),Z3382,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1379,Z4008,Z1379,Z1379⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z789,Z3613,Z789,Z789⟩,⟨Z1487,Z4076,Z1487,Z1487⟩,(R (R Z2168 u105 105) u122 122),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨Z1520,Z4098,Z1520,Z1520⟩,Z2225⟩,⟨⟨(R u71 Z313 71),(R u123 Z3087 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3883,Z1035,Z1035⟩,Z1620,Z2333⟩,⟨⟨Z536,Z3297,Z536,Z536⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,Z1824,Z2433⟩,⟨⟨(R u70 Z677 70),Z3443,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4029,Z1405,Z1405⟩,(R u71 Z1988 71),Z2667⟩⟩,⟨⟨⟨Z88,Z2865,Z88,Z88⟩,⟨Z924,Z3722,Z924,Z924⟩,⟨Z1539,Z4115,Z1539,Z1539⟩,Z2242⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3908,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z569,Z3313,Z569,Z569⟩,⟨Z1306,Z3978,Z1306,Z1306⟩,Z1852,Z2467⟩,⟨⟨(R u71 Z723 71),Z3508,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1422,Z4046,Z1422,Z1422⟩,Z2025,Z2691⟩⟩,⟨⟨⟨Z189,(R Z2908 u118 118),Z189,Z189⟩,⟨Z958,Z3763,Z958,Z958⟩,⟨Z1567,Z4134,Z1567,Z1567⟩,Z2265⟩,⟨⟨Z459,(R u123 Z3254 123),Z459,Z459⟩,⟨(R u7 Z1118 7),Z3924,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 Z1733 114),Z2383⟩,⟨⟨Z607,Z3337,Z607,Z607⟩,⟨(R (R Z1348 u25 25) u59 59),Z3994,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1892,(R u114 Z2583 114)⟩,⟨⟨Z761,Z3572,Z761,Z761⟩,⟨Z1462,Z4063,Z1462,Z1462⟩,Z2062,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R u121 Z3038 121) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3829,Z998,Z998⟩,⟨Z1587,Z4158,Z1587,Z1587⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z500,Z3275,Z500,Z500⟩,⟨(R u71 Z1156 71),Z3943,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2409⟩,⟨⟨(R u6 Z641 6),Z3388,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1383,Z4012,Z1383,Z1383⟩,(R u70 Z1938 70),(R u123 Z2625 123)⟩,⟨⟨(R u1 Z798 1),Z3617,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1493,Z4080,Z1493,Z1493⟩,Z2179,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3680,Z892,Z892⟩,⟨Z1526,Z4102,Z1526,Z1526⟩,Z2229⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3097,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3895,Z1043,Z1043⟩,Z1626,Z2341⟩,⟨⟨Z551,Z3301,Z551,Z551⟩,⟨Z1200,Z3964,Z1200,Z1200⟩,Z1833,Z2444⟩,⟨⟨(R u7 Z688 7),Z3469,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1409,Z4033,Z1409,Z1409⟩,(R u71 Z1997 71),(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z2875 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3737,Z931,Z931⟩,⟨Z1544,Z4120,Z1544,Z1544⟩,Z2252⟩,⟨⟨Z424,Z3221,Z424,Z424⟩,⟨(R u6 Z1074 6),Z3912,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨(R (R Z1317 u89 89) u122 122),Z3982,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1869,Z2472⟩,⟨⟨(R u71 Z730 71),Z3515,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1427,Z4050,Z1427,Z1427⟩,Z2035,Z2700⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u58 (R u57 Z2947 57) 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3787,Z975,Z975⟩,⟨Z1572,Z4139,Z1572,Z1572⟩,Z2269⟩,⟨⟨Z468,(R Z3261 u125 125),Z468,Z468⟩,⟨(R u7 Z1129 7),Z3930,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2388⟩,⟨⟨Z613,Z3352,Z613,Z613⟩,⟨Z1365,Z3998,Z1365,Z1365⟩,(R Z1903 u69 69),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z772,Z3578,Z772,Z772⟩,⟨(R Z1478 u125 125),Z4067,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2139 u41 41),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3050 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3859,Z1002,Z1002⟩,⟨Z1601,Z4162,Z1601,Z1601⟩,Z2311⟩,⟨⟨Z506,Z3279,Z506,Z506⟩,⟨Z1170,Z3947,Z1170,Z1170⟩,Z1794,Z2413⟩,⟨⟨(R u6 Z648 6),Z3413,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4016,Z1387,Z1387⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨(R u65 Z824 65),Z3623,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1507,Z4085,Z1507,Z1507⟩,(R (R Z2194 u41 41) u59 59),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3696,Z903,Z903⟩,⟨Z1531,Z4107,Z1531,Z1531⟩,Z2233⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u54 Z3175 54) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3900,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2354⟩,⟨⟨Z555,Z3305,Z555,Z555⟩,⟨Z1210,Z3970,Z1210,Z1210⟩,Z1841,Z2458⟩,⟨⟨(R u7 Z697 7),Z3479,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z4037,Z1414,Z1414⟩,(R u71 Z2003 71),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2892,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3749,Z939,Z939⟩,⟨Z1552,Z4124,Z1552,Z1552⟩,Z2256⟩,⟨⟨Z437,(R (R Z3234 u59 59) u61 61),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3916,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1718 u50 50),Z2374⟩,⟨⟨Z583,Z3321,Z583,Z583⟩,⟨(R Z1321 u122 122),Z3986,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1879,Z2479⟩,⟨⟨Z745,Z3539,Z745,Z745⟩,⟨Z1442,Z4054,Z1442,Z1442⟩,Z2045,Z2716⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u58 (R u57 Z2953 57) 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3803,Z981,Z981⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2274⟩,⟨⟨Z477,Z3267,Z477,Z477⟩,⟨(R u71 Z1142 71),Z3934,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2393⟩,⟨⟨Z622,Z3375,Z622,Z622⟩,⟨Z1375,Z4004,Z1375,Z1375⟩,(R u6 Z1914 6),Z2601⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨Z1482,Z4072,Z1482,Z1482⟩,Z2161,(R u54 (R Z2779 u50 50) 54)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u58 Z3066 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3863,Z1013,Z1013⟩,⟨Z1611,Z4166,Z1611,Z1611⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z522,Z3283,Z522,Z522⟩,⟨Z1178,Z3952,Z1178,Z1178⟩,Z1798,Z2418⟩,⟨⟨(R u70 Z661 70),Z3427,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4020,Z1391,Z1391⟩,(R u7 Z1965 7),Z2653⟩,⟨⟨(R Z868 u50 50),Z3645,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1511,Z4089,Z1511,Z1511⟩,(R u123 Z2202 123),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3656,Z876,Z876⟩,⟨Z1517,Z4094,Z1517,Z1517⟩,(R Z2218 u105 105)⟩,⟨⟨(R u71 Z310 71),(R u123 Z3084 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3880,Z1031,Z1031⟩,Z1617,Z2330⟩,⟨⟨Z532,Z3294,Z532,Z532⟩,⟨Z1189,Z3957,Z1189,Z1189⟩,Z1821,Z2424⟩,⟨⟨(R u70 Z673 70),Z3437,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1402,Z4026,Z1402,Z1402⟩,(R u7 Z1976 7),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3718,Z916,Z916⟩,⟨Z1536,Z4112,Z1536,Z1536⟩,Z2239⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2360⟩,⟨⟨Z566,Z3310,Z566,Z566⟩,⟨Z1269,Z3975,Z1269,Z1269⟩,Z1849,Z2464⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1419,Z4043,Z1419,Z1419⟩,Z2017,(R u114 Z2688 114)⟩⟩,⟨⟨⟨Z164,Z2905,Z164,Z164⟩,⟨Z950,Z3760,Z950,Z950⟩,⟨Z1564,Z4130,Z1564,Z1564⟩,Z2262⟩,⟨⟨Z453,(R u123 Z3244 123),Z453,Z453⟩,⟨(R Z1105 u118 118),Z3921,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u114 Z1727 114),Z2380⟩,⟨⟨Z599,Z3331,Z599,Z599⟩,⟨(R (R Z1345 u25 25) u59 59),Z3991,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1886,Z2485⟩,⟨⟨Z755,Z3563,Z755,Z755⟩,⟨(R (R Z1454 u25 25) u61 61),Z4060,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2059,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3029 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,Z3823,Z994,Z994⟩,⟨Z1584,Z4155,Z1584,Z1584⟩,Z2291⟩,⟨⟨Z490,Z3272,Z490,Z490⟩,⟨(R u71 Z1152 71),Z3940,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2399⟩,⟨⟨(R Z631 u69 69),Z3384,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1380,Z4009,Z1380,Z1380⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z790,Z3614,Z790,Z790⟩,⟨Z1488,Z4077,Z1488,Z1488⟩,(R Z2169 u122 122),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z884 114),Z3663,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1522,Z4099,Z1522,Z1522⟩,Z2226⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3088 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3884,Z1037,Z1037⟩,Z1621,Z2335⟩,⟨⟨Z537,Z3298,Z537,Z537⟩,⟨Z1194,Z3961,Z1194,Z1194⟩,Z1825,Z2434⟩,⟨⟨(R u70 Z679 70),Z3445,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1406,Z4030,Z1406,Z1406⟩,(R u71 Z1991 71),(R u114 Z2674 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3724,Z925,Z925⟩,⟨Z1540,Z4117,Z1540,Z1540⟩,Z2243⟩,⟨⟨(R u65 Z405 65),(R (R Z3210 u118 118) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3909,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z574,Z3314,Z574,Z574⟩,⟨Z1307,Z3979,Z1307,Z1307⟩,Z1857,Z2468⟩,⟨⟨(R u71 Z726 71),Z3509,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1423,Z4047,Z1423,Z1423⟩,Z2028,Z2692⟩⟩,⟨⟨⟨Z190,(R Z2909 u118 118),Z190,Z190⟩,⟨Z972,Z3764,Z972,Z972⟩,⟨Z1569,Z4136,Z1569,Z1569⟩,Z2266⟩,⟨⟨Z460,(R u123 Z3255 123),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 Z1736 114),Z2385⟩,⟨⟨Z609,Z3339,Z609,Z609⟩,⟨Z1353,Z3995,Z1353,Z1353⟩,Z1895,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z763,Z3574,Z763,Z763⟩,⟨Z1468,Z4064,Z1468,Z1468⟩,Z2063,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 (R u121 Z3039 121) 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3830,Z999,Z999⟩,⟨Z1593,Z4159,Z1593,Z1593⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z501,Z3276,Z501,Z501⟩,⟨Z1158,Z3944,Z1158,Z1158⟩,Z1777,Z2410⟩,⟨⟨(R u6 Z642 6),Z3390,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,Z4013,Z1384,Z1384⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨(R u1 Z804 1),Z3618,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1494,Z4081,Z1494,Z1494⟩,Z2188,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3686,Z898,Z898⟩,⟨Z1528,Z4103,Z1528,Z1528⟩,Z2230⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3098,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3896,Z1045,Z1045⟩,Z1628,Z2342⟩,⟨⟨Z552,Z3302,Z552,Z552⟩,⟨Z1202,Z3967,Z1202,Z1202⟩,Z1836,Z2450⟩,⟨⟨(R u7 Z691 7),Z3470,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4034,Z1411,Z1411⟩,(R u71 Z1999 71),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3739,Z933,Z933⟩,⟨Z1547,Z4121,Z1547,Z1547⟩,Z2253⟩,⟨⟨Z427,Z3231,Z427,Z427⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3913,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨(R (R Z1318 u89 89) u122 122),Z3983,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2473⟩,⟨⟨(R u71 Z732 71),Z3519,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4051,Z1428,Z1428⟩,Z2038,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u58 (R u57 Z2949 57) 58),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z976,Z3789,Z976,Z976⟩,⟨Z1573,Z4141,Z1573,Z1573⟩,Z2270⟩,⟨⟨Z469,Z3264,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3931,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2389⟩,⟨⟨Z616,Z3353,Z616,Z616⟩,⟨(R u123 Z1366 123),Z3999,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1905,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z775,Z3579,Z775,Z775⟩,⟨(R (R Z1479 u89 89) u125 125),Z4068,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2154,(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3860,Z1003,Z1003⟩,⟨Z1607,Z4163,Z1607,Z1607⟩,Z2317⟩,⟨⟨Z507,Z3280,Z507,Z507⟩,⟨Z1172,Z3948,Z1172,Z1172⟩,Z1795,Z2414⟩,⟨⟨(R u6 Z650 6),Z3415,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1388,Z4017,Z1388,Z1388⟩,(R Z1952 u118 118),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z830 65),Z3627,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1508,Z4086,Z1508,Z1508⟩,(R Z2195 u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2855,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3707,Z905,Z905⟩,⟨Z1532,Z4108,Z1532,Z1532⟩,Z2234⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u54 Z3176 54) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3901,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,Z2356⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1212,Z3971,Z1212,Z1212⟩,Z1842,Z2459⟩,⟨⟨(R u7 Z700 7),Z3488,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4038,Z1415,Z1415⟩,(R u71 Z2004 71),(R u114 Z2684 114)⟩⟩,⟨⟨⟨Z141,Z2895,Z141,Z141⟩,⟨Z945,Z3756,Z945,Z945⟩,⟨Z1553,Z4126,Z1553,Z1553⟩,Z2257⟩,⟨⟨Z446,(R Z3236 u59 59),Z446,Z446⟩,⟨(R u70 Z1091 70),Z3917,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2376⟩,⟨⟨Z584,Z3322,Z584,Z584⟩,⟨Z1322,Z3987,Z1322,Z1322⟩,Z1880,Z2480⟩,⟨⟨Z746,Z3543,Z746,Z746⟩,⟨(R (R Z1450 u25 25) u61 61),Z4055,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2048,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u58 (R u57 Z2956 57) 58),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3810,Z984,Z984⟩,⟨Z1579,Z4145,Z1579,Z1579⟩,Z2275⟩,⟨⟨Z478,Z3268,Z478,Z478⟩,⟨(R u71 Z1144 71),Z3935,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2394⟩,⟨⟨Z625,Z3376,Z625,Z625⟩,⟨Z1376,Z4005,Z1376,Z1376⟩,(R u54 (R u6 Z1915 6) 54),Z2604⟩,⟨⟨Z784,Z3596,Z784,Z784⟩,⟨Z1483,Z4073,Z1483,Z1483⟩,(R (R Z2164 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u58 Z3067 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3864,Z1019,Z1019⟩,⟨Z1612,Z4167,Z1612,Z1612⟩,(R Z2326 u125 125)⟩,⟨⟨Z525,Z3284,Z525,Z525⟩,⟨Z1181,Z3953,Z1181,Z1181⟩,Z1799,Z2419⟩,⟨⟨(R u70 Z664 70),Z3432,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4021,Z1392,Z1392⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨(R Z870 u50 50),Z3651,(R Z870 u50 50),(R Z870 u50 50)⟩,⟨Z1512,Z4090,Z1512,Z1512⟩,Z2203,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2838,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z878 114),Z3658,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1518,Z4096,Z1518,Z1518⟩,Z2223⟩,⟨⟨(R u71 Z311 71),(R u123 Z3085 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3881,Z1032,Z1032⟩,Z1618,Z2331⟩,⟨⟨Z533,Z3295,Z533,Z533⟩,⟨Z1190,Z3958,Z1190,Z1190⟩,Z1822,Z2430⟩,⟨⟨(R u70 Z674 70),Z3439,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1403,Z4027,Z1403,Z1403⟩,(R u7 Z1978 7),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u54 Z2862 54),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3719,Z919,Z919⟩,⟨Z1537,Z4113,Z1537,Z1537⟩,Z2240⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z3207 u122 122) u125 125),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2361⟩,⟨⟨Z567,Z3311,Z567,Z567⟩,⟨(R u58 Z1287 58),Z3976,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1850,Z2465⟩,⟨⟨(R u71 Z720 71),Z3501,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,Z4044,Z1420,Z1420⟩,Z2019,(R u114 Z2689 114)⟩⟩,⟨⟨⟨Z187,(R Z2906 u118 118),Z187,Z187⟩,⟨Z951,Z3761,Z951,Z951⟩,⟨Z1565,Z4131,Z1565,Z1565⟩,Z2263⟩,⟨⟨Z454,Z3246,Z454,Z454⟩,⟨Z1110,Z3922,Z1110,Z1110⟩,Z1730,Z2381⟩,⟨⟨(R Z601 u5 5),Z3333,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3992,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1889,Z2486⟩,⟨⟨Z758,Z3564,Z758,Z758⟩,⟨Z1456,Z4061,Z1456,Z1456⟩,Z2060,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3036 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3826,Z995,Z995⟩,⟨Z1585,Z4156,Z1585,Z1585⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z493,Z3273,Z493,Z493⟩,⟨(R u71 Z1153 71),Z3941,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2401⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,⟨Z1381,Z4010,Z1381,Z1381⟩,(R u54 (R u6 Z1925 6) 54),(R Z2619 u59 59)⟩,⟨⟨Z792,Z3615,Z792,Z792⟩,⟨Z1490,Z4078,Z1490,Z1490⟩,Z2170,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z886 114),Z3666,(R u114 Z886 114),(R u114 Z886 114)⟩,⟨Z1523,Z4100,Z1523,Z1523⟩,Z2227⟩,⟨⟨Z315,Z3095,Z315,Z315⟩,⟨Z1039,Z3885,Z1039,Z1039⟩,Z1622,Z2336⟩,⟨⟨Z549,Z3299,Z549,Z549⟩,⟨Z1196,Z3962,Z1196,Z1196⟩,Z1828,Z2435⟩,⟨⟨Z682,Z3446,Z682,Z682⟩,⟨Z1407,Z4031,Z1407,Z1407⟩,(R u71 Z1993 71),(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2869,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3733,Z926,Z926⟩,⟨Z1541,Z4118,Z1541,Z1541⟩,Z2250⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3211,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3910,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1661 u41 41) u49 49),Z2366⟩,⟨⟨Z575,Z3315,Z575,Z575⟩,⟨Z1309,Z3980,Z1309,Z1309⟩,Z1860,Z2469⟩,⟨⟨(R u71 Z727 71),Z3510,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1425,Z4048,Z1425,Z1425⟩,Z2033,Z2693⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2910,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3784,Z973,Z973⟩,⟨Z1570,Z4137,Z1570,Z1570⟩,Z2267⟩,⟨⟨Z463,(R u123 Z3256 123),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2386⟩,⟨⟨Z610,Z3341,Z610,Z610⟩,⟨(R u123 Z1355 123),Z3996,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R Z1900 u69 69),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z769,Z3575,Z769,Z769⟩,⟨(R (R Z1476 u89 89) u125 125),Z4065,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2117,(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 (R u121 Z3040 121) 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3854,Z1000,Z1000⟩,⟨Z1595,Z4160,Z1595,Z1595⟩,Z2304⟩,⟨⟨Z503,Z3277,Z503,Z503⟩,⟨Z1163,Z3945,Z1163,Z1163⟩,Z1778,Z2411⟩,⟨⟨(R u6 Z644 6),Z3403,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1385,Z4014,Z1385,Z1385⟩,(R u70 Z1944 70),(R u123 Z2628 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3619,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1497,Z4082,Z1497,Z1497⟩,(R (R Z2191 u41 41) u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2847,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3689,Z900,Z900⟩,⟨Z1529,Z4104,Z1529,Z1529⟩,Z2231⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3897,Z1048,Z1048⟩,Z1631,Z2343⟩,⟨⟨Z553,Z3303,Z553,Z553⟩,⟨Z1204,Z3968,Z1204,Z1204⟩,Z1837,Z2453⟩,⟨⟨(R u7 Z694 7),Z3472,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1412,Z4035,Z1412,Z1412⟩,(R u71 Z2000 71),Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2890,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3741,Z935,Z935⟩,⟨Z1549,Z4122,Z1549,Z1549⟩,Z2254⟩,⟨⟨Z433,(R (R Z3232 u59 59) u61 61),Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3914,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨(R (R Z1319 u89 89) u122 122),Z3984,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2476⟩,⟨⟨Z735,Z3522,Z735,Z735⟩,⟨Z1431,Z4052,Z1431,Z1431⟩,Z2042,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u58 (R u57 Z2950 57) 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z3791,Z977,Z977⟩,⟨Z1575,Z4142,Z1575,Z1575⟩,Z2271⟩,⟨⟨Z472,Z3265,Z472,Z472⟩,⟨Z1132,Z3932,Z1132,Z1132⟩,Z1751,Z2390⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,⟨(R u123 Z1367 123),Z4000,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨Z777,Z3589,Z777,Z777⟩,⟨(R (R Z1480 u89 89) u125 125),Z4069,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2156,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u58 Z3064 58),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3861,Z1004,Z1004⟩,⟨Z1609,Z4164,Z1609,Z1609⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z510,Z3281,Z510,Z510⟩,⟨Z1174,Z3949,Z1174,Z1174⟩,Z1796,Z2415⟩,⟨⟨(R u6 Z653 6),Z3422,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4018,Z1389,Z1389⟩,Z1958,Z2647⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3632,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1509,Z4087,Z1509,Z1509⟩,(R (R Z2196 u41 41) u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2856,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3708,Z907,Z907⟩,⟨Z1533,Z4109,Z1533,Z1533⟩,Z2235⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u54 Z3178 54),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3902,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2357⟩,⟨⟨Z563,Z3307,Z563,Z563⟩,⟨Z1213,Z3972,Z1213,Z1213⟩,Z1846,Z2460⟩,⟨⟨(R u7 Z703 7),Z3489,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4039,Z1416,Z1416⟩,Z2005,(R u114 Z2685 114)⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z947,Z3757,Z947,Z947⟩,⟨Z1561,Z4127,Z1561,Z1561⟩,Z2258⟩,⟨⟨Z448,(R (R Z3237 u59 59) u61 61),Z448,Z448⟩,⟨(R u70 Z1095 70),Z3918,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u114 Z1722 114),Z2377⟩,⟨⟨Z590,Z3324,Z590,Z590⟩,⟨Z1330,Z3988,Z1330,Z1330⟩,Z1881,Z2482⟩,⟨⟨Z749,Z3545,Z749,Z749⟩,⟨(R (R Z1451 u25 25) u61 61),Z4057,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3813,Z985,Z985⟩,⟨Z1581,Z4146,Z1581,Z1581⟩,Z2276⟩,⟨⟨Z480,Z3269,Z480,Z480⟩,⟨(R u71 Z1146 71),Z3936,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1758,Z2395⟩,⟨⟨(R Z627 u69 69),Z3378,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1377,Z4006,Z1377,Z1377⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨Z786,Z3602,Z786,Z786⟩,⟨Z1484,Z4074,Z1484,Z1484⟩,(R (R Z2166 u105 105) u122 122),Z2807⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u58 Z3068 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3866,Z1022,Z1022⟩,Z1613,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z526,Z3291,Z526,Z526⟩,⟨Z1184,Z3954,Z1184,Z1184⟩,Z1804,Z2420⟩,⟨⟨(R u70 Z667 70),Z3433,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4022,Z1393,Z1393⟩,(R u7 Z1968 7),Z2655⟩,⟨⟨Z872,Z3652,Z872,Z872⟩,⟨Z1513,Z4091,Z1513,Z1513⟩,(R u123 Z2206 123),Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z880 114),Z3660,(R u114 Z880 114),(R u114 Z880 114)⟩,⟨Z1519,Z4097,Z1519,Z1519⟩,Z2224⟩,⟨⟨(R u71 Z312 71),(R u123 Z3086 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3882,Z1034,Z1034⟩,Z1619,Z2332⟩,⟨⟨Z534,Z3296,Z534,Z534⟩,⟨Z1191,Z3959,Z1191,Z1191⟩,Z1823,Z2432⟩,⟨⟨(R u70 Z676 70),Z3441,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4028,Z1404,Z1404⟩,Z1979,Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u54 Z2863 54),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3721,Z921,Z921⟩,⟨Z1538,Z4114,Z1538,Z1538⟩,Z2241⟩,⟨⟨(R u65 Z396 65),(R (R Z3208 u118 118) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3907,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z568,Z3312,Z568,Z568⟩,⟨(R Z1290 u25 25),Z3977,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1851,Z2466⟩,⟨⟨(R u71 Z721 71),Z3505,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,Z4045,Z1421,Z1421⟩,Z2022,Z2690⟩⟩,⟨⟨⟨Z188,(R Z2907 u118 118),Z188,Z188⟩,⟨Z957,Z3762,Z957,Z957⟩,⟨Z1566,Z4132,Z1566,Z1566⟩,Z2264⟩,⟨⟨Z457,Z3247,Z457,Z457⟩,⟨(R u7 Z1116 7),Z3923,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1731 114),Z2382⟩,⟨⟨(R Z602 u5 5),Z3335,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1347 u59 59),Z3993,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1890,Z2487⟩,⟨⟨Z760,Z3566,Z760,Z760⟩,⟨Z1457,Z4062,Z1457,Z1457⟩,Z2061,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3037 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3828,Z996,Z996⟩,⟨Z1586,Z4157,Z1586,Z1586⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z495,Z3274,Z495,Z495⟩,⟨(R u71 Z1155 71),Z3942,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2404⟩,⟨⟨(R u6 Z635 6),Z3386,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,Z4011,Z1382,Z1382⟩,(R u70 Z1935 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3616,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1492,Z4079,Z1492,Z1492⟩,Z2175,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z889 114),Z3670,(R u114 Z889 114),(R u114 Z889 114)⟩,⟨Z1525,Z4101,Z1525,Z1525⟩,Z2228⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3096,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3886,Z1041,Z1041⟩,Z1623,Z2340⟩,⟨⟨Z550,Z3300,Z550,Z550⟩,⟨Z1198,Z3963,Z1198,Z1198⟩,Z1831,Z2439⟩,⟨⟨Z686,Z3458,Z686,Z686⟩,⟨Z1408,Z4032,Z1408,Z1408⟩,(R u71 Z1994 71),(R u114 Z2676 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z2871 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3735,Z929,Z929⟩,⟨Z1543,Z4119,Z1543,Z1543⟩,Z2251⟩,⟨⟨Z421,Z3220,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3911,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨Z576,Z3316,Z576,Z576⟩,⟨Z1312,Z3981,Z1312,Z1312⟩,Z1866,Z2470⟩,⟨⟨(R u71 Z729 71),Z3512,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1426,Z4049,Z1426,Z1426⟩,Z2034,Z2698⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2911 u118 118),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z3786,Z974,Z974⟩,⟨Z1571,Z4138,Z1571,Z1571⟩,Z2268⟩,⟨⟨Z466,Z3257,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3929,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2387⟩,⟨⟨Z612,Z3351,Z612,Z612⟩,⟨(R u123 Z1358 123),Z3997,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R Z1901 u69 69),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z771,Z3577,Z771,Z771⟩,⟨(R (R Z1477 u89 89) u125 125),Z4066,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u58 Z2136 58),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 (R u121 Z3041 121) 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3858,Z1001,Z1001⟩,⟨Z1597,Z4161,Z1597,Z1597⟩,Z2306⟩,⟨⟨Z504,Z3278,Z504,Z504⟩,⟨Z1168,Z3946,Z1168,Z1168⟩,Z1783,Z2412⟩,⟨⟨(R u6 Z647 6),Z3412,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4015,Z1386,Z1386⟩,(R u70 Z1946 70),(R u123 Z2629 123)⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1506,Z4084,Z1506,Z1506⟩,(R (R Z2193 u41 41) u59 59),Z2818⟩⟩⟩,⟨⟨⟨⟨Z35,Z2853,Z35,Z35⟩,⟨Z902,Z3690,Z902,Z902⟩,⟨Z1530,Z4105,Z1530,Z1530⟩,Z2232⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3899,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,Z2345⟩,⟨⟨Z554,Z3304,Z554,Z554⟩,⟨Z1207,Z3969,Z1207,Z1207⟩,Z1839,Z2456⟩,⟨⟨(R u7 Z695 7),Z3477,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1413,Z4036,Z1413,Z1413⟩,(R u71 Z2002 71),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2891,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3742,Z937,Z937⟩,⟨Z1550,Z4123,Z1550,Z1550⟩,Z2255⟩,⟨⟨Z434,(R (R Z3233 u59 59) u61 61),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3915,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2372⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z3985,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1877 u5 5),Z2478⟩,⟨⟨Z739,Z3524,Z739,Z739⟩,⟨Z1436,Z4053,Z1436,Z1436⟩,Z2043,(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u58 (R u57 Z2952 57) 58),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z978,Z3792,Z978,Z978⟩,⟨Z1576,Z4143,Z1576,Z1576⟩,Z2272⟩,⟨⟨Z474,Z3266,Z474,Z474⟩,⟨(R u71 Z1139 71),Z3933,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2392⟩,⟨⟨Z619,Z3373,Z619,Z619⟩,⟨(R Z1369 u89 89),Z4003,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1912 6),Z2600⟩,⟨⟨Z778,Z3591,Z778,Z778⟩,⟨Z1481,Z4071,Z1481,Z1481⟩,Z2158,(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u58 Z3065 58),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z3862,Z1006,Z1006⟩,⟨Z1610,Z4165,Z1610,Z1610⟩,(R Z2324 u105 105)⟩,⟨⟨Z521,Z3282,Z521,Z521⟩,⟨Z1176,Z3950,Z1176,Z1176⟩,Z1797,Z2416⟩,⟨⟨Z656,Z3424,Z656,Z656⟩,⟨Z1390,Z4019,Z1390,Z1390⟩,(R u7 Z1962 7),Z2652⟩,⟨⟨Z845,Z3633,Z845,Z845⟩,⟨Z1510,Z4088,Z1510,Z1510⟩,Z2201,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2857,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3710,Z911,Z911⟩,⟨Z1534,Z4110,Z1534,Z1534⟩,Z2236⟩,⟨⟨Z368,Z3200,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3903,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2358⟩,⟨⟨Z564,Z3308,Z564,Z564⟩,⟨Z1214,Z3973,Z1214,Z1214⟩,Z1847,Z2461⟩,⟨⟨(R u7 Z704 7),Z3491,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,Z4040,Z1417,Z1417⟩,Z2011,(R u114 Z2686 114)⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z948,Z3758,Z948,Z948⟩,⟨Z1562,Z4128,Z1562,Z1562⟩,Z2260⟩,⟨⟨Z450,(R u123 Z3242 123),Z450,Z450⟩,⟨(R u70 Z1097 70),Z3919,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2378⟩,⟨⟨Z592,Z3327,Z592,Z592⟩,⟨Z1339,Z3989,Z1339,Z1339⟩,Z1883,Z2483⟩,⟨⟨Z751,Z3546,Z751,Z751⟩,⟨(R Z1452 u61 61),Z4058,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2051,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3027 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3816,Z986,Z986⟩,⟨Z1582,Z4153,Z1582,Z1582⟩,Z2278⟩,⟨⟨Z481,Z3270,Z481,Z481⟩,⟨(R u71 Z1148 71),Z3937,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2396⟩,⟨⟨(R Z628 u69 69),Z3380,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1378,Z4007,Z1378,Z1378⟩,(R u6 Z1920 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z787,Z3603,Z787,Z787⟩,⟨Z1485,Z4075,Z1485,Z1485⟩,(R (R Z2167 u105 105) u122 122),Z2808⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3077 u59 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3868,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z527,Z3292,Z527,Z527⟩,⟨Z1186,Z3955,Z1186,Z1186⟩,Z1805,Z2421⟩,⟨⟨(R u70 Z668 70),Z3434,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4023,Z1394,Z1394⟩,(R u7 Z1971 7),Z2656⟩,⟨⟨Z873,Z3653,Z873,Z873⟩,⟨Z1514,Z4092,Z1514,Z1514⟩,(R u123 Z2213 123),Z2835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
