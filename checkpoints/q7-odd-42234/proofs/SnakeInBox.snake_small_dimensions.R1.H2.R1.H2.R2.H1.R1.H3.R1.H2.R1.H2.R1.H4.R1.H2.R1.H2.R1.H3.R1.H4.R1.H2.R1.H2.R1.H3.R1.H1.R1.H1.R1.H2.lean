import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140754602934462) (lf 155655) (lf 155655)) (node (lf 12684992677) (lf 16107044871) (lf 12684992677) (lf 12684992677)) (lf 14832771277) (lf 107598678076773038304280644)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 105015911211163) (lf 15704965226) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429617172) (lf 109412288176133265261609002)) (node (node (lf 120409073901723) (lf 3391835) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197728433) (lf 131956025983066) (lf 141300197728433) (lf 141300197728433)) (lf 122610379350219) (lf 69826438324271)) (node (node (lf 93469629776035) (lf 1105925) (lf 93469629776035) (lf 93469629776035)) (lf 127008023109831) (lf 69825364418639) (lf 1007715))) (node (node (node (lf 73733) (lf 141304358904001) (lf 73733) (lf 73733)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 7449862223) (lf 61029942616163)) (node (node (lf 10134659219) (lf 3457327) (lf 10134659219) (lf 10134659219)) (node (lf 103916399665309) (lf 138550948364346) (lf 103916399665309) (lf 103916399665309)) (lf 52232641372183) (lf 68726792478821)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 139653278580836) (lf 1614019) (lf 1614019)) (lf 51133398294557) (lf 140203773485263)) (node (node (lf 100617059360931) (lf 14362001413) (lf 100617059360931) (lf 100617059360931)) (lf 119310502125765) (lf 140202699612319) (lf 140754200363224))) (node (node (node (lf 598025) (lf 9482770504547611443392) (lf 598025) (lf 598025)) (node (lf 864788446912544912) (lf 16107044881) (lf 864788446912544912) (lf 864788446912544912)) (lf 53331750395977) (lf 1908841)) (node (node (lf 954862087519248516) (lf 3260741) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823216705583) (lf 119860189937736) (lf 69823216705583) (lf 69823216705583)) (lf 122609976533143) (lf 132507057873069)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 112713432342723) (lf 139103053766869) (lf 62129722499121)) (node (node (lf 10994520702001000833058) (lf 16912449541) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 58829979639883) (lf 106390194929471084095471648) (lf 114852675792889672658288700))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 104465886920854) (lf 15302295652) (lf 104465886920854) (lf 104465886920854)) (lf 8265082710607389065360) (lf 136904835915977)) (node (node (lf 10330573015638220111880) (lf 3178833) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 140200551866543) (lf 16644735060) (lf 140200551866543) (lf 140200551866543)) (lf 136904298930391) (lf 9298240007368015970476)) (node (node (lf 106113677910173) (lf 3375485) (lf 106113677910173) (lf 106113677910173)) (lf 47834058006599) (lf 9298167940976408625308) (lf 132507057856689)) (node (node (lf 3020251173) (lf 13422362631) (lf 3020251173) (lf 3020251173)) (lf 1679437) (lf 9445746397716005191840) (lf 70927023726687)))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023841393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 15906611405) (lf 107598678076771388835266596)) (node (node (lf 1187977) (lf 3359007) (lf 1187977) (lf 1187977)) (node (lf 103366643761306) (lf 17047142526) (lf 103366643761306) (lf 103366643761306)) (lf 14832836821) (lf 130307900137643)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 125359358771296) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 121510733373595) (lf 132507192090855)) (node (node (lf 6778363941) (lf 1474565) (lf 6778363941) (lf 6778363941)) (lf 8486466157489704943750) (lf 123710025195727) (lf 8389566565))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 108202919607636519910162470)) (node (node (lf 1237139) (lf 3440955) (lf 1237139) (lf 1237139)) (node (lf 106115557138605) (lf 14362869846) (lf 106115557138605) (lf 106115557138605)) (lf 12618104422856315822102) (lf 68726792478765)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (lf 53332555767837) (lf 9372026984762366017742)) (node (node (lf 819750800901554310) (lf 15033171973) (lf 819750800901554310) (lf 819750800901554310)) (lf 128107668906183) (lf 8265145767599913156766) (lf 8389615675))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 3959840787) (lf 16912449553) (lf 3959840787) (lf 3959840787)) (lf 101553310987325458780586000) (lf 62129454243913)) (node (node (lf 10256777031044682629126) (lf 3227975) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405495) (lf 128656283091016) (lf 106115691405495) (lf 106115691405495)) (lf 48934106603593) (lf 139104127639757)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 125908377182403) (lf 123709890928845) (lf 111225344864161882050265136)) (node (node (lf 129204227498147) (lf 139271) (lf 129204227498147) (lf 129204227498147)) (lf 12175328519692063694914) (lf 141302345490653) (lf 141304224653533))) (node (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 33539064487979) (lf 2031796) (lf 33539064487979) (lf 33539064487979)) (lf 1761493) (lf 136905372803273)) (node (node (lf 32437539397651) (lf 3375445) (lf 32437539397651) (lf 32437539397651)) (node (lf 7084410014100092207262) (lf 123159664394326) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903762026697) (lf 62129856929895)) (node (node (lf 864779649745649808) (lf 3473789) (lf 864779649745649808) (lf 864779649745649808)) (lf 56630687948871) (lf 69825498701915) (lf 9445818464107210014896)) (node (node (lf 4094042157) (lf 14362001415) (lf 4094042157) (lf 4094042157)) (lf 5436448837) (lf 6913040483) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1204359) (lf 1729453183866994800) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 1474577) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 128108474179749)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (lf 14832803989) (lf 1071986469458493610)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (node (lf 1597507) (lf 16644833376) (lf 1597507) (lf 1597507)) (lf 999920078253801626) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 12482723845) (lf 125906229502117) (lf 125906229502117)) (lf 48933703852103) (lf 140202833862871) (lf 8523800679))) (node (node (node (lf 73735) (lf 141303956250849) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 3162431) (lf 46731190509587) (lf 46731190509587)) (node (lf 139101174472861) (lf 15436611686) (lf 139101174472861) (lf 139101174472861)) (lf 14967054551) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042021443) (lf 138554169589866) (lf 55531042021443) (lf 55531042021443)) (lf 68725718556701) (lf 9372026984762097385646)) (node (node (lf 3288653861) (lf 15435874309) (lf 3288653861) (lf 3288653861)) (lf 8560262142083443769540) (lf 1843297) (lf 8255266907))) (node (node (node (lf 1417361) (lf 3326211) (lf 1417361) (lf 1417361)) (node (lf 12617949332) (lf 1491124) (lf 12617949332) (lf 12617949332)) (lf 123709085573325) (lf 7584161893)) (node (node (lf 819742003734659206) (lf 3424585) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372719) (lf 139651399532616) (lf 106115691372719) (lf 106115691372719)) (lf 5973401673) (lf 132507057823917)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 125908377247941) (lf 139103322218653) (lf 132507192107241)) (node (node (lf 129205167055019) (lf 1474567) (lf 129205167055019) (lf 129205167055019)) (lf 129206375243971) (lf 123710025113761) (lf 140754468831452))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 1573046) (lf 32439015923739) (lf 32439015923739)) (lf 1794263) (lf 1117024664621465800)) (node (node (lf 50031738707987) (lf 3490133) (lf 50031738707987) (lf 50031738707987)) (node (lf 9371810785588483047582) (lf 131955757547606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1117012018962530504) (lf 69826572574823)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 113812943986883) (lf 53332690001951) (lf 9445818463007429755056)) (node (node (lf 90673421238059478307651620) (lf 15033171975) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497029) (lf 7181492323) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1597587) (lf 141304359002305) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 12482723857) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6375989323) (lf 127558718357668)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 106115557187757) (lf 126456320278586) (lf 106115557187757) (lf 106115557187757)) (lf 119311307415701) (lf 62129722712165)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (lf 68725987057755) (lf 140203907735727)) (node (node (lf 1368103) (lf 13422362629) (lf 1368103) (lf 1368103)) (lf 99135754527523827993837576) (lf 122610245099727) (lf 140754200363224))) (node (node (node (lf 1122439) (lf 9482770506747171700960) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 15435874321) (lf 106114751783085) (lf 106114751783085)) (lf 1712209) (lf 130857454854310)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298023808194401632412) (lf 16913006716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610110881943) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (lf 123709890977997) (lf 62129856946257)) (node (node (lf 1400875) (lf 16107044869) (lf 1400875) (lf 1400875)) (lf 8560262142083443769480) (lf 70925010313297) (lf 70926889492573))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 12752183462) (lf 14228553812) (lf 12752183462) (lf 12752183462)) (lf 123709085556937) (lf 136904835916005)) (node (node (lf 1543675913) (lf 3195211) (lf 1543675913) (lf 1543675913)) (node (lf 140200686117023) (lf 125358553464916) (lf 140200686117023) (lf 140200686117023)) (lf 6510288969) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412670172896167501956) (lf 8265136760400524181660) (lf 132507192074417)) (node (node (lf 1053944579064430763) (lf 12482723847) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129207314800843) (lf 123709890896033) (lf 139104060407996))) (node (node (node (lf 1695903) (lf 3522835) (lf 1695903) (lf 1695903)) (node (lf 94905178124557991190806554) (lf 14631223386) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1794195) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 3473751) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744829) (lf 123159932829786) (lf 141300197744829) (lf 141300197744829)) (lf 12765696389844770185290) (lf 69826572574767)) (node (node (lf 87650737709102135901454371) (lf 3506559) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 127007486189767) (lf 69825364451415) (lf 958515)) (node (node (lf 15906218155) (lf 15435874311) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 7181459491) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 15906218149) (lf 16107233392) (lf 15906218149) (lf 15906218149)) (lf 15906513101) (lf 107598678076773038304280612)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 104466222637226) (lf 16107618416) (lf 104466222637226) (lf 104466222637226)) (lf 12544308438262711230484) (lf 109412288176132714901618730)) (node (node (lf 120409073868947) (lf 3440987) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197728417) (lf 16644784218) (lf 141300197728417) (lf 141300197728417)) (lf 122610379350171) (lf 69826438291535)) (node (node (lf 1351717) (lf 1187845) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 69825364418591) (lf 1007667))) (node (node (node (lf 172037) (lf 141304358772929) (lf 172037) (lf 172037)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 14027448523) (lf 61029942616135)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021045) (lf 139650460008506) (lf 139100906021045) (lf 139100906021045)) (lf 65427317907479) (lf 59930565189709)) (node (node (lf 14832345243) (lf 3506533) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 128658296356966) (lf 13624729795) (lf 13624729795)) (lf 68725718605853) (lf 140203773485231)) (node (node (lf 127005338427555) (lf 14362386518) (lf 127005338427555) (lf 127005338427555)) (lf 128106595147973) (lf 140202699579599) (lf 8523849851))) (node (node (node (lf 79174032212100) (lf 9482761497348356702400) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080961229026328720) (lf 16107315312) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 62127843418185) (lf 62129454243941)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 123158724870216) (lf 69823216705567) (lf 69823216705567)) (lf 999917878962077846) (lf 139104127639781)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 117111478853827) (lf 121510733455517) (lf 62129454063665)) (node (node (lf 10994736874783114616866) (lf 16912523388) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979607107) (lf 106390194929471083827036192) (lf 114852675792889672121417788))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 1531963) (lf 15436513382) (lf 1531963) (lf 1531963)) (lf 8855378520966094717072) (lf 136905372803301)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 138552693194836) (lf 140200551866527) (lf 140200551866527)) (lf 136903762043081) (lf 9298226494919463764140)) (node (node (lf 123705863954589) (lf 3391869) (lf 123705863954589) (lf 123705863954589)) (lf 56630151028807) (lf 1826911) (lf 132507057660081)) (node (node (lf 4094009387) (lf 13422878792) (lf 4094009387) (lf 4094009387)) (lf 5436448843) (lf 9445746397716005126304) (lf 70927023595583)))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 16912539772) (lf 3288719403) (lf 3288719403)) (lf 8707854109071898132676) (lf 107598678076773038304034852)) (node (node (lf 1319057) (lf 3490079) (lf 1319057) (lf 1319057)) (node (lf 104466155389082) (lf 12886425658) (lf 104466155389082) (lf 104466155389082)) (lf 14564368581) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (node (lf 9445602264933595480224) (lf 126458870415456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 14967070923) (lf 140203907735787)) (node (node (lf 99517413499043) (lf 1474693) (lf 99517413499043) (lf 99517413499043)) (lf 1646665) (lf 140202833862875) (lf 8389566549))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 108203214755541699262988326)) (node (node (lf 1269907) (lf 3522875) (lf 1269907) (lf 1269907)) (node (lf 106115557138589) (lf 14631305306) (lf 106115557138589) (lf 106115557138589)) (lf 12618104419557713690646) (lf 68727060930661)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (node (lf 46734143692867) (lf 139653412798566) (lf 46734143692867) (lf 46734143692867)) (lf 68725987057741) (lf 9372026984762366017710)) (node (node (lf 1035923583015338118) (lf 15033475168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128107132035269) (lf 9371954918371161194654) (lf 8523833451))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 1378133375235407890) (lf 16912621692) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 101553901283135817486237712) (lf 7584161895)) (node (node (lf 100615985488019) (lf 3342663) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691405487) (lf 131954818023496) (lf 106115691405487) (lf 106115691405487)) (lf 5973401685) (lf 139104127639725)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 139103322218709) (lf 111225898279995991998988336)) (node (node (lf 129205167038635) (lf 1187847) (lf 129205167038635) (lf 129205167038635)) (lf 120410416455883) (lf 123710025212065) (lf 141304224653501))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 33539064487963) (lf 16912908412) (lf 33539064487963) (lf 33539064487963)) (lf 1794261) (lf 1117024664621465828)) (node (node (lf 50029725442067) (lf 3391829) (lf 50029725442067) (lf 50029725442067)) (node (lf 9371810785588751548590) (lf 125358687682646) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930377) (lf 69826572574827)) (node (node (lf 1008894837821505680) (lf 3506557) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 98530627489893313900199942) (lf 53332690034719) (lf 8892402629997261095088)) (node (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 6241787981) (lf 7181475939) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1335431) (lf 141304359002361) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 1474705) (lf 4228243499) (lf 4228243499)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 1423171021246398492) (lf 119859250413626) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 14295802005) (lf 129758144315562)) (node (node (lf 6241394717) (lf 3440993) (lf 6241394717) (lf 6241394717)) (node (lf 4765294659) (lf 138553498501216) (lf 4765294659) (lf 4765294659)) (lf 1810525) (lf 132507192058063)) (node (node (lf 810742502000967812) (lf 12483338298) (lf 810742502000967812) (lf 810742502000967812)) (lf 57729796874309) (lf 123710025162911) (lf 8523800663))) (node (node (node (lf 188423) (lf 141303956250817) (lf 188423) (lf 188423)) (node (lf 3288719405) (lf 15033573472) (lf 3288719405) (lf 3288719405)) (lf 16040714439) (lf 128108608413863)) (node (node (lf 5704491029) (lf 3277119) (lf 5704491029) (lf 5704491029)) (node (lf 139100905971885) (lf 15705047146) (lf 139100905971885) (lf 139100905971885)) (lf 14564384967) (lf 68727060930605)) (node (node (lf 1302559) (lf 3441003) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 139653681234026) (lf 46734412161093) (lf 46734412161093)) (lf 105180088500219139439820828) (lf 9372022478413690945710)) (node (node (lf 319497) (lf 15436128358) (lf 319497) (lf 319497)) (lf 7969930299079227113608) (lf 53332690051153) (lf 8255266875))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 12148048020) (lf 12483723322) (lf 12148048020) (lf 12148048020)) (lf 132505178595533) (lf 7047258185)) (node (node (lf 963857191810515078) (lf 3457353) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691372703) (lf 117661971955796) (lf 106115691372703) (lf 106115691372703)) (lf 53332287332425) (lf 139104396091597)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 7822338331541218279556) (lf 139103053717709) (lf 141303419363565)) (node (node (lf 129205167022243) (lf 1474695) (lf 129205167022243) (lf 129205167022243)) (lf 129207314784459) (lf 141302345490593) (lf 140754468831420))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 94905178124558541550665770) (lf 13423263816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1761475) (lf 1117024664621449416)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9371806279240076607646) (lf 16644751446) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1794139) (lf 62129856897103)) (node (node (lf 3422855203) (lf 3408255) (lf 3422855203) (lf 3422855203)) (lf 118210990497987) (lf 69825498701903) (lf 974965)) (node (node (lf 11879686315) (lf 15033491552) (lf 11879686315) (lf 11879686315)) (lf 7315628109) (lf 6913024067) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597603) (lf 141304358969585) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 12483436602) (lf 11879702699) (lf 11879702699)) (lf 7449731147) (lf 129757741613220)) (node (node (lf 3422740499) (lf 3309867) (lf 3422740499) (lf 3422740499)) (node (lf 106115557187741) (lf 128655343566906) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253) (lf 68727060930667)) (node (node (lf 85837127663781805736280084) (lf 3375461) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644392003) (lf 131956697071716) (lf 6644392003) (lf 6644392003)) (lf 53332555816989) (lf 140203773485287)) (node (node (lf 6912532515) (lf 13422862408) (lf 6912532515) (lf 6912532515)) (lf 99135754527527676485877768) (lf 140202699612375) (lf 17181909224))) (node (node (node (lf 1237127) (lf 9482770506747171700928) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 15436226662) (lf 132503030849709) (lf 132503030849709)) (lf 53331750412361) (lf 127558852591782)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298010295745849426076) (lf 17047224446) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441649815) (lf 132507057873125)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 16913465468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 139103322218715) (lf 62129856913489)) (node (node (lf 58827831877675) (lf 16107217008) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443753096) (lf 106390194929471084095537232) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 12752183446) (lf 14362771542) (lf 12752183446) (lf 12752183446)) (lf 132505178579145) (lf 128108608659657)) (node (node (lf 270359) (lf 3244363) (lf 270359) (lf 270359)) (node (lf 105015911309487) (lf 126458065109076) (lf 105015911309487) (lf 105015911309487)) (lf 123709622509781) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 9298167940976811344028) (lf 132507191877809)) (node (node (lf 1053944578930204834) (lf 12483354682) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314768067) (lf 123709622460577) (lf 1153060608667254972))) (node (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 105016045559979) (lf 15033876576) (lf 105016045559979) (lf 105016045559979)) (lf 981902380739608722) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 3490135) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 125358956118106) (lf 106115691323553) (lf 106115691323553)) (lf 12765696389844770185242) (lf 69826438324327)) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 127008023060679) (lf 52232909938719) (lf 1007735)) (node (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 14832738507) (lf 1876069) (lf 140203773386943))))) (node (node (node (node (node (lf 548871) (lf 140203706269886) (lf 548871) (lf 548871)) (node (lf 15906349229) (lf 2031623) (lf 15906349229) (lf 15906349229)) (lf 14832738501) (lf 107598382910851810972958756)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 104466222637210) (lf 2031798) (lf 104466222637210) (lf 104466222637210)) (lf 12544308436063486509076) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3490139) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 869299194305052832) (lf 138553095848026) (lf 869299194305052832) (lf 869299194305052832)) (lf 14832853195) (lf 69826438291503)) (node (node (lf 3020202019) (lf 1089553) (lf 3020202019) (lf 3020202019)) (lf 8486430125394151096454) (lf 105784551419033653416149022) (lf 811059))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 108203214782563847118798918)) (node (node (lf 1220755) (lf 3359035) (lf 1220755) (lf 1220755)) (node (lf 139100906021037) (lf 13423345736) (lf 139100906021037) (lf 139100906021037)) (lf 12618104422856315822150) (lf 59930565189677)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 131956831289446) (lf 1630403) (lf 1630403)) (lf 53332555767885) (lf 140203773452495)) (node (node (lf 127005875298467) (lf 14630469637) (lf 127005875298467) (lf 127005875298467)) (lf 119311039013063) (lf 140202699579551) (lf 8389615723))) (node (node (node (lf 900799099506311300) (lf 3162371) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1080969475564863632) (lf 2031633) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 62128917192781) (lf 57731273498697)) (node (node (lf 5838659603) (lf 3162439) (lf 5838659603) (lf 5838659603)) (node (lf 1432179320012783646) (lf 125357748158536) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1777753) (lf 130307900350669)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 125907571876035) (lf 139103053766861) (lf 111225898279995991999184976)) (node (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 12175256455500821782594) (lf 106390194929469984315408416) (lf 114852565098911132447113276))) (node (node (node (lf 647175) (lf 3260685) (lf 647175) (lf 647175)) (node (lf 34638710399019) (lf 15704948842) (lf 34638710399019) (lf 34638710399019)) (lf 8855446076609906966672) (lf 132506789388489)) (node (node (lf 32437673631771) (lf 3244369) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (lf 123709622493385) (lf 9298240007367613317292)) (node (node (lf 123708011454623) (lf 3416479) (lf 123708011454623) (lf 123708011454623)) (lf 56630687899719) (lf 53332690034775) (lf 132506789224625)) (node (node (lf 7315234859) (lf 14227767303) (lf 7315234859) (lf 7315234859)) (lf 5167996997) (lf 9445746397715736690848) (lf 69826975227999)))) (node (node (node (node (lf 1335429) (lf 70927023743073) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 17046683655) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 130307766132933)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (lf 14564368533) (lf 130857723322570)) (node (node (lf 4093878299) (lf 3342687) (lf 4093878299) (lf 4093878299)) (node (lf 1153027620231053472) (lf 128657893703776) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 14967070875) (lf 132507192090831)) (node (node (lf 125905692565667) (lf 1490949) (lf 125905692565667) (lf 125905692565667)) (lf 44535120453701) (lf 123710025195679) (lf 7852564565))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 3277117) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 15033958496) (lf 139101174472885) (lf 139101174472885)) (lf 103367511432038939215052822) (lf 62129722662989)) (node (node (lf 14832345237) (lf 3506535) (lf 14832345237) (lf 14832345237)) (node (lf 55530236715075) (lf 131957099724906) (lf 55530236715075) (lf 55530236715075)) (lf 68725987057693) (lf 8855513644349823500462)) (node (node (lf 1035927981061849222) (lf 15301640197) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 128107668906181) (lf 9371954918370892693662) (lf 8523833435))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 103915996881045) (lf 17046683665) (lf 103915996881045) (lf 103915996881045)) (lf 101553901350691461298487312) (lf 7047274569)) (node (node (lf 118209782145171) (lf 3375433) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405471) (lf 16644636744) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348809) (lf 139104396091621)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 125907840344261) (lf 123709890928797) (lf 111225898279995991730552880)) (node (node (lf 102816082649251) (lf 1105937) (lf 102816082649251) (lf 102816082649251)) (lf 129206509478091) (lf 141302345490649) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 17047126142) (lf 34638576115755) (lf 34638576115755)) (lf 1745091) (lf 1080992019110461640)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751548574) (lf 126458199326806) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1008925627905638600) (lf 62129856929871)) (node (node (lf 1008911880453062800) (lf 3539325) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 98531217785703672605851654) (lf 53332690001999) (lf 9445818464107209818288)) (node (node (lf 7315234853) (lf 14630469639) (lf 7315234853) (lf 7315234853)) (lf 7315529805) (lf 6778806339) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1597575) (lf 141304359002353) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 1490961) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 129757943210180)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 1423205656064000028) (lf 123157785346106) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 121510599237829) (lf 130857655943338)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (node (lf 5033730115) (lf 139653010145376) (lf 5033730115) (lf 5033730115)) (lf 53332555817045) (lf 132507192058031)) (node (node (lf 1026915284114751620) (lf 1572869) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 99135754527527676485877828) (lf 140202833862863) (lf 7986798679))) (node (node (node (lf 319495) (lf 141303956119745) (lf 319495) (lf 319495)) (node (lf 7583703087) (lf 15301640209) (lf 7583703087) (lf 7583703087)) (lf 16040845519) (lf 131407143297191)) (node (node (lf 10182981046450943836164) (lf 3326271) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100905971869) (lf 16107700336) (lf 139100905971869) (lf 139100905971869)) (lf 14564384919) (lf 68726792429645)) (node (node (lf 2214846487) (lf 3457387) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 16644964464) (lf 55530505183301) (lf 55530505183301)) (lf 105181121531399715726917660) (lf 1974385)) (node (node (lf 401445) (lf 15704342533) (lf 401445) (lf 401445)) (lf 8560226109437932765320) (lf 70925010329681) (lf 8255135803))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (node (lf 103366241058964) (lf 1573044) (lf 103366241058964) (lf 103366241058964)) (lf 132505178595529) (lf 7584161865)) (node (node (lf 963870385950048390) (lf 3490121) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200686117047) (lf 119860995244116) (lf 140200686117047) (lf 140200686117047)) (lf 6510288981) (lf 139104396091565)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 8412670170696942895236) (lf 139103053717661) (lf 141303419363561)) (node (node (lf 837765199746654370) (lf 1490951) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416439491) (lf 141302345474265) (lf 140754468700348))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 94905178124558541550665754) (lf 14228570196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1761427) (lf 1925227)) (node (node (lf 102815008792731) (lf 3408215) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 138552827412566) (lf 106115691421873) (lf 106115691421873)) (lf 52233044189259) (lf 62129856897071)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 127007083520195) (lf 69825498701855) (lf 1007733)) (node (node (lf 11611234469) (lf 15301640199) (lf 11611234469) (lf 11611234469)) (lf 100344827939109294114947140) (lf 6913024035) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879702695) (lf 1572881) (lf 11879702695) (lf 11879702695)) (lf 6375989319) (lf 1062977070777794724)) (node (node (lf 3422773267) (lf 3457325) (lf 3422773267) (lf 3422773267)) (node (lf 139101174472891) (lf 131953878499386) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740) (lf 62129722712141)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (node (lf 13356277955) (lf 16644866148) (lf 13356277955) (lf 13356277955)) (lf 51133398294605) (lf 131407411994831)) (node (node (lf 6912598055) (lf 14227767301) (lf 6912598055) (lf 6912598055)) (lf 99135754527527676485861384) (lf 122610245099679) (lf 17181909208))) (node (node (node (lf 1368199) (lf 9482770506747171569856) (lf 1368199) (lf 1368199)) (node (lf 132504104607919) (lf 15704342545) (lf 132504104607919) (lf 132504104607919)) (lf 62127843434569) (lf 1071984270166769830)) (node (node (lf 954848892909928580) (lf 3195205) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9298023808193998979228) (lf 116561655005256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967038151) (lf 139104396091627)) (node (node (lf 6375596059) (lf 3342703) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 17047683198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890977949) (lf 62129856716849)) (node (node (lf 58827831894059) (lf 2031621) (lf 58827831894059) (lf 58827831894059)) (lf 1663051) (lf 106389051217826615441096736) (lf 114852675792889672658419804))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12282282134) (lf 14631207002) (lf 12282282134) (lf 12282282134)) (lf 132506252353741) (lf 136905372803303)) (node (node (lf 729111) (lf 3342667) (lf 729111) (lf 729111)) (node (lf 105015911309471) (lf 128657088397396) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043093) (lf 9298240007368016167084)) (node (node (lf 6509830175) (lf 3187075) (lf 6509830175) (lf 6509830175)) (lf 47833655337027) (lf 9298167940976811278492) (lf 141303419347177)) (node (node (lf 1417261) (lf 1572871) (lf 1417261) (lf 1417261)) (lf 981897982156300482) (lf 9445746397716005191888) (lf 2089087))) (node (node (node (lf 927837191354318982) (lf 3326231) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 105016045559963) (lf 15302312036) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 61030076801099)) (node (node (lf 102815008776339) (lf 3539287) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744801) (lf 126458467762266) (lf 141300197744801) (lf 141300197744801)) (lf 12765696388745191309338) (lf 61030076833839)) (node (node (lf 11476967587) (lf 3211649) (lf 11476967587) (lf 11476967587)) (lf 127007486173379) (lf 69825364451407) (lf 974947)) (node (node (lf 12685025453) (lf 15704342535) (lf 12685025453) (lf 12685025453)) (lf 15906480331) (lf 59930162520133) (lf 140754603065566))))) (node (node (node (node (node (lf 548883) (lf 2105473) (lf 548883) (lf 548883)) (node (lf 8707709976289488486564) (lf 2031751) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 107598678058756990325784612)) (node (node (lf 663569) (lf 3490077) (lf 663569) (lf 663569)) (node (lf 855787295844155546) (lf 16912924796) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544308438262509764628) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1153027620231151792) (lf 139652607492186) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 14832853147) (lf 110620845065368920025317422)) (node (node (lf 6778298403) (lf 1187973) (lf 6778298403) (lf 6778298403)) (lf 8486466154191170060422) (lf 123710025195735) (lf 13651140118578578866226))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 108203214782563847118798886)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021021) (lf 14228652116) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656798742) (lf 68726792478797)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (node (lf 1663171) (lf 16644882534) (lf 1663171) (lf 1663171)) (lf 68725987057749) (lf 140203773452463)) (node (node (lf 127005875364007) (lf 14630821978) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035271) (lf 9371954918371161194702) (lf 8389615707))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 3959840803) (lf 2031761) (lf 3959840803) (lf 3959840803)) (lf 62128917192777) (lf 7047274597)) (node (node (lf 5838725143) (lf 3211591) (lf 5838725143) (lf 5838725143)) (node (lf 1432213954964701230) (lf 126457259802696) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 53332287348821) (lf 130307900350637)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 125907840311491) (lf 139103053766813) (lf 111225898279995991999184944)) (node (node (lf 102815948431523) (lf 17046741118) (lf 102815948431523) (lf 102815948431523)) (lf 12175328513094859710530) (lf 123710025212121) (lf 114852675792886373586534460))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 34638710399003) (lf 16107602032) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906933904) (lf 136904835899593)) (node (node (lf 50029859676187) (lf 3342673) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200551833759) (lf 119861129461846) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930389) (lf 1957999)) (node (node (lf 123708011454621) (lf 3441021) (lf 123708011454621) (lf 123708011454621)) (lf 56630687883331) (lf 53332690034767) (lf 9445818464107210014928)) (node (node (lf 3288703013) (lf 14228185172) (lf 3288703013) (lf 3288703013)) (lf 7315497035) (lf 9445746396616225063072) (lf 69826438225983)))) (node (node (node (node (lf 1597573) (lf 70926889525345) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 17046757502) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 130307766132901)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 68723570860077) (lf 116560715481146) (lf 68723570860077) (lf 68723570860077)) (lf 14832804037) (lf 130857723322538)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (node (lf 1153027620096835744) (lf 131956428636256) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 14698504347) (lf 132507192090799)) (node (node (lf 125906229436579) (lf 1491077) (lf 125906229436579) (lf 125906229436579)) (lf 48933166964805) (lf 123710025162959) (lf 1675407238955302996))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714443) (lf 108203214782563297027211302)) (node (node (lf 5704425491) (lf 3309885) (lf 5704425491) (lf 5704425491)) (node (lf 139101174472877) (lf 15302393956) (lf 139101174472877) (lf 139101174472877)) (lf 12618104422856248573974) (lf 62129722662957)) (node (node (lf 14832607389) (lf 3359083) (lf 14832607389) (lf 14832607389)) (node (lf 46734412128323) (lf 16644915306) (lf 46734412128323) (lf 46734412128323)) (lf 68725718556749) (lf 9372026984762365821102)) (node (node (lf 1035927981531652230) (lf 15301910628) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128107668971721) (lf 9371950412022486253726) (lf 8523833403))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 12617949348) (lf 17046839422) (lf 12617949348) (lf 12617949348)) (lf 114912858317001) (lf 62129454227529)) (node (node (lf 118209782210711) (lf 3408201) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200686117051) (lf 138551887888456) (lf 140200686117051) (lf 140200686117051)) (lf 6510288983) (lf 132507057823949)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 125908377215173) (lf 139103322218701) (lf 111225898279994892218925104)) (node (node (lf 129204361715875) (lf 1187975) (lf 129204361715875) (lf 129204361715875)) (lf 120410282221763) (lf 123710025179297) (lf 139104127525053))) (node (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 12483739706) (lf 34638576115739) (lf 34638576115739)) (lf 1745043) (lf 1117020816129425608)) (node (node (lf 50031738740763) (lf 3473749) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751483038) (lf 128657222615126) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1117015867454570708) (lf 62129856929839)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 98531217821735768159698950) (lf 69825498701911) (lf 9445818464106941382832)) (node (node (lf 7315365933) (lf 14630838362) (lf 7315365933) (lf 7315365933)) (lf 6241755205) (lf 6778806307) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1335443) (lf 141304359002337) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 1491089) (lf 7449600047) (lf 7449600047)) (lf 5302214727) (lf 129757943210148)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187765) (lf 125356808634426) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237781) (lf 1941613)) (node (node (lf 6241361941) (lf 3490145) (lf 6241361941) (lf 6241361941)) (node (lf 6644342851) (lf 126459138850916) (lf 6644342851) (lf 6644342851)) (lf 53332555817037) (lf 140203907735759)) (node (node (lf 1026919682631049348) (lf 1572997) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135754491495030974873608) (lf 140202833862815) (lf 141303956185305))) (node (node (node (lf 581639) (lf 141303419248833) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 15302008932) (lf 7583703085) (lf 7583703085)) (lf 8781650092566125297862) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084401006900703232156) (lf 2031808) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610110881991) (lf 68726792429613)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 138554572243056) (lf 55531042054213) (lf 55531042054213)) (lf 123709890978005) (lf 62129856946281)) (node (node (lf 10920940892388130586632) (lf 15704563818) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 8560262138234951729288) (lf 53332689952801) (lf 2072701))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 103366241058964) (lf 13423247432) (lf 103366241058964) (lf 103366241058964)) (lf 132506252353743) (lf 132506789404901)) (node (node (lf 2214780949) (lf 3162443) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117039) (lf 123159530176596) (lf 140200686117039) (lf 140200686117039)) (lf 5973385289) (lf 139104127590605)) (node (node (lf 14966841503) (lf 3277173) (lf 14966841503) (lf 14966841503)) (lf 8412670172895966150788) (lf 9298167940976811344076) (lf 132507192074449)) (node (node (lf 1053937981860438178) (lf 1491079) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206509461699) (lf 123709890961569) (lf 1153060608667254972))) (node (node (node (lf 1433759) (lf 3473683) (lf 1433759) (lf 1433759)) (node (lf 94905178124558541550600218) (lf 14362787926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1794243) (lf 61030211084387)) (node (node (lf 120407194837147) (lf 3424599) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421857) (lf 139652339056726) (lf 106115691421857) (lf 106115691421857)) (lf 51133398212635) (lf 69826572574799)) (node (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (lf 118211393167559) (lf 52232909938767) (lf 958563)) (node (node (lf 12684992683) (lf 15301927012) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 7181459523) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 141304358969537) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1573009) (lf 12819243183) (lf 12819243183)) (lf 7449731143) (lf 1892455)) (node (node (lf 10109040946669330530323) (lf 3522861) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 103916399665325) (lf 16644522042) (lf 103916399665325) (lf 103916399665325)) (lf 1761367) (lf 62129722712109)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 138553766936676) (lf 13624713411) (lf 13624713411)) (lf 68725718605909) (lf 131407411994799)) (node (node (lf 56628003266595) (lf 14228168788) (lf 56628003266595) (lf 56628003266595)) (lf 114912455614661) (lf 140202699612367) (lf 16712007896))) (node (node (node (lf 1630343) (lf 9482770506746634698944) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 15704662122) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192783) (lf 130857387475110)) (node (node (lf 954862087049461892) (lf 3227973) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 117661166649416) (lf 1564735) (lf 1564735)) (lf 14967038103) (lf 132507057873101)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943859833552900) (lf 139654889193596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 121510733455565) (lf 70926084186193)) (node (node (lf 58827831861283) (lf 2031749) (lf 58827831861283) (lf 58827831861283)) (lf 58829979623499) (lf 106390194929471084095537184) (lf 114852675792889672658419772))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 104465886920854) (lf 15033860192) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353737) (lf 132506789404873)) (node (node (lf 270357) (lf 3457357) (lf 270357) (lf 270357)) (node (lf 140200551866551) (lf 131955623329876) (lf 140200551866551) (lf 140200551866551)) (lf 123709622509769) (lf 8855504637150434525356)) (node (node (lf 6509830173) (lf 3219847) (lf 6509830173) (lf 6509830173)) (lf 56629748359235) (lf 9298154428528259072156) (lf 132507057856721)) (node (node (lf 3288703019) (lf 1572999) (lf 3288703019) (lf 3288703019)) (lf 1053955576194228418) (lf 8302034753247350751392) (lf 70927023792239))) (node (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 15436529766) (lf 103916399583387) (lf 103916399583387)) (lf 12544308438262711230532) (lf 109412288176133265261609034)) (node (node (lf 120407194820755) (lf 3359067) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557105825) (lf 128657491050586) (lf 106115557105825) (lf 106115557105825)) (lf 14967087323) (lf 69826438324303)) (node (node (lf 11476983971) (lf 57349) (lf 11476983971) (lf 11476983971)) (lf 127008023044291) (lf 69825364451359) (lf 974899)) (node (node (lf 15906250925) (lf 15704580202) (lf 15906250925) (lf 15906250925)) (lf 14027432133) (lf 64328208785445) (lf 140754603065534))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa61ccc39100e096c15f8995106a20a440f8833135227044e289b90ade305c4b7885d121e170c2df84470a4e2664274899c987330e44c44c4198621fa261cc79f0c82201c4c080270042096c12e82bf0452265441a881f10660be44d489c51372093c60b817b12de06ac42e8661119a30e261fc92512e22332616c56509f52f8e4d080dd0186036c61689890f3619044ca879d09c6266426e899d09c226a40138023004230fc24088eb10aa233c1ce8447137219745f1898c987f144c2938c33138130f64758965122130b640380270046265441a8829103e26a44e089c508d22674293848111d6215448885bf0ad230b261dc7910e061fa261cc999088e0e7261bc103051530d6367805c98670ab43ea489392b6224a618cbcd123530be5ea8ba0985b11c44d24bc9804e00945e44c2b869e1852614c6d30ee1309e3678770984b1b4c6024c2385aa096a5dfcbbf125930865a488ec983f1bc460ec5e90c49223e10181948e8317a4315460b9312246c466888f004e0094010825d04b61e740cc82d10f3619040db8bb31362198432c865d133226b44dc839d0e82181630287770c152ece4c080270042007c30f81ab002e05ec1278253055602f42748bb298370b2412d4c1985be0a1260bc56f0f261fb260ac5a318271c943fe4c1186f618da607c7e9179a243a5edc7ff17b62002606c22900f92df65be896e981719743cc4415882a1fa2604c8cf180f259448e4c058daa0172601c6690f31300637d862e910725744414bff938a1ebc4c84bfd853a0a125fdc8290f36260c00f82ad04ba093c187817b03f6090c331819497f3129420f87e897ef1bdc3f44bf5855a0c225f9c2a305092fc6013802309092fbe36c805c97db1c443ff4beb8aa61f425f4c96512c52f9e27088350f312f9626e879e97c7260400f825d04b608a40d5801702f6093c12982ab05f202f45f0c4dd0f390e9e270881d0b2217942618473084a1e641d3838497bf138c3cc4bdd859e2d4a5edc5a50e3201f2478c2af00b9216e42d88f097b320a43ce4bd7904e1e725eac48517a724844a388ee97a3233c5e7c96511d52f364b8896e979714643e04bc98bd2181a5e3c8290f35229642e88a4978b20643e84bc3869e0eea5e0c6590f312efe1cc88d590b623525dec6c30fa52eee274879897730da425284210c492ede47b895b12e92ed6419879a919321bc4ac88c8976726641b2839897631e542bb836909492ebe388876e975b0ab41874bab90621e625d4c819174f0ab43e94ba592e224925d1c40500b92e863c683370c0d2e7e2f48602973b1ec43c34b8b87f62e2a0e0c20b03812e6e18a83e5078a0cf45ccc8d712ba22ea5cbc6190c2e101c368805c972b186430b840706a52dae2198b6a97271c9c219807c9723074c34a4b8f8bd61a643404b8d8bd61a8433f4b7f92c224be4b8892e96d708b403e4b6190361ff25aec3fd03f20172436c86d161a1e943d58b13162a2dac5b08b5d0ff92dee0e6828a96c321b458687a516261eac58a8a330f622be45b589f316fe0b845b04b718dd22c2a5b5c86d161a1e945898b710f562c545bd87f516d61f525bdcb7110da2c343d58b150f4a2c4c3d88af9146627cc5bd87f7170210bc288827d0fa92e2e1fe87d096f721b458687ab162a1e945bd8b12970707141434b8185c60b8403e4b7b96ba20025b8c86d161a1e9458987b115f2151451989ab0a8e017415287ab162a2dc414181f917052dc64368b0d0f562dc25bbc717102a1ff25b9c94712552d365a6800896af02b4241486d96f62c545ab886d16e62ddc589868b16c12dde43681d313e626ac5bb4b7390da074c4f989ab17022db457c87ad162a2dcc5ab828497130cc43004b8790b224825c2cb7d11e52dce4d589f310da074c5b68af90f4e2c4c5c2868d14662d545c080ab01ea2dcc5884b85935627cc43681d316da2be43d38b130f5a2c545c0868717072d743e94b8190da074c4f989ab16d62c4c5bbc7a716ed2dfe2d0859f00f92df642e88e896f721b40e989f313561eb45bbcaf916db11e423b801c96d3151402e486d96da0a244f98a3316d22c545bb886d0d2a1a3c5b689ab16de2c4c3d38af907b201f45bcc2e105152dde5b48b1516da0b8c1454b6f854e2d525b4cb6d146626ac3d18b1316de0a243d18b13054e2da25b7c69316aa0a9c1444b6d946627cc4d58b6f02422db40808b7510da2c543d18b6916262d543494b758d1e1a5410283fd00b92db65b68b6f96de040c57c82830f5a2dc65ab8b1496df2c444d589f314660a0c0a78b6f0d1e1a541fe8b71003a2dcc07d83d900ba01f4101822903012dce57c81070f5a1e9c0918b151626204c3ea4b71946627cc1ed83d715f201f43d682e116292dbe0a78a3313e626ac116807d0e4210bc58a86930f461eb45898af901f62d525b6caf90f4e2c4c5b5c29d15592da651989ab0f461eb45898af9054a0f4c02e486d8e461c8403e486190da212e026884b10c12d9e374862696cb21140044b6380120134422895d10bd2d665ac886a96c32c445afc8130ffd2d7640c8aac96b7235c5acc95d11c12d5e16f8a7a96ab1b2c364805c96a70a5c1424b51866e2b0a5a7c7950c492d36034884912be21b25a5c86d00d12d2642b8966968f0c7c3464b4588e611d400e4b43963a2c9c3218b3496832b8457984c71621) (ReplayFast.packedGroup 6 0x293a657ccbd14661e2426284dd195e289c304852719e1337e51f85eb0bfe32f45198a4b0f121e9402980510bf61b8c262808f011a180c48d891d123e217442a8857124a25bc488894112ce32e43de81190a4e14ac51384e909ba288c51588470f2e33d4521876b196e206c3738cde99eb111c3a286eb149e217e40f8a1e908f292c51f89cb130601fc6378a43088e33643a2821103d21b9c37686eb009a293c42f88470ffa21ac2b1806902ba170a637c05300a217ec3718a3f0bd6023c0468c6f0eda32dc32e86e70fb628ea64fc08d0116201c64f4ce18c8219746708a3a99e7069431f4ced834a18ea669cbaf19da013c4c387d5092e334a678cbd3090133be29d87d4997b139c65e4ced99c6291a674ca3f0d421a645258a4319d233ae4128a4699d32ebc34b8a3f0d421f4c5254ce7902a1f4a5d7cbaf148d339640a87d0975f013c4c38baf14561374669c0a5017932f6669878d144d2ebe1468baf197a284a671c829143d335e3c98cd699c30d9466dc6fb0c492ebe05685ff147e17ac2fd84c5011e0234029805114961b8c3d287890d42334c5198ccb144e13a45118cdb12c2259c42e885712de247c30186410c9e19145218a3b196e1dac3b88baf0dce201c66fca4f19bb15bc3f44cdb8d421e243d287c50a3211ac5174ccb8a4e332c2414cd3898a13ac2738a23144e0cdc5ea86088bff17fc50f4ccb98421f122ffca470bfe19043288cdb0f3517fe51f81830bfe21545238ccb1426182c50d87b312e62504669879b100e20d440f8a33149e335c66dc8331485335e34c86eb0e8a1fa4223856f1446138c5154cd3947e060c2ff8855148e332c509860b14361ecc4b985fb011a022c02980510f2e0c3c18682ad14961b8c669865d1486335c3758cd5149d3366223880f0e9d335e15f8a1705aa293c40487ea99a7291c3cb8ccb0bfe21544a08927147e023c046806f00da334c521876d0e66335616a8a1699a728ec35085eb0bf61cd4374866d0c4e13ac0d88a33101e1d1a665ca47030628fc6658a1f14261dec3b985eb19a228ac27084dd195e28cc1278a27051a0ab452586a10a4e18043e28b499692247a668c08d01161e4c50b8a4f05aa207c1864ccf851a093a666c4470e89332e52385fb0ca2290c65b8a2b09c6194c5114cc986ca18aa663c6fb0c4d331619a860099870cb41ae83988bff17fc5234cb98d421efa65ac5eb0d460ce430045ff9426247447581830bfe131465c8a2709d2288c3298cb50f12292c65e824e9983197465fc8250f3532f61568a1e996b28fc2f586010d2e1a8434c8a4b148632d424b825299731e342428c9d815a094a422c08f011a1a5c34c8c9c8bff284c0c3818911d6060c26289cb130601fc02789870bfe32e451184e909d6289c5198339066232ec2418529009a217c42388450012024405e82529977272c4c1807f015e02cc5b14cb99426060c19b8a27091a094a65bc7930f2a293c51d865d175d3286046808b0a5a1ef43e28807194132d641287d09967204c3e84cb1901e292c2a087d0995f138c26e8a23066e289a424c95f109121864308068975f023c046805300a21c445d786e30ed532b60cc8626975f023c0468815175d32ae42f804c995317ac047808d0d2e1a6452187710e2219043128a3a994f0cdc3004ca597aa18025b2c84716c9328e1b284a499430a3464fc30f143d32763b88a4299370b541864c99876a288a64bc337192b1804649cbd308fd24ee034870710e6242c49d4c91837606fc27d84f901da03c41e183bf16c5235e4ae88d6991f0c7c1fc8356991b05ec1294beb905a322c47886d317d5322e3ea87d30aaa3092613c45d184d23c615888f09913100c1ff8614990f1c54642c1a30c7132066408c838a9e1b5c3e84c8197de1f443e9855111e131fe5c583dc98fb1ff440082d916d531461c08c5098f7102402e85510dc531e6202835298ef2c242708aea98eb31d456184e1157d31d627184eb15d131ce202835698bf317c32a8651158931c638a876e98df0144029808f0dc61dc2636c8070f3531ae56886531641317e62f8b1a98cb318436b86d918c931a6521880d149d319e63086d50da631965b4805d18c70ac43ea4c618fa21f4c1578b6898bf194c5654c5d8c8e194c5634b698a8e2da262dc2d510013166156825098af0de431b4c558b1e1772602c12908123012629c94711a531463898636989f1a5c30a4c4d8aca16fa625c20100b92efe5df862498931ef4623cbcd12c1223e32086670cc2223a622c85d124a18aa621c70b16c130e62b78c1717ff2edc2524bfb92b623da5f1cb8509492ece4b888f2921b2e9448d48b38c821974331888f911e26c2010c0211379223e5e489ac90eb01a41628871127222ca429c45108151f6e1b28624882b104c20a460b852e093a250c90d01bb01a442988748043030c4c6802104b6265460d82d517fd00864c480c317c6263406e80db18722654305885d0f3a25bc00f825b04ba1e6c1688c43135200844e082ad17f6093c2eb817b0fb6183c447402181862f8c4c680dd01b630e44ca860b10ba1e744b78c43135213ac4cc84e7133a096c16a89c50f261e6c32082d1057e097401380210f162fc44758855119e0e645d984a113621fb432e88091371310e12d82d5138a0b4c16882bf130616c460b880b13820ab45fd8251024a)) (q (ReplayFast.packedGroup 6 0x273c037853709d6289c51183830f160c7430a8a371adf193c4224d6d9ad6338c2a08a271ada32fc6b58ce30a82289c6b6853b1466131451f806d00de290c6b788071026293c397856f0dd61eac3c986370fd20d6c5ff4d6f9ad6338c2a08a270f3635b632c8a370f1a211a6b5cce308e228aa440c95b110135866b089769ad3201c3ce4d67903e1e726b2c8330f39358e4ad88d09ac32dcc3124d5f8f561faa6aec71b0ff9356e2f486ab194d338e6718a469ab3205438887fc9aaf12943128d5596e623e21a1c08f0112273c03783b907760d0c1c44d53811e023437386fb0eda1af451f4d2b85460ba2671ca1f19c634ac6a8cbad1425338e6718d2a996313346584d47995e1fa2695cd2b0b5e023c045804f00a6351a6a7c08f011a1a5c350876b0e1228fa6a6c6e70fd5352e15f82589a93196431c4d478aba17946a2ca471a8720d450f4bc38cce023c0448bc29a83251c4a24d3f86ca34f622383949a77198c5234d379a6e1ff248ec4c50dce247269cc79506ca191c60e4d378e221c6c5218a3f0bfe193c34c8d2e9a6b1bc41b28d3397fe1fa2695ca4700a6013c69584e70abe17545098bad143d345e68b8a1e975b02340458bac88f7005c00d847a9a6319943b84d2f8bd6180a437c86f00d134b632b86149a57013c02984890ab134a625288d391f2251c4698d2780820e6a692c6cd19cd348e40c8c5a922f246448b4d218f4a1a6c3de4d1f8766288a68ecb7f0d0116be2d78a1e9a3734142df45af8b5e34665238d17942e172640f85c89a2b0a343e04d059766243a2e4c08d0116326a2d7cd050b9201bc03585ad0a6e16ba689c7e9195e18b2688c7451a1f25bc686c971127d342e320879e9a13311c3e04d07988e1fa2682c4690b91340e32e879e9a0316fc3e08cff97d2244267ec6590f3d33ee3748cf98be21892675c6bd011e0234675877090b319743cd45c980a6013c2e4855908e2216266fc7ab19bd06c60d8874699ef196439848c9919201a2670c08f011233561bd866109c60ee265ec4e30f3d32de2698cb1888e16ea2e4c5c70b921e745234caf92ea24a64ad8928995325e442d847e98df0afc3f94baf809e261c06680bc90b301bc0358baf10b216b25d7c053009e2ebc2b0858b0abd2f8e33384ec975f287c40c808d011633541864b8591ea25944a648478c82211a479c79506ca0cdc42ec4a5170a11fa42cc5c7148e01bc0358053009e1e742e485ad1026158242bcbe3090521164238baf0bfe28fc2f584c5011e022c52787ab108a28cc27584e71446289c19b8ba11426246c48f892110ba215c42c88f312de259c477847f0a2631bc52186eb123a158c2f18807104e0944525828d197124763c9891c98df1e4c047808d011620c43b785e30dce158c48ec7f309520afc061885584b6285a422ca4f0f2628fc3d588470bfe17ac2fd856f1882290c4228603123621744b7879b147e1eac047808d00a6014440388250fd21b8c373876a908f17fc51f85eb108e293c3d5879310aa28cc2b78c41148619a465e8a230c062434670485590aa211c52787930f2e17fc51f85eb0bf61314029805109d6139c5118a27066e2e8448d892110ba216449288ef19c211fc36f85130fa121564238a4f0f2628fc3d587970bfe17ac047808b14961a84301891b123a247c42e885510ae24944b7894112ce31bc65b8a4314661bac40487e90f7a158c28985e2908f1e5c2ff8a3f0bd632a452587a50d42180c48d891f10ba215c492896718de290c4238a2309d213ac5138a330a4e328640787bc908f28fc2f585ff1952292c3508603124221644778797098a023c0458847144e0cdc23f85130a4e147c5198a2f0b16178a423c797147e17ac2ff8a4b0d42180c48d885d124a31bc521891f10ae259c48e8855128224443d284c509ce28cc650880f19721ef4295884698df19a46378a22995317fc51f85eb195e180c34c8a430cd2288c5d08ca9144d32be262891b10ba32c4334865d144632bc51d4cb19242216447787970bf6131402980510dbe1f442898cb1146613ac2738a23144e33d619b847e99631e5c02885fb00a61b7c3e885131486247442a8911098a16c467a8a2709d215045118a2f088e159465885ba99eb144c490885911de1e5c262806f00da014c027847d08fe156419b8a230cc21cb427f87fc99d3206c3cd4cdf8dd61fa266bc4790209334e1ad83b4988317ac34c86eb101a31043014cb19466127c037806b100e32c450f85a918b6285a65bca43149e31a43d58cd69953139c51985ff147e17ac2fd84c5196e32a452787ab0ade32f4301891b10ba23cc492896f095233840618a1704b61e6c15f88070fd932f651f808f011a01bc0368697108a1e5c32e87330ed932a62738a330bf632dc2ff84c5147e023c046881b0f36197451d8365195e217448d8b9f0d2e1a843b68a4b0dce33946548541125628bc42c856511f21292657c365103617ec65b8a3f0bd623cc49284a50c4a158c64fc6e70ff921163508845104a292a5d7c0ad0bf6023c046805300a22ebc6748cd314961b8c5238c9f19be190465787710ca2290a657ca3f0bd617fc65e8a330f4a32bc2938a2709d2288c3278a4319e320cc50f4caf995e28ac65e8a330f1213143de896312ce215442b891111da247c3048483144e13a4511864f0726290c2dd881b0ade) (ReplayFast.packedGroup 6 0x381e5e68cde9c0b15e456a493192ca24c2701c11d06113806362868d07f218526ffc151050937f622e85e2980b1f4c60287d49bf71afc360805c9bf3072c141486b90d601a26fbc1f903ad37d62ca88029be716444004cf986ca33e26f8c39b073a0c4c19f4def8aea1fb26f6c17d0505219e026890b10cd37ae2bc84a49bd31e946f3c69b0f7d379628c8ad49bc7176c3b84de18ed2100c3b74ddf9012111c6888b6c928b25144a389149bbb2fa447a48d192b623441cd4db59b6a1d126edccdf1bb3311c6904dd782ce0c2a6eac7a30f7d374e2f48ad89093212400448bf92b222fa6e8c8e3117b257c45e4dcf853a1f4a6e6c69915b9372e0bf82829b93343c3a34dc78f4e14643de4dc5988e1efa6e1c1f50505370622c85de9b7f1bec3f44b5996b201a26dec1d3050536ee0b2810102b134363a289259a1a24926dcc83708be1dba6dbc7471b6b1efc6d9cbe9128136c61a686149b5f0664061825e986b0a2c141812116e91b7614b83048da31b4461a46db8db6016c36e4dad8f4a2e3a462c95d118936ae2f487911b531bc43134da794ee1e4c5444da596561e4c5764da3834a0982176c05900ae1b7a175c2ed00ee0baa6d0c967122614b43e081110b7d36662c187ec9b231e0c3c28d8f9ac21faa6c6c383084a10cc3b54d2b8aaa154c02e4ce78a9e154402e4ce585f2096264bc05900b60ada64ac15705dd2f6e22386e90c921a6c3a24b95898e11fa5c0c253049e04ac05e4b45972a00bc30c494d8806118225bc5e9192d12c61568d2a80ab015401d803d04ba275a02acd990962206c02a8bda870b134c64a4055903612c46ca8d99096e11c402a8719043e0b5c17287fd0b2236441c28d8f0eda1af43208a51131e29cc53d8c25056a1f54645851314ea134c6d143a7929a1e1a02ac4b11b3201f416c805519d20e163318aae80ab3664258807d0b4a12dc0a9881b1b2a11cc1c284c3098a11a40a483a705ce0b645c08aa70962206c6ca84b708e2366403e85a50ffa310c6728d8d18ba06bc6c2878d19d21d44673812f0ab2015402d8b4503b236840c04da38f1a36143e786d30ab204b412a8da1830635ec6cfc33714e5339640d8ce49b1b206c2898ce59b1a33926cec47f17a20e6225bcd990962206c3888d59181619743ff85a5096e18f4606c03d1819366e38c82e10ffd36662d18b769b2f134c67a4d9589c6300a6c9c2e7100136463b4876f0da611825cec337173a18045c389509b1f1d7c23084010fa135ae200876c8963206c24f8d6b19ca363c3fe84b10f39363e40d8d8d8ea21e6a6c5c2e70b4a20026c4ca0700f9361e288832707bd36162f485eb164521ae4ae886a9b070c7c1ef4d81960613a45604d7f8c4a24343004b858f0e2e142524d7d809e291a6bdc47f17a6181a6bcc2df04c1355e3ca8d569aef190c19b839517a211fa6bac6af0c05013e6b6804e9ae7035c2df4d6d943e35464148d509a3f204c3fe4ce390361e6247bc95b11ee12921a1c669068533763d286a10f792db63d18cdc94371e8c3de492b833218aa475ca1f0b92293a42fc08f01120d6c1b28d1e892b190c300404f809e11ac671404f949635ac24a8a3b0f2a16bc047808b009e014c2898a270ac21e2c6a185e5098a13ac511836510be28dc50d8a430c9224ac5b6862d0c4a1e042f985f511d633ae68b8a4e9977172450f496392d6216c24148eb83322db43ca808f0116179426284eb14460d944048a1711d6259447a897309561fac06182bf04bd23ae3c588eb12c611fc24187bd06661acc65d4b6d8dce1bc43fe8a4e925728ec3ca806d139e249c4958965128e23ac47c8483095602b40618a13142e0974129818f0355286e51d836510be28dc4b7c6630f35217e3c583370c8a11fc4758965119e211e0208398892b12542d78d6d10be12546718d6d130e273c5b685050a0e35dc50d8d750a82014c23b83571ae628cc6b58a27098e211c2898a4f0f2615bc6758a4318d21ebc4b787ed142e0afc64cc1a504b125be047808912ea25bc4ad897111ee243c2528cb106b632626bbc1d30d261f3c1444d6d9ae6338c02780531ad935d66b98847092a338c02780531aea35b4671898700a61504361861508ee0d4a6bacd73108e1254671804f130e273c0298bc30ac21b0c5098617031e2db25e1c4e9178535ce423879b0baa1e7a6b8c78b0d560cdc69bc7bd1243308423f48ed92b623b2423cce31ad616bc047808b0a26190432c865d0cc228dc5218a23108e292c3c486ab1ae228cc29b8a2709920cdc23f88ed11de256c4a38967124218043c087bd100e20242f28d37149d35c6423805319c6013c2d88d6d88d61582423c6611446196451b865d092a35ac67185af0a2614ec2a08a33144e13343c6833708fe23ac4b28911108e217e4098d5c908f290c5278c690ade32da24acd6b19c6144c51f8495108e190432c865d0cc228dc5218a230bd61a6442f853b0a8228cc51384cd0f1a325a48fcbd30c01217e34c85eb14961e943ce87890c82338c28988070f7a259c4b4895b128e247c4a286010c060cdc5138537146606d466c48478f3e12566b58d6d1496125432c8a370f12211a24ac79b19e21e6c42f84949adf256c48f449580a601446b686e11486292c6b5806d009e01bc39786371ae2158424a84e90c2a288c51b87891add35c66b5849f19c6))) (q (q (ReplayFast.packedGroup 6 0x227c4978c910d01392e5298e4b14da39563c98a5a9ca72b943c98ad29ca31e4c5734e4f96421e4c5754e4b9c9238cc5368a5914be29844c489d11422297452d8515098e392c5e788a308fe13ec27c833706720cc407780ed01e23934252888b12f21fb43f482c104de106c5a583a70bde2122726cc07082e39341d38247109a391446d88630c8e0f1c35289809c9b17a42f78e449c97296452f8a5b098e23d425480c304b62942724c7af0f6a2c1a723c7d10faa0ac45aa4e45806e105c1b680091195390e2928e41867211fa71fc3c7109a236a71eca5d0aca296a71dcad715aa15945694e398bda17bc5a64e3784ce13ea71ac7af0f5a2a4a719ce331c6a2be42bc8ae89c6b15a42b78ae69c672c5457b8565160d38c65888519160538be2138431077138b60e98c349c57111421f88609c5302ec15582509c4f2a043508a7c9c4b2c5428c8b069c47052c0b54e2186a2186a70fc227045606026adc1a30c7d332e0e98dfb0d1d331e6fd868c997301ec2168695131e0752640c65f0c6d307e3d487a515353006218838897fb1e9c3d28afe973b17c43c88cc696e32c3428c8afe96db1e4453f4a0394062ccc3508b20941f2a0c66f8a8094172ccc59c8b2b140f1ba433f4a03966627ec59049ff9b0a1a8430049fb8bd618024ebc9d7165a1a8458d49f7888e349a4f9c4350e6216ae03b85ac8b4f16ac03c85a693df01d403885ac93d71d543ae868c93cf1ea43d18aa293c7055406949df86960eca4edcb71161902263288b1c808b022402249d78d361aac58c49d39612146457d49cd938e27343de49cf819a096a4e6ca5f0a3229724e3c7a70f522a4a4e1c24303fe07cc34749a7802e269a4dfc7a90f7a26ee3558a60936f2c442678af29367016408249af807e00f431f49ab8d1a263c372498782fa261a4d3c0b91347094c12882010329267e274899b8cc21e7a4cbc4e91327199c3cf498f8d1a07e434a498783ea064a4c2cb4706a20f74346498183122e7a4b8c5c1128a1d3a4b2c78d173912de3c684b692bf131c665495d905e32024adc78b1ab523ce26488f292b3202c5b649578c86307a4aac7a51971254e3c88c00803b26ec00e4951934625524a7c99f12a5252e4cb8950928f263c4a749399386252a48cc9ab128d242e4df8938920b271c48c4901936e242a47fc99b120923ee4c5890091bf26cc47f48d9935e23ea460c99311bd22e64d388d8916f0b245fe407d930e230201cc985117100a60148038803f007c45b40438052010a022c0290089005600a807c8027004c03e4011802201f200eca03003925564f5801c92a7279c00e495193be00724a7c9d70039252e505801c928f27cc00e4939940e007248cca0f0039242e4ff801c920b278c00e490193a6007247fc9fb003923ee4fb801c91bf276c00e48d993de0072460c9cf003922e64e6801c80e701cc00e407180e2007201fc03f003900f601e801c807300e400e48b79302007203ac075003900ee01d801c809b22dc0264009916e002245ac8b7116921f645b887c80d3242c034486592722192428c93910a1213e49c884e916324e4460484d92b2213243dc95910f522ae4af88d8912f257c44b48a792ba22c2443c95b110d0e9e4b283a69147259448048a192ca229a43cc97110f121c64b88870913f25c447f41f1917207c20bcc8b902f1027e45c809e913b22e445541439232050a08dc9190235223648c89049117246447d43f5928e0fd210cc947043121ce4a388728f1f255c3c7478792aa1e1a444c9530f0d221e4a7878690f3252c3c3487792a21e1a1fac8df07e9092e451824a8433228410c41f1913e07c2439c89d03e105e644681788287222c0a148719112050a08dc8870235027e43c809e90d321dc04f406990e601a2432c87100d10136434804c90c7218c026485190ca0132004c8510011213e4278008909b21340044c918f6632426bbc78d1aed2e762f58b9c98831eac6204ddf8f26377a70ec795095535ee3c68d7a9aff17a46bf44b78c8a12da665c78b19952ee63ca8bb8980b022c6024d8d807e36326c8c77f1b21356e3248d5a91e71e344794c7d807e31f2633c82d18cd2f6e4078bda96db1e4c5b64c1f8f22307a1a1c4e9068532e63c48cb8980317c46004dab8c8636aa65ac78d19692e4e01f8b92816b008c05a40c9806603221b5c03706d50dbe01b836e86db00dc1b6433d804e0cf25cdc02717350cee013833a867f009c19f4449810e1122226c0870899112e043844a971b1e945c64e1b8cce32f263cc8291b9d2eb64148bac929b023c4a64c73805e31e2233c02f18e511960478466871300fc1c44383807e0e0a1c3c03f070d0d56017835488c3023c2304463811e1192122c08f08c502fe01580be817b00ac05e4243811a090a120c08d0481077e046824482d3022c0b440438072010a0b6c08b02d9011601c80448383077c0e0416b811605aa5b5c03f16d5034601d80d081a700ec06940d5807603520d7c03d035d06a601e81a886a700bc1a940c1805603020cbc02d032d06b601e81ac835700f40d54357805e0d5a1acc02f06b106560168194832700b40c94d8387f2360a647c02f191d386609785611c2f016c15e4e15870218fa709c4f10bb938463b484290ee1383e1c687449c1b0f6438e868c926b251c49a4e0b979a1fa2704c6870c2d) (ReplayFast.packedGroup 6 0x2fa448b87c10f7a3b4c733828d051e0a4471f4ee394be3c244b3896b122e149c26a88ed1dc616fc06f84829e13297c26a8a691da6399c3f64f0787ee1182782c79b0cc619647734e3f9312284429385bb07da212c47185bf02b6295418482d105a63bc42068e3f14c226fc67a844a9de3284c0088015002623ea733ca5f0ade296c2b985750a4e1ef434b87c105220a3c50889d113123bfc4258b4b1de21fac4ba897711da35047828e1b0f36295c32086631cce299a782ca61137e33d45338d9514ad3bc637387050e021be45318a6514ce19747784f038cd21e6a780c2370e993b4e52a82c105860afc2938a1113a2262413187c10f7a0a3414782910d2e0c24183815b09aa3bfc4258b4b0ae616fc4878bcd0fd230ec37386ff0dee298c5328a670cba1a3c11f823d1da53bfe35a86b114c225bc5334ef18d1a1d9c6288c111de137962938de49dfb0d3c30c49c9878e237402689c90011241e2f486470c0d14ce2998851120d3bee009890a9df325ac48b85be888314ac2204ef7812612a277ac23f0ee13bce37d8b269de30f4c2304099813212a2777cb7310ed2fe62c08bf89dbb107c2524bff8b022ffc61d4ecd8ae63b32620c86b1dba2d2a10cc21914da3104697c46b14b1310653587af14d231047758a551426262c6308c671d9e1a5c5338a650dd61fac4ba89771ade35046978eed836a1d1a775c6410f353ba62f58a649dcf299c3788a629dcb29943758a669cc71f543e986d916d131063d78a1113a2284c4c4898b14be0afc1618a550f3631946308c671d9e1e743208a610d2e299c53284c50dd63b943f48c4112ee25e40c48d41122e3ae43a385290462398c2df4ee594be3b8e2b78ee188e2296a76fc33707313b76655832f10913b6e2f785ed109134be509898b18ca29846308ecf0d2e34bc5324ed98ade12a276bc6fb16193b5658786eb16193b4e31c8ed182fe0752767cebb16aa318218bc317074d0cbe197847e9d9b10542dd4ecb866e1812764c4e31cbd3b1e3788ab09d8b2c6c3758b189d872acc3758ab49d8317ac5774ebf8cce1e6275ec19917393aee2a38c629d731d1c3a282351c553ade0a5830a9d6b0054008803c9d671aec3384eb18d020f9c3414eaf8d8e186a751c04107393a3e32b86169cd31ab4222874484e32d543e942199c9208647518a6d14d629a413884c50f3909c652c8a5f14ba14542b4827114c239a44bc89171c7f38fc3cd4e6994be29742b4879b1cd23a3c3f44e3f8cce198c52b8cb714cd09c628a856914222744138848311d22f3c44f8bcd122213ec27c879b1cd21fb43f485bb01de106c160826f07c6037443c88dd0bda0f1a138c5150ad228444e889891c7e09c43f6826f09f6240c3ce88ed09c611fc439c33714ad09c612482470a2a25d44b9897712f223b4451891708fe13ec27c85bb06620ce419b827101da09ac2078b6511c232ac22581890d5e08dc4394e3f8a2a15a450889d1131238fc3f687e905860b043ce84e314ae02bc19b847f11d2227c43c84f90bda17bc20d8b4c9c7f14544ba897312f223b444388a3122e11fc2f685ef0bd613ec27c85bb067203c42078e3e9d5b1c2431b4eab8cb2198c754cb0b0de22c3a753caaf0cb22ac2752c44709b216ea751c21917c229a2750c31306dd3a7e22386eb0e893a7626e87989d3728e44fc8860871f0e3c1c685ba9d3315a452e4e97833a066c5a64e95887216ea220c4410b753a4e30c86150406064a63fc6c318fe34ac3e84e81965a111c5644c7f8db21f4c10081f70c361a3c3498349085e31fa73fc6590cc639dc2238b248433086473f8e8114d13a4661e847e9d1f299437386c30d1a1f443e98b8b1d1522a64548903192209ca740ce8114b53a363788c0f196d3a067198e810f353a2e09785589d03198c3338e8714b2297c52e8e8114ce295c28a84a51d1334146584e879d0e2b5c2648ac29d0f131c2668abc9d0b2edc3f44e838a2a120a73fc21914d229ac5368e3314be296c2678e7f14a93a0632c866714c60d9452b4e7f9426262c7268a650f36190433186590cce299c5318a570dd639f62f88e7b86ca355a73cc6630c2d39de32c8667158d39d62f886fb1ce70e9c738c9730fd139be21983829cdb196431b421984322982733c4471c9708d43a642198b4e098c725821914d108ce16182c110c108667198a5b14ba08642678a5e8433392452f8e6d14d60afc5368c171cce25d44b9897712f22fec44388a3122e129425482470492294411984f90b7613ec1f180ed043108ce28d8517043329540618a1113a2284c4c4898b1c9a29943ce825d09d206640638a5706ba0d84426886f10c608cc38081bd043139b67248a6d14d6284c4c58a5114aa39343cd8a651cd225d45fd84a91cd7030c12d4e698fd2337c37d8a670cba298a733ca13131617ac5328e4d14a939960788b629cc7056c1864e61888e0e6a72fc6610f31396604380830b85393672385550aa62d5447887d29c97392c15f8e591c9939762f485eb15321c6c54d4a2f96122bac2b28afa917328bc00a8011002622e272dc33d0012230a72cca6b14a2348c52a4e4d94a629647198a5b1c9229745308e4d098e297a726ca6d14be26244e88a110fda14544ba897312f223b45fd88a3122e11fc24184a5095213e42df833706720cc408780931c99392e4008e4a9caf)) (q (ReplayFast.packedGroup 6 0x1e4432185e910121e8c35587891eea1fa44ba89771ade350470786009eeb0d9437888091f2a158c1b286f10c8620243d186ab0f123e5c3a28f930872111c5e489a913422e1c4b487bd137a144c4ca84e11ee93e5e01b86f10f22190c2f488090f461aac3c48943128224fc6b78be9179a2e7c3008bc90f7a1efc3f581eb066a046410a8f8f90963e3a7cac6431eae28a44a18d6f12b611a45124f93806e1bc43c886430bd220243d186ab0f121d143a38443071a180448d8b87179a25a43f587bd0f7e08547c7811903d2212a10ac6f10c8620243558215041e36ac49287469f23168c39288049be7208c6f94f8f883a05045a54f8d906625ba5b3c5f116cd3e2e307861108153e26009801500753e1e2be8c3a9f0b1c2431c4c5588ae31527c1c4d115e53e06273879c9eff0d446964f7d810e02041ce8a209ef715e45754f79847e1db27bbc17103c2070a699c6f706c234ca7bac8350bb93dce41a879c9ee307f41214f6f8d561d127b6c5310a5e08ca7b5c961113e13e27b4c85b1111161610282b6894312842c24f67864610ac1c14f658aa21f527b1c5e10bce109c1224f6197f613446514f5f8fd2337c3788b229ebb20d475fc4eb1d7d3d4e72385511ea53d6e13287ea9eb32e1c43b4f57810e02143a64f558f5e0b047a8c6f90fd52fbe36b8bee9e8f0ccc1ca402f9e8e1b0c016802f0c3516be7a8808b011e16bc2f34f539c8e09c41578ce69ea3022c04785e49e9f00dc01984aa9e9b17c41d34f4b809a239a7a3cbbd0562257210cc6970fb1044e10c8a6902263c9e4198a54822729b452f81130ad215bc7708a5c9d4313647504e6193161cdc655852b0d621ef239bc52d05221f02089cf4714ce29a453687af1422262452f87370caa111c08987ed12ea25cc4bb89791ac62fa46a08917131639843d78a670fda25cc5f4898b12f2245c52f8737142227444c486f90dee3c6e22384d91d4a11042e1852d1e35044e5368a5f1e8e29a45338737088e19543d78a111312044c3f4897512e625dc4bc8d6317d2350448b898b1cc31d1435886ab088e195426c80411d463a941cd83130a5a149c715c33f117e218a089ca6d05820b0c52f8f4714d2299c39b84470caa28444e886f10dee0374465811309b201047158e6112cd38ae3d7898b0582274450882c30dee21ac4c484d91c55044e37b84470caa28444e88989099a3c9c4b4896b1a82245c089844104661acc7a4c2370e9d3c9e26682c10586274450886f710d61ebc4c4898b1c57284c6b187af13161bc453186f70dce111c32a8a1113a226240208ea307360d6c7368a61137e0cd429682329427244c6d084411955262e14786b30f7d1cde52b873713161ebc3f6897517f6284c4bc891712ee35044b98be9125223b46b78e2b14c606c453089971326296426285270b7e3c8c70d8a5a9e472fec47684a901ae120a0d8cdab0d5606c45cf4e2b8cc2267c52c85270f7a26fc34b8e1b0c2a296c1948b948e6f1ebc39b4a138dce1bc453186611e4a18dc52d835b133e3c9c52c498b8f5e28444e88989057e0b0c1608a510e6e262c3f4897312ee25e45f48d41122e3ccc509852d0a4e3ae452c86ab132e2982509c7c1137e0a444c98e2b098a16ea4c5ca1313161b9c3788a630cc218e431b81a5034e0dd41bc8f2300791cde325865114c629844cf89931c3629642628a5b0a4e1cdc3f48d7392ea25e439dc8ed17f6245c2418d7309511cde39d87370b7633fc3de4f47843229ac5348f4590522952730cd631cc13d0e2fa819b0c4d3d0632d8c2a9e7f245c2e04f3d86ca0e5279dc44507e21d1279cc6b10e893cde30b861b0cce0d4a79ac46908d638ca6b0c70306c6358461d4f33846e1acc3a34f3197f612ba797ccff0b753cb60438e2a9e572ecc4664f2989ba33f2793c4c709493c7e0208f1e9e4b19846084f239d6a3c86065825a9e3f3a8c1cd832b06dd3c7644f890e9e3705744304f198d76185278bc61b1e2b261c3494ee3888e3b8a77fc51b1dfd3c4e59785eb16393c462668113888e32c408985c29e0b110c34e87449dff03b427d4ee38caa3a8a769c1a104b13a860208e6187363a841ce4e3f806e00c473089e09c73196c6084d2f8d861f624e6c6c30c350866131821913ce29b452f8e3f14b234bc52e851914d227344ba897312f224a448b8ed2939b297c52e85690a3228444e8898904c61fb43f4879b05860b047828a611c7227343e08eff05223b8a787c6f91c953c3616182c116953c2e21d836107353b4e5f48a1113121f043de828f05223b4c5f08a5b099e16fc2dd815d07da212c50889d10f3619043ce84e914ae32c421d8a671696198c32e8a6114c617a41b2819d0c5534be10c826313ce29b471f8d2e9dc728444e889890d6e1aac7714f098d6e2602771c84b14ce2d2c32e8c3b14c53b4e2b78be114b5399e3f682c105861f043de85bb1d9a0a3c1f688609c7f28444c48a5f04c6149c71f8a5d0ad229a4733897512e625e45f488a3122e27343e084fb09f207bc1f3829104d6013444388dd063619ec1e3840f09aa16ea733ca5d14be15a42938a1113a2262413187ed0fd20b0c1608f0514c238e44e687c103de3bfc1488267109613ec26a8b4b113e243c7664e3992ce258444f84fb09f203c4137841b1c72221a71fca5f0a4e29a426a8a511dc625d44b9897911da) (ReplayFast.packedGroup 6 0x74c3494f5184a6093c0958f50a16f093c85ac29f05420172859c253049e185c30c812b080e3d46102805c841f083c7a850b18f7a1f043588291195542be5d984a4a15b13b4855c043076942a64468978a14f08b417980790e5d42962688e7a994f1a6465350a388f2428623b8946a13f1024097805c90cb228c3c687ad09f213ec3f6841b02760254085821710ca21bc5a58885109a3b6c079909d848e0e9a84dd0990aa2339c61282a50fa542663ea87d1054e309284bcb55056a1f5234ec7770eea1a741df867e8d0706f4341509588be13942ee4cc58f121ad46624f098f123c220b0c83321260c240b0805ca12720cc453c23f060d0b1616288a71955424622085bb0b7e10ec0888860a11f206460a9089210642362d2908b85b22002844c819210f1c9c842c2d70ffd395e3d88e56a107285c0098011002a251a840c45f106e179a83fc027004a181249bc639126e18da83ec375007d24de1ba81a5007d1ae602689370d7141ee05489e2a0f31114292904ea0ef096412e815301a53e6e1dd8f9b076d41d652b8a6714b619241b28d5720e71ba45325071875a31ca5d1c253014a2e02005c00b17453e5e0058f969f13002c7c44bef80162fba7d2c00b1f4909c600582709c9b002c7264c4b8016312a731c00b1cc53b3e0058ece98c3002c6304eb580163ad2723c00b1c8d31fe0058c7e9997002c6654e2d801638b2039c00b00e527be00589ee998f002c6634071801601c201dc00b007501d60058074807b002c01e403f801600fa4d7c00b135d30160058c049a57002c69546d180161b42673c00b19cd30d60058c349bf7002c6fd4b8180162e02645c00b191531ee0058c7a984b002c6124beb80162faa632c00b18c92576005895c91e3002c4784c678016319a5b4c00b16d12d760058b5c972f002c5cb405d801601725bac00b16e92d560058b5496df002c5b7506f825e048c143506d8f5a41ae2bc87e8a0d30fe41ee506782420412832c54b10561f42831c6ab173d414e8298829121541760fa81d4a0a7002c82e9053055a01cc3e9906183fe090a82fc1fb0485417615687d5001641741568071061e09440b5854b01794176156830f20b70ab409487d4a0b304a40b550578246041a829c07d105a0ab482987d2a0ab04b405e505380163094128812d0fa94146005803d007609744a34f5380163d4a827c56f0b75413640b87d0a097117c32f83b4a08f2e7c4c090469ea720bc7a950498312411e0c38b62a08b13ac3cc50438cc21e6a820c4eb1cbd40fe275879ca07b13ac7f24df385aa37ca81dc8351f0140e638f8fc6a06f1c6c3ff5035808210467518411073140ce0a680d2a06315e466f502f818e15ec254502d8c8e0d9419b8846a03f010480f502b819e0982814c5811875409e0d8801c9fe33fc40d55025843a0c327f8c22b1fe1408e2bc84a8a043115c3b3501f86be0e6280ec0c320370afc12d501985be1ffa80bc4e7202b20743ce402b8f5a15e43f6400f902a2002006c5650951002e007800d001600ac47d4ed98a4e11fa016c7931db100ae015802d04a5404e390859f100904e609b81390fd9404640287551001403e03b80d2a01b3554255500b8f22044a804c2290355401e11581aaa00b1e943e0500190424002801c1650bbd400616a87fe9fff195c30c4411882211327fec32b16c53fee15182549ff31e947a64ff78f16147c3d387c09feb147c2414ff383a20a2a7f8c2230d1d3fbe11682f096f307445bc4fed8b020d842524feb8dd6357a7f4c5630ff93f9e113828a9f7319847dc4fe59066300a7f1c1a90c7d3f8637f886a9fbf10542244fdd8ad21eb43f684fb057e3f6e0718284915b14bc3de4851862a0f12149c851115a0a4a7ecc29705053f5e11082429bdf1ebc1618dee9fab206463e4fd38aca32c27e8c8170ff93f3e1f483eb08fd34ce2c08d329f9b0b3c4118fcb8b1620027e4c82f0fa93f1e0e8868e9f8b16545bb4fc389c23dca5ebc4e117ad3f0631d871503513efe2f685ef16c93ef63d186f11b6d3ee67dc801c9f77178c3cb85de9f7306c446f4b4f86ca17c45a74fb79946341465b4fb58c7218fc7d9c66107053ec6167881f10013ebe19c833116c53eb643c89609f5717c46ab4fa984420c327d3c16d02d2173c0a4880099471e546514b4f8dd22d3a7d2c6c70d8a0172371c05900ae1b8a7d1c79509563e866aa862a9f3f1e541b2864d008218ac7cecc3f07353e6e192842507113e661b3836916993e5e15982b500b92e8e3e987d105660ad45d14c4b8fa61f4430b812f18953e5618e83889f270a140fb828a9f1f0a1414482251bed3dd660389409eb3052c0b44eed84ba096405082dd01a50cee1f2833a9c1f1e3419b8bc99eb218022d9c7a910da2a5210aca330026004448c41eb8332352a0d8c8090d561e242f486430f221bc40d88625124e24a460389431dda2e7a0d8c8090de21e443d181b10fd6085415f87e90c8617a435587890b66250c4a08d6f12522fa45cf8601179236ac3de87bf03320fbc08c81eb1c1e096450a4e0f806e3e3a2d9c7a310121bc43c881b10fd2107470780370fd608540a086430bd21aac3c48f570e8a21ac06e88e111963dd43008b8712d21ef41f585b308913dd620e831307d20dac2b7844883631bc432188090f1225d44bb8d6f125235040d84e0f8de2)))) (q (q (q (ReplayFast.packedGroup 6 0x28ac50f8cd10de6289c2d78a33098e1e2c293808b146e199c3cd881f149e286c2b7821192ce1cec4b5407f8b5e28cc40786f3144e24ac51584c7143e149c223807f1226250c658904f0e8a158c52786e710bd01fe2d78a33088e203c422892b1456287c66886f3144e131c3c58527139601fc4c188ed17f6120c67580ad04a20a343e3896912d6350448b8cd90e8a32c42e28237042210842b8810f10c132ee32a8e9e92571bcc51385af1466022c51b8a47108a386c51184d30f16149c7958cbb12ce23b40458a371256120c0c78c9c99771bcc513878b0b5e28cc036806b00de371c23888b891a3202c50d485f903e1ff242ac57318751bce52386f3011628dc5e18a230caa2342379ca4710aa1bcc51d885f06b6285c0458a370cb218dc3738cbb149e445c468d1071485217e468885f1485234642a86f31476022c51b84dd0b5e28cc5e18a2309b20104037880f088e0e6c6b189430e8a1b9c8628e6c8de7137451585af1466022c51b8bc314461364020836510be290c22388d10de5217e0459107146d21560458a3719fa28ec42a8a430cc633c43d048558b5e28cc0458a371786288c26c8041088e1bcc6b18ea307360ca442f88548de716bc5198447101e244c4a18cd90e8a287c11a82370dce16bc519880f139601fc4c186f10de6293c78d881f1fd1445e2d78a33011628dc5e18a231bbe2152867c17d0329371615187d89aa7074c3474d51859e1ffa670c01719c1353e40c8c3299c305ec5c0492b88ea11cc03e48eb80360d5a1a1c789066e149c86a408b942e291c4758a47143e022c3c48d511495022e6a9879d0686288c50f88331486193c49588291496353c6708a2708de022c42ac4691455022e4148a4b0f4620cc52188070b5e28cc4e5808d011601fc0358983093e15bc6ef80d30dee1be442a8305057e305c4b9897712f22fa46a089170f7e33640f48f1a90ab0be442a4d53925633845138a1f09ba28ac4228bad1496353c6a987a30b5e28cc405808d01160c3418782bf051a371460b4d5399c2289c26e892b068601bc6a990c588da0e0a6a9cce1144e137451583431446287c2d78a33105220cc3cb8a4b148618dc6a7864f0dce377a495c343144633845138a1f147617a43228d5308de28ec5f08a2b14460d94036806b00de034c77887910fba16bc519808d011601b40358bad14960c34187880b0f460afc14b8c1705e625d412e89291255354e50f8829106643121a1cce1144e287c2748d5314760d0c52181b117b2292a6b6ccaf0fe10d0e4198d950685354e670899f144d33862d78a330f1a354c51d8d6d1496202c6a785271436259c4b588ed122e433c5118ce1145615bc3c984c7222b3c8c2df50cf8f1a16bc6cb8a329aa7287c036806b00de354c8678a4a9aa7354c3c8878d143e16bc51981b10a4e290c41991138f4616bc519880b011a022c186830f057e0a34888cd090fd5354e50f85af1466023c04686e70de2354c5218a4b10661db43b786970cd2435c511510f8a4e286a886c7930ade149c2528ddd1435442e2f48626a20b065c0c050d18ad21fa26a7c6ab148619746a7402d898e00b270ec7890d4217ac4aa8603051a060c1274d7d82f606526a9c6f1148620946a94d4588f211dc03e46bd8d7a1f426a1c579194516be6a285ae8bff0d9470e45af8bfe289c2d784e7148d345e3f6813f09511b7616486dc99d71e2c297833308fd17fe52385ff100e16bc8688a4b011e022c02785e30ac6345c52788091486442c3cd45ff948e33ac6a285af1a864344525808f011a022c3c987a3220a290c6be85e30ac617fc3f486e70ede291c885cd430f26132c27586630cba288c51b8a3b205a44261b290af119917fe6a187dd011e022c6a28d7d0bc6158c8828a430f2616bc265808d12ea2fec252835b148e13ac5118ca3147619743b88ead0bfe441e7c68a1ea20b291c8688a4b0f46350c3c98d450b5e132c3c5808f011a022c02784eb0bc6288c2b18d351476287c3cd830f061a196414682bf146e1fb43558dc4a2070bc40bf828a9dbb031c2c184a88843108476e4bf997662f345fc5101831e095287fc3290c2943363c590fe9a8728ac5238d43219943fe4ba897311da2fa423f90fd8f7a313e1948c4ea1f711d487cc0bd04a943de20984210e8943d60c18b9e923b075434a484580da01ac0378ef08c1319643cd45ff946e0cdc3c68a4f0d2e023c046805100a628fc36f85ff108a1eac2f586090c82246c3b78bcd17662472879c6490be24292878c25301422e02877c15d0b7d43b64168c32a1d7040c14450e98d42180a873cf4b08954396471844aa1ab1aac86a86009a6f1a6c3c58d36a1c724a431250e196e625dc4ac50df975a287a86ec6690f3d436e2938d20994f1e343278ca6a1b31e2c5ed852712822fa46904f75888e0cdc3a28f750c01435e29384d3096d43565c389690f79434e2b190a4a1a335b452350cf975a3bc2866c4e10b5d3cae6758807011e022c404880b148e290c519804f0b5e178c27384c509c213ac2b18a271456288c3cd86630cba28dc51d8ca31e5640b2865cdcb035143265d98fec8497213c12550c7909a04fc4374f9587723e541dd50c5949606c452146dd811a022c36e50c38592094408f8b52a1830a8c14150bf8d3219fa804c25d2012096a85ec7911abd42ee00c80bca173) (ReplayFast.packedGroup 6 0x9c28b6c04f212e1f428b5c12d04a145a602787ab0f5e1e8c1648e3515423b3c54d5167809e20a47675165925a222c26691638ade328a8b0c56f1a69457e1b284d10f2a290c6aacd5509594576215832307b903a600d83d703ad027e4258849016203a404f515b819a09828acc01901a5455e3938804a1ab053486a5155824a05a28a9c6570c71454628f8a1aa29f196c31c514d81f60a228a5c6fb14c9449e0ab9126a2931c5c3fe514785b20b5c7785145847e0c3a8a1c04f0ed21d9c11f845d19ce23c43eb51418a4e15bc47984c70f221e8c4ba897312f223b45fd8be9122e11fc24184a514361f048278339022a0da435b90e69e0f108c783513f899235c289ec04f0ba2059c6fd876ca277044c52951398216272289bc77d0ef620243278f2aa26b19a44189044a26713843d05119866e4462898c1a70c7144be1d389730fe5225e3d28d07148d16de1de8b8c83c31944795411b901e149c5238969126a36b45c68961113e35044b38d6f12d61a842f587a51e5632d430187450e8e0cc40b881e1087e082c7968b4b112e22ac42481c1078a03c40588c57052216dc08d512d906a297a895c83514a9070e0bb81c2a25308f418351278b123bc249dcbcd113e1fb43f484f9042e106c49d5125834e0962891c337099217a465187b911e944861ed8382a23f0cdc26487930bd20d9432287b911ea249c65187e10c491ee66038bcf0c021ee423f511d8d4235fa88dc33706ca44663228d7ea22f132425b511394aa0b545285107898e15942dd50ff9f5a1ef287dc3bb0087013c02150f380ae158286fca9d0d562a5a86ac0a7020934f6327833709a634f2862c6450c862b2a85fca6714b2298c4ad8a569f13013c0088f88892b17a424a507394ce41cc5314de59bca2b5c28f8af8a17b15c474b50af88460fdc23150639dde33ea82ec28b02fe06aa824c1551ee940ce172901aa05b168c811c7210ff9406e39187fe9feb08b43964fed809e004c00a801112713fa61db83b907fe0d5a7dec6970d1a275a7cfc15316d53e6616a8aa89f0f0ca41db4f7f84b229427bac22b00db013c0364ca19bca32827b0c78d1ec139863d48e608687203c1a14e758f2239d2678c46921f527fe33a89fe997320346784a4f8c8632e2395c791149d1ca6027811f00b9156e394807b0e55155e2ab80590ab53c7e26b8f1e9ec3193c7ba4e61901e398269bc7a51a6d3cae3c490d48687193c1a14f23804a4122785c0371f313c264048fbc9dff132c7914e758f5639d274bc0351d2d3b7637490f29da31e548574bf98f262fe275ac4cb20593a7e3ca8f609d3713447cf49ff8f1227fa722c9b11d3533c63c98cf09a3317ac85f4cdd8f263b7266dc7931fd93346265902e99731e2483147378f521cda653c6cf1efd262e3d4898a98af1ed477f4c0d899a3c2a4c0c64713012f0e18c8e44975b10d465c4a4f8be2336a525c6471e11291e3c48cdc948719245a74a3f8bd6329a51dc6fb217900ae3c9802a946f1e2c7fa4a338f26408a515c7ad1f0d289e38d863e86770c5419d4a2384463b4250fc17d20b9285e1db84250775261602780130022005446f48b985aa295236ec04f0026004400a894a8b5f315c045408d814e40ca045c04f0022005400989ae80df013c606406d80263ad2035cae3167e00b457a404f80de01ac036804f1de101fe14e87d480fb1e043f4404f948e022c51b804f1446199c70d8a2b143e2eb4525807f00fa1a5c47486171766063c45c808b146e013c5118bc3144e386c5158667011a16bc519879b100e287c50b8bad19a2207c36e8a4b0952293c4f385270186433480d87ec93070b5412c4845857e1faa39dc28d0b9302b4128408f8a4e2e5203ec07f0d2e013c511808b146e185403e834f144d02360278a23011628dc2d78a33148e2f0c26a8a2680fb022c51b85af146601fc3c585270d2e43fc5ca4053802e063c5c0404f809e287a028c32108d20d4a027c5c90716022c51b85af146601b4028806f00a6291c68c8e9f06a6013c34b89830e76183452186e1147e1cbc22388291d3a28ac1c188451cda192451d404f948e022c51b808f011a013c33188330ee1013e523804f148601f451f898511a6292a4c2c69b00fd01f62e48d191d3e014c1c5835300de01b403e8731011628dc037898480fb1724029838b1d3e0d4c0458a37148e196430b846f00f9234e41487d080fb022c51b865900fa2f944694e9f864217224c2c46b130935162b485190b7531a6409879a91a701bc00d817b070618ea422ca430b5e28cc5278c690f261bac6888cf08b9301b4035806f1de217240458a370c2a260c74f8a468b93022c51b85af146619042e48a2b099a291c3318659148628ec3ca8365108a3a7c30d818f117212941b285af1466111c26688d2917316bc519806d00d601bc2b28d4511713a7e02880530e76437c3704d3b864e0f72678c56f19bd1cee0458a370d2e1b0c39d4baf85be09622e4c08b146e172469d8a42939705ec8044983811628dc34b86cd0e7517265238469011628dc32c8845144e28ec0458a370b5e28cc0368a171256287c0c78bad0b9206ac8048a4b149e2ebc293878b0f221bc41288ce5222524ae5c090f1002e402239dca4b00ff291c50f808b146e01fc7c68a428de743344ac407f8b5e28cc40786f31446195403f46f39256)) (q (ReplayFast.packedGroup 6 0xd5c1aa83ff074610da929c3cb003611ac1ab8667236a20ea928c2a700b9493e2c681490bbd49361ff8352a04f409c46c4cc780ba0f4c663524b8d1e1afc6fd914da16a4532924c153029a0a2a923c22905e14916594851f15f9490e02c805b05753d963328c2a92bb20bc7b2895c8dfb067437e8626a437004c90d50638be2418a920c2d1061948fe15986d50fa532963c68ca4a47b092443c523b8e362012732c0ed1cc948e611481a8a46f323c1da4cf58ee633d291ac2e70b2e2012919c151051637fc0fb81d6a4632cdc4fb8b12a057069c130902b0982356a917cbc50faa0ac61588beea45b0b941738014a45716547e8515b819e47c2815d02b04c2456c8f89223007540ae173902aa4533dd431d5227819e0b4c130521587020b4c1689214a44b01046f8522386fe18fa910c2c90509487e10f876ca43b0ef427c521b80220054482521985a601bc16892179f12097290ac0132415484e38f871d1f1148463b7876703fe0902907c0cf05ce368c239847500e148361468bcaa4170dfc1c08011007d48260d280130e4a3852903c12702d1481600a8011002625426fac1a700da1c946fa5203855605aa10cc5130431480602183b8a3ff1c8440251fd970202f48fdc057032947e631c81a70b5d47de2128382a3eb063c12951f3834e0b9412c51f18e4a1c9c7c451ef90861ff28f6c1911ea2186a8f5c2df100947a660785c0a3cf08741214fe190520c1c20481ff00ba048c1424fcf8e023f827a3cfcf1e8d13f628f84fca3cb0aac154805ca3c71a544c78a22a3c311dc23c88de9b2b20cc6ca4df9854a37e27acc5e71eb217728efc7b30f622a4a8eecbef0c1a04ac24e4e6f991639bc8edc7d30fa2154c7cb4e918a2a0cdc7489106a3b307dc0ec51d785ca455a71bc661178d1226234846b15ce1ed4579846f08da25443ee8489057e2aa453b903b04b238cc0cc817f02f606940d08aed1c6e475c6a38aef0d1e1a4c373842f0fd21cc44ba8f8d1252442c5754d478df6351c5ce51d78c82191c30b8aea9c6f11a4237846d12a2122453b82bf15522bcc12c81a515da066423587dd207638cc5748ae70f6a28a44f489a10d2e38dc57786fb0be21fa44ba89731252228c498895318ae19fc3408417077e06ec1194e3788d211bc2368951091229dc15f8aa915e609640d28aed02f605fc23587dd207638cc5738e3715ea47564148e4c9c6f1a5c5748aa90f6a14648ea87e912e62fa44518e370f8547563ee86e70de21a5457883fd1f1a3d448d58112891311a42448aa8a3a71f543e88e6f8da63e5a6d4c6391cde18ea244c7dd08d211ac57387b515e640ec5748e330fda2f3449f8da915ea20a45f58bc71c9a1e74578864115de122427486eb0fa22afc8e8c697199936a62348da914ed473e1a891cd831e186a6d4c7dd08d211ac57387b515e611bc81d8e330fda296c4ba897312522fa483b846908d62b9c579903b15d21464237846d12a206640bd81a504a6093c576848d0f3a0a343cf88330f82190457887771b51472e4ba89731262221c1348680a393010c1d951c7839e004a8e2c18b056609528e1c17f03b201ec70f91c18c7e18e432d8382a37f1c9c3ff51bb834a19c28d7d1bb05660ad48d751bb84aa46ec2488bef0fb146f6144814f020d46ee05d8254a3730a6c14c805ca36f196c2d751b58fb246ce15382a500b946c61df8860a35f01745f78e20a35b2e443478b6f040a0ff4372509b9056426a8d5c78914c12f2e27989c71795058658885151605013e0278160a13f013c84f4f51809e3d4285bc04f216d42b602790aca12f013c84b509b809e426a84cc04f213142ce02790b29fab013c7ea4f53809e3d4a005c04f00153e5e0278f9697df013c5f74fa5809e3e92138c04f04e139360278e4c805f013c0174c4b809e312a731c04f1cc53b3e0278ece98c3013c6304e47809e391a63fc04f18fd332e0278cca9c5b013c7164cc7809e331a009c04f002500460278010802b013c00a4d2b809e34aa368c04f0da1339e0278ce6986b013c61a4dfb809e37ea645c04f191531ee0278c7a984b013c6124beb809e2faa632c04f18c92576027895c98fb013c63e48f1809e23c2633c04f18cd2da60278b689727013c5c94b5d809e2d725cbc04f172d2dae0278b6a80bb013c02e4b75809e2dd25aac04f16a92dbe0278b6ea35307bc149505785120a0c0a790568a87013c0368011002a004c01f863c8a7f013c2a1853f00b9469e2b28ca2a1d317ac87451a5809e3e5c8c987d29df7013c00a8efa9b13013c2cf85a11b11468e35084b6a3431ffc7ba8260a33f013c69586e09b1f1ddc3b987750de219246c7519d8bc217942008244a33711d406850b5809e42d28ccc201232f04bc15c5195840a464e1018256a323149c52350ab809e1984855518f809e0a9c152827d00ba2da41e98510a31b1e2c405910e9f3f013c12e863b1f3e18e28c5cdb30e894626588880f166937fe0ab8dfe88770d8c21d839aa30f08ac0d45185809e15242a6805ca307005c12e80a1134546062668ca2a2ff1e443f88caf221535b63c886f11ada36aa8bed17b08f211dc49c87a3120945ee8bc8b3f0f4e2c1a8bcc7a30f5a2c128bbcb370f462ce28bacb030f5a2cf28b9c6930d1a089c0ea48c1809e004c0088015118145c611281d4a2df013c2a285471f2e) (ReplayFast.packedGroup 6 0x199432b8c6706a6016402d81050a22158c2cc8589086a49f45a08cc7167a07648da92550fda06044ba819917f62c9c6a38ac919462bba953d1b51679490e0299242a4ff30c4308827b00f2006c00b83290b3e4a8c082847100b2048408e87d91e6e0d4c1d683a3075619942ef843724b61c8493f526d8f2a2c9a618c27b00f601e400d8017057e0ca43208357191e0d5402c83ad020a4a8c1778c310cd2198428885630b32162421a927d0d1a1e746c2880710524a444f389d724d249b404787ed12ea25cc6b78be90c021ef4939d27315b130c613d807b00f2323c00b801b06ae016408292a305de0ca461885110b32162421a868d25021f6417c87d0a547167c2884c3186ae016c02c8355191e01ec03c82bf0652190432f92a305de14442c48435198e319c59e91b5186109ee235827aa5432c645758b17158a0d94395529593fe299293ed27d25262bda92ac7a30f562cc28dad2a116753bce59e8c31965e2c745938b3b147630c44ff4d6d9de62cba319cb190df62c5a13dcd6d003609ec334866306a909ee6b6801b065219048da86650c22195c1a9805b07f20ffc85c8633252a158c2cc8589086a4a9c3ec87d104f6201c0c0819924aa2cf2953cb4100f60afc41e82c91b4e2cf459d928325421fb44ba88ed15c22c4494ec78b1db14a566b691b5003619941a983f90cae184403d851105024a9a319c6650b3e1c5c2388632a36b35b403d801b065219041ab8c8f06aa016c1ff90b90cbe11c495191b50b1210d42869295032e05f46e28289052e20f294ac4350ac601ec15f929d0ac609ec0c08199035e0b24120883d0eda37144038a6d24ab4a4c5979295164d46d600d8d6d191e4a8c320832906ae0ffc1aa865f08e242e46c283ad057e46d4288925505021b9c3aa85dd2552060c59e9293167649a494192a10fd625d46b7860716394aa603d92a7830206bc952c2c9156d4a8e2cf871724a94a763ec883d0592369c5439283167a4a74950c80b16214a763f689751ade2cbc4ff8b1c907b090441e876c9adb11ac6b65279959e4a7459b5275967e2bd42b78b12a4af49d45755247961615bc576517f96722bc42b78b0e9adb491c92b801b057e0ca43208d6d0cce184432c835324f2016402d83f90ac616642c490b922fe31e43ec87d104f6201c0c0926703324a6c558928b25261bc43f8897512522e743168ac9253f0d94577528ba5162bda8bfc5630cce196403d917ea53b2cfc57a8b3116262ca48b28a42a5372bc47d5cb39164a2cb494b86fb1f554a6658a8ad115ca2cac2938fb6a4e32ce45928d47165945fe00b80bd22fe095494c928524e14a665678b3715ea2cc476e8b28a4e3499c15f928324ca49c494587ed12ea25dc5fd8d41094a4a64164925ea533298c1b28aa4a52f2c941b28acaa5172b4459c8b331dba2caa8bfc27b030206bc164892b057935b6923925700360afc194864106ae323c1aa805b07fe42e41d683a30cc249ec2b185990b123614945929118f237143ec87d1032e09ec4038181033229b48bf92931ada2c6458b92958f56351a6b6cd6d15614a4e3c88da4a2ff2c945968b1b0df645fa948cb37167e2bd45988b1f15c62c4c34c878d0c0230c465c528b9b0a158c3db9267251536166c28b190be22c5a945d28b250b4a1459c880b161d4a164049284a51f2c5457284c715ed4a2e941926913ae0afc938926d2516023c3f68975251b35bc3008a7ca5170b24944c83f0f394a1e53681b114c14a164078b14811f023c57b52838f461e945995271a4fa4992923c46b24ae0ca49238599085a162485c92712501494e14b8a68a48f491c92b8329236a11c493c83ad07460eac32d927b07b2494c940d25b24ff2cec5a0927f1669023e58a808f15c949fe5978ae124c62c4293ec7951b4949ee85c855b086d49e6238861124ae006c1a9863307f242e4288855b050218c40c052538bba177c17e9252a48f11ac923527795e615bc588526f98621802923d25700360ca4647835521720e8c238926f0ac614342c48435248e49c63ec87d1053a2102923cb3b24b62d04570807924d219ac15f86410c7e05fc0d28289248e369c14b926d08fe149c52f526f8652495c647801b06aa0d5c02d83ad08e242e41ff8641236a144492a828104fa1b9c2ad86310302060c0cb926f0bba177c17e883aa4df496c59d8b41057e49a49329271123649bc5e68ae512b22b5a938d26913ae280c93b879324e149de501860524eb15bc584526f9246216c93752738a4e2c22938cb4115c249a4936926f8b921212936c8e911de2f345c38a030f461fb292bc07b00360b7c2cf91b524ae49b433386110cb206bc235818106a60a041fc8510a4db11ac00d859f236a495c647835524aa0eb43fb879ca4d7203c55652698f121e2c56c5267a4ce132c2678ad6a4cf2ba426a8ad2a4cb2ba45698af115de498e2938d36a4c329dc3ca8a7ea36b49741e591b4a4bb144413e87d8a4af11ac92b86110b3e0b7c03d925d182606bc0c082810a2210bc3fe525f94e62a0c5408a7f17b629ea92ec6110b3e0b3c16f807b0fee210c2388633075a0eac32d834d0bbe06bc0c0827b038e0174092825514a118ce308801b06a60fe41ff8511086e0a041c386330301495e2cf9257182619aa92dd189167549662938aaca4af167c00d87f724aa11ac647525588d6))) (q (q (ReplayFast.packedGroup 6 0x48629a4c6590356144423892e304b94d1e397808aa60f09ec983534588f2242a9a1d33715c94bbe9778b3a9dcb3b94536534187f20c7c1a9533f95321bc454e533da60a09ec16a90a2a677479412a5339a5822aea99bcad109922bda99acb3315a22ce457b8b2b06ca17c43748d56a6670d944235331967a2cbc5668af3164e28ec1b28caf0e554cbe599869b16714cae13d932aa65b2aa45528ab114862ad2995c477265311e44a5532780f2360c95f532594ce298c52b8a5f14ca436452c5323967e1e445945321956628ec558530584f64c1423b847925c201c4174531f80f60ba2982c27b260926ce23589b2a63b360c18f8074a637044c98cd1ab14d54c5e5628b19161232ec58d4c0998123a8a8a5d14b14c54c561b28d7ea6273a7c4ba530b874649aa980c8310f394bee55986fb156149ae18e8382a4bb2cc437d8b289f7349ac55a49b384f6323c4d98fb924ba1f443fc92fb104e4c0297dc9b3191e3ee497d930b26260a743ec5313a4ba1f443fc92bf10821624984530b9366323c7dc925d0fa21fe413d882b260311dc238847913dd3ee697d89b304f64c04983930b1f714c462698ae8a61f11e48f08939204e2412986c03b20113ee623c847706aa24e44828fb911b14c2e13d93070cd211dc1aa530980223bea983c47908ee242a980cc8f257e0b7c9819082a5e32ccc59c92c715ee2cac568891b174a290a4d9cc8f257e09ec97d9301260e323c95f930313664bc42885301991e4afc941864126024c1e179930588ee11e401d803d04b94c066479303065226cc980530388ee11e403a5301a4d24a8c2888015002201bc7f684710ff6162c4a78951042a240446c863f098e149c97fcc9313fd26ce00a801113660d5a948cb1f166217ac94852fd96422b945998ad1167e2ce458a85eb06854bee13d92e0a5f320b43b652f78f1a2c7297ad2f50f5e1eac54d52f595461ecc59952e9a5d22cf2979cb270f222cf2978c7f90fa14bbe59e880916694ad605192b4a5db09748c180d2a5d704740b452e98f262bca973cc1f15421ecc59852e584aa29a2971c0a701a54b8623b847900e54b7e9428b3f166e203458952dd9b0a4a448bf81b1248d275e4eb87bea5b71e4453152d583622cd2963ca03167d4af61d583ff06b14abe02c805b05714a0e1d1831d06a944163c88ab0a1d3275c9578b1e9de71e24874427b88d609ec00d8ef3220a184492a9283002604040ab85111b060f4c0e983530d1e196c3328730a50708a493fc1cd0301495617082e300254416779827b00360afc194864106ae323c1aa805b07fe42e41d683a324aa055c009806f039a0b2c17082db24fe4a0c33491050ac649a49658a89257a2ae4960c80915694af69278d85151229f43f689751ade18044eb92af96621a6459b528382ae004c1658ab6a20b3714882527f8cc22ada92ad0b9057e190492e851124d204041408471002601bc11682cb05c20b6c0c08d5b0306361455b86691512495440385dd250a4a4292acd8514fa181c92a891b166249fc59452558c0e246c5e68ab1036228ec596524fa5064952779c27b25820eac1d183ad1de6184432d834d0cce199495e8d83258a004c9278157258a004c0a984c323de4b1c398868f02fe4b5417592af24b64aa496b92d995c21e2c59d52d782262a7a96ac15304b94b4e4f387af15414b463f687eb22fe1bc492352c7a58a004c95d82d9035e060434587fd10861f647cb8a50a58b08b4112868e9de709ec96083ab07460eb400d832906ae323c95f8059257a060c00b86410026041411685110d1a158c96284711ab649f42d68ef31ee60bac3ce882724d24b446c282bf05a21e744038abb0fda25d46b792c69de73bcc3e8882b0cd53bce10f822d057e190477988070eda19aa968c9e724ab495459f52cf817a0942966c60712362e1c5e689691ebe2cfc5728b3323222c52965cb6d15114b2641b876ca58f181c55752c580264aec961c2d714e149a69348b1f0f1a2b8a960c01b06aa0d4c30883f9257b4af495fc157029e144295ec01300de08940c052bb85ce0b9400952b9a356044c5518a97153206c454e52b7a55202ec0c5805ca56b047c08252b38cc64ac65318a5b14be29b45338a5722ca234a956c42f0ed94aae5668af3099a2c4293fcbcd1475332693e8af716563324568526d94be202c536427b88d609ea618ca43124a2f6a469ca6314b629945218a5684f709ec03d807900360ca4618861111a60f2c1ec8423085a3cdc1a983ad0cca49b41778471255e4a042ee82fd0bbd49b6238926d0bba208c55b526da5022f1455b52438be2189a8f7d26d15e546ee56e85f115b5331e16a91ee91a730c4308827b00f601e400d801724fe0bcc17792ab198e3cdc02c805b020a14442b185990b1210d434681d903020664469927d0cce198c320927913ce4a149389243049e279c93e926723764a643c58113151a2a4454c8edd15354a6656e8d4715b546ee94c8af6998f09ec618807900f649fc17982ef0c220ca466392ad0b32162421a868d23760d3494092af91e21f62954d1e5049d46ee00d835323764aa2956c07b00f2006c00b8511020a016402b8121023a0d4c1d683ab0bbe090c3ec8839061d4aae308807b0036383432d81a506a64aa60c0805b03b1331e03c827b00f649fc1778c310c22006c00b82bf0c82) (ReplayFast.packedGroup 6 0x328c53f4f3d94e63cf453f41058d7a1844060938d0b1611e4400880510464e940828511085e1b72082c10500b204741a983ad0756177a9c6c0c108f24eec8098efb0e464e3497053bb88f24efc9dd53c1834209829dfc59f26a22a129decadb15a62b5c8c08abca77711c4194901125014ee65868b6716154e9670f92e0a73f396451852d795d2149c56947f5a6824cf49d580128d7b1af49cf938b08d611e43e887d906ae0d5495e8c8f00b20eb43fa93b125ae21049d0c2ad14d14b5e23592d725064e9296bd39f271611e423592bd191e0d5c02c8355075a1fd49d8807108e21af496b807700f2323c06085a10a2220140a6872d1b462a123fad39f08d6323c9c5847906ae0164082851125061af406087f50b1219ac23c93b71eea4e823fad39f08d64e2c23886bd0fea4b5e96b8ae08feb4e7c2358c8f271611e41ab8059020a14443e892830d7a167c3fa866b276f022c6ad89aea74b1af406093a50cd54ed6050803aa5af4ba497b87d10fb2201c42082ad25ad4ece8448ab6a73f03049cf846b06ae323c02d869322e605fc9d053b18b1a4e8a9d7c52716154eb608291c7086a14429d5c68d044e1a4a9d4ca7f0de22a0a813c0111fda2614009902724354e9e03b873081ff03fc03853a5a476383481b85a10fea289c347822301154e7e35e80c1065211ac233835706aa4af46478059075a4e7a9d1c5110bbe0514082539f88f211c4235866b273e4a042c5858d0b124d1c97081a327430964542539f8a2204140a285df25014e7653e939b83622a0a9cccab1155e2ae49cbc1b115694d3e3188258a533069c54246bda5324d3c9c5846b0d7a323c4f5534fa53211ac23c846706ae0d54647805b0cbe1a3434989eb22e61c2c386817d238e4d3c2c69390a69f2e049a75395a55e093a840c16521014d3e979934ea71b471c347538583921a4a94cc0c1065219049c292f508d611c423c846706ae0d5464792e90cbe4a6463387d1100e20ac59e938d03320964538538d965e2c445938af30ade351a94cc059271a2a1459e92990b1a16249a8c25b04b200ec0d08f88a533158c6c292e925ea4a9c5a089ef26a209640cc8c8d253202b458e8b2f16761a84652538d8a2243549c653939622135457052c796422ccc59f92c71692291a9c8c3ad075617729c7ca7d1502389c4fd538d84b62a129c5c54108cd4e169c283ab01822adc41090111b121c649c4c23d0ed94e1e0a2830ca70b030433787110ffe208455b5383955e291c55940c188ee03029c0d3810de21bac5915381964a1bec596537592524d6213dc589086d030613d840501824e043089374a70309ec202937f88d60d5a9bec225043e081a9bdc1cb0d253b067608aeaa6f30b2454252a58206242a060d2a501814dde96281cb26e71a3c34983d90e614a969528a84a6e3074c4854cf795021a6c54140c184f6101467b861108ee4dd49b980c119ee4b14308827b080a11ac2828c730d1a1a4c32d86650e624c0c0e4805d0a7a29a4954935f10824dc29b9ccf70c2209ec202847726e64dd62358f36a6e7030413d840508ee4dcc29e805d08f2141434981c912154dce23580c119ee184413d840514d214149af868d0d26158402e87f703ee2ef29b8d16f0ac1030613d84ff018131964148c64a6df2aec556880d15694db659e8b35101a2c429b5cc65156d4da629e805c818311dc0605339a6722ae26c7cabd15be2b4c5728adb06ca363a9b0cadd26c22b929b3ca671a4229929b2ca6926c74aa455b536194762b6a9afc12d26bd4d1603c9344818311ac060535991a6299a8aacb31159e2bd45948a43166d41c611687fc818333dc308827b080a31cc8388f3707460eac32d866526b2030455b88f105d7093c53440c1880a030417592a914a103062029361025a15848aa92a90181455641d85e5029245529b0c4710ab60ca4940853d26c20b44169850504a610dc7785361907617940a48168a6bf04bc12a535d903231929acc4051e6e4d629adc47901794d66542935785aa2ada95cc11325722a8267bc46b19ed4d568f28250a43f08b490f53539572202c5565351a5d24d3e97c92a725ad4d264198f78a68b01ec179528da1d24b9c7dc87bd251a259a995c63f1b094be658e8789167533de2cc827a8ff708fc97c459988ee119a13dc46b0ff609ec23c85990cce0d144854599a68a055c2cc87fb258a4cac9a0868d086a33dc98453458b321fec9628611268a09ec23b847926924d2c03a83d31e6e3bea995d345059e4caa5a3d0b504a91fee23593450b3209ec64792bf08f24d245a3868d0ff610d400a835500ea3bec9a6c6690cc21cc25a3c22d168e01ca9a4c51105021a4a9a2c46b268933de3318cf6a68b16649a4827b08ee4cf43339344a69711e4038533da6824cf41a9534984f616642359348a5ab2c7459e8b3b25aa2c9a9a4cc8f257e4c9c9818c8f002a0d5c99ec05b22e54c9e116868ca1430974178459984f6166423c932721414cce6578a3aa64f0b2423b894a8b3311ac2cc4cfb86ca33ea983cb3d177f2cbc5668b2715e617c437d836500822efa893cac916464ccc5774599a67a09ec2cc9126a60b4b7c5998b3f15ca2b4459c8b2b21b22c52893d32725c20bca4d9ca6b0f1629622ccd30505a24cf499389b30c2209ec98386590cce4d049a485991256449c95945998b32)) (q (ReplayFast.packedGroup 6 0x93a0efc10501820eb423c8dc5065219049ec835706aa4af4941926900b643e4334866103be21b423888de90db42e49f1828d052e3614874926926222abc3008b8712d221b455c53e3850605f4127486d93ae25543e3886d123f149c56e48dfa4d2253c46f88d9003a24e448c89510bd21aac263891f1db1077e23c8dc51f9611c49ed92dd24fa42e46c2924f0ab609ec81381cd05060a3414b8abb03be4ce49c08ab1045e06643138ab9124e2fa44eb53e193fe2d244aa53df8026068493f53dd8a1a0a2a87cd3d906ae016c08280c121f206540be8283052e2ada87cc10508f24f641ab805921f22ada9edc1010b1a14429ecc4790c222e029ebcb2515b62c8c9b1d3631a6d363e9e99381249e49f46c787eb0f1625d44949154a7ab29d43c58a86a7a72cfc3c58ae4a6ff4b840eb527fa4fe004a87cc29721f14c7685c8075253f1a349d58730875b0fe464790b50c220a0c1428b4702061ca40e581c72639041608292b3075a4e2c3e887d910524a7c64b937ea53f11ac1d692b3271604143ec82b30fa220a406083550cc24a7c53853d1a67a034a9e6c789155d4ec655693a38ade2aa22d5c07b0b554b76039807500e2409a966c78914f943560d88a96875b11ac1d647f59ee629c21d6d2b30fea0414194864124d20d543348661075a435496f93a325a64ae43be93230f222c9458b8adb26c63caa95cd2df257143561d692b306ae016464784670182294412d933d21aa14442c4847926a10eb608292b306aa198433483570fea030432083ad0652016c647929f27464b4c96f93b1049e060c0ca817d08e21a4c6c292cb25be49a453e92dd259a2a0a9d8d2d324d20a349d890e9150e1efc4b38d6f271d4ec69d5869308f2287c5c053a3a5be2c8459f8b2b16722b9458a85e913ce149c795529f84b235f449543ad820a4acc1aa86610cd20eb495e87f501824a7c1d68f72a53f119c647835700b6016495781df049e06540be817b002e1a4c9d893a30ab6162411790269e7b358c4948a7b253e1cac79e929715e13cf66b18f3c924b1ddc3b98a5714ce298c52f8a6517b6249431252b388d64aca9d6ca6d2743299c4048a6aa567041433386590cc618443fa80c11e6e31cc9d692b2a4bf350492f52b387fe0164333934118e64acc308935b04a54ace33186590ab6199c238847925660e1c13d8a5127424ec49a853a18f2e4f249a847f5820a4e843fa86590cc211ac1aa53a1820a204c23587d10fa610142338b6904023cda3fac46b0fe94a364078a7a8feb030408283290c821fd41ab8355191e0eb433484711ace29549d08fcb00b649a423c8b81030606540be817b0d26361412c8a7b251a2c7c57a8ae32777131c6bd53a19f962a9c556852715711fd608280c10c22198c33393a1103e20043ff85a10b3e4e943fa872ca6233ee455c4e879d0e2afc9888ad2a75f4d8c56d53a18c2211e45c08a54a5af4b5c57a5365966e149c5875363a75e2ca27e5c81d1f951af64f387c0820b041420286bd0c224d9269fcb2915ea2cdc5898d3f159d3f5e3de8ab30d362ad241ecc67156d041608287d927422ada345c7af1fae1fa2082ca8508e20412175c35126c5041635e8611020a0d449b24105820a1af434586570cca0bac320883d167a4f1c9558b27165e2b3457986fb1cf94c2e5988b0d1db22b7241ec6bd0d1619941a983ff268220f430880c114d2094c95a85110b122adc983823d25923dd470f93b504bd4c1e0368f8904bd1a2e3458a8490771a6c3a3468b88e21a2a053c0a700751a2e08286bd01821844175883d0d1611ac41d500391aa252241dc32925020d4c02c93410ce2096c86a85110b124c2c9a381a7274a18fa345c10505d61af43088329075a0eac1a7834d0d1620ec94085e714d24eec127483d8d7a400c32b810505d61994320846b00f2360c238832906a60ffc41e93cd25e64aac98353cf95422a542938a8ea79b20dc9e4483d80ee016c03c8733107a16342888145279713c42ef533d82aa4cf2801c2eb018204142359002a78f49dc59e538792b22a5299ec14d0a21400e03c8d8300ee0ca4801835300b60ffc121933d278e20e49e7883900ee016c12193870a214cf641d933d279316349e48510a0070ca41d683ab156e400c99e53a9a7521fa299ec471250127ae790807085d711ac35e82eb0cca03049a0933d0d1a1a4c4f587590e1a471c55b938727a14f260a285e2a78b08e41034fd79d8e2ad2175cfd70d7a18441754fd7820a1af40608ab7278a196c70693c9279620e49a083530fea1a3402d8fd7279a4f4628893cf82960c329e6c839270d4f2670693c927970d449df53c986a61fd41ff93c7a00611c427853ada6820d4c99e868d0d264eac02c8017275a01e439853c58ce22adc35e834d277f479453450038b1a400a9ddc1271eb14a7e5918ac91d024a7c1ca535d96161f6c56151c384c201b49e0803c820b1af408281c9a6ba2ada082c6bd0c22030408280770b424eec8e1923b08f220044028071277e19c41d683ab069a177c0e481470302096c0d753c395e6132c57053bf8d7a18444218671069a1a2e9548a6883931a2c0e4851101ee01728e1c5a100ee01e4308846b08e211e440280710e5a196c31883530302016c8e153bb8b420304808410588d6041279eca7314f629dc2238f3c9c070484701538d94e6) (ReplayFast.packedGroup 6 0x4b9c33292f30c8226f45028a45164e2cbc5668a9f0df617c4238933115e633e44938b7317d224c44bb902904ca0fcca25c46b25b10fce54f8a45140a26f435e8dd507e61aa411985311d6311ac5704265851e0a441328eb1046536be15f8dae8c1b18341d15449a37248829b8c47908ee4dc414454478a221a241444ec79d8e1e8c5434ec78fd23b1c5415425a84a183c534860b156d5116a218acea8830b7ca205443957a149c561544185c20b8c841543f8b3e4522a1ecacf06ca2bd2a1dc717100550e6229876ca86f0a945b4543585ba0b6c00954339b8a06445b45431a172074c0c083d90d1e08ac398542f98921faaa12ca6901825092a16d369075d0c0e2ee83030bbd0ebe2f183af0bc141be23b934a8ac341bc2b04fc78e1e3f1a9b4c53926d150ae1ec870d0d1950a62648e7aa84f1c14435542588f24c5aa11c6fb1aad43ce02d90f2a8330a14144822503ad4c5e30d8477031e242a5a3c19904b116660c890b683bf2c9c3958b2e8183077c20283a3018211ac1ac453f92ce25a46b78d4127be4c5a082c447157d03060608477020903062cc81df080a030429f849b168e29a22ccc59908d60e8c32d81df080a50622ccc59903bd0e8e0ef840508d60e8c23b8356a8434e6455d541f906e0c1aa0dcad7281f15bc56953fb95721e2c55352b392524cb21d1c3a308ee4aca27fc25514a90e8e308846b03be101427f80c103be0e8c941cb691f9b141c7c94efb80e61cb21d5cad7088e2af21d1c3a3283611ac0ef840501820ca42388efb1f9a0eac2b04fcd8a7a503c02e4efb956e3f3494043a38c2211ac0ef8405074613fe23b8f368747077c20280c1074601741d5c0fb025e0a121d1d41b09fe077c060941f07460eaca07855b1df6141421b4efb8182077ca0f834500ae18442028479156e4a0c77d810127f601c2a0fd41b0ce150762ec830aa83711ac0ef84050cca506623b8352a82f490c31683651591505622b827aa82746e418354118bd21f6aa07d37b0a123e4a1acc6590cc20d626aac7951aa9503696f93ff26dd502e0fb8692a8132cdc3c48b1aa80f46e41435405a0ea298a6aaccf906ca3552a01ca8d152a2a3c7db8a98a27744eca00ca590f1a29829ffc82918c14ff63c58a7497070a945c152f7a5ee2b8227fc4ff03bd4fee0e3828a83bf11dc0ef53f990624f229fbc0bd13454a468749291166d32b66568258a7d736149f55375a6ea25d29fac4350e5d4fce2c4858d00294fc6584880f16354cb69968ab2a7df29ec2938a74a5232cc45678ae3163e4a44589491f923e2c329f6c29727b14fae6b789290c024a829f4d27d23754f7e4fd8a64a7b30a0c10d8306a50746e4941805ca7af4d4c55d53c5955e2a9c5548ab122462a929d6c4cb09ae2afa972d11f15494ad683392b525c94e8e5978b27159a2bcc2f893638df6429299ac18325514bee1308a84a57b4bec3f452918bd61bac7b05283838a4f1293fc1f5049d49ee9a19334a4f3203c00e52658402065a6cdc81b1b3509fe13f8692a3774e043f4516182020a2a79ec58d1de1347666f86eb1b9132ce21884350c7d30fe93f81a30025237e0e3818083bf04140ef846b08f230fc64788df217223ea46fcc3f08d60d5c02d81df27b20d540cb8669191e4f9c23c8471020a030432088df196631e43e88807104e4fa479e933d1a393cf60698d1d84b629b45328a7d27022ac493e87ab1a3a066453d8181274606e43f4897312622e3c5334d1d8f56351c9d18a5e99671904194847108d64f6461f83550cd2237c659929125be493c23c93e725ba43a40ef931924fa0d5c02d81972506323c95e810501823474080933d050a144412d828d0ac62a243df8d07a702341a68ec47108f24d8c14687bf12ce034c6b7825b271d32ce46f8479187e11ac9ec93e706aa19a496e855b06ae016c0ef819700b24a0c64792bd020a03049ed827b26c6409c15e81cd106a0a2c286939091bf4f642358c3f06aa19a41ab805b00b24f9c08281df01820ca46598fcb1b0a065c235847908e2190498c90e911be4fac40f82bd155e0a0c1428dcb0c0206e42868baf1236248c9338805150e24bc42d86e7261636b45334c3f88d64f6423c81050182199c9a08c3f217200f401d8261214530fe9ec846b08e24f9c333866303be30fc3e88813104e4ac261fd3d908d6184479b83ff08e24f9c33383872682198c08281df01820ca432093e9187e4eb468e4d3f964a20245954d1d8ab6493c238927d08d626cc69f8e87260a49e4932938127ae44248dd8f3d02020a14288828b051a158c0dc8d1d253544265648b2d22c22c3279ed363051a11ac2388e8724f24f5c9829381249e46ec79e85630a1a4a6c14581b91a393cf693e927b221249fc79e819912ce351c6f3917ea6c70a146e5850d24f649fa69fd3db04f64f7c5284c3f88d6199c331861108e20ca43208fcb1d0e4fac61f8807264934763d2869b1a3a379a61fcd3f187e45528ddd1bb0be22c949b18b28a7d720043ff859f1c3e1cb29f4c47911f54f9e32c866106a94f96039807500e24d1a9f1cb370dd62cfa709c8371c254f660ef8a68a4cb499457a5365a6ca2b7a893c9310d014426288927b02024f7a6e1c1d305152d1e85a8dc3168d077e23581dea1f32b245919109224d21b655783ad8d422aca0efc10503be101423390b50c22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335e91e8b64907b1afca3d4587832a05f4a3645378ebe51fc6124139907a04e21d4c1571d6d077e112828482730fcc58e813925e64be49538ab71676077c29b85870ac60a34593864107522cbc9298a9f08d61bec3508af30f4617a45228a05137a2b849e191951aae24cc4b3897506d21a043e287f303763db229bc139156e0fcc9798807163a4be495381df0cde0a3459d87a3164e29144de86410a6e2b841d48b2f0d421bec9298a9f08e22bcc66b816702ca4f0c8ca893312ce2e343e283bd0a260e8a8cac5e91ade2fec494888713f62ee466e8b9d04920cc474b513d879646542054cd7a85a0aa453443a986ee4efa0efc139156e4a9c40383a903bd0ebe11e870f2279077e09c92a703be0fcc40385370cdd077e09c8ab7254e201c0ef83a98b121634984823d150a0b4418341df87e619bc5348139156e4a9c22f880707e64be4a358471150a077c1d7816702ca17741d4937919ae0c1a9bcc759047a08fc984805d079610da66bc139254e117c40383f325f22adca358b1d26f211c454281df0bba0ea41d7816502ce0bec1689309191e0174a4a83cb2329323e02d83a3085e4b241018f508747335c28841df8a264da411f830f0bae059402193c314d208fc22f8ae10c820c1c168930903be0ecc1d18c8f232b1d4421b41df847e0d6c21981df2592249c8ca8bcf16ad4de65938b2f16761904a4c83af08f2059c05e937914d21bec35087a30bd20a0c0dc8681126635bc779818304ad52669b493791f9951ae09c8ab7254e201ca3585890b1a4c2411e870f227a0c3aa35c139254e2adc1f988070cde0ddca3551c98b9e4722a4bc6d5055e1f5aa4ac45d0182102c964921f07961cca10ac0150429524e8dc82cb0615524600b80bca91f289419b8f7c9b7f1eac6df548d957e15bc561548b810e020c2e25489980e2fa46629470a90f021c0408a2906ca0e6aa42d1b9139d51c6a40947086ef11741bb54838a561ad450d54278f4615cc2ba873728e232aca1387eaa9031adc1478dd4a88f03ec9b4944728ff049c2f1547b87a642e248cc94f0a4e2462a36d14d07a61a4a9b8c12d04ad45368a6805ca21f14149bd4c3b9f2e1f5209cc83d28fe4dc454f8b3b07e64be409c87510ec21d7434b8b1d164e29144de866f07161cd497986411bf61afc084946d156e5204588811328f6056c75887a30bd2443c2938277038625844b5884b179a245c47185c11876112aa40cab702ce29a4a3dc2ab061d51b6a3d856328da2ada9b8d47f027237ec35f80fb14d242d49b84139907a04e4a3fc3f3163a2cec3208a69164e2cbc54294799c3a249c4b98b9d03d628eaa2cc933171950ae70e9458827304e45345389a17236f41e991b8827311ac09c52a58e060da4312413996761e8c1f992f9163a2c9c2f48a45140a26f4337838b0e6a4bcc3208ae1156e4e24588852704ee4a9454f81c3285611c45798b412282305c61d87e9042e51c44b3896b1ade245c09c542b87e619bc55b938928f5070e52586b703854a9614b947928ee2d4c14183d3254a04040e8942b002951e6a159478a8fb11c4579547b88e24f1aa3cc2cb059a4c229c4c45f106e51e42c6858926121c3c9c4547988be0ddc8f2883728d751aca36823f0e1a1c3c9848165061d4a9685c92a484ef1ad4a3081c39692443a09ecc071142292c433884b11362d2c09e8277038609d2a3bd0b5139d04e62df85bb027221ac470844b06720fb4300547588b6102a928c9cf1bf24942a39cf970fb151c639b8232a8cf23842255465852208ca4e7c285050603eca3343778d7e0304a32437386ee0dcc90c89cf26a151be0ce8705221551b622f883728d61b047bc546b80ba059ca165469a3ca0b24861828328cf072c02e54658d7e0f4ca31c5390815433e01b80350c5507d60fa90cea8c30ce435a8600a8bf10644284e1d980e2fa470e545d90561f5aa2dc45f09be177229bc537212951663508be912622554146868103720e9c1348a5328af0b241415455828a4baaa29cb25173a2cb2a28d21904b5513e02d91eca897512ca2750bd865642f2a27c19116d234baa25c2010d86063c7cb83d322e50fce1f98ab714d20ab4127860f03222da43ec542580f216346c353b1926a25da998d3b125790fce1f98b3c9fbf14c42978caa87e7509453483f30c1a513499843f387e62ceca1292d325de4bcca258a9f0ce22cd4597869b164e17c4378864108e23f7c8e5c97317d2472c6f34fdf95e60e2c59a8b2f0d362c9c2f886f1148a28144de91bb0fd63d5465c90290b0611ac06e8ae111ce099449389411e86077c3a28f0b1fbe092429790fe84cb2fa449882651bcd128651489e90941513630786c51ea14e8e2f98624883b43dc20e894312521caa9b9cff10d0606849b943f387e61aeca12860d14d24cc630d8191031e45cc1e983db00ba242c05b825105562ada3f1c0dd11ce1f8a341c17f1fe10fcea1292f307e64a9c3418b3c8fc70e641cd83e908991a0e33287350c822a142388683159a3e0c5938b2f0df62bcc67c8b7312ee4b9c2c087f3203a3552341cacd1f062c9c59786fb15e633e45b98977153e4b9c3f18683177f160c3f946838b6213cc5668b27165e1bec5798cf9125a2354493893106ca17c45228a05177e01041cd83e9089a238446b886b10a21a0a3f1c7e327450fce59e8b3b284a) (ReplayFast.packedGroup 6 0x2b3c58f84c906ca497419b8d7f0c4a1a8c3528927022f2f3c08b49ff954a2abc5538ab315520cdc4ff891b174a0d943958aba8b6f16dc53b509389c21e72647c337252909a680881c90cc619a4320847104d211ac6478af715da2afc57a8aef15a62bac19b89ff12362e9453b8b471739323e6c28c8f162e2c8c56d8ac7165229fc19b86a109923294056825914c632344d14c8fa4fa36142db8c8f15c62b3c26483650f71323e647825b04b2295c8788d7d0552424a647cd8506ca323c3ed8927125a301c4459119099239ac255511995ba2b64779818312562962647c3651b0a48b426487b99cd62d1c7d145b7a4d249f46c28a89191e29cc54387db124e301c9c78a75066e29f2134d011039219a423886630c8211ac88c8079268a09a457b8aed157e2bd45778ad315d60cdc4ff891b174a2e740cc92ed14b509a60e490110c8219a4331847108d6446488e8d85266a19040e486690cc64044238846b223216dc373911d08ae4d1403c9269057e49f42d892e709e609a459889c114922b8c5678b1f19f2132419b8927262a2f3c35186a5022f11fc08b848484d30724334847124fa198c6c28641293e1ee45648ad1157a2a3435091a30a264d5448d8b87125e21e44b4868104d21f129aacef303064aa452b47b99b0a1ee49b05119a23229dc16882d32409446615f921914fe127c93e8d8525ce49a45448c8f14e62a1c3ed8b7312ee1fac53a911f14f9323e37d8a808b6f40440e486630cd2190422b903b24d2323c2388af724fa2afc57a8aef15a62bac350833727d624cc5768aef0d424d5488c835b0b6e10da9aacaf70df62bba647d11d0392198c81d8d850cd219046479335962e2c8c56d8ac716521a842648337194a02b49aa8a62991f404424f927d223a0724331903b24d2361497386690c82323c59f8b3115c62b3c58f925d19f2249c6038a6b266a2e82647c49f24fa44740e493452076115c03c82bf0cc636143348641191e527ca2c936115922b443f5942b12e54d8624f927d1b0a1f6c4938b73180e25dc3f59361066e280aa4fc49f24fa2c845628ad925420d94264892d1116298425592a90186272e4e5825ca8b340ec3dc8ac915a22af48d19369047e3de4102830f0bae3dca8d1c6a1151a28844cc85dd0bc613140b383a3232a0ef4a2c47b9a0761f6c3dc892715ba301c779818325522962647c1c92076115c03c86631b0a19a4320922d0c664dac26491a30a26178c0b382fb00ba323c8a5d14b14d9468e19b91a31af64cd4532536b95921bec56847b989920cdc3dc88cf1d6918ce3198b20a45b2b7437d8ae4a23b01e402c853907960e8a808c46b223a072440d87fd0e322004a1f84710cc619a4320922d20221b9ca55522d98b60b64a5d8a7f240a004c0088015123223fc46c8901129e1a8488b511d88d6072440d87fd0e321b9ca1f84711002198c334864124d24daca59949f05ce4aec9168985240a00443ca88ff11b224044a78365066e4472a59c6630dce19a432094aba4c229dc53f9269154e2a1c53e8a731c4e0cdc98a536ba4d2533c16c94bb24c2261490280130022005447f88d91202253c1b286a1223132b655b94d529c61c84a70490b8e161ff20e4c1c9100e242c656936b0cd514d636b85450fa1045e08b8534a023316ca599011287e51ae17386dca62f5344a35490b921632b609c81c9100e52d2485c1c902722adca73925a839352ac48581c9027219042388b3508d62cbc59d869b164e1ba454f87b30be24b6455b94e715c247bc5938b110a4e1ef44b38a8512520b5465641c9a9ca072409c490ba9ca1834a55813908ee11ac2388479121619c4a7487210e464c2455b94cd299229a40d79317031e1a1c0c054e9a9ca183409c88052962513453454e7a99e2a12a72d4ab0cd5538e40c8800a70b2da428286cb2709538616b82d92611537e29390fea9bb47bc44354db885e0f7aa6ccbef0fb2186c10082b699f72a6454e8a8d153633ec5485067902e14ec7e894d108f233bc40090671fea10bc2884efb88f211dc9818efaa9af2bb43748af0a63f01e498f54d590321ff2a69ca610bd2298aa68c07900ee1cb2a67c82318b55336411908aa9973e94342853d01ee1442a64c2e708ee11e41c4807109de010c1d984630d8a186c0bd8258a98f4d94a2292d7275e290c48f4a078be2281a663ccc71009531639089ab87b226aaa61cb7503ee0ae2a60caaf297f1ef43558ab4a97b2c9458b8a99275e1aac3d487bca9770b5c16c8feca973016420483a2a96b50fca5a8a84a96f1c6416b8802a96b52cc80882e7261152ce1729010a9634b14a57c68f143e186a871d0e312cd52ae09c8ab7295640446c48719295b400454254ab956e04e4a54c2d51509529e51c948714415296009801511b126063528980923f247c59854a395322a446518a8ca93f50fca4f54a185ca1ffaa4fc7fd20221c641738feca93b4e0c939891f154e4644556549b8b1614f4a4cc1670bc552561708e2d00e551fe2cd87fca8d70b642d08802a85b0b8c92a80150022253a9dfcb731a821bd4885820d0e8d4de65aa854716de1f52875c1cb21d545be4178cee87e745bc8b6413987e604e4335516984b20afc8b487ea921306c45874535809a242429a525383a6060291ec125024e09427b6cadf03622b8a75bcaf103622bd209cc1391679)) (q (ReplayFast.packedGroup 6 0x27045248b37163e2b8c57a9411103a1ff437386aca8232c7c0128b37149227042d881c90c8213cc59f86f10d5b045c56784eb1ee62ae208bc795066e1324a089315124e1abc3568116a5e349a45728ad1066e4bc29cdc0e5273600940e4866d284e2aba90bc2e71eea485a9cdc0e5004a072433684eb202a4e6a8c5d18b0f794e6e0e480e5004a19b4a13939aa0234044551539b8d064e6c55d542789d63dca9c3c1b1157543569b9825d04b2054c96282ee81cb00940e480e5163e435455c9355150d4a369468ab8a6c34aec12c933582f624aa946c81f10021ff439094baa1ab2bd43ca8b13166e4b7c59f927525a61bc409ac7e912ea2fec494806b1b56030c0cc825d150d039693480250c824d8497390e901ca264450c8a9d15362a4454789d9152e2a549e786e902361e54263880f0f7a15c44b3896b17f6245c25481350b7d03960e4802521aa4d149c38025039243549a2936121d2361497392690c820394988949d12ce35bc301818304a6093c056828d251a2a9c556933515514a365788adf12be2c3a072d0e91b0a49a440f935510021ff415f86e701ca4a34541487195ae203c56f40e5a4c229d453d8a771506149ca6f8f2b0f7a092401383310672259c4b08a81142a27546b7811b018e411c2b8815d01ca21c29ddc01129494d16934934516414d8686a81c926c22a8c537935515154d8686a81c926c22c849c3ca7d26aa2aba9b0c02521aa49a40e4934526c229c440f88010ffa0b5c16c872121054d860e4802524d243549a2864126aa4c445548aa708ee11e43d4926926c22ab499ac527098e4cd4a5f53618f2a17a43d49269137228045209365161e0074a5f84c702de259c4b08d6f11da292ca308ed909060cc40568cd704a60944655818b255e042402e5355903e316a9a2c7a916724b7c5728b15251e1aac29387bd266b259c6b788ed149e120c972c1831939435601289fea023435454e4dd996362c64584927315d6376465c49ffa73a1f74459c47908ee4b74495826982f641da012c46b004a09a4531475596562c2c405811284d30094238813d8d0629fa012c46b0392198c1348c43004a2c8459f87890cd22b44320813d06ee11c49a18a6d15ca2c842f49163157504f60e482691886009409e8aba804b11ac01281c90cc649a458f866904d219043aa837708e229ac8088ab88eab009455c813d839220cc4ff402588d6072413486630cd249a40128471027a1d545578aa725ca2aa23aac1c908e20ddc33188b323461d5453051a38cc629f2459c1c908e20ddc33488b30eaa295c52d911f14b122ce3348a7314ee447c53a413d839211c4331813d14c2198c3418a7c827b0724134802508e2198c9348c4325a622cc8d18a8b0cd22a9452c8aa90f2219d41b284c90279468e0e4866304d20094238868318864b4c93488b314e1464644588888d0711e423b8683125522ce2f481c90cd211c41bb864111662a445478a8d0992294c8b1d1e5185d22ce0e4866908e20ddc33a86412022295c52d87bb8f220d942688a59027b2ffc19b85e90f22190475a88cf119a301c5e78ba5176622cc662860108fe2744508941128de328c29887bb0fce04f2808d1e50eaa29cc80884d109ae2b4a808c5e914ea30be19b8251049e02b40c18c2e8eab4aa423c84770d0741dc1b1c17b007900960e4866304d2310c808880710661d743aa8471155e19a49698363004a11e4347868320ed30e63c88365187140460e489ff88e24bb21b1ca91151e2a3454a93cf234500963348a730cd23a1c53d89ff004a259c5fd916314ed0096331926914f619a4743864106c623d44b9916325ae00921b1c66324d217a453d8737290219a47438641180e22cc662836293ff198c93485e914f619a47438641124e24b45b98c0717d2235448b897711663314a53804127de1cdca408791202200dc4ff40258e6e52042f48a1b0d6a4644013802513424eec4ce4363a32225d45fd83630aea328c53b51918f2237bc1b1c7910bd2433ca37919106ca0d8c5148860a5db19a494ac4ed0f3946463c890cf0c4a28543818860a0231cdca40879107360e64043833713ca27fea138e6684d307241348833156207241348833157209a40e4883108d627fa134c46b04d116d63c88a910fb62dcc4bb938684d309a480881c90cc619a432092690b6a2c5c5858b2b16462b6c5638b2910161a8419b9119a3222d244fd45b584d216d44ff8ab89aff060c49549ff8392198c80886690c8227fa2dac269202207243318d8525ce19a4320911915422cfc598925d150e2c4c58f8acf15c64c8c59f92691afe29ac26983371256060c5d0891b12462f345d288d5173a3a8c0cc85b518df31bc12c4d7f822624ac0c18ba112362f345d28d7ea2d325d447684829aff35fc5ce51198c820724331901104d219a44ffc47113fd35fe0cc916893ff49a4973927d13fe35fc5648ad115862b14a21936b291a202c44b4d7f9d0e36146bf8b2115d618cc92b8e7a9aff49f493483371afe44645778b0d123e468e2b788f2a23349a435086fb27d64c544b392d711a22ba26bfc08f17a6280a4ffd27d1b0a2b5c5698a8f133a28944f28abd15b22b94916856f12b2202c6b0897329124d82134c46b04d22ac40e4866304d24044334864109e611c493485b11b0a49f455389ff15ea2cfc59889c11492) (ReplayFast.packedGroup 6 0x2c2c4068112a5c747b452f8a6d101a402a96bc26903924b5c13480e50cda319c52a4f699ed211fa96bc66914cd4a1e19b8d7aa3db1e3452c4269839203946d282691561478695f83a2a32b369453850d596d2379e101824e84d309a40e480e5186219b46d2911d08e24dbc86a8de6a23b209c81f50d59b4a1904545926724fa4bd455d8aaf15522a9c4ca8a1d15664cc43c68699232a25d26f3c1c901ca36946188ab49b4b4ffc4148c3308123d441018b6884d30724072847122ce29c48b38c3108f211dc86a90510d9209a47a84c31904a48fc5b491d28bff13a42dacd6715610fde2348aec81cb11ac0728a6307ee072407280250b6a18342ff8fcb103a1ff41168c311fea44742148ab1293647b402e4c318e422614a658c308bff03940e485b51cee0fdc5948adb0f162a643d48025164a190458593af101e111c2ff8b230d36462c37387fd103e2ac22ffc1c901ca16d473b8025164a2c2c2238b29101e4ebc1fb860d15b61e2c54c87a90c8217fc373918b0d2e30c630d818f23c116d601283f7039219b42da881d207d16d60728adb07ee11c45948025164a2c5c35581c90f162a643d4864116164ebc40787bd12ce35bc2da92f1164516d69d78adb15da2ca43c58b0b098e2c9458b86ab101e2a643d487bd12ce23b424180ad14fe4d544d1825126c24abca6243f781ca298c01280e5165234fc5958a990f522c940e4928716464e049b992d71cee2ac47e18f731b4a2bb42628d3314fe39dc0208adb1f862bb47b984c50c1a1a6c3c58641289e014c9b49009186216d406192e301421444128828d23ca379c6db83e107ee259c11b82351f7622045fd815b19ba03840598e44a5af07240728a99004a2c945958b291a7e4a1c591938125ae4dce594869b15b61e2c3d4864116164ebc8c6918b12ce39fc6b78b1725e33bcc0c1892b14fd4a1e0728a7f004a0394a088471250e039401281c928224b5e336942715614a1e5948d3f15b61e2c54c87a9297a259c4b08bfb179a418e5858b2b1b4a2bb4968901d005903960e4906301ca4b5c528506388e2418a884c4e11d79402e529900b14d9418e23580e514d60394528802501ca0724943866725e226cc52a81c91ee613144f3927d0cce18343208a6d14ce3b9c52b8a5b10120d94020910920c629949b986970d8e3e949b481671f7610e43a29003a0060e6a9b9c61b26e6261c349868f07b21cc4999c2d104b13bbe77787daa2131e1488452f1936649f474392df14da044c5338a5b152a4f3c2b79402a50f039452892870392039496bd35514a9446e3ca911aa51b2ad49c38aaea50f0094072912b94ce4a1c53550bf95e22b7c58d9117159542f69788b20a05327045248b37163e2b3c57a81171f572cdc3788b3e9f3b2c6c3788b209eb701e49d34f47906a0c1a77dd0bf14c13b6620486e49d7b44ac3ce40e588d603926c7c8010ffa4c7c7fa4d55a7021ba45994c31a012034c2dac07705a609960d5825881cb072401280e50c1a199c13285b515c62b3c946847115ea45543ca84c906ca24b444584ab01862a1c9aa9009031e186c9ca8f5091fb2b7447e8abc8b6b16d4a2180e48bff1834402944d296116d613281c901ca199c012864126aa11c42da85ff103a1ff40298efa8bff4c442ff8ab3154a23f486c8aac91fb2b5c6188ad28bff4c4474392e7153a2bc459689b914822b7c5659365252e2c3c3ca85f10f163f5c4b388ed17f624a44438ed919462ee43158249217916d6306944d0c3611e423b818f261912867e18aba84cb11c4132441d9f3a1892132d42b03920394333802524fa09945718af5159e45542648365125a222c25580c30bfe2a1a132d42b25ce072407286670c1a009432084f304ca2a249fe8a7324fa29bc9c08a8319ee29dc7ad8a8084cb49f41328b3915ee4d0c5688b3306ca35545214265a4fa4b9c9c08fab101210744cc89e114422af45468abf15921e2c2f8869b23961fac81482bf04ca09644938ebc883b4b9c93e85b51f5620249c088fd083a1ddc3c58d8f15ba2b4c15f8a3b06ca096455380c303323dcc2628fa2883b20242d88f4715222bbc2f891cb0fd21fac7aa841d058612827a3c80906ca3d1c54d8a8f0be2132483191098f720afc6c84f4786ca17fc0618f5b15ba13247a34f5b901217c4521892716e62fa449889771bce3d6c3404f47901226d44fe8a3d15ba34cc25588f511f22fec5e78be918a625d47a3898b1baa51943f548fd90124e0434b86b30d361ac430d8a9b136a27f451e8add15de063c1b284c91a66402406184ab11f223f45fd8b7312ea3d0c3ed87eb0f0a17cc04f8f0c9f574e045788b2d15be2b2c94b84c919f23556496888b0956030c2ffc053201116d693e92e7260a4b7c74393811f56442434d8a3b018616d45618abd157e2564623918c8b6b1a6c2f8938125ce16d42ff878b15ae377c5694a3b84ba096c0cc82bf26662d9a2ffc69b27023a1c51d8d212316259c2238bfb0bfe2ba251dc69b0be24e0474392d7298e377c6aa892716e626a44f88a310b0209944bb8a3aa21349f48848aee9f573a1c578917f1f55510e02990a2a8570394012860d289a186c0c8818f22e60f649708731295d5046306944d08f211dc30d9373031e00ec12e539b866e2b42072c47101c91ab69da89a281cb49a401281c90c8213cc07285b12736))) (q (q (ReplayFast.packedGroup 6 0x1e2c8864bff8f2a2ffaa37c47120cd4cc600b9330a0570b948154fe182ae3f826a3c7ab1a8d1f3e3e78c78a0f3203483c529d8f2251ba861c4c725391fee39a87fa9ccf0a848614c7f88d631fa641c71b28fe40dc60a87fd0b4a399a415c82b247e339c8e9495d905e257464188f0a2bb1c6c40e87fd0b1616543ff81571ccf01bc31f808b044a1a5496283fd22b9396672c8e6690cb008c432493b8f5a24ea848ce592121045e3278116a88f202ca3851638f1a458a29fcc5f0a7d411e83f90469e37203c78d4eb99eae3ae2454c7b11151472e3d991caa283202c8a0411b8f16046a89dd36f227542c63d490b09ddf1e547774a3b8f2228eaa15c78b29bd4b4693e92d09a6b1e4c69a54178f2250aa9f4c7790f4135de2698d769873133461c53158fba4fa297ec795262909de405827683871e2c0e151c980ae511a7ebd24f25f9307e60f8fd6a2471e24891510d90164432699c7931a653ede2698fb697ff0da45ff4d618f2235822e8c5d123914efe32193bea7b31e54a0b523385964f62813c015204d40ae393902aa35b074c8d64fe180ee48ca6a3c7911a8d1f3e3e78fe09977203465d51a580b6469288fc78b223d41e62639078a03f193480f49bfa35626fa88dc793295d174e3c6911a875f174c1d754b38b1a532a90bc22d242d52063c49480a54b1e4c95253ed85964fb267cc79519f151be323946ea8c31e24a304e438f1a390a8eec7cf23b91bf62f886fc8fb71e543ed44fd8f4e13f28a8c78b22a135164058d44a20f14548835143906e450a86cc80f21b136fe3c88dbea92b132465151a78e4652526aac59729991fee30f8d548dab1b543fd519f8812467a82dc4cd234d0bf617e905aa92f20b4a4b545f904252da949c3e528bd03a603d80e890a30f94428402f905e00ba83dc7dd252512fe25f907aa0d30c7c834509f840a427a0cfc84b19562d2c0cf8b649e773cec19e54b18d86185a0cfc6f5033e189aa57c56f1b7d52ae17388c0a94f1b0c30a9395a72a185a8cac477168901ae238919520ce01aaa52c3fd0dbd0ade0c8861680d70adc7a2806aa93f2ab45598f6115494656035919514a13d8634c8f60a8cb2094a32549d98ce30c452a54658a6a1b34625545989c21e7a969cad710162b92035c47100d54a8e223865523153bee326864b159501ae0728efb251a01aa09ac3fd0c2901ae072813525463beca4d940324fa516496f946516522c4c59f92751f564b4c3f4897517f601ac0619009150d5196951946520ce29daa32d2a320ce51940728efb25465164a4e878b28064b7ca085465a546419ca32549da0ce29d2a4dc18f2165504653f926724fa2a0c378941112ea25e448b8a7b27de52262b79114a8cb039477d9403151151660728bb51df5510e2028614a54729ac52d8efb01ca04d43cd881f24fa1e7c2628835100e3e344d98a5914be29b477385270ade4a8aa15c6fb1ff225cc6af541192b229eaa01c81f0f354ff69368112a5d7178c97585109e2b4d0478a53c989da1e7a9d3c18f16894e569a09387a756287c3495373907e1e6a9a2d06714a94ae698f88049df704d452a847908ee014c4a54135826a039477d928d906a1e6a77dcefb1571435e19b93e09df704d477d8835056d418e41a90449df72ac477d8135056e20749464efb826a0394767c8310f3504d609a8ecf103e0ada767cab9155e2ab45588aa714aa03947678efb21be435c5468cbd20ce29ba77dc5e9154e3b3c07287a91df632f455a834315493bee7679269154e149c98887a9297e259c4768d6f14aa03943cf84c5090602b41298183149e419c54149ff9ade3bea09acecf026a24265898b091616242458a41359d9e4b7c93480e5026a2ca456d8b17275e52f44b3896117f62f344f38b2513fe1e7c26284e31ae22b1a4ffd06314fd04d609a847124f904d6767926925723b3c96f847113fe2c7c59f9275166e3eac9698134a54735cc4ac49ff9d9e40444ff93449edb3db456c4ecfa5463b3c52a52a388e24a8a986c20100b94a8e7678a7120cf11e423b907706c62e02767c0e51769363e051811f01791e865ab82508eab20cc55345378bd20cdc7b442b781ca1e6a134ca990eaa2ca20e4c4ed0f41039623580e5039209a415b86630a6e204c29a8e631002347c3e884770d862fbca6d8ff502424a8a29bc1c9056e09a407288131cc618345b487cf0402186a15bc1c901ca09a44098d8f1d9e14ec677904d040a14dc8f682b720ce04849864d7786ca111c6bb536194c629645308a5b222e295a85fd0bf16494c364098d1f0fa21a142884ecf9b1e3b3c52a51e194c21a645324ecfa61a09a407281c91026200468f93ff1d763b3c16c8ff5085e47845b487cf03fe05ac187530d81ca072413488130cd2015494a4d8f81ca0724134881318620fcc68f88011fea10bc8f084231b4a24ac6c751e1902620043e882ed23c1108e2a28b691f2e080c3e9426983920394134930d104e14ec67785350fa21b0c5f78121024e361c28884230bc54c3607281c904d211c49865331819a4022986cc650cc64dbc333927d261a299c5318a6d15163a1c52b8a5b0f5e34d42b78aaca61b319496b8a70a5e3398c29a8f96a5af11e423b8053261947b6677853b1d7623c45c5840327920e8a134d2d70e6a09a40e480e50cda11c488e927d14c247b49718a991656) (ReplayFast.packedGroup 6 0x1c340098101051220f485a4b9fa7ae1fa43d18ab893e70b7479048fd88f204f447e88b292c7131c55649478e1e074492548fd88ee4e3c03980710db922ce09e88b316f2532c47e906f1af123f65bc801324aa53aa459c60d027a295447e81d3128e258c0c088b3035e08a41158c348f771eec56d4963827a295430688fd128e20fc484926903a64dbc0c1818b1166161c8a686971db20ff45c886e713e614440808fef1b7a0a343cd86411572258c6ea87c70a4e2b924b1c96712c235bc5e6895916562e7c590494783a60a8c860828901f62d5412793770b0d23f609e8a5511fa11dc98748fd8546093c0ca820326ee37e2306c13d128e535430647c98d9e36c2306d4f1027a29544a390130f92428c0c794650cce1834743861b0d2e258c47e52f180b24ca24b1c18f23ea093c056828d26222ab4978950f0f16149c4b187c6aa1f2cdc56794ef1661540654392531501519630b8619080e42da994c0570dc123f656d8adf11fa2b8a978cb231652494e3d2895e9f8f063c9294b9780ae06445cb494794aa3f1c97893290cc604f4a4d8947286742d485b8251032250c66c79418928f1b3c4a3534b92e634563c58d14928f18541a38479128d4ca6331949b08f2402423b803aa5e304f452a87c9107e2f8e3ce8be30f353f1e09e8a5528de4bc433195050d763f1c30b818f265251dc23b934b05e14ca61a39328a5e3295409e87c928de519493e8a8714ea29fc53d8a891506149c3d184c70ade34d47638a730cce433296bc18f03a650c436386c522991f2697882a32a02543496b950f0f9250cc127550f854637145f786d70db203ec8a68bf31f1e0734178815700f2361aa86c6c32866542e30d80c10c2d542628482869af301b47c48d79210553566cd881b287e5354a7dd4fb0db9404e80994cb29a9404e5bc901329d61b72a83cf9303ad51969eb946526dd4e8e3ca8367274527de1b289f6aa0b198c78c55038b420b8c40055019026398ca7fc535236553f66cd881b287e50b4a5a94fb8b422002a7ac52929e7057c2df54ef8dd2111c52186491a1950de01b8033006a3e8a8d3c7d1286e1f4a5bcd1a702062de2a75c10129cf370c83754d585c20b8c36e51a78e4607448d383db0d29532e1ec872117224c0aa16c2e1285952f68798ed8a71f0f643868477172201d2983d4f51225448e3f687e9057e1b9c71643af80d616342c485cf0b160ebc53f8da51eda2a2275bceb715d540962648aca9edb4e7454347bb9eda2b921d7c06b0b1a16242e78a7f00d616342c485cf075e1eea2e7c8351ee648642dbc2590b9e409498343af80d6162489a8da50b1620d42c6912315d6481455f86450b6e08f438783af061e47941bb8de0a24701ac2c491351b4a49a42c685632245458e8f2830ea247448c2f48a7ca2472a1c53e908314e608f4a4a83370c8a132447a91631cf6301c02c845d0dce4e3c6fd92c88f7720d4a5a823d14ea3dcc90c85cf0619045e341806b0b1649f42b18a6314b6296453687af022e319453587bb14ce3b9c40487e912ea2feca4a91228f773e34341411780d6162c5368a5914b6298c50889890d0616242b185b109e629843dd8a671dce06c408b9123a84e295a3ddd40129a629843d78a5914b6298c41a8c6729aa29ac2658a572246191473d86fb0f761e6aa08c82725e14ff62758992a5db20c44b746838d0629528a3d46f14e11ea63d487af167d1a0e3418a70a1af448c86b4219973e0864241413d827a29a4a378a84a1fb149c5e78be921fa430a80dc423049d3dfe4108f7f287e3624a7094bc9eff2084400943f29c104f609e94f29df3167c2d0881f228e406c778413d9df204f45314ef99efe419c6d28a8714ee3be49718da525be29d43c5941115114b8e41992ed0f353ea633484ec9df3369403585631ace167c2d0881f098a4b8c9fe94e72996230454e8aa10cea0b5c3c58ef90ffe056c7d454e7a9ce500c6b393fd14ee53ac3338a8714f62a0c407852729de2a0aa75d269150e29eca75880f1505539e40f82d504b2539c98354eb950e2a0c53e85270f521e5426286ab04221ef29fec81f296a0b5c3ff822124070c349018306a5c701ac2d0859f29d653148414f7f80d6158c5298a5b14be1e549fe8a671efe29b43d786f1101a1fa44ba8979122e53ec63292e314c153ee4068a59098e26cc535852722293dfe035859f0b42207c8a387ff1eea3dfa9fecc67136629ac9fe859f0b42531477854f984b2096c0d5801713c553de4ba94f597f600b2a79ca7129e351bc52a4d15979e2fa41d38d1527d153be7db8a72a9db05ec0d554eba97e53a67c4806d04b952fe17294bea9cf08ac3ff54e58c921f6aa6ac66929a9537e57b880915e15356275845f00863e52a66c781167e2cdc69a8acea9972a6ca6488c0929b1dbc4a687689df32a6c54a92e715424f3c407869b1df21ef2a64c2d72035531e16a9306a98b0b5ca5f54b580220054a5a54bf903652f638c87fea96f004400a801311fd52d6009894ea95f1ba456e54658cc65192a3fc40308c54f0600992bb278151c61b38b84a3db47b46304c2988b630a272cc80b1cb1045e3c68116a88f1e24a2350478c8e411a8e5c69b239545063c49140a163262c85852d18fba4b42748c4c71d214bf632292fc84ef1e2413b41c39016070a891c645224543263c990c8a21b)) (q (ReplayFast.packedGroup 6 0x4d4413d845100ba0d4c0e3818d0506081430d51c388ee4c0c8e154cb9f260a2c8d3937ea93f0eb4a4f853d26d23e94887549f88f211dca4f80fb0a1e3e9498e549f88ee11e49ce851107b229c4a18d431286a252aa18cdc3238700ec8e1542b8c32080c30a50bd965642f48628b20a0532ca458f90c520514ebe5448f6d14fd40a68148b28a73b29c49c7c10105ba0a2c23c847700e2469e0bf825899df209c29d8cef234e01fc15391b308062e2c2f193db02d14e261678800a6f326fc533534b8cda1e6a895d12b14c51f1e11e82d10f8d4d1602c80570dc94cd692792cb150e149c5448d079a0e2342994c9b513fa28f44305317935a27d451a8860a61f102437052e38596420a3e7c8290f9d077e0ef8288a4e710043b887670442090284cc825234e42642a38c24a4a71a845324f89819e3e22925d2690f82375448f86a124e524364868b9ca2ef45dc55851e189b2135455e51779b7e2aca1ffc3b9076e0ffc231516996122c3c5618a3f16190eb623883aca1eb0974037825a9df73bec5928655158d42b65588d47156541be336879ea0cf1f6420591b2a04f2ad4a4f8aaea0374784533501394fa2a0434c8a82a01f18543ec834723653c8616d82dd204d3be610181969db3081415e4ec7a6f2469a6d2d50926f51f1e1868307024e05aa1d6c7c7075a04f46d28a5b0c160a5c75dcbf104a136963e383ad027a369414b82510c1606440c794310c1a29da6d2c7c714b530c60fa828297e3363c4e7c1f5051123f64198f028f8f1f1c97183ac8f8f0eb409e88fd0c160a5c3e3881f059e4fb482f83068f8f23f41d6813d052e094405687c71b4a2fc483389ce97e31eec48484c724d22c5c5928b2b16524ebc3558483184246324e7c7c7075a23f46d287bb1212131c96f927d027a0a5c12880ad24d2182c0c18263139e149c24188e911de2f3c4768bcd17662e1c488896717e2293c8bb87bd0d6a45fc4b385270f821ef426384a9273e00846d091a897e32c847ce8958939f0eb447e8da5150d23f61d6813d11fa273c40f82cf10024c5c3ff859f0e5a088440f82cf060e0c3414d816a8f9f1f3c03f49cf8f8e23f4a00927d17e243a448487bb25be29ac92785270f7a25845e689cf14d92fc61d6813d105201fc9ff8b6903fe3aec414829d060e0c3c166816a91fb0eb409e88fd103e0b3c77c880091fb1f1c1d691670f7629aca00813d11fa29b49ce8a6291fb459c48492df04c60b2460d948501860f845368527098e1e8c2b7802d11ea2fec5e78be9122636845f8918d0f824e7c8d447c7875a3e341d687c7103e2f8a3e3c3ad0f8e04f414b82510c1606440c78c6511fa50c24e7c56f237523f696f927d015a0a5c31189cf057e0b34165926726063fb490d8215296a1e2c3d185270ade45a43f647c7875a3e341d688fd0f8e207c09e82cf10021ffc98b859f1eea2ebc52847c791fa0eb463289b3027a4b7c61887c715ae2b7c56e8ae50c9615bc6a3819914ea30d6164825898634b7c9278b0b164a2cac5918b29275e32e434d8c488f8f0eb463288fd24fa297c96f924f14da26cc9c0856f0fd225cc5f48a6b0a4e4d9a311c6230f8d23f61d6813d0c1a2942459c0fb1f491f1e36283d326064a7a311c6c528f51836164847708f2306c12c803b1b964e2414d8fa4875b0eb455443b19b36206ca1f950324090eb655383b1027a53543068a55076230c493488b3075a2ac43118aac875b29541d88c311166493c9eb927d0c1a49a46c2813d04c60eb45858b2b16524ebc2638c34875b49f49eb87c7075a2c545868b130c8e51e21d6d27d27ae1f1c9278d85098e0eb447e852728561ef468a896711ea23b47a78bf12186120c19880ad012e268c0b7824a8f8f2c2426387c68c47493c9eb92611b0a131c3e38ec71572149c68a87bd12e6259c6b788ed090602b412981830c06188c55d4ec7a7ae131c1d64c359a2a23d44b9802d203a305a311d10d0c46256247ed24f24fa270459f927514122cc492e8e75223625d44b98bfb126200b4252868101360d9c0bb824a875b49f43e383ad15711f1e9278d8516122c8458f86330a4e4d2c4ac43b1954e22cc306813d14aa0ec447e8c3515622ab49888ab521d249a453e8ec7098e2ae43e3828d049e09440c180ad149e37e65e984828f8f49a453e8ab90c8637e43e380ad12ce094c6b790f49d8f149c5434df9aa022ab261ac13d14aa0ec45d7933514aa04f41d882df04b62ebc30689a303560284807496396122c7c9298b1891fb0a8c409901b0fa90ec6459860d24fa4dbc1d889090f76493c55d90e9270215bc3f4897317d2463455c43b192c604f452a82a311fa0ec455d48fd96d2062c12743b18c1a258c52a813d054653c453d856f26de22cc53a84c714fa1e3400d927d1b0a371434b824f0306062c0be914d294a43042038403057e4afc17888fd00f625d41c48d6f17f630d43018641215a0ec24b1d36f24fa22cc3068a55027a258c93490e912121eec9278ec71572149c3de8961179a37e455d4ec7a012268c878808d03ea09341444df98ade3b1a4b1d36f24fa22cc306813d14aa0a8c12781f5032a430410182bf1b8a144c5538963268a29f453d878d134602b424188e9179a2a2447ec56f11f930d63c684a50c064a5c321864f158d23f69c087f0916704f452a88b311fa20f60e989472496) (ReplayFast.packedGroup 6 0x86c11d88b30dc60a0c9b4828d1eb213140988f21954a2a9c7908c5d1fdf193458b4f21955e4f1419b8aa927c243e275bc7a30fda311c6ea4c3183a21a3c459cdfb01f60a2a41ec08d0515071603b88310a124da40e2823b0eda427c141437780ee20c43b7821f04764da428441fd85e602fc1d688311d6e36dc0fe946f11661d5c1bb82f10a1214e485a8c31216d0dde3ab80790b961ccc0a4883d06ee11dc7dd90b500e243ac9b448b3875a02fc17981fd28de3adc6db88b308ba115c36e90b502023c261448df783ea093a459c83111660bc431185090eda14e49b48b5d840642da459c831116605247dd85390a7a4da423c90b703164fda459c1010c460a147c9828b0eda0a849b48b5d27b507f61d680bf1d6e36dc78481fd0eae1d4445982f100f205243998fbb221e4da2459c3ad017e426c1798eb71b6e07f43a887590eae1b9c78482bf24d220c493e938f14d63bc421792eb0a264da423c80d304ba40240bd817f040e0a344598a6c83fb0bcc05f83ad1d6e36dc53883ad10624e3c77884571bee1db412081fd00ae07cc7904df788ae426c9c788311e8e1b8c6fb8ed91e4305a414485071f753c261d680bf1d6e36dc4188f090eae172ca7885089e130eb405f82f31d6e3c2479086231fdd3c860808f21048207f40f982869fdf0eb47f7845721053fbe1d68eb710621db434b85090a264d826fbcdf716ba006c0098f5f870e50527a3d1c91bf53c8605f83ad1d6e3c2423c8831020253ac06a81590f3a176c2eb93f90eda0ff4a124f09875a11e4418938f0c463bc4069845704c214243b681ab213e372a75bc5891bd3163436e4db783b602fa4e1caa715622aa455285d3155d23ee57a8ae316522c7c2e98ace916722cc5588aa9154a2abc88f8aa691671e8c8884623848207cc0fe82828b9701e4a7587328b6f104c145459980363a4a284c5e328aa05a409382848a0314e42cc9368882711e40e6847700e50bce05f82398cc6076e76783ac82632bd45948a4914122b3c598925d1fda0d942f882090c9a0104395841d1aae24b4209858311aa1f8a05fc3ad017e01ac34185890b1a045c2e783af075a1a0c08b883500d616342c4856324fa31940298efb14ea08e497a928b270204c454381db05e608c47a382bf0fe625d45fd90a285e74a2c93e82f315e22bbca6f869b1a390bce945938124fa132c94d88091ebe25d44bb8bfb1a8220ec47d41db94ea1e2c94593810ab64bd477d81ad24fa0a3415481db05e608c411782bf0fe625d44b98bfb17d229dc26588fb253620246f442f38f164a2c1798aed15e22bbc34d8f0885e71e2c945938124fa132c94d88091ebe36dc4ba869b04f72fec47d4239847209ec179821f258a0c3c0b38fa485e70c2418381670442086c7d2868e84f70bcc39889c3060d08e68f282a907a61b148b94117822e294a05fc3ad04f616242c68501106a142405f85cb0a724da48418239292502fe1d6827b0b1216342808509106a01fc9d783ad0a0220d403f827b0b1216342848563017e04c49f6928b249e49f45438a6710124dd47af41318b1a162484140bf875a140441a8623237202fc30593ed0322417c128805d024b049418740bf875a140413d850b0c4646e42c48479253e02fc2868fa502ce04c2284c8351ee60b242db4501875a09ec2c485090a0614ec9b48501275e3c847c94501875a142429d936904f614f428085631fde072c7d286928a1322cc28493af04f6158c85e850911660eb481493ae8a1309ec2b1927d0a124a2c8d39339249e3ada8d3c50904f6158c85ed28b270222cc6c283ad104e1f543e882a7054646cc2018f59098a3bec5528aa91cf6298a814c8271d8d23ee56e8b23292a2b22459c3ad11f609ec2c68563205222cc7f750a394ee132c9c64fefa49e3fba459c62311664b5ca3b92e105e140a61d6827b11f6142492785631fdf4ce493e8efb24f63ade95991ba91f7209ca7f87d4916711dc23c850d0a1623ec5c88fef1b8514261d6827b0b1a162423c84770a1a50c213dc3ad04f622ca1a9d42b0c2a0ff402e427b8a120eb413d83530a723adc1648a5100a650ca75bc3ad29e20d4e13d83530592428c0298a5086a70eb413d85090ab633bc1a983ad08f203546dd90a32386363c8fa8a5086a711e41a98259183611dc038817f249127fe3d1942e8a130eb428488b384f620d49a5460d9d6e2bb2284c3ad04f6142445983d90c461834a4282cd25c522ce23b8479263a22cc28845098c4614f49b48fa503964ddc9bd8509280d09ee1d68cef293e4ebc27983ad0b6233bca4f92690f7640a49ce933924fa27fc927855b21d242f423b847925ba53548d3850f0a0e09ea8d3d1a7051509ee23b838708f24e0428880fb26a209ec21c845100ba071c141828d0402275c46f896712d206644948d411df61d14a2954d5857e53524ffc4f3075a16c4677949f24d21eec814933924fa11dc23c92dd03a6540415f8f2107b24c7434a86970dce543ca3789feaa1f2cac57b8ad10ba62c824ffc7a30fd627fc4ba550188f24b746e18dbd01f6143c98e946f1db153c67e69368a997290c539549fa93e532c1d68cef26720afc927927d157653569c087eb25674acc4ba54cba93e156c9ce835314e1470e2888f9305164d040e6817d0026186c1e586e086a711dc1c38479075a532c07d850f2386)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c56b8adf19722b725f8cabf15862b2c65c8ac896f708bc6e591b9081610a4212863688cb01ec21783cb085633cc8dc90cb0c7d08e623b847900d6196411783631b9608e430c834d23710a660c6847900d611dc5bd93e517e2119433086830e5e4e941138283052e0a640cb4465831a01fc5bd8bf10db611dc23c84650706104a5f8c06b08ee11e45bd93e5054e32645284b7b831a01fc23c806b29d6243447dc47725be01ac970803f135e23ec9a68659116501fe414807e831b11c40c6494796722ccc9318b3e8a13383428494bc831b063423b847900ea01ac64c8a708b6f3b2c564427f88f21c7423b8e2d00e9063613f8479031a01ac2db94bd128e19845ae898506ea4f9434185071fce1cba5aec47929d640e400a8013007e23ea4a3c18d04fe16dca5e847916ba251c035847727ca172c2838b7b0e5d2d7623c818d26de01aca7590391387005445945b784fe20fc03590430b6d261631d863704561cba2dbc5b7128f11dc1c145b788ca09fc0c689470db611e423b841380d64f941aa85cb0e5e16dc20993a501f6143c141840b2619251e23c818d26de01aca7584771166198447d803f121b38b438f801291f748a49db48b39d0e0e0c9db871f002652d4a5b821524363fb49dd801d0a4e1e8c6b8427fa50609fa3f0c6e70a011f363758adc8ba73b5458a427f831a01ac23c827f0ba6198423b93e50d061cbc20993a505060a9486081968d0718e40d1817f22c2150a2e9c06b04fe11e40c6846508ee0e0c1aa93e50b961cbc2db8413274a143c83390c11df1172e31f93b702fe4582284c54523662da42a38b550396369213fd2510d920f4c3ec827f0a21140655383b1955e2acc2f59026875f34f456443778c763dd431b418d88e201ac32c818d26e50a9e32c9465031e4f920edc38303b62d120c6c06b0cb2063403c807b045e08e41bc91b7085242ac1a693032366372a13dc42f085618da11cc47908ee0d8c8ca422f8c7210cc31d418d80d619640c6822f2a1a08e2117c659250604d407d8bef0c2a08bc3ec42399d8e1b0ca5882390f9a261ca84869284731b0c6978615045f0d348d9418d80d61964941822f2a1a0632117c479026a03ec5f786170c2a403c93581db86c618ea09ac5111b0e0fe409a418d8d8652c405fcf150c2901ae05f83ad103a40fc1d680bf0b1601ac677881d0ffa1b9c7e582e305c211c40c681db29fa50fc62183b1296e495400a93bb002226147f689010d42174a0edc3ad017e162c0358cef031a20743fe86e71f963ec423881db05c60b84a5b9255285a00549dd8011130a3fb4902801d0d56174a0edc72121d2270a0c6c3ad017e162c0358fcb103a08bc0c6943f03b508be05f83ad0b1601ac7e582e305c23ec440e87fd0dba10bc214850125d506361d680bf0b1601ac6778fcb05c63ec440e87fd03b61c84217842925d64da423b93030a0e31cc0c681c70c3604c414441db85c60b847784117a6d62b1a05fc471075a02fc0ed8683022e20d475f83ae83b70eb40ed9427017d076e1d680bf09d6076c4188c02844317c434041fd92e62fa49b341db875a02fc0ed9421075a4ff405f41dfa72e2ac20edc4eb104e14ec3ea82a7236611647ac4131a5e23b6205fc3ad017e04c434181171f1a0eba098c0bf0262076c305829704a23e345f841db826202fc1d6909b1062076c16682c9059608e45438ef1038a29d422b81fd0e1a3d1c11081de83fb0bcc8a5822e83bf115c2c4876f047e0bec9b485e283b702fc1d6909b0262076c03b81df14d609ec53a81fd0dce1c3c11782f398ba3fbc562422f9b0a295c5308a63191e246c5d287db14ed07f605f813103b6077c1d68077213609ec53a8a6b047a20c40fe864118620bcc1838a6d0d2e0a641bb822f0332452c52b850914c2298c4868c8e8a132c8c57785d316310dde0e6937e85e708f4964845d2372104c141427b983611e406941fd847a20c46f0876f2926176c3cc41df847a0eb44188663184e524c0b386d11bc61e620edc0bf075a04c441881db0b963bc422b842f1b6e1d443ac80c128c6504a0edc0bf075a04c441881db03fa071423c80d51b763bc4110876103be504a110c45710624d24060936908ee178c1c38167227a01720fecc1b04b2023482e41df88ee0f2c7af41c58b123cf2098c0bf075a426c41882f324d207f403b8a5502621c3c113822d04423614141828d216a0a8422e85390a12158c0e2864104f50716934883124fa1dc47ac8697098a3c841bb4131875a02fc41882f314aa51bc0fe909b24d204c415f821f044a07143208947249e077c22e875f216a45349be8183150e2a246c2927d155e2a945538ba112362f345d288b326421f8455887db155122ce9e287ec83bf02fc1d6909b03fa2954179883128de04c4112821f038a251c3209269243e1a5c1bb81df0ac62a245578aa5154e0cdc9f58975278a45da0efc27d03be093c101936928aa178a13ed0b504fa427c1fe851086ef2cfc92e88fa838b37843b48b5d229904c693483ad04760a3485a845d038a158c09886411862361413dc37704f62cac5728af715a22c8486b8b3284f72abc9e28aa5154e0cdc554917727c209ec4ba437795ea2ca459f8acf24ba4292098c3ad047642d422e8130847737dc1414131951201ec03b9269075a20c439a927d0b620ddc3b787670ac6) (ReplayFast.packedGroup 6 0x1e4c3f589751ade2abc7798a6486ab0a0c14281c701f6143c429805c854f4da428381c71f9a0a241788201034a237a098c5870036005c035803d003e0ebc03d807919de08bc13d81a502f605fc178828b1b96141c1aa82a70262185a1aac6db0a0a0d5452888532169172e404942e8b6f1f3456f4587a606007a209c79315510ebe5ae9302803f00f4035801f053f197476741c983961b04347401f807a01ac00f81c9003611c414f8835075e1964330838308ca004c61f93ed24ca104a232c01b002e01dc166872f0b950ebe4c2879909d60e0a14fc4710392006c00f806b053e19841c183af082630fc03b81010e5e0a240bf863e882705ec0be84650c7d0ebe23881c9003601ac14f86610706007c01e8cef0cb249a499c8017051a104c61f80770e5e172c67982bf1b4e2a1c5c08ee5075d104e14684710392006c035829f0cc20e0c01e8cef003e196436d90e924d2190499c8017249e05ec100863f26d21b9c15e8413193210e454387bf12d235043a28a8288cb0af4141429f80d600f423881c90036007c4c28505070509f677985b68393007c4a3415995961bac56440399d8a2c8200fc06b003e005c00d81590cc211c41c1803900261c7c9db403980d600f400f815908e219646778039286a074c08082cd05120a348d686e70c6211940c0827d053e161a0acc06b007a33bc00f803903a611c40b682dd059a0404144828d02b21b9c0e4846504fa51ec85a450589d61e7a1d7c3af14d9119615f92692672369c5358abb075f1e8c3f5897315062fa44dd8dd4839301ac01c816d029211c400d801703b652cc27590b90c2e1854282817b0bbe0e7c31d415983a600e40b6810105120524238801b172218dc31c91ad0a0a0e0c0bd861909d601c61cf85de807353ac486401f807a33bc131806b075e190432c866124d211dc23c847122fa26bc00e8939003e00e4482894f11b2254447f86e70d5620243c9913f0a6214bc03882bf0fd625cc4bb8be91a823754799829280e311dc23c807125c2252ca42805b1de20654305403d80d600f432e815908ca321c4b180790e26314411785af034a0bc441981c892c711940ac9435007a01ac32e816d059a29c247dce191b0e14fe02c8e1688cb01ac01e865d031900f601e8159057e01ac232801b12c623ec164847116ba2dac32c866127ce1b6c2b0853f0c16062c0bd817d05124534287850718612dae035822f02f6182c528453fa5be3f5c29f93ef25212d761ec8b5c8a7f369c874924f13664b7c7eb92911bb21ef44b0853f179a2fc43f587ed066e503c2e94b5d8e3a2e424b1c46511f601fc283862291f70564232806b08e2005c01e807b00f20bc40d29076916710bc2158cf28c4715145b491b30a13071c1444465a60600f60ac8465007a0b341658012807b00f403585090cb249a4330815908ca50d400d801725be0afc311924f057a43a47eb929108e2369c74383831bb22a9c9db863f020205fc144828d24963adc4b3917f291a35bc4768337147e4c2a311c06b0a12198432c84650036005c01e92df02b2074c23888b302020a248d68631030208040cb827d28d914260ac803d00d605b4166937288cb01ac232803d08ee11e4238807111f50ebe035818d88ee11e413f416d86ee01bc5b58638807b05640358479007a006c238816d057a06343308383276e18fc166810102fe0a241518a54831b0564035803d02da0af431c806f059a04040c642bd845a1cba0c6c06b02b200f4238816d286a0afc0bf8289054646cc2a281350a220ef455d8a7d26de369c5338ab30dd61eac34c85eb0cfe4ec46af416da31e4e140e987d9051203ec5aa403d88f211dc970803b27ca00f4038916721410566238818d213211e4035865d02b201e403d8713045e16bc31b837d00ea0d8c716817f1b960a2c07d8bb5051a19749eb86231b1a1a5c3688ed924d205b45728b1515a22cfc5908527066e31ac963416da7ae493c55c924b12ce23b45538c9d02d90a6619b8abe82db49a4743816d0906121419b944482db258c575415980d619745da909908f201ac32e8299190e1a0c009870902023e4c142828b02fa056402c812f1b0d05665c082bc81ab03540b68158853311e4035865d08ee09fe01e803f0c750636238818c84732c3459683af16310636035818d0f9e11e411c90f304fe01e403d82990a124c0c5ae822f0cc2090c2b0905906092d7600d84670f9e372c8dc84010ac2270e1bc90aa8ac3493c96f8c031fad0a6603d90f30cb208bc14c930f0c2e18540bd840503ae158214cc71d1c5a39b41be89ae84ff08e4035818d0f9e43cc23c92df04fe493c98782991386006c5ae86611fae0e0c60185cb0506089c3974b5d80d61f3c879930f05321a0c3978e1f044e0a0c14b8196938709fc4a3c06b08cb11e423b93e48533196430b8615130a0c74202803f237237b213fc23900d606343e7847925be53ac13f94bd16ba40e433089c284ff19645ae86c5290908e60c6806b08f201fc96f829904fe11dc92793e504721b6c232851101f63174330822f16f632641b18dcb0652182c1468c8f15ca2c549478946991f43a49348a871bb2492c4b38d6f27be19445334c5d80fe1b6c92792df1fae0d546018dcb0506071c02e8c31881610a4212863e980749a49488dd921d20a3414b924b12c214fc5e68bf1066e)) (q (ReplayFast.packedGroup 6 0x2adc17094e2807f42bc91b402988d6158c2cd859f0b4201cca5a88ff240a01b40088215002600a401f84c7190a01ac06a8465144e230400e89010f66360c9dd878d1b1a3fb448c8d21227e34dc4b594b70652245c3308b9a9b1b16842cf8073002623fc00886dd20a63bc26c1c65906ed32160398d8897373a541da4073973601cc23591f300d501ce2358073173601ac6059037187f207c5384c37903e2ae2605c46b00d61c8c2d0859f0b3608a4112816d144e1a543309120973701cc5bc859b08d604f44d7cab705ae449454248c590325322039c46b1b1a01cc035881f210d01ce6c682d70b36158c23584f300e647bc593813d01263dfc281cb2f16761e9496c8ae115e62c445a08b3525021a6c86d90d912ce25a45f48bfb126a360c2528a070c860da45cd43eb860e0c348dc91e5040a049c15d409390320b5c14e85030fa901ce2cd8af308d6363484492d90e4e26bc2cd8b410ac60fac9738eb1140a29145978b3516224a0459d869b0a4e1ef44b3896b1ade23b45fd8917090632c41f785bb0b7e2b3421f810f012601cc048836d163a4a648a7436d866219447918ef280e71c9c642807281272b345228a05137a187c320865b163a3bcc19881891e4632ac04988c506da129a1f5c46b1b1a422496c8727210e26bc2cd8b4105ae16842cf85631d622cbc59a8b1125022cec34d87a50a4e1ef44b3896b1ade23b448b848307de16fc658810f159a302c1f58073186e040c111828519ca2a12605ca45140a190432d8b1d1de60cc40c18f23181630fc048907c9817356c970463d981618f44a683a518e136de61090c29b4b0e8467e4d8d956e11ac03591f314e1361e54a84c71521360e47a892709522d9c061819925f52e0e1d58ade8b0b1f542c287d08a072da42818b82969f2b4c56f8abd169e2b6a6bccb0b15ae2b0ca4a8ae89a1345a456b4cef89062b5a659c153100907ee0fd876a991f241c58f4c87a13e464a62ec6ab0bd2438c3de4c1d963e30745944b7f8f4a19fc5bf89d6986305747964c039a9e2ada1f7c3ef07d216ea5f8cb310bd62c7a5ddc66b173f010c1da4b9183223aba5bdcae91a722c225b5c86b1cc12d762f9947093ef2fbc02e87d90402185a2c2c2ed0b0927be10294a486a709ec6c1861525e20d4a4e7c819156d26ee6aa8ab6935f208484349ab8b3e16840454963965e2c743508b3a92a30c8c31b494f870618da4a5c7252571251e40d885892731c445b0490d85ca46fa482c2e5100923fe2cf85a1002923ee6b78a4e91bf1e943748db491b31e24575485395661ba455847cda8d653ea341c59f1825188e3338bba8b974d2c2cec4e90f39161e267864b13ed119632e84648ac3207c2d0908a8a871c744d54533904e1e62286c6eb15de44fc5644509951a195454e42f184f60c8c1bb40c180d60bc40604507a3fa268a150c6970c2a43a2140c71f0d290356035801f050201e42d082e30202540c7d8923b1f96204c23c8507050a0a2c23888fb02fe0a8412c80d48a0f04041718077040d119638885428503007c035846514e20a040d28bae8503007c2328a7100d60a042cf91f31af1119600f806b103e0b3c7d891bf0b3e35e21f5c01324aa1c9c34143af85c246fa039c72700e60dd431b41c79d0e29ac5338ab3155e2a9c92c81c6850301ac00f828126061b721acc5eb1ec10a061709156838f1e946b88aa482331c941be8636803f01ac08c801f02fb20cc42c401f803e05f4080815729ce071a0f4c7a31a121fa20e3c01f02fa055c2ce811900d6071c03b80790e5e006c2328fb30d0507360f981d6838f007c7f0817d8232007c035817d08ee11e423881c713de2d742d641c78a1a11c423b806b0b12071c0e6865925c23bc43058297139d071e2c4816d06ee24342c481e9038d05f608c801f00d605f43e7807f05920b2c281934727ea188c2188fe282fb046400f806b02fa1964330847708f211c428693e5039a32cc2c4817f0ac20a220bec01f00d60d549a3816d02624f7208cc01f0ac601ac08c865d21320d541408017190e004c2c6859d0202055c0aa8dff0516370c3418da3051a05f43738b81136629b46d3924f27ae2e7c4b98be91572492c3df86971d1d0d5621884350c6d0bc620383588233046400f806b08ee11c42868281039a01dc0ab828b1b8605fc3978fb4839b004c0e6828b02da08b433082a78706356a140c47108f211dc08c801f25c237a44f7423b8d562aba103d507051507a638f81d10d2a30dc1ed803e838f16349f9801104fd04c611182270c71046600f806b196601ec03c93030a1a0694881403d8a62218200fc03d00d60a7c035803d003e0ebc67784f30b0e006c2388131251a196433093e70db608ec15f82c905021f3408c860b02fa062c8a641199b4e1b6c8749269249e29ac5338a6d10123b948dc86410b62172c3f5897512e625dc6b78be91a82275c3a287471eae046421c83eb046207a47dd816700ba071c103818314c241fc13e8532850314e49b485072372142211dd4f10f9a46e41aa41318b0e006c035803d003e0ebc03d807919de04c432c93e70db60a9c14087cd216a08ec17888b30a22093c128818b0e511f361e58852850301ac01e801f00f201ec2c382a7026219643208471075e33bc52881a51166144464c82bf050206040c18ee514b629ac99c924f1576) (ReplayFast.packedGroup 6 0x33f427685af034e29c2209c35b1062209432e827f08de11e46458e17103638cc8be80a9014a201c5da807900ee0e0c9338e4b03521e7c12d83a104a20afc3e6828d0d2e2aec20987ed12ea25cc5fd8be9094a1f0c57a4e6395222a3c8868aa09c97197431c87530c2a0e843cf40118c7208bc38a80109b0737b43898d829c3320c48994e178cba11d413f4e0d8cba18543cf847308da0d142764dffa2f62cfc7d587e89b771e8c50d87c107ce04348d44db194f615a453c4d938faa1b2c6734d8da0b62c1a6c4c8cd1766416a299c4e70a6535660c8805c995b146ca79416182c22b8264ccad915f614545844c8b9bca2c14589851515c531f68f084d71585319e3e987d1054a339a626d09f23b530fe1ad8f86981702b44d14b9b8f1a30ba5c9d2e509092d9e13d83de93df05542d449ab92ea1fb24a5c375068a0ed249cc05d17de36c22d6cae315ea2c1428a8c4c8b5316a400a85ac921710242ac4905966a2c9c5b38b2e918b0dc41d94139802a04e2456c8ad0905113e1bc844f076922b66f28515160918363068af68f9b196c30a47a596422b9410a933719491cb604b811516c51b767148aba8d0702ec3cf825304a21844097849c8c7b01647cb82508b4316c457b8e331f6d167e15688290fa5162e41387d30fa215c62a78f968ac3094485b80bb040601722a1cc8b0ea61f6229ac659045e4702232c01515250ec67d2861b0322063c8b983fb00b90db600a813905d311a4035423987de38aa10acae527362c820cbc57115c104662f5869924de337a00ac215032e00542c5881d08d601ac341801d023229c210ac197002a162c40e846b00d61a0c00e856118fa00440098d830a0e3bc20e3c7231209065e00a858b150a533c55b413d8d3632d41b689fa823300542c594cf0f99024ea5a8d55154d022e16f880080db1ac44564029831e542a00ec7270ff90056235801d100e0054014806b206e1c6c3fe8c0b135500a60148015003a201c036925b1b12242a036c0151b1232b2014c06d002a231455b401588e20074403846b0052022c0358683012600542d0856112724c4200ac011002a004c10a846524f23fb2049c807210e46fc3938229043e4c4432e863c811700a4036c01d156e3dfc92d4029803a201c235806d023200a40358683121a531c36e4029956e319c00e806d156e348c2cf880705aa1ffc014872d0126022a08cc5a11b2501d638c94a080db0074403846b00da01ac3418a710ac242248414073898a397c743406d956e01cc03a806d011711ac09e4075803a201c34194e1100101ce2358ab700da04f4014c5a10b3e00a2036c46b01aa01b45cd859f0b42024c984406d88d6035455b4029a1124c2200ec46b005201cc6c6806b00da1c6c3fe881f003a39b403a8dbb14e101d6235806b06f2046200ec46b1b1a0354039802900d601b400e893900ea48ec6dd82e707b23834a5c854280eb11ac6c6802900d601b438d8c3f0ff901b6238846b1b1a01ac036865900e6022c03a8479126e1c940e382e71932063203ac0291b1a11ac035807300da022c03a8197038f19642d78b931b05022e0368d8d01160466235806b0cb204641178b4508f20d8a045c46b1b1a01ac036865908ee11e40ed407588d603540358683103e252a036c4711b1a01b42b0802900ea37fc40040759b1a11ac03580750cc2022c3fb818d1932363403681978ac229c2045cd8d00da15840148dff100901d66c6881b00da158423587e11b1a206c036856100f20074235806b08ee11e41c1863f06c62e040e3406d80da11c403a406d80da3634235806b00e600a460987fd08ca1b9c3d2866102d901d60368d8d08d601ac03987f700ea19842d7407588d6363406a807300da207c17487f710360074035802908ee11e40458075034a22cc679835b04ba0ec487981d9232e06040cb8251015a144c7439269154e120c47788ed170e314c4b3823927062a9458f8a3f166d0ec6046851080db3634235806b00e600a4400880510361b9c39287a500220054009866104fd00762358d8d00d600a44098d1f1002304c38d801d029e01b432c8e630a6a04d484f8c4a80db007470b846b1b1a01ac0148d1f0e36204c60988011ab211dc4f785452716118c855846b1b1a01ac0148d1f0e36204c400801d05ce35643738561076229d200ece1708d6363403580291a3e1c6c373881318263564039801100da360c00e86610c75385e2358d8d00523f54409880100d6347c5c98dff85ce29c24f7c7d10faa27bc95f4df784821daa6f6c6570c6d37a619484809bc7262c7ef90b09bc305fc0d44dbba4761c6c173808a9b1b2a145348d3d88d651ba5a8cc1316a22002642c18f03192e6e40c938896f32b7c0078b7716a30b9ca5a49198dde392a480c037006612ac4f448ff8d3e08dc3a347b38a062aca3d2c0110039166e0448b348ae32b3419b8b1c86b32b5c5a88b08803b52d410a8015002652dc9dd890106b20072039c46b00e601ac014915705ca4b0a039c07328f915b65478a95152e34f45464503954a28fc55742e1951a28fc54b4073841200a423584f3093e01cc2cd91ef164e04f45bc82e10a06517c55b450396762cbc3d28ae11622291450292d9093e2cd4281928121b61a6c2b6857112d2037449a88dd10a2281a2cdc02922ae0b94542407388d6127c9d9813d0052))) (q (q (ReplayFast.packedGroup 6 0x443e411908683e707cc1215103842e424287cc17b03512ede0158bb7146543ae3d787b521c72aec00a8aaaa1c3288c34a50d78a321ddc3c08be91146234433d84f8842f1fa410b87eca197111c40785192315430e6aa881d2992408e7f7859520454306830879aa17b15e4a144847925a235442350b18af2508a857c6c30fa218542028c4aa1470b9c7f750a18faa1544138509ba95e2b7a82bd31f0ffe10d44004f099a5612448e249a797b229c2051c0a3054607e605282508147028c4d382a304a207e46e286d90d860a8c7848d8f00a65062784c1f91b8a0a8c78486d70ac13c264d380a283f3028c40982a30fe2415c0fc927f1a5507e68b592ce81470a8c3ea80a303f200543f8c541003d028e15187d30faa102400b916b04e201747c780a3234907e615187d30faa102482b81f922d601723f7ccfd03e91dee3f8877b0fdd269e41488131576209c55682a31e12426c151824f04a2269c0fa80bb237a430284dc2a31052209c5568813157611ac7844e2f9c5e0ffa784caaf01aa2a9c55585150f1a13542b487ad0f4223a444f84fb01c63c2284cc78d0a2a42367528c3d1b2d420e15187d30faa2ef45f786d902464d7c0c79418a0fb36a4192863aa0cf2a0451f8a7ca0c3204c2cf82ad1ace353c830895d09d619b2830d061061220040948e22a0c30b6416b905920c20c3a82ec81f299240b4829d08d1fdd40e640787890d56371a814c2b30fa537366e68ad89e9b0fbc23f4f178f623d32633c6c31e2d2dbe5b78c669b272d543ec4b6f96de364a742c793146615e474250278f5a15e469a4c0f8ad2303c6a2500f85aa097a7f7d4e921053f862748fe493bf11644ef4fdf88be0eca7eac36522ca255a78fc4df06f6130a6e0c5491b8125365728527167d21f670b847e84832534120921081cf353c2cf82ed121503263d88041088e145475284f909f6244c48a83bf078222046b18d411e3e231c465887d1e92212c0af80eb0166039c06480e09e931a7c7a44df98a2a3b248f0873518be187c24f8df9135a28d45628b21088e1eb4406856900823a944898911122a243c4768d63114635045e68ea3073613e4199832b082e0dbc46388ab078e32ec66f869f0ee6212c796c0b3090537e67ea87351d92317c28a878d23c22b444cc89e10f5a20342b48fe10b7e16ec656815d154a29cc7f682bf242a37e44ba897311da2fa424180ad1fbd37e6406878d0fda1fbc3be86e70df21ce46798f2d134606240568df90c053fb612c825b1fcf069405048658f5a21927f0c80d0a2a1e34489891111da2fa424180ad1fbe2a92432c8650fd13f7e62c8251159e0a347fb4fd589aa14543c68655066e111c7e6c47f1f9723bc6298ea29f8320342b48cb698130cdc32984d5088e302451f4fb595aa2c14645917b1ae13ece56a8b051916271c6b8498586f63354792842913093ec67368f93a30e18ea7c3c61321f53dfe15686cd105a1f4a0b4c5dd0bca04a40b44f6188660ee27afc48315c90c7e84f812f0c36101418f940b00b913f65168015149910663d38007012a13f427d8419078d3d1e3d38f469eb315bc2b28f479512005453c4d899b12161a77cc7a3101e13342b78d3488c343843ed424188c2016c1204d9d851a07a206dc29f0cba2ed44a380db155a367455d8569155536762388d9c9d9f194c4fd4d9d928e0a7c06d865d176a2ab46ce856f1575367632e8bb51551340e59f85691609036e06d865d176a2a9c32e8bb500223b3c6818cc10f36201c06d8ef9157249a42628f4711da259c5548aaf270636747564f478cba2ed477c8aa90cba2ed40088ecf1a06330406d9269098a138c78acf1508fd3cf63e08f21851a094278acaaf066e2a9277cc65d053e2ed4556865d176a004476789471982340c262879b100e036c55c9269143a27744ca8aaf14e22aec55387a30f263be42df94f51dfe259c4ba88d10f82396435a91a89df3243c5e6891117d21e8c3e08c17051a0afc127825904b6253e0bd80a081b7197414f8bb5155a19745da8d0309ba2aa432e8bb500220a7c7678d03128e33043cd880709ba11ac5388e3322f6131450e89dd132a2ae45578abb15561e243c9894f0b7e32b477c8bfb01b628ca77cc90312ce25d427c84fb1cb236ea4a7c7931226243c5fd8bcd0fda0afc12d80c314662aaa13dc95104f6253a767cecf08d61974660829f176a2aac5568ef18a322ae2712ce25167d3b665748af50a322b9a76ac477031a06946d44ecf853e3a54660946f191502864d180a10a0d278e356801913c53b1e21689ee9d6f358c7514d9d86b60dec55280410ca60cdc6ce4eb195ae0d6463e847e9d5f2bac3c68ad29d2b19745da8a709c4f389c5434e4b946e121470bcacf066e2c7a13fcafb15aa2bfc13f8ac09c1b0cdc6524635817a04b43eb427f8bd60cdc3298ca48023004432e949a80231974008801910b220c431a827f0f3e3834736893706fe13b2706c859106200443a98e0c84ff004413f837f1c2e340a13fc65d04fd385e42c88310cba004470b863509d9385e1ba827e8c6b11b400844139572147c55340118cba00443cd427f9f8237b2008c831104a197413f846f08f2322c70b881b1c6645f40548807176a00446f6863b0dce1c540d4825b24ce0afc55d87ef1572433455340119062197413f846f1c2e2ed420980110c6a) (ReplayFast.packedGroup 6 0x1ac56a8adb16f2138456b8a7525da0154572856920aa2dcc4bb8c6f154e3e34a009331125605ec283505596f2138453a92ed00aa2b947818abd15b619340498add173a066455392ed1f1a1e6ca00933118b20ab491390550fae45d43b0830e98df024c9168ae50ee61dd46374b7994ea1ddc0498add00d62b542628ad315b63c0c55e864d06ca42c457292ed16f213b2976c96f24d12de639a8fc500ea3fbc2cb8b78a2d7343c66f43f9a61249a2049c09322d626cc1fc91e5154d0fe6990916b24d24ff499083f915ca430c55343f9a6424bb456f8abd22d62b8c404926907f219649468aa687f319540358adb15aa1bc41fc52eda2d64bb49345321a2d649a49908f8d154d4c868b589b324d24c840c793490cce196499b5349a2d626cc04992692642064402e818f04a202dc9a4933719fa47c4276533795be2af456b806b15b64cdc56a5349a2d649a44d9818f20a2010c049894b249629d24a5c94b06ea118c2148e6ca68f414405b8250a66f36248f88ad29cf31aec73c5321a2d6093c4d9531d86120c3c10f8242a2d74c240498201280245b47cb831fa2d609c2100c6c3177a1f44097805d04020c7c79b53038cb202fea5394b10d86028c05f409381264c0ca009309261f1b243e88b8b080a319a981d303012524e63338938812749a43628093069a199c30a40939366024c5d14ff18fd249644bc49f38b2e3fba1fcc1f925f62b4a049d2691366063c36289f301261b9c7f883f90d1942a62b484f92152465297dcfc3154d07e63bb87730fb632bc8364093a4d207e43318adf1366063c4f986c5157a2b8c7f8809307f30f4482880a904ba29d2049c18f15b619340358ad50eee1dcc9d5868d23e22b4c3ed892d16e6222c4bb905b15ae024c572880920d9024e390809283f349a44d986c50c2a0fe49c381f9052e2a9a0fcc9b324d2063c3628615068e07e482849f3a5f626cc93486c50cb2185430b834d07f20d1c0c790511c024e1c9d584750e3a3fbc6d489f321f13ade75b8912a5f74bec32c90af261320a455352fb8d924beca0053038d924bee2cf8aa6a5d710c40aa8feea5cf2cfc58a8b071c4a371c972ccff1fa54b8e41a8abaa4d71e7c3ce8669107d1666117863b1b5249ac2cc470f8e1a1c3c7f752e1a5c2257458a52e1a5c20ab453652e198ca2c1c2b2849f08fa20a45de92e115a21824595864d1f1a49ea970c82925bb199c3cd52d7802e33b449b84330e5d4b3e41387d09ed73dac3de52c789d620fa962c68f085e1a4a70ac71d1c294b0e6c78250a57311cc23892998d1e1a541fe83dca3e311d48f85217894a159453c4ff385b63fca744c07900f60bba2d0c06b0b42255e28a8b0691333a2482d41c18bd20cc419c802712521eb43c88dab0de2255c44390cf0fd205d44b98977114624c46a084fb09f23d5c04e8417109a226446d83c70d3234745c78c910381392684684f3152e2c84724921716363a34562508d962e1e3484652178ee64a622b8d16d0ae24282814cde720511e9659c8b2116661a643d24fd1818609727d3c58b26aa3f4440092170e4210a41768fa71f76427c8c9c54f23254a7e489891111da2fa4725873b1fed4a663c8908ca5232b2c5678ac503622b1a7dacb011f6a2bea846cb25158e423458b528b9596365c58d52838de241b293fc2ed0fa549e660a8801237e49be2d28feea4c71d144a2c9450b75496648b8ea4a4ab0a741414b6b8aea2daa6ffd24f237535e66ff8b28915b2fec4768e871af222b49de525195ca2b5c56a8b831a89492ea4d826520121e7c25a80d2a46f45446108a3684cb402403b815304c938867108a7b243f13740298659096a40228bad23d02d5388632a892922ea2ab43ce8a7b1c42066412e8ce5049e09440c784732769388632c933116162c543c893b9289a38840c791f188e64142710c92b1c424aa28bacd6715593ff63c584d7146e11fc67580b3015e3ff27f4c1d305113e0e28c8f6b1b8d3bf641b949899670b6416b8fee990f0bdc90349bb8346387c31c446795e61344566435781a211bc236846920a23e0c0c78acd0cb63bf215ec6170c2a06441a8805c81a313149e1921f24364e4c23a847320a20af478f835700a63fa4068863f137647c2068c1a50c6232cc068435788ea11cc828805308e63fa423a847320a20d5c6798a8486af11d432f923700862cd432082bd0dce0d5c59d8c87156d0d5e58e92f7167a11c48ba8b0315c211cc355851f22a2462c4b384391ade0ecc194835708ce2adc30280590606060c6784c87855a20bc6435237900e4bbc55b82ad190f30cc3e99055190e339a15ec47508e6414425f858f0b2616447f78377276e068c32f871f057a4bea7f4c0431fd148a61018194a1c31c6c8708a26a43f4f0c1bd921b95c2135c566491d80f61c7448e46e584061b9290acb3f27a61ef2902c56915ad47f6561856915a147265908b090ad22bea83fd07f1359470e4e387be859b0b3414151bda2e208948dbc2cd1fdd46b659e8af31d0a2c0a8d3c479234b11dc828519794f2145453d51959c6a1fa28c9cde70dbd463e3758b34a30f147c23f517da3720b3418545378f1a14da38ac7150e263fba8b4c5e30bc2117c27851618af22c125dfcf0d177e2d2a8a6c379190144f63c984a509a2132c55e5133967607a459e51218ca22bea888d4031569)) (q (ReplayFast.packedGroup 6 0x6cc9169193209a1e7c2768835157148b6826879aa42f15947db519b8f3e1e6c270883ea3274134717509b86520a82826c1b301261e2c5678659213641348c98d67243e4f528c9c0930f1606cc55c504d81261e2c0358b29209a429e7e18ab8a09b4f4c14a873501261e2c3b987751626322c96f904ca13706cc32c93d500a6381a826cd031d1938be7fa91f099ab2f1c53844c39c5e0ffc2618079233510a6271866719aa0dec71c842907fd3fd600d93a68367014c0d94cc1996e29ca0d9d1f1036518d61268634836706cc0298cc10cb2381e13290090152034a660c1b300a622bc14a87350f3e13b48598043032224e402c82b504a202dc828894b249506ce0d98a7084eb1b9c73641b394ee22bc0d980a3055a20a4632800b14f61f747199267052a1cd4049878b0ee62034507897512e625e45fd88a1114624c448b8901005a485c5379079273e008453c835b0a2a315c88385bf087e056c18490a71cda4e045408df104e92f8e4b988a1114624c462b84f91be21a741e08274836706cc57b8813115e2f8a0d9c1b30cb222a63cd8bc7115106ce45780a3052a1cd404981b31982002c703922d2182415c7fa8d1f201b055c2d44cc190262a220d9c2950e6a024c0d9882921824b820d9c1b31153204c55d41b3915e499c03580a3052a1cd43b9800b0f3619043338e8b245a330415f847b051a0ad48048bef01861f4428988a9201a41340d98afea01b1ddc3b989db16164d741b2900c83671ddc3b98447209a2bf41b286e9083a06cc7d1504d8e6a0034812c8f916e64cb2454c7790ee6266451089e1151a2b0c5608ac90aca00345fd88a89d1738cc93d4e07a5c22aea457c8270b162f6c15a8bee852b024c3c6878b052a2cd45338b1b166e22bc5879411104e3044580800b1672381c57885790f362bc432086590cce409494d4e079f862ad2457c093052a1e3458d8a670b6222bc7458e0716013a2e00a847122fd381e2b28af11897014c8f848af852a024c3c58b3714ce2cd43c68b1b09aa22bc32086590cce312c414906100164a6c3ce921f1505312e14a8ab4915f0a540498b350f162cdc5e38ab4852b0a54049878d280249a458e8825155e2ed4152c2ad0fa604961568c250ec204941284295852a024c3c58b3b054a20cc9fd42a581261e2c9768b3a852b0a5415246cd8fa23a2c3e942a594d2198c41286cd0fa21f4c152944311e10a9636688250fa61f4433188af054a49cc8d948af8d9a20943318c9718950a5614a8867904a25ba14acf7f156d09d64258f0d10ce22bc3bc8775052a09d40778dcc9be31ddc3ba869f03761a026e6c7790eea32ac433823310d622bc0de829504e533063e987d517de183c9af4c1199820acc15a8bef1821330640b8bda9823339c8264bbd802a205c2ac43b1876a0edca3f84ef08523042005d0830d8645b45de800b025e0ec25edc7d30faa1b646734bc3816e41425a8c6d9056d0fe61cf924c81272b841fc809315be2d444d9801124d12d4657083f90126330456f409381262a9a4f9c90d16a222c62ca89f2875747c423993a709c638e41bd872507fd024e39a8ae107f2024c56e88b115ca0eac5698bdb0cb22f0c65c928d15ad2f0e4b9893112ea2fec57083f917b619641d58ad301262b7439a88b115ca1bac30f899d0eee1dcc3ba879b19fa2f1c41a84c515c62b5c276869b0ade0e2c340867f094a12a49ea80c3018a306c5e181bf151d2f6e1d58ad315c2024c56e873511622b9437583f9133a28944f287730eea49a456c94011b9a20a405182ad0f361e745478e370c82131455e884515ae45bc56a857900822d3c3f9897512e6358c5fd89311986336c2548cdd171e03140df81bd16992d3e15f8fed14e921166f88cb887572b840498add0e6a22c457286eb07f21dcc3ba83ab24d250046e688291f863b2456b8abd101a32ec49f8a75179a21147f643ab893e2b840498add0e6a22c457283f90c3e28944f287730cb22f9c56b880d169e2b8c34d8e1b23c22af41d58bdb003e2a3c70385750ae632ec4a1893f1ac62f347aa80dd119619547504e07957a1a6c56b880d0ee6337c6f8c9771a8232ea5edcae515ae203439a8ad524a215a45bcce07121d2d3e57083f90cb22f1a458cae101261e3c1fc875515c11e3e00a92692802039c1568d4f2326167a3aac81f0c110fe657080930eaa2a9c5bc878f07f22b946b384e314ea500c16a8667245a49a21fcc8b11c36138c1fc879c9163024c56d875521362b7456f8b7915ae2034325806b15aa15a46a38a7503321dd4569926704ba030c742478f95c22a9c5bc8ad70eaa01ac56a80930ee62af43c78adf15b62b744038829103e2b8c5728bdb0ad224fc5e68dfe8f1f2b8456d875515be024c3258add0f361e74336878f169e29d490f8a588f1f2b843aa8adb00d62b5456f809321362a9c5bc8ad707561e6c33685fb0f3a131455e864b15ba2674493892d125224c446a89430d3a2f6c0208df111621e3a5bcc835207e2de4572806b15aa3f0c56985790eaa2b7c56d809315ba3b7455e4b79906a2b6c3aa8adf0c96024c56e8773261249a47b98fc31d7e13145bc8ad3157a24b41b2888b27aa12ac990c2d51cd54c2641a90c112ba5002916c813244f20043ff94d120ab10d42d44c6f8f36162c88e892b0c1e19b25bcc4eb09c22d3a3aac7550f3a) (ReplayFast.packedGroup 6 0x1dae12d8bf5028e45d234ec07505450c063b583010ecd183e82a87fe8923090c10d8282855f339c1579144876308f492042a398b635546c541758bea0e9c0ba862a852b152ca2e41b3812612443ec409383664b645348093116e0586156824e82473e4c31b409383662a140d992d9054629a40498ba9116d024e0d98a69139e1a7458882a3002a2c0c5f18af30aca2d04049816102462a7c50289bd148a4b6497b82950e6a1ddc34b86c3165e395c277890f07622b342238ea50b7a201c0ad8ab705aa2fd21d8c0430c26183c1d88f8706f251fa4e7c1b30d3a2c44151801516062f8c57985651682024c97b82950eee2c9c3258e7b159a30c44e7860f0c26010c2778f9a986306cc53492d9055a2ada4e7c1b305464b644e787d297c706cc97b8a69135f063c8f8409383664bdc534818f012647c45794093812606cc34e8b110dce4bdc151829517c62cbc3748b27135e29a461890f9229e2b3426984470c7219040c78fe306b6005458187730aca34a2618c2a303664d5c0d982a325b21b9c4e787fe935f06cc14a8be3165e1ba459389af05452f8e0d992d9054629a497b89cf00150a8e09181b325ee024c534818f03221a7458892d9052a1dd459e880d05461b9c37886eb164e2cbc361944b270e1a3c5818161077a07542b484f900f6228c83489110f9a32dc56642a3852a06cc34e8b11167a20340918a6925b24bdc3b9877505462cbc361944b270e2c0c0b083bd21510a8e0d98b3d054622de0d98ab6854706cc34e812305462c0c45b847124ed22de0d9869d012629a497b819125b20ab409182a316062da43ec939317de042434b82951622203454f8a05137a29143c587770ee61dd466f897512e625e45fd88a11262245c6f8867f0d0206f436b8525116e373466e947c916f06cc34e93930ee6105c252947c8daf16fc61885ba85470a540d980930d3a2c444068a9f140a26f4522878b0ee61dd427985150ad22f8c8ca412383664bdc534818f03224b6415181230d861b5c7c7872904a1048e0d98ab703664bdc96c8a692106064440c8b3d024622dc542412383661a7458892d914d237145b48b030ad2144c97b9083100e0a543b9877501c6048c27d805d11460fec4b987e919be1b9c3468b2e98c3316455b4937855a242e41787d68d3b06cc96c92f712ba2ada0d9c1b301261e3434e8aae8f1f1f5448587d28d970ad493f469d81261e340d9940124d20a5439a831f0f1e1a74590431f90520ab418f8e468d3b06cc049878d24d21a745628e37162e20a414a8b19178e1e7432084eb09c62c24757880d126e29f40618a3a8d3b06cc049878d280249a414a873507161b2c4038aaf055a1a74590880d16122f1c3ce866d14fa31647f6824f05a2417c18782fd0bae02f43eb801724511a760d9926901261e34557869d07160a5439a878f1ace3d4c27646cb812606cc34e8eaf09920e2c14a87350f1a1dcc3ba8c611642005457d8e49161228bc64c84471f6e16ec846891312222fec45184a509f20d6c1de8aaf036649a4a0080a3052a1cd43c7859f0d964382724c1b301261e346308b2124d20a5439a8aaf1ea61e3a6f4c8b11f4d362e2ca8fee98c337a404981b30d3a3abc264878d280249a414a87350eea0ab44148c6115f6409c58b879d1b163d4c7628e8514fa030c7f6825d049e0b440d2905f24520c3c2eb87d69b170e2c2764c6190520ab4630916f22ce1a5c584884516311a761c581b3280249a405182950e6a024c3c6869d164237a47e182ad10522c244068d8b1bf22bec63090d50fa937a60d980930f1a2aba2c5d16d2142427c2c54d8b8b6201ac57d91c91932392234ec1b301261e3434e8aae936740b4819897b9b163fba34ec1b3052a1cd482e878e836706cc4d98de90d3a204c7a28a51113b316c3ce82d50b4a168c25c91a08d3b1a740d98a6d1bd226cc14a873512f641e452f904d113a1b9c7728e392605227614a81b314da41e452f880d12f626cc3b98775113a1fa2826c295101a1cd43b9877500d63b9c8688a5c8d3b06cc5368de9052a1a74403880d2126297a34ec1b314da26cc34e907914be22762b4889c8d3b06cc4d9869d113b464c52e469d812606cc6f489b30d3a14545eb8a5e8d3b22740d98a6d13660a5439a87730eea3d14414820114ca3b9466f8973114624c427c84fb0782038c34e8a53116e294234ec2950d3a024c4c48a1113a21e2c6f880ef01da37327a2c1b314a937a60d989b31bd23d141004de9836641e452f8e3d136641346348093036641e452f8e3d209a29940218a5b099626cc14a877314da203465c893712ea25e44768bfb122e12941ad919314ba14548838ea50b7e10e452b80d71bd20ed28c9cc6514a938f652d8e3d0ade00545365079836626cc4ae8a54a09b024c0d98a5b09960a5439a87770cb2199ca024937a9ee32e2100d30f040106ce8268e1b0366024c3c58937157109d61ad8274926f41340298f5d03664134333940301261e2c57a82950e6a2c4c96f927503664134333940327a6024c265878b141229244e082950ee64f5449b897512e625e45fd88a11262245c25284a919ba53d483c835b0186402412d8c1b1cda486455086e7081a1c745988df11b9924de826866703660a54049878b0ee61dd460b87e9057e1b9c378825904b62ca40d38937019616ba826c0930f16)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5e7f791c7050114d600d81a30a692d5667f8a691f4a03ec36290b51fd2469a211c2ad18661f4c096842317de080c5aa840918f6467c2ac4ec59d8a0aa48f382589d8b0964183821d05453a662048309060e04a40ff805c9ad7127c2d885651ad645fa737c98f21c1387e10f905e9bcf15545f74d6b802a2c02642cf3112e92d8e27d84f902160c545b142718faa15541384c2f965a007c2f58ec51601308600d837f1f612ff65338b39156a1e4c5788c8515be2ff456584d718962cd459c879315e23f0c6428adf17fa2b2c3be87731636317c617828d055a2cdc96f93651ad6308467a4d6b9672321456f879315e23fdc2388b00992f12d412d4c9585560c12642cb390f2611a4578416d82ae05b25fecbfd18ca2ce25fecbfd164a1e545788b3509c632143ce4bfd97fa2cd2642cb35103e2ad2632cb350f221e4c592818d15e12ff63309110870b145419b865307092da6235806a96cf13a493549f796163b5c58a48d99b0a118452b47f1961a2c8c564846115dd16ae92e87890c65161646c8af48a772c843c48b3e85e32ccc3f88b38838b29ec7ac8a76803f007c5b482f10566071227fc2b30f2e40a2178ca55003e151429d8b6927fe20a447882ed83fe0a9e1878307029241620edc65916a1071623b8479049e062c828418d8cc232f200fc479003d02f605e8112826b2b7c4068ad6817b297c4068a66803f11ac0358015003e02f463288290faa30cc932847108ee414409a86611f1e11dc23891ed038a162470f82a6826b2f1c05ec46b00d6005400f82ed0cb202f45f789f70fb2185c6428c96817b11ac03582ed0cb202f40c6801b026a0d54117851106c6047c09084fe826b11c423582ed00d6063432c81db026a03dc7f789bb031e29520edc05508d601ac176818d00360bc432c81db002a16ac96b8a7085e301ac32c8471104e41040ed418d8cb20632176c05508d601ac05e8015003e1f842c2882705e20bb43ec81210a2212fc23884770b56414464a8da31b4e44ea178c01508d6007c02a87e10b0a209c03580bd08e24f441788477227641446d38da3257e0bba4a8c05905da51ca3f0c46b228d0bc600a80770b560e8a05ec055002a11ac03580bd05e225443ec801f27fe451c64b40bd92a24ffc52a895100aa11ac03586590cc21f6400a92cf281a4ffca3982b5079e0f2c05e905104a611c40bd83830fc218fa4a8c05508d601ac00a869707fa0bc432086610cb21b7c10287d5104e379c414805508d600540498aaf14da2964552833727be301c4a08aad14ce32ec55942f185e225445b3472f86fe18da178c42f0e5e536c03b82f08fe32b44a778b2a80ff2ff400a924f25ea1fc403f8ab30f562aea67fc46b01a92ff66a889cd01462ff43d88a6497fb35444e680a314b900764008c13003a0b8c7f749cd97fa27345984229845206ba65fcb39167e2b445908c7989a635c2602c66319c51b368848a5f180a1b3423491f108e24784049816f142227444c48a6714ba296452b8a6d088e1eb428a8569101a3a944898911122a23b44518d4108fe120c27c832b066602cc057800916ca237465586551e923c0437b83c6980b29546b284b51066015488486cd08d2024c5358a510f36306c32e8a6324da402a5f1c07902ca164c8ce4b8b8b4645225c0ccff1fed27363d88b0492af1e9c865489da3e2471c95c48678e421c8c7f74825a5760e0467946cd94aa1b34528473194ce2f8c53046cd903e227205fc95715c9014602a86c3017e1964234806b0d9a0804409882923e211cc23a8051268227344c392c50d1e0f74398805907f601dc11681071b865362028c47323e21b0c63390b900a231cc64b8d2e8d9b11a462540bf97ca02fa31ac5691b7d12ee1e091b0855f40dc38d8d5d02ae16a482b8bad086233ca02ac6cd17d60152152ca5b2296429202ac2a500aa2962152c2a50d9a20943ce949d197e219c25d82ad024a1f5c12782af170235f48c1863490e7136454a46cd80aa2a9c25d8a548a0f0d947d08ca2854b294415284bb904a39ba152ca7500ab01545288cbf0a0e209415242af8bae0aba02ac507197e209460287d30fa20154200c54f11e101564128cbf0a0e30143e8879d08fa52747c387c70d9a2e2c200805504b612e406784bb1fde416421b8759061901564338cbf0cd220947c3805508fa141c32e93310c6a29b4a4e8c0518f24b6c3e885130f3a131415f8d6b0dce21cc74c8a5e90e738d423e80930fe625d4476847f10e62982602c6d30ec223c4602830e9f0f11f4412879d1f5232fa6b5c50708fa527441287d30fa21b3417a8d6a80ab141c41280551f0e4d54800869d18461c5c4f74f87997e141ca628f871fde11f47e280550cd23e3e2768bd89f0f32fc28388251be21d442cf8a508a0f11f452a8cbf0cba219c4128f8714e21e7449593310a0e05ec25a825c9f0f295423e8cbf0cd220943ce882b09d93dee9028ad49703016c02b8559292d18d662c81250c6a2e027a2caed1a8e2bba774cbe115cd3b1628a8f689d5f01e403b87329c933ba45304df18ffe055c3fe4dcd9fde16a438c8b609b172a6454684b7151d032e0ab87fe8077032c01d4d51a3be2a6c3da8afe9a532bb42bc8afc99333dec57d4c31845608743b44bf5903e35425f1ca57147e29624e7c801116f0b647f747c780ee1f1a3e4c6650f91) (ReplayFast.packedGroup 6 0x22c4400503180aa2a72814cfa505790e4634d86eb0ad2255c666877322d50e361c6839108fd405e80b84dd0b51408e0d285a6a01717a42834fe39626111c59b4e7f8cb239fc585419fa19e067a72cc7a31cb12d8e0118b62854b0a94531413d8f1204f2683c80b1a0d2efe3c98bbe9bf311f46fc4b7f8cea2dfa286c8090a193f163c590fc839f073c59f48ad812622b2746c80d1d1937669f88dd89f6f2ff49384fa983624502283c7950a0d37fe3ee8dfe8e5b008c3964fa78be242c2758c0931d61378e3c58de29f431e2488c4f9396da4ea27c3c09326150e163c683849ec701548304cef812633ba5aec79516b93a463c68e90811f024c0474ca1812632826bccd7924b53d7e3c892829cdf1c6c7374f598f2640c26f5c7931bd53b562388ed49b2f1e346cb406d8f1601b25a0c78b21b501ce0398b409e631354a7a4f01898e4432770c79320d93b5e00a940c9d7f1c6c3464107a2ce007a05cc0b920a103e607c905081fb03f482840cd819a4142081c10320a102ae0559050814b029482840a981524142048c09120a1006600c8106802f005c08340d3802e034a70fc02308fa024c013848488eb0b9c037447388262aaa1b1c46908ea11cc70f825d06c62e8c5348e1b0d99387e25a91f108d2014c53489930d99227674482ef045a22726cccd0f1999071e03d80770b52071a63ec82318f935e640392ef18fb40cc1514c4996022c144048b0696ab2c14589856515e91a2e55f8795158d12469918d031af111be7788fd287d72c045838afd15823be4573426989a2409a05bc0b716a904763f4868b267d02de35d86c30d8a3e942378c4907d612446e480b704f61b1c34b903b1b3204742348a6b1df609a43b98a6714ba3b9c52b8a5f0ad23334687919484d349f4089826900e2299a248c80725be4ce43118c7c87d7372405b86c30d764e8436180b707d629aa08ec2c9289246e408e849106090fae0498dc90d8609ec237917b016e1b1435d869714ce29745318ee714b2147c8a88791285e192c4b48961057e35045e687470fd229541188569225a0faa6e4c46f016e29b26dbc8071d7e4b7a6ccc66709d20d3c23480431f3531f641a854d09ce059c7b14c49816e2942237c46f1dad2d168f08c7d15ad1c8e55c8aa91b6e371a237c72320ba11bc53847238e46199c6e448b7903e53243fe88010e4222da237c27b08de02dc76b8b450cce138c23d8e93068a41440549008968b02dc3668ed70e4711bc5a284ec88df11a462480b71dae11bc23690510e4637243cb8e1f0ffa1ffc83b80d3278210b416f91e28e471c8c39092bb1b321e5ca7c88009daf359c5aa4e1f80ee0b9ca7c88049b9302dc6ccd40314a93126624881f16a931265a280b70d861aec34b862308d23bec62488010ffe158c3738a8714ce296c52b84d114c60d94768893f14f6203c6664c4988d22d1405b827b0d861aec5aa94c905b23fbc39087fd0ac6299c5358623189235262628d669893296c9c68bfb1226295c52f8a5d101e14647524b55816e29525a2c81d0d121a1c4a6d03305ce408a343d0c314e111e640f931c88c7417453840b7816e118c36290b50d0e2fd423c8a708d0f1c8c39086871fde0b8c1414463a89a118a394c18f03011a2640e88010ffe1c8c4584683938e1ef2231c04308f202dc36286bb1ea21e7ca01949b0f36184c8f8881d0b4e13b423183b5064a0e24600868288c7118c2138683a63e47fa2d3c46f08da414223cd44d29364024054924a816f3e943628683216a11e4a268251016e492a23cca710d061b1485a86c304f61b1c7d286bb0d2e38a43059469247a014c1288685016e1ca4403883520a20a2414286890d0e0afc8de92cb00a60c948f885a7086e10e45448e331916024c8bd847925a22ca45718b1315ea25d47d58eff23d11a0e7d2894d1c5225347d286c30d761a0ca2684e726e5253604986c304f645ec7d286c50d761a5ca26879f0f361314403894d23ca20d41288c8b015a02dc9258a870f7a259c4768f5f191645ec04987bd12c22f349658db1275125363cd88070f3e13148cd883f27fa253459b8b3f15ea2ca45829027159d25363cd883f0f3e466c40384c52936024c538924b201202dc0618251051a470c4b38bfb15564b8c439ca3315511ea69228ada8d0b0c3c70f830888f3024c9688c8b189109ee00986c508f211dc13d90508bbf253458a401388d62d540098a528a6b463452c4013802a1b0c35d801325be29b404981130f263b821ffc71d07fd0e7e4398a8c839f1bc496f8b1324ea2bd456794cd22ca5392038caa3151a2a5477c8a90802701c400981391f4a1b145348ab723ca073a122cf55046a37220e7c47702c5068e6cc886a82c7526c9a340f78f52279c5504013a34e03dc1ec868502c611c400981a30a69058e07b868507b211ac8d3801b00e21b1c9b48fa50d8a1aec0b1858d08e247040bd81cf168a186431b839f0742177a0e7c65b048a4f2a07bd1a7002e01c4363936916aa11c407b81cf0d2a287c511853500f2162495a85108a6b006c8e041cfa34e1c74a59801281ef073c140407188f2469407b807084f7063c7a840f796aa3e9407b846b00d619642878ed70e3a478c11740718d8e4da47d2846b08e201ac32c850b0a220f64342827b1a9239b429a84eb02f6004c30c816300e1142e2c685890a16)) (q (ReplayFast.packedGroup 6 0x1e0423f88e9179e2f345d989111d9a04fe0168c17027e346a1ffc66109c60dec792804307fd35de1cf8a9d0ca22fdc547809304720cdc22384d31f9935ce216900c8987138c764837b106a010c2614bf797ee29ba68dc21710e9341612c825d02a6456267dc1a508c92fde017891988d21a7e2d3902308cb096412e815301a508e62328a8f1aee08e454e839f805e19746e84239952a0e7c551869f047214ac55085171b151a7e296851b1b162a821cfca950a260054549851915422a2c6a78a5284731194547802f15162fdc550882904720b162748e5e84732a2c2328a8f17ee2a844148a95020e2a4c2b485131c8e2a6c4068735132228645468509073e111c02082c51d460e6c18984691522211465c86990d3e25e448b8238858b1bac5498569101a264450c88cd18a6358c5e6891512861dec2e188ff123205741624bf788ca2a3c54a851908d62a4a54cc69b1089119623e84650b6214546c593ce8dfb1964a53446594a62a542898a8b106a11946198aa088cb294c28f8a931a7a29ba05ac58117ed00be05a8465151e01ac549802f0dfa145454a8f5d15151bf654580b5005e199c8318465151e2a5426a86fd016a00bc333806b1526024c54c94031c362a8c5488e3324fa20346b98f5e8dfb2a7478180b4805f00bc54541378dfa04da607c4c9204d04562698515196e244c48888ed17d2228c08a40718a2a485a017c0b5005e3e3454e402f88ca2a64607802f152a01c42768d66805f29bc54c8a8d181e2a441b28465151e13240358a93005e37aca4a8aa30ac6533a017c8351532303c5488795151a192439a846500d62a4c05a88f917f62dcc4ba8cfb005e25345508aa3189b20247af4c0f951a420c54c8465151e01ac5498bb11546417454d8a9908ca2a3c86c8aa100d62a4c5d88aa3103e1cd48544bb18a2a1e4471a85691d19119605a8a99151640ec7c68a95132e2a74546839f088e119426e8d670f3a2f6455188071542427c3c886f116d2303c549446588ca2a325d5c667185525364a6868890ff198c5d5487ba8fe30aa232ca9100e2362423247e38a3209c2151cd0520b509c62b28d1b20b5039e1388c4d22d902d654c8a970c8e02d400a8a9301ce17a415184e709ba13a454a8a91151a15946c48a8b214a2a74373900114dd0a8e05a8d67151504de26883650f2a233c47a84ab1762031c3f140b594de40445488a97054601545508789213e2a64551879101ce11f42f4899114322764545903b1fc22a54179839f151a202c2b7804106ca11846b08ed10e0a246c43f8cc5149623dc4ba8da11426305c431886b057e04dc43d8133018e096c070915901a6024405a50118546039c26e8d6515150a8e54c901115420a8c6c5ca93020e2a2a151c0e705462a546bbd03b15150fc64138f8085472a8c3d68a9920222a8454e86f1152e190c3c880e70ad220343f489771a822a2c4148e4d15361a64666859d1519039e545806b1526039c6c58a95151e14546bb8a6f1532024c54b85e905462a3432283371af6060c4958a5285472a8c54b83f109c62a4415190318ad21454321880d1ebe25d447681c108fd0fc65ec8fe507e1362e073806b15262a64545942715462a3c54b8a8d20623f0c5484d77951e131426a8a950b4b3dcc54540e78b4a01ac5498a99152e039c5458d67098a138c54887951aee13ac54a4d7795222a84547809304220a8e47e8a9c8423159428f880f042240e2073c06b054635dc545805501ce294a6bbca53063e2a2a2d2c06b15262a3c54b8a99151a169454e90b11b162a846bb851505462a526bbca8f096e1a6454d9033152a35dc548905d151540ce8198a6e9b172a3c54b90df0a3e362a6bbc5151aed42c626b8a8c8b4b2a345478a9709ae01ac5498a8f00aa2a8428f909f10362a3419b8093153212dc23f86970d4223a454d8bb3113e310c38585630ffe13e4a5183bd264e1692818c5790bd2191447990a50a3e1bc48188aa0a0a34e1ca8540719546203454685b1152201c42668aa1204e041c54942a3902e2a2c82882a321122a7c854d0c114a50a8e5458817054629ba828c055153d354648688b1182652ac40042e18bf62a341708337192713246494a47a13e291c8288d50a13f2a8407b8015138d291e7a98a8a8d5f193c35781891d951066289916c87e340445504115932211f4049851509061e9c3e0811508fe1ef41f88a1903de32ac46b888309f20c5420c8d21153a2a7c529847d0126145423f8a47151a0cdc54b8f038cc637465da8a8a948f16c402a8aa10f160e2c54a85190f4e1cd44c88a191ba2291c4748bcf11da227c48889671b4213e42dd87c10f7a0f9c20781ef21cd37463348c6c948f0154550878b152a146423f838b0f4e1cd45238f0312c225ac44f891709f216ec1f78315081e112e19e8dd108953c0e550878b152a146423f8a370f4e264450c87c10f7a04541f891a8948f0154550847d148e2a2a20cc7a709f613e420c80f300ce0f1a523ca8f0126036c0358a930a3e271c4198a4712ce23b423f83371e062a32523c51f132228643e087bd148e1ad454d91a9022a043424188e9113e13ec2b18c43154615e42b48a9121073f0c54a45a58b4616944605079a35e41de0c785a6a0db069401d506193ce2a8c54e90df10121ef282cc57521dd414600a92f4a067205c4a69033209b) (ReplayFast.packedGroup 6 0x2c2c57692471016298c70e88f512e61fb415f825904b653e40d5817b0186182c00680e515f90cb693e8d8500fe221446c832d15d2202ca3c8a5a865b1bec3c4836525fa118467c8335065a249c49680411262222c20e867f1a86103c1e2844d96b6113246cc6fb15862afc405895911b238744b9439f80fe221453e8a8114e20e7c2738d64873f20cc42c8a7f0c8e29fc53d8fe114e60e7c47a89811512202c52949819066005453c905b17c229da1cfca7b14fe3f8453985eb0f1227544c68a15180e228c5238ef30c022604662880b0306061c1968a511512258c3058015038a0e7c53c8e650a3213ea529c97308d2446c53b4a4794f617ac3c48be908d2371c53b81c514f200549b18a88826f0104493813693b33d84399499188661cca4b1c4dd1ac924362d1926e918353145c59052914f12ec27c48858f6e013a436c7691c221cca427c8370e2a408438a8fef047a1da22b8d1e505ea50e22b6c5831a2d12662308aea809f12644368e27093215c44b190e90d2e20cc3cd8d6510b2190433484c51b0a114c12c825b0332030c0278d7d109e24ac35084dd16462bbc2b68ac8809f016c154804f0b49213e24c896321d2389c419879b0cd22b1442c8b170ae21a5c229825b018609640cc8d851aca13143208d7d125613742b68aea8ae3494c530445385a20b4c7f7883310b2114c6b244999c4e43a434b8a6b1572258c06d88330f3a15c490c82d308a7169437e824f04a64aa449582f508a6125c24c92ad08151bf60ca8d7d04ba12d406945a59066036c02d82a9047e4aa4187818b22ea402481d80a08ae32ae48748963106629ac2b882a9114d15c6713896314d6096c0618259033243a455c88330f3619a4567879d098a190406d8b2917e235f487884dd15ea15b61b28fa28a1320dc8f28309060e059c11f805c884322c440143439cce0b2460d8b53029b0d0c0a680168687029c0a680188473208c64d41159f3e0962064ca9f005f00bc06486610472108408a4239805e03242b69040822b2a8c5fb8093068614245508239213e04541cf90df0f7a25ac48b8967005e03245478a95133613542718a910f26522208ac1150a1314244148a8a8a130324821802e868700bc06482e18cc231b208ac02f01921984636802f0192198408a8421154504fe7e28910822b427c55080c9005e19845fb8a8f047228644ec8115152a13544cd84e315221e4c7e2856f219a23d44888c17042e33747668874822b4ff4064c13f019213842d240c9951a032454b8d77152903261cf8a9d05c22a8c54a880d151a2fdc547802f027e135c24f82390c3e264450c8509022a2a8437e8a9b003e2a4c2b480c91e3a32da08ac02f14de196454a8b79073e2a741708aa3101a2a345fb8a8f0ad2045209fc2e115462a341cf8a9d17ee2a3c0498239005e2a443c984c9027e2a54406856f196e244c48788ed17f62f345ca84a519720cdc1ad8a9b152e39b437e86e712b22a8209fcbf7151e2a3454884c9027e0e7c54e823906862a5c19b864f1af6060c5d18a528687291c2b6834315422574545456d906a2a2a1a1cbf7151e2a3454884c905c22a8c1cf8a9d047200bc4048d710c122a5a170ca6f005e0b8440e8d5085c32a3409f839f153a2fdc547802f152a0b84550909f068615c454b42e194de0e7c54e8bf7151e024c11c802f1026243423a8a9b0ada2304173927915220b8454b84ed178115b61cf8a9d17ee2a3c0498239005e30546098725152210c41708e6d152d11d6641903705aa0aba09fca6f073e2a745fb8a8f047200bc09f8aa3002a2a4c4278a970bd6397454d915d152a22145468d9711de23b462989670ada40e41ad8aa11cde289c5af8d1f085a11d2442c13f154600bc3308420909f04fc551802f0ae31964210d403151504fe017813f152e19642b88a9508422a4c427945915211086210813f152e00bc32c8ed514dd213e017813f152e19646368421151a2fdc54784d70efa1e041cf8a9d012608e44c88a1913b2213c2bc8a9b294e2a8486687e90dce39b41ad913d11ea2fa445184f91b7613ea427c5790bee17e437587811eb23a144ba8973018e031447688a3109e120c27d8885016603ca2b8c421027e2a5c017865914de15c42b48b788ae30e7c54e880d027e2a5c2108a8d17ee2a3c01786590efa15c45508a6f022a2de676a8a928ae30e7c54e880d151a00bc32c8bf7151e08e4a538a9b003e2a4c2b48b79196d1086017813f152e0e7c2b8842114a6076e32c81db1272526c0218059056a252c9a3442197ee2a3c09f8a970ae22a5426a839f153a203401786590efa1e0411c8a1913b22a848668e1b152215bc60b8fc512b2085c47a842119ba21d22b8c13f27fa2a5a09fc02f027e2a542b886610a0915c609f8a950fba2fdc5478a8d066e17ec2f58a9b073e024c11c8a5309ae11fc476896720c22a841ffc8270ae104fe1cf8a9d101a16c42f58a9b0bda17bc3be878117ee2a3c0498239005e264450c89d91aee2a341ff8a910ade361c09f84831a36244c4878bfb179a2fe40168ef7182e085c8634d1b97ee2a3c11c85b1005e0e7c2f58a9b1aee2a341ff8d870126276450c8a9d101a2a4409f84831a3617f4194856f0bda1df4827843921560d6c2528e6311ea2fec4ba88651b1504fe2b7877d0f0223a45e68bb317f204fa68dc56f0efa))) (q (q (ReplayFast.packedGroup 6 0x387c5588795154a2aac4ee8ab3143a1efa100c9272659036627084e709d6131440e926101b2233c47a8927271a158c00a8a7514e629e450a898d14fe0d942bd857709560314326804107320cac74b8c9f0c59036606c84e124c204dc01784e7012613ac53a8a7314fe08043438a808403005453c87b513aa263450a87bf14a23044543400b8016080206cca7d09ce024c27584c5002a036402a8a7f044e2f3c5398a7514f22a1c19b9186844f015400a88f5271a158c6218a8114e6024c3228a7914ea291c54340d994fe138427584e715064984262881d218a089c2f4809314ea29cc19b836509560b3c4678927072a0e6469c80d90e723832167c337180e2f3c4ad906708fe294420c8a86844f17a4273809309d6131447a88f9180e314c5b98a7514e60cdc1b28d39072a1ce43004137803a0b7c1678a70803b138427584c5103a1a241d78137003a1ffc3dc880129a2158c4588595044e10849c688f916e6171c9f6932c8b8f20042b1938d11f22dcc9ac4421907a468209bc3af0d12138427384eb002a00bc09b85c708421d84531807f01261e5452e89d114ca234c4c48a1114b2295c3df892688431a2427384e1103a1ecc2108b230f522a02210c5c709ce13ac262881d002a173c21047a98f36096c67d86590141173e049879b0c1219047f68a7d14ea29bc539442188421ecc27384e1103a498412c825b21e205ec13281ab00f608ac40185cf156110863d985c7026e00bc344807f09ce024c27584c5103a005421088f5179e2fa446c869b0ec22b1c4fc87a90bf2427246cc8f5179e024c5918aff15922b7428f847f066e182458c47a98f6e024c4d88a3915fa2b6c3d489bf051e1f12210c81d098a139c1d788d90d122a04210881d098a139c1d788d90f6629fc529879a94df253c28f8a7894a7207426284e7075e23642e38093002a190432c8a7914ea29f4523c51f129d090e0b28309061a0aa412148d984b2096c06190f1095205ec2b180a11006182480344218f6613ac40e8ac714e647cc12c879b0c6210823d9c5c7026e00bc1d7868900fe139c27584c5103a005430f87950f6623647a7938d0ac6200c3738a81148e249ca654a4792622f3c04985f10d363fe43408247037629e45398a15131a29d44dfc51f1ff9236647c8b73299623e45b988f517d22f3c3ca809313fa28f44da8aff15922b7428f83650c9205d47fe828f0d661f123d9c3af0f2a187c09b87350d12138427384eb098a207412c825b018643c40bd8265035601ec11588030ac6173c81284a88b8f04dc39a83af0d12138427584c50ec223643ca85c722aa2b3c4968365111612ac7358a868b8f0ebc46c8761026e1cd434484e109ce13ac262881d16be20042b188b10b8e08ac12c938d14ea23d46038981115e353c3d9498194ca17c483a48d98ec220745948b5f100222c4115825914fd04de017881d026e236437e8b24929f0cdc350847f17a627ea46cc4eb1596005458084e715be1a2459683af09c2207430f85f111b22c6c322894f166e43a428f90be929f2d7c40086e721a523663448b2d0be20ebc3ca84eb159629044dc8a01002a2c042738adf00fe024c262881d11b21efc59b88af14cd2366565861f11ea249c651856310061b9c77d87da8f7f147c5e78be91e2e091c7fe828f0d521f1209bc3af0d1213ac273881d002a015446c813716622c8c57f8ac915ba147c4b78b19110a445a09bc8d909ce207409b8a6314fe1e6c12c825b0f7e24aa46cc81d17d904de30f83af0b62207427384eb0d1204dc02a801511b2198c4c0825904b6253c495498194d6297452c8a5714c2221428f911691b320743cd47bf8cc6253a09bc4c5002a1e5402a8093150e29cc50a89d514f229d4326851f026e2f3c23f833723461e6a3dcc81d1b3641321d7c81d10020ebc4584761903a1bf68df904c8a6b207430443af89c2207403b807b155229dc12c85cf0456200a00ec81d003a0ebc45841a394ce14d40d18a688a6b29843ee896711da14d42628a6909ba138c2708a5914ae4c6c52f852719e914d65348ebd12d6245c4b48d4112ce35bc5308a670ca21aac3ee912b142227444c493192636297c4cd877d14ae180c66681890df21bdc3f28f1a834729843558a551f86297c2348534807b4c64533802f0f5e1f745358a610d5626244e88a1114b619443c9931b007a520452a87bf137e3dcc81d8291098a13ac52c8a570a5e0cdc6f18d33046618cc4ba8f55034518ce6b788ed0c0212140578fbe807b00bc5338a6114b61e4c3d7896712c235bc5fd8bcd1eaa295450889d113123dcc81d84c509d6296452b913f0a5e1abc66d8cdd007916e66878ee0865b0e7c81d8bb51aca3f84320865d09ba114c19684999b0a2c5c3198ac516421264584432d873e40ec5da8d6509ba114c32e8d85098a19047f0807f110a1e241968b2315922ccc5868aef101615bc1b28ed11236258430187bf0306333c532445398464d54800843513dd0cb61cf8bb50cba359426e84c5106640ec3e38fe10e6a0cb4536839f176a197439a903b1fc220cc3e38d65098a13741968b2b15a22bdc1b28b1524fa3614320807f110a0cd422982d30ec216948ba86fd061e094c14685b90332097468280d3017116e61b287891d361d044938be91c3a16e43e2433595ee2cac32087b8865b49f4320807f065a) (ReplayFast.packedGroup 6 0x29ec6118cfb13c50fde00e881f10060b5453d436f8082203c22385191a42259c4b58d63122e0e6c7518e3f1fa63a94a45831307ee0dba546c6e7003a2c6c5808b0f070a2b7c533881f1ace137454188d985aa308c67d89e310051ece45380710cb243a42da864100fe00e42f58a8d0dd61c0437f8acb16021ecc5478b8711de2a4428f88d895232b2c3c4903b0b6e0cdc4ed4a8f8f1227ec19b88d99ee6139c56f47b3948226e450080390f1243a496f85d30a32371c2b484d90f6623644b58d6f0312245c6629059195a2182546ca531511276e26b847e914f229c4afc01d1d862aea453cab3114e2ad2464cef11555229e03886590b6a190437686ef155a1fee9888ab90ff6146455547fb8c3e2abc5558aa5143a277481c844712ce25ac6b189171fa63a9475083f78ad62322038d38112be043c00a807110a5043e3fd8b2a80e32a442da895f151e2a349c086410dce01fc0388b2b164626c451c89f915fa00745fa869b0dda1bbc4ed8e7f005e203c28c810f09b20fdc69087c30ee6359c148828f09ba535c2b28cb1122624445fd88a3205e229a1fbc96b122e3f4c1fb410f95fa1464407869b15b63284269896712d225ac69b88ed1a82245c1998a371e9232dc2e2856b021e3912038ca8f0dd21fec57f801d13b6203c5498add00e22bbc5328d67243e2a02549c7fb003a276c3748a8f1b122bbc26e8d66952316d43364a8f958e1ba4564495fa702257c54145b58b6a2a0c2da86612702257e59c86e7156a17fe16a881f0ffd16d633390e90cc22a346c293810c8216d45998b19002a00743c48aff13b640e44b38d6f0c06060c5328a811566359c61184e921e116d633390e90cc22a349c0864100fe1ba45958b17002a007457e89db2072259c6b78ef320e6060c33085ff15da138c2da45ff84a602b4127828d12be17fc56d4a8d96522cdc3748b3094a7294c5998b390ff62cac32c866115a214ec59f869b25be3f5c23592e7151711a457b4a5396721fec59586590cc219042508a5294df2ccc2f58ad116722b949a18a3f17362e1c146896913ad294e59980390bd62ce43fd8b2b12b629b4523c7a513e733ec605495ba0762aea4a6c015151123668748b2d1672502459b8ef311a72d2450d48b99f562ca243dc82716dd207632c8c2086ff1b9c9c0837f1cd91ea603f87c1051a09449b3468988e2001a1f7c6590c29001e3d484c509ba138c27085c70d12001c3db917b01260fbc59c8adf0ad21ecc4768a3714ce02b4128828d1fee25ac48b80df0b7d1ece489896712ea1f043de81ef0f650fbe26284dd09c613842e38689000e1ee43db917b07de085426e87bf989629b21f7c447012615a46a28913122223b46b18be911461f043de8d21207207bc358828d004e13ec27c810d062a0fbc5128e2a87df111c51b80ad04a2284402680410caa23741cd8417078d001e3db855722f6024c56591fd15a22af400383ef122624444768be9146e1f0439d8a56800f2af45658d37000d0fbe55285bb087e111421c8a211332278419487bf11da28dc52b80ad015e0944129828d052e47940c18ff7005e25845e6889f09f20ef4205869707de1bac66f877d1cad0fbe18a87bf1ade0fbc1e386510c0623742f780088f7f240c4b38d2120720fba003c7b722f6024c3dc89e1159647f44cc8a2115a22af423f88e9179e23b45e6889f1222259c6d084fb09f216ec82c87c10f7a01b4207873903de32ac3bd888311ae08cc1e3800701e51ee604987b917062b7c92886551d6d1ee63db917b08fe23a44778bcf11da2f34629891112ce1f043de81ef0f663b8c59c47b3a0b215a47528a0113722ff488147a989c2138c2628ac10f6e13747da8a5d09ba312a1f7c56909f2351475283ef062a103c19e876197320f1a344c4e114be13742708b0f0d12127c3558c4b18ed1a262708b0f162a137424f8c750b66171c3db809309c613143de896711da1a242e9847115f21d84758883f1d561e6a3b0c5b301261ef44b388ed15ae48dc23f8eb1015a297c19482511c4218541558fa48d13138458785b309ba024c2e387bd12d2350424f8c750caa3ccc4b388ed13e226a45188ad708e22be44df816f23e11a1e03c80cf28a1173e90c91251fdd171e27084dd08e237922cac7ab0dd634622bbc2ad0d0a093a29ac419156d10862b2856f21c510663db9339003a3ee21d7c5770af621ba1d5cf5f195e36aa1cac34f0cce13a41dd83b7084a21ea167c183120d0ace2348aa8808b2ab400a8aab156a111c26c804107160114736835b0736314c48a846f1552295432c84690755080669582b31a56064412a8d2b032215545f7849b0c3504de08f814c803b007480a40d98ffa5284458401d826e00741ca8a7c803b0b3c09b80d904020a7c00e881d05ca37a43cd4395903a139c06c915d040204dc1678395053e024c27584c514e62a0c19b90671246216c23f85131a9e29c21cac9f314e90b3e40e80d9003a0b3c16b88b105b2304c7f742cf81b20a7c275813718be45742738093098a00545528aa7155e2acc239894f1571089e4d18ba3014a47ec85d4201a226007209bc53501b3138406c8a7709c203647cc801c81b3139c40e80d9003a04dc02a8c6f117104de00e80d905ca0b9c7f788b1103a253416a813709c2139c27584c5229200bc00a8aa7157201fc0498201179e)) (q (ReplayFast.packedGroup 6 0xfdca018b330ba629b422384d9178e4b7c59f863706b60e6c70e88ce87ef500c590437f814a2aea18ec10f00e21b9c31b84b30f3d0bb698888ed12ce1ef455c4159907e2f02087c0a7014a043c03894030979029e0528b3900e24442052c3f700720bb459b40398fba3b941fb8a830fba01c43cd879f100e1a2403893810dce18dc1fb938119f6121457880a50f6e43a459687dd007217ac038879f098a16dc1ad8f01161e13ac0ac8c5f134602b470640a580e21e7c262879b100e121404987b707ee4e043ee86e71cda42cc0c8835b014a466c57880a7063a0a8430a92f12176094414682b91baa03544b3851d17f637aa053c3f7090a1f7403887b7014a466c578879f0f3620fc27585d50b9a4e043738e6d06b6526c1a984c5100e16dc5fe838306fe096c9da8f21014d0dfe24285b70fba01c403f82bf1d12035428e851f219a00aa053c0c3014e12ac28888f50a3a2fa47fb40a5a7021b9c038913129361e7c3cd8485251a0dfc052825105f2096c066803b0b5e13b21bfd3810dce39b41bf837509d912161fb9381090a1a7c541448580e22f921fbc0710dd60fdc586928d1d850fde24280710f3e13142d886eb05da2cc41fb84e309d22bbc04985b7123e1a8c489891111da2fa47c3909b23191a8e2b78793209e16fc39c8eff12ce4632242c0710f3e131437582ed166228f44da89fd0dee1be40ac8e810caa01042428c531ac6250c37f89151e3635142b78aff15de2f9435146ff8caa08dc3598cd88d4716c423884ec890b1bac740815900e24e043cf84c50dce0e6c1ad863685db3b0c5e3807185da12140388ec310521f7437f86eb150240ec35146ff85da1f7403884851d8640ec4148a830d4704f4772463385921f3a28ecb010dd62bfa242c2ed0b6e147424280710fba3b943c293810cb200e433081590c82135c3194607980e2f3c5c986068c672e6c1568ec28a3b0bb43ee93810cb200e43308071003e2ff43f287930fbe1bac5778aff159242645eb8b0c890b0bb42db80930fba4e0432c80390cc201c400f807f1dca18cc59689fd136a28f457f8ac9066e135c3518c07179e0e9c35784850bda17bc057884d08fe02cc28e88628d470bb49c086611592010426b87dd0cb200e419b8071165a1904373807f1122233c1ce83990e7a1ce41ad8e0f265606640db8ec303060582319c2ed0b6e024c3ee93810cb200e43308071003e190403f86eb0bd626e45208b0115960e9c70784d700820cdc46786a50d4630bc7b484110a423d2a176c2ed00e218cc25e8f6320e512f64298ab48963145494542ed80e21b9c3198d1f05da243425e8d5b23e111e65578ab515662ab46048aa685db01c431986e716be204c6f88d1f09fe196400e85a914a201ec409801d01461b2c25890571c461f543e982ed08f113fe31980710dce2d7c16a84ff0dfe1c04839861f1d4d1c0668f88131be252847f78431121a00743ce84ed20f219b467985a68dff19843338b1716321ba458d44ff80e21b9c68f8813294224346f885fb0dfe1984839879d09d213fc49581951afa034c12e46ff8bf6347c4098df129423fbc218890d0cda33cc2d38813003a4a52319c0710c822ce4599810f0cb2198401c8ad10d3217ac5448633104e0fc4572821514da135c3ce8ca509c227ca319ca8900e216d655d882914da04f63b5857705a645d2038c13d002a01c4529894c80e304f431986eb00e211c4578407180e218cc37585b5159601045208a010dfe1c0409e801527c6196401c90e90db6190426887b32582202c76b8a8f08d6246c49185b71766216c46a833719ba33ac5ac84108f6718cc375813d0f6633fc54e47b38c661bac2da8acb09a201c4020813d002a2ff432c803927c643a4320807f08d61eca220c91b12462e1c5e6891712d2305c22094468f671bac5208a010f1217ac2db8337194a27ec5e48923170e091c42d88d512d233ac6618dd529021cb2319c0710cb204f400a803921d216d43208b2d16622ccc37c86f708d616dc06a802f15920fdc00a8b33147a26d44fe807f0a6211c4577453189ae0cdc3c4913f0a5e14c43d989671ade18cc3578caa8f671e4c3c48de3131621ac31982330b0626aa286c96912d6350448b8cd9046e3c6a09ec0710cb243a42da88a7027a2cc458c8b2d07ee1e2457f8ac900fe1ecc59988d9161a3f0c7b984e70b6e147c28648d98a3223442b4925912d51ece1fb878915fe01fc00e8d6716e22c343de896712d623b448b8d971fa62b7426e8aee87ef203c4048b0d003a2cca09ec8a700e2196487485b50dce04f45828b1f17e22b3c9f1801d16260e14571836f94d6359c26e83f7150d04f63d9801d00e21964874861f0b6a190403f813d0eee17ac33e8afb158a2c6c51a89f527e22c247c186ed0dde371c223856b0aca259c06e8d6311963a8209ec6e7114e1ecc00e80710cb216d4320836f13c22b2c5608a2115862b1481c89671ade23b452b8d67098a04f455e84dd07ee29ca09eca37015e02cc09e436f914e1ecc038865921d216d43738bf5103e007432c8a8d0dda1bbc6a4836f15f22bec4078fb314ba3ba424f8a7907ef207c46c436f8cb2352400e836f0ee6024c3c493f11612359c28c84dd15d628bc658891317f6003499092cc86df207c00e86590c3e19041b783f714be278c5748a91a10e24324f1c01d093e) (ReplayFast.packedGroup 6 0x4b840838b211d222c1a39fcb2b00d636322ffc5ff27ad16862d08b2a8bff01549b742cf95a20c7458a84d908d22b9455d82cf00aa041c4148b3902ee02fc0058655088e2c8410a8fcb1b2d0b3e1678a888b731b147d291e5268d0b3e23482cf0f7e0852167cabb08d20c742ef8b3f162a2b4426c82cf100e4a147c68b2118d62b945368859165616e449542cf94da2aec234831d0bbe2cfc5728093162a2b4426c8471160e1ee423f8f8d106621644778b21165624ac5c382ce89433fdc39d8a36863b106459c88311f02106459c930115ca106459c8055167e20c418e8ad1098a1284595806b0c9a2a24583851f14da1e6c331892b164208542dcc1830bd235ea250c4191672036c5364419a5c6256c20c448588da169c0e984bd258a121220cd09315ee0c745688ae509ae0104049873502ee106459084a1167e1954544879b0cb22cac93e806b06ca45ec583851f14da014c132900922b2030c9da84ab04a223d447c828d17d2314c3e287c10e7e0e6a250c82718fe002a20cc73502ee106459f8f531575106639a84a108323f0c53684a1100e17ec39a831d26961cd425084190bf640ec2ff44a1863a2b442dc85fb12b62b942508af7227e147c583806b14da17fe544822799f6089a2e9c16522f916e63db89e719fe45ea0a7c14f002d16d62d381d316ea3fa229fc807106a044a25ec68f0d2610bc1ee44858a7e0b6a16ec5b90e990b6e14182dd05b63fba178c0d522f505de0bb89691a82259c6b78b331672029c1788b210ca2121459f853b15763bcc50184bd25be14760da883a897b40ec7b984eb0429121659982f116422ce40bb89671ade16d42428ad1147e0fc457244858b6a0c7627585d285e305dc4b48d4112ce24a459980a705e22b4425e85ff063a121428e431d897a029c599817712ce24a44b48d4105e22b4418e85ff9672195459f869b15761dac94685ff0cb22caa3b5c76b167112f659c82f115a219540bb89691a822ccc0538ae5097a2cfc34d8abb20761dae58a92df199912f657283f10b690bc64cb866702ee25ac48b896701262b94178806b0f3e1e6c26284e309d6201c57b927d162a14742ef8e3322290bc657280430cce05dc4b5891712ce2fec47682f1130a2bdc26584bd1c6e4a3459f8e25162a4b7c719808f15120ca439144bd8f3e1e6c275851d107d0bc623884bd003e199c0bb896711da4ff43cd808f107e0ca41f7942b0dc2100c39e8a8882ef05dc572895b05e1174e7b98aba85e305dc5728b150b6a4b7c2e9899714da2b4459c8655088e010426c80a716662cfc34d8ccd1286358c1ce832915ca175432c82f11515175683b86188ba72ce40bb85b5167e2c545728b21207211ac58342fd818e03145a6416b90520ab4183830f02920bf40b54177966605dc2e9851d0ba91cb6194835b10b9175658a8b39167e4b7c5a045d382ee11f424285d3003e01ac3308fd68ba72ccc0bb848516422ce434c8b1508fa01fc6508b3f0b6b16d454445cd905204f2242c47d14da190432c866700d63a2c9828a891576487c5ec417782ee2cfc18ecabb178e209c23e8641063a424c5998b210bd63dcc27587a514da02b462c431da5c217520bbc47d012629345068b331672029c03f869b063a201c20c85cd0f8a121458385d30f36190432c866716562b442f885ff124e2f3c4988a0b04420f0c1df81e31f862bdc9a18eef090605dc39645ff99f217567e18af68ba711f440385cd16662ce40498b210baa41142e945d5900e173481f8b39166619b4590847d012619842e9cad1042a28fc491885b13b512160358a6d20824a3432c84851511173620c880708fa147c583806b0c1211f428f8b0700d6410423e806b129a29b4242cb391642194459985eb1f86291a18ecb3316721a6c23e809300fe1ef428f8b0700d62aec5368835251a3f0c82086410cb229bc59040a7808a01c4946895f008b011418e80a515ee01c4a018aa8808b12140228071014e17342e9810fa8062ab2053c7b7021e029c05280710dce1a5c997869b21d22acc73687cd103e0e843cc45cd80e20294053810f063a011424286e700fe17542e68b330bfe2aca2e6c80f0f6e1b9c4cf80930b9a2aec2ef921515ca4a3c4b38d3711da0ca424180ad0e7a29b467d879f13460e94736473da156270c1ba9219224a096412d906d1fdd1c8e2dd84392156270c1ad92191cd6129a380c8bd06791736049880f0f6e00542ff85cd119232842108aa712ce25ac933872311da2fec48b83290906441c2df843901ae1bae855835b094d175605280711512500c53845cd960e500c55545b787ee453a242c0710dce12142db85ff18d22ae22dbc0a500e22cfc28ecbc7157512f600a801f167d12160388a8718d2029454443f7869e169c0bd861886ff2afc57a8ad31ae22baa022c3f7154a0fdc556807106fe31a41fb9311014e0fdc32a8ab30dda1bbc1bf8015021e1b9c02287fa86ff0dfc1fbc31d021e029c05280710dce01fc2428e872806174c5728af707ee2b44223865525c239b496f8b3f1f8a0d6c4678d26896718640bd8e92890b01c408786e707ee39b41ad80a7014a2f1c67e940325be2cfc2628b33141a27145268ad10ba61bbc37684470caa01041cd8c531ac624544a18f491e6a3c6a1fbc3f7014a1b9c56885ff14e50fde62f810f014e029403886e70082)))) (q (q (q (ReplayFast.packedGroup 6 0xdae645897317d225d44768093090633bc5718ad520722b620fec79f098a32f45e380930c6e18e41ad83a1074a338439e89a3234e369c0568e33191612942418ad282ef1e7c2628bc701ee32f4049808f02ee1b9c31b863906b60e841d28ce10e7a268c8d38da7015a38cc64587ed169e215c53b417782ee0daa07bd17b01aa03da0bbc227038900fe0478013178e05dc3cd804303fa107c2b181c519f63fb44d180a124320be46c7825d06f2093c6be803f21e6144220fd267011e05dc87480a500fe4b7c1b5897512e625dc4bc8bfb1a82245c20f89c114122c7c59b8ae316622bd4589865119ba3cc447f8eb8883f2fa4874807f012637643de891f26ca194470e436b811e1fa43bd8da7056b0afc7f641fd811e004c0bb926721d2029403f92df012638cc64581fd0ed6286c4b3896111da2f3424187e9015a369c67d89a283fb322c9338093163e2cdc5988b0515ea2c4c3288f590f2604644ba897906522fec48b8723150d05de03f806b1c6641ec04990e90f7624243068c8b098e341c58f8b37160a40c459440138126023c3338177083e004c03f81fd1c36526c1b582b520f636dc8318c8b24ce38cc98a897512e62fec5f4853f04ca40248ac80c3276a12a43d48af48a7f38cc6458a8701264c544b98be91506348454042b5883e07f470d836b0cce526c0bb8013011e029403f80930e7e33f415a92df1916499c7198da71f621fa41ad83a112ea25cc1508bfb17d2129450d8af486d7199c0fe841f2936386c0bb8013011e01ac39f8cfd056a3ec41ad83a105422a1c53b8a7b1e0229d215ac667216606442ef87cd0e7a100c37041fd82ee004c021841f0126023c0fe806b01aa0dac39f802f25be14fa0fec1770026010c20f808f056a16e41b58a6b0e7e38cc645876b0dea07f4728476b81262b7c56e8e531bb507f60bb8013008616e41b5808f056a29ac052851f03fa3b8452d473f906a410237ac0a500fe38cc0fe87e88b7305dc5358177083e4b7441a8c8b056a004c0478e1b0b711b765808569161d07f604981fc8b7301fc0498e3303fa4c5215ac66718d9004e20f85a50126023c15a806b01aa004c238802f0b7214fe72a853e8b73201c8208ed6856b107c2d2866718da0ad22d2c667293616e405b86170c2a06442d245b98cce526c67e86dd1f620dd41d085b90f991b7633390b303224a3467e85df0f9a1cf41d2947f0e3a39b22efc667293616961a6834523ca4d1c02e42b5883e199c049808f0b4a177c3cd85a1106a0ad40178e5502250ad660d82b5011a1b14a2445df883e199c261847b1d2636947d8453f822614fc82045a58cce02dc15a45a186f614ee67691f0892f311c8a842b58c2e0ad430a441f82ee199c163436b8cce2612014c27b0052469a18ec34d07750c4e7028ad2858f1e6c963879e856b261c1a68345097905de3338bc702ed08563338bde82ef29543338b5112720ad4127866716a224e402c8043031e05dc457894b178e29c43cf82652012138c8ac41778cce2d440c78939056a4d1a05fd4b10d864e1c30a9069069a0d1403d8a1f0979023e1638215017e199c0bb808f215e20a455d408f94da0c7410a80bf058e265c5728b1509aa199c0478615068a0d3430b819100ba063c5e18b3f05e2177c96f8329012611fc47689671e79023e18e8215017e0b1c0bb899715ca2ce43338b150d2e3724361827b167e4b7c2ef917b0086328421484d512ce25ac57b8e3311da2fec48b808f15120ca43cd8723107d0b1e05f8f8d157502fe05f8a6c82870b1c81c40bf842a02fc0c68215017e2a244cf8226817f2aec5908b2b042a0c7458a849709c636545ec8b39167e02fc9658b69160e40e44b38d6f149e060c234892a817f02fc18e82151642125c2718bd90a76365496f8b39165611c459f86ab0bd245ec71290fe817f0c7458a82151642125c2718bd90a76365496f8b39167e1aac595838b0f060c4c0a1892717d211a43de806b017d0c4e10a849709c62f6459f8d9516721e745958b21063a2c540cc8a8916d23394583824f2072060c163c8fb12cd050e24f8b210bd2191c315910b083e1bd42388783167e17a458a8a4d138a28345838e25207207844b3896b062635bc1b58a4f118e232c0c38849116a0374124809d01360b1c0ae856b0285125e5448af7063a2c54267927d16420854167825904b6030c5b48b07001a23d45fd8be912ea125c2b8cce10141125e5838b1509d23f845ec8b3925be40e424842cf85a60b3c8ac8334859f09748048ce102f613a412782f90f39085618e82cf14da2aec36e8b2118d6168459585e9151208544668ba51992066412e82591a0a0b4c19ac0d30d5908565368ad1063a0b3c55d86dd18d616845958a89162a08547148b210bd22bdc1b28041099a161c1cd8399167210e41948055106635945da8b3f066a0cb490c82d31bf61c342b885a504a2017424b83cd081508565908b2b0bd22b4457b84cd01262b9410a873f0c0e23d22d0c0db0ed613b46b485a08ed7036c0bb8ad116722c8457b91d5167e4b7c29d86ab08d64b9a36ecad1162a1dac008865919fa05dc36e84ec8ed72bdc5958f8d167236245b48b068dbb1b7481445a195ca2bdc5688b15167205dc223876b167e177c1788cbf0b4219647e28911196e38cc06a827b272a0fba2d0c5a115c90bc617889e68ed7) (ReplayFast.packedGroup 6 0x28b20dbc05f00c201240318047009603847228f8d262e17a4419879b0cd228846b284c50c82096412d81990326258c2b841939452521c3ca8365188a233209ec24f04b205ec0d5807b04460b6a070ca450092018c0258061008e017c214932903264c5c2f580e10306021404381b70c8219743308a41014e288434c87491422250c6b78ef31742180c5248a250ee6007c51681fb0f3a139c50e813d142907ee04288071026209c5268a310ad234720dbc0490096017c0308063008e064c98b80e1030610a4994879b0f3e201c1fc84c5146206dc4488895180e245c9cf81fb1de6292400f8813145a15a452641fb8ca2290406d8f26836f0124025805f00c2018c0238193262e06dc328842b148106de0708183010a02040db81990f3e13143cd88070092012c02f806100c6011c0c9931701c2060c21493290102021c31d8639045e0d6c37381fb073628844cf8a11142a0e8450e41fb810a021c4678d63180e250c779874d14920154520419381c2060c21480850102021c0c98a21148a19640fd8a41014e19541fb81b7033218243cf863b100e13141ad90031ead0fe641a8a1c87ef19640428087112a224c46a89430e9a1d2440386971782185426288c683f729140088a1083270384214819303f6291432d807f226a01542db8d831cda18ec5188a49144a01dc37990f90b4228a20fdc65b148a18ec1fb83f88327064c0fd8a450cb60fe60099403143907ee4cf8a4483270dec51483750cb603842148a4500fe44d402a8011146229242db8a250de618e4259817b0c260fe40fd81928de7149c26386e70e22293440586f28b6f196c16285b70ea63d02070c0e114211696409801281c3094c52285a501c2131450e8f730f3e21843308a208b4b10ac52085df1492058450e442b8cba2ed450e40e1948a10a4070842b01b62902215c04900c6012c030804700be4ca439a80a7085503860568a450092018c0258061008e017c21493290102020c4a1894111022fa407080c3049e285450e825b051a0ab417c8a490c12255498b442b810a021c3a58f570d2e1a643208617146910a6215889d1492284445a8a1d0852291404280872806036c946879f1482131445e8913122a358c6a0874f0d2e1aac51a85a507de231e1948f7c917b13145188a4d273e522c2b785c7145110a650e842b148a4a3444e8a49142210ac45a80db148228c43288655146a288402184291452133c4cb8a250052149c516948b0f4e04fa45ac8070f362912457ce030299229e35d87090d1d22762158a45178e2872215c42b148a22747a98a1c913b10ac5088a151a7a287415691d50b3e20a462c878f025a425a215c0490096017c0308063008e10ac98b8641010a292444e8a31148a19743308a4114421aac66c894117d240e451684fd231a11ac512489d94922914024804b00be0184031804708564c5c3208085010e1974330801d1482023c35588090e9e250c6b1889714421314273948e912f3dcc50e486189b228c2429c82721411fee06792128857196452241d583aa0f343484383a3e20c941c1842b131e24723f2c9ed1dc227a23efc1650bb21c3c96447cf979a37ba2dcc64d0be216e23dcc82329921ee23dfc8230e360b5a3dcc82305ae35543908fee8f672b6428f8afa8f5317a457547a5940a26f45a642d78ffe1ff416b88b08e7b2be44078b0086ab40dc45b816d86aa05b2391c7ff18461c844f746f58f2a2ac2139c1b902fe352c13946e19616203c59246dd9f1a2aaa365c7dd0f222ff458b8f8d1561177e4078809149a007451845b986ca1bec20e4567802a27b209cc015011e04e229fc0150d2e09ec92787bc897b0054248c08f167910fe21f85670b750dae88091f0863f006c25e40a5814a376444b8a80858f0c7c01f8661058d0c7e01f80132732023a13bc6b511a6518208ccce1113a096201fd4270026024c047803f0c82198403582cf25be03dc3dd890919160c7c08c867506d6124450089b914822ff458d8b01164a070c26a85e904ee3454488892712e64164656929d10aa2182248c06b0126124451a8afb162e27d44d687910de207a43f4828d12ea25cc4bb825111da24a45f488a31a8202b47a1806d09f613e479984871b760c54732449180d6024c0d886ab15fa26c451c89f914363dac4b389611ade227c27d841f0efa09dc79586030662060c0c381890c163994017441f8d56286c4b08bcd12ce23b43f487ed042e1bdc09d8b4b1156107c1f28331078d107e0f08487012a3b6a1b5c9c1163e2cdc5829323165222e424885e912ea25cc4bb8d6f11da24a444381c1114635046478c1d1e86121c27d84f91cd2062418c8417012e44e208cc08f002600fc330806b059e0c7c64589090f7603dc96f864101260294874836b068600bc20f8b1f166e2cc458293231652124408c81c112e9107e0498d0714361e44632896912c22c8c57e89b1147227e458b8935113e32446d6431f9212472418f86dc86d743a448492df15064cd48e4831f8ad2340c0d88afc859f0ab4414831f03fb1b2c3c7403f80262f1c65e803f275e0b3c0bbc2590ae2096a01fccbd007e004c5e392df02ee25d44768bfb03fa1b9c38e83a1038a25d45fd8da70f3e13141b591a719c218ec1ad84a514ed0e8690c8fec86d7322c96f8093011e369c541836b015a094414681e9150d)) (q (ReplayFast.packedGroup 6 0x19343cd8663140238fc46689dd174a417427f862887ef27d43238a0506da1e44506801d13e200544f6800113d2000c5f0879d13ca138c28a89e11b2e2f441ff436d940a000c77583f70bd20db44fa43ff800227a45028003006200dc5f0879d13ca131476f43f7940a2744867836d13ea249c6038003000227a430f89d50f3a0e5c5f084e3030627945d089e086db0db44e8439797c224aa1b6c003000227a4502879b0f3a487c4ea42e98b4650ea16ec70b205a32cc3ff4065852e4e24919890c800728140028003141a01944fa81b105b9019603282dd941201f641489dc80cb019416e800113d2187c28c852713da01f44f2406580ca1e44174406580ca0ba60018a0c80cb019416ec9f1047720d44ee4065800227a430f806513da01ac03ec36d00022f944f440658f46201c00089e90ad201944f28be5006a00dc320866314021bc468940658ad200044f487a31c3627847468005940220cc4ee4003903e2772000ca050002283411d940313b900065028037006a0b744f68795006615e425788f916e6254c5fd897511ea228c5f487ad00ca0014001800112fe0ba44f8807d14020154504880b0a3213e427d83970f12371c3e086b70d6a04344e443978f2a0b744f68033006e15e42578bfb12ea23e45b982e913e201f45008055141200d44a989fd11ea228c5f483970c3e25fc4fa8419016e024c5d5864d13c10ba601b803505ba27b43ca80330af212bc47c8b7312a627f45fd89750476127c1ff862f0fca17a41fb880705d227d21ffc037006a0b744f68795006615e425788f916e6254c4fe83970476187c37386f114020ffc32389f487ff20c405b95050ece115c834868c87ef00dc16e89ed0f2a00cc2bc84af17f625d41cb849f0bd218844fa87e5101228047c689dc872f0b744f6823b0f2a187c01a8031006625fc01b8a0507ee28241fc84af11ea23e45f488a318a62dcc3a0862b0c5a27d43bb85f10dce27f405b861506520ffc50686f1140210644f888310ece10e422f839713c1106601287a7101614646e387c109f213ec0f783e7021a1ae21ffc7a7003a27c4346851924390fe62bc8565011e00744f843f7940a08ec01a8033006e0ffc1fc89fd0be20fda1ffc05514020b744f68795093e00cc01b8807104e204c5068e33190a3d7a1fcca05047600d40198037215e27d42f483f79f4613143cc42e9a15e282216eca050c3e2da203ec035006e1bc4406807d0c5d08ee3ca8035006e190450282dd13ea1d04496888b05d2280433489e1047627941fb846b13d90fde50282e9140219a44f08037006a19043ca82dd13ea1d04496888b0066416c25789f10af2007404742e9806e00d4320879505ba27d43a0892d11162744502803307ee27c400e8a0d036228241ff801f05d10fde32082dd13ea17a4267943685bb281432087950cc6199c50089e107ee27c426682dd119a2ecc7a743f7940a199c4f08663140219043ca8035006600dc00e84190de218b4496888b0476279423582e993da15e425742dd93c2133471f423b893e1324480422f89f6099c3f6421f8cbe31c410f8bec83f7089c0509008836f271c3da8b0481f338f452f40f583a6072c07e80f507a20172070cb0100aa2c0a043d03914f902168b08af4810723741e3408198f229ca031c23b1435018681c8ac480bf016c511404b8f1214bc720404981f20172023c69b11bd00965228a1d004a011c5264025804a292441480e100aa0212023ca1103f6131402f80610092018c023804b01c239143c881b700d628b451280831442009452480551482020404380a3176228c47a98fc3265216e451441fb804a2f6452441b7836e28c42738896836f009452481b7145a041c50e41b7810628840128a4900aa290402f80610092018c023804b01c239146c48a29143a13745ec408381c200945248055010629344098a1d010b43045084083810628c40128a4900aa29043ee880d010a28d40c9c9970025021602f80610092018c023804b01c239140128a4900aa2904378864b1eae24fc5e6894312521e446d58199142a2844051825914320afc3d787ea810713ac44b402580be01840248063008e012c0708e450f6e0094520864b1422064c51481b7010600745268085058d020e520805f00c201240318047009639145188083145a13f403580858362265c51a40838bbe021404180870f4e14642b289710b821a5c3558911146a199c5d58fc5144906de0c98a29004a29042ef805f00c20124031804700960384722864b010628840fd8a31036e3be43f184fc83f7017c030804900c6011c0258e45010a021c00e8a4d0de20b745b48a2c8327064c7e18a1c8327009452085df00be01840248063008e012c0708e450c96021c5188193149a1bc40d88f57146a252470d8917036e35141748a2c832728c40128a410bbe017c030804900c6011c02580e11c8a192c04280870fba13f428c81fb036e522c48a8d410e9a064c05341fb89c6359c50e41b790c228820c9d05d143900965088a15143a20cc3db805f00c20124031804700960384722879b1f1a35943208669262e131451085e9036e0b2416a8a4d0f2207ec514948703260d944668199176609746f580c3145a12b42b1802483f72934024804b00be01840318047262e1e2426287b71f86258c2e38a31144a01ac405948b253e) (ReplayFast.packedGroup 6 0x5ec31c8da90dce0d2c7cb94731876150c34b86df100e181438d891b167a2f3483549c58126124c129495b956e4be404985a70baa124c0c78351267524ee1568fc88113256c5348089042624ea4adc95b0111270e04986c32172169a4dfc46b0125261e2d48fef20e22002044c93b130e022455b49b58aa61b4c1a59474811324ec049898701122fac59a42a7984a1f5c695823f054d266e32886471649261e04980551a1613a462f493b9276261a4c7c8ab0b41261e97c93190c82024c3cf84e905e6036c62f493b92b6261c320809312762b343268b271317169c23481a520f924ee4ad8a690c8224ea4c3c95b150925c6273887e92b719040498d0b09d225c45da895b01262616a4d85a692e3024c68584e912e225fe5528a550c9a00445584971812613a44afcaa50caa2ad24adca570caa299a4aac417081e0e6a4a9cd592551252e17290a2908f211c1fc4949812602ec368861b0322461402e845d081524ee049834f0bab175404949398126247e8e685a6923b4e1c30d490198a21c548988fee91ff024c40c8bc50fa623262a988f0867f0d442054213a0f2024a107c3e5067d08362f887ab0de21e4410689771fd6083c10988c9107508363788d4116e61d1c1068b9c91d7029c47548fb910a1ef2475d18f165d237e41082d51005235635486a70995234e5888af3278e159400a8b029197315c25d48c9a24e2502463c6f11fe1020e4518be90126322c69087bd0f8213ec27c86b30d62043418c8417009a020a2c7c5b70b1d22f66e98ada8db3154c69588f10db21f4a3d4c7a915d922d681e82c6913b168c26547a59636015458f46b98ace132a012c0250f490ebe01286b88003000401283ae85fb000401282fc8883009400084408a63009400085308a1b0004012850c8977009400084ba90eb00040128874912f00040128b628daf000436b4895804a00045df4893800200945b54891800200944df4865800200944324881800200947d7486f804a36ea435c0251bc5067e012819e90c7000472d48618002335a426c0250002511a149c0250525212e00080251cc9212600080251f9d1f960128fa882370094000811a813f0004012809e8fc700948d447db8002009449d47538002009472b474f800242423a6c001004a3c8a3a5c0250002411a379c025142518be0128e608c57009478546298002009478d462180023ae2309c001004a3c32119c025000208ca2efc001004a31022e3c0011cb1002600080088b73000442445b7800221322d1c00116c9168600080251695163e000802510dd159e012800110d50376000802501b901a6000802500d10136012804c89ff009443144fd804a212a265c025195512be0128e96894f00040128c9088432ab42108aa88857028c52844298c9a118220fc6630da20af21ffc3650992215a1fcc64d0fb5092e000824a87ef2c7c5678ae31c2e135c6bd415182a241521d4cab70bfe05ec1d4846914e20b9e12e825905ce034a1d4cab70bfe0054403817b08f629c412e84b50f390e1653c8a7d14f60e1453943778f361e74271866c83fb0054156881903f906de0db909e86db0b2c143403390422e2c019421b91d606520f9c21b03e508ee580851f15bd08563d18f4680fb0094000851f0f461aac7b587bd12c22f3444f8cdf083e13ea01bc58f0b263fba000c001140900d61d485e48067517c7f7400586f638e432d8725241e0dda001c5911e3e475c8f880cf241100060198037000627a401a8bb3042a27c400089e5098e01f2000c00513c200044cf89f8842b00044fc800513c2267c00189e9003a28343c98035176627942658900806b00044fc800513c219844ee906313ba00044fc800513c21984a0189f1000227e400289e10cc228343cd899f13ca000c4f4856f0f2600dc26384a517f625d44ee890f100e20cc4148a011412149c78089590e72413a002c00313d2134411d8a0d000627a401a856f000a27c201ac00313d208ec5068793042a0e2c0198037095a23e462989d1000a27c471f864f006a27d2002c0052076277211dc2150716000c4f48033006e005400e89ed13e20fe426684a711f2314c32a8e3e842b00044fc8a0101b6274203ec4a7005a0fe42b38a0c806324442dd40058716000c00089f9000a33f4304823b09d900164fa89d113ca0cdc00189e90992024c00089f9006200dc06d8a010c9e0e6446788cd17663d3c3be8606800700044fc80051d92278400189f5006200dc329807d098a138426e89f113ca0cdc1cc89d1119e036c6038a01147e27f464184711bf227b203ec79d000b01f411d89f1100e000c4fa800113f2282410a84c509ba138c4f289e10a4e001400a894713da28043d38d70800b28244f28527100e03dc63c8004842b001400189f5000227e432889dd103e28344cd89e11412000c4fa86ab047627c426c8e3f119e2fa48c6846913c9000e001847113d9000e70d89e1042a000a01ac001006a27e210ac00113f2274401ac0110caa2802001c00113f233f427089f1098a386c4f086090cb200c401b8003073238fc1948a0107de036c3a984b322a5000e00089f90cb22f944f28cfd09c227c428a84f30126182440384c5119e2f3c24189d1015a2774008940318b2001c5044001806a00dc00089e9000628141b6877d0f2228344ea801d13e20fdc10a89e109b2))) (q (q (ReplayFast.packedGroup 6 0x24c27489930126169c06c8071150e024c19a825904ba054c23480d2866b03640628071012613a43cf866928121e744038b1f03022ca40cc846b08d22c142c283ab186e023a038c093018a13a406c8789066a4c6453e879d0b4e01c412e825b02f6093c17c8aae80e3024c0c080c5077a036419a93190f1229f4245846d0b4e13a43cf866928121e744038043024e02243b980d300f2054c1c48259033205ec0bf8c8d0d92124c1d9843900e21a4c2018f5080e32c640388d0d2485109e05c826522b10cd64cb809285630d3c7cd424190362d8412084272421049e58b87891651039e0e985a681b30314049812723aa015455a8093018a0fc409391d501b2060415880e714a90bae4c783c681cf0afc04991d50ee61dd407388071026023c5388ab1155e1bc412c81991b562dcc4bb8f350fd10ac604980c507e2049c8ea82b1155909ce139825c85631dcc0628093024e0ac40738813011e06048ea880715621bc404487770eea1fac4ba89290c4e066424589bf15562aa42678e851fa229c2158c0c50126049c8ea8a5484ab3d6c17741278302031409380d9102601542e5809284272b042b28ac2824f0314109848b024d084e1f88092824f0314047801f00aa029c06c818101121ddc3b987751c66049c109936f262a25d449482551562189c55a8ab30332023c5388a3b04e709646828153066909560628a550427024c2748bd8824f031400f8e33011e0154053808901261dcc09388290b321a5c0b58a6714ca297c52b880d1b32337a0b5c82902d5049e062801f1c66023c02a81810eea4dbc29940d9818a036409388290426295206cc48b01b20ef406289bf012609541098055030209cc17582b10aaa1b0c2474555a6de024c06284e91c66023c0c087750a674acc98a42b190520ac2175c09309d2095402a879718fe4ac2158c2b10b3109ce146848b01b20ef406289bf01260954719808f04261de43b9877505d614cc63f91d518ce1a34349880706a21b9c3f491b30b4e25cc01788a104e629c2299c0c50a66199c24580d901260954109805503024ac2299c0c505d6122c06c83bd0126095410980550302123c61592b0893b1ddc3b9935d15d1123e9d586932962270c50f42eb812647743e5879884ab152c27388270a662f6c8ee92ce81b30314109801d14be03640c08ab1018a204c12a809317c2031212ac2550426296a12ac0c5003a204c06c80930c4631fc02a80a70426295c24f80890eee0d9426684211aad036640c80d8824f024c3e98de70fa9036604988ff17de155463140c594d22adc04980d925f209542348af30b4e05bc58e89bf1606060459389bd01121ddc3ba8beb024e2cd44db88d31866353c4038b3d0de20eac7428d57033a031c062862a84ab3c242d341278126152c49d40d9950a084c59d89bf03022c9c06c8e3111760bac12989390d2e024c23489b711a62bcc58880890eee02ec24686d11f4a2cd48c48b2f0dd23b746ab8acd06b6010c1d9843924c503660499077091e060404980d9069e11a4021846d1272093c04984e51ea2277c2018c01071237041818079240d0366566848f03022c9c04483bd01260bac36f861b0c322cbc33889490da21d7c3a8875d093a095423481270bc603642628af30ac62cf437d85d485d70bac049448f842626fc049848f11764d7c2ae854912a62ada2aed35f0aba102430d48bba0ee024a066c0cd2011210603d87171bed1b7e30d8eb30c31123e24780928bab1ddc73d454384f641420c0c1810a8629a20c0c54314aa150c0c0865926322f640c086590a86024c98c88291f02297c0838a5d0cba299c26284dd14a2296c811825904ba0afc16a80c3011e20345db459981261f4c46487d08a87060404985430b3219643cb84e709ba1a7c2ea83a523b605ae0b58c3303fe34aa364c6970d2643a22eac0930b32150c26e84b28b33150c0498599091a31822ccd2f90a86024c2d3848d23e9150e2a180930b3211a457945998a862a1424f809320460964049859902a6034c2d345998126408c12e4543830219642a1809308d2024c34f83a48a87024c5ec848b09671a7c538448b88d2024a0ecd339003a4c420c0c1810f3e07640c0809309d213742d3907d091a32321d2d2cd150d0936049848b0ba9076612693190302024c1d285430302093498c809303b212ca2a9c71d0d290e961d281808a87265c2cc43a597ca024a1a5cd6b15e10cee22389451999093604985a708d233ec66a818083b3122c3cf4181830229a20d9c84b09f506064ad81b303023e5c12741818126169c0c081a51509060602d80930b4e06cc4dd834b08d211b41de895b030236a419d86c9049a07642468ffa867726d42a991db0fb2371420582ad23b2116475f8840849b100c87d41b38696024c234846d0b4e256c0bd818b0c7218ec6d48d2b0676127405d824d008601740d9840307750cee1c5835b0126169c0c58d2b08d22bcc1de8773098a0e942728b1111a6129447a8bfb180e25d419d840b28e50cee04985a7031634ac0c1846915e605bc1098b1d137a022423e86970c0a0cec18a88bb0b4603142a186d30d922cd45978cb918062cf22a1c6e7012634ac234846b0eea3e5c61d805d0a86201c4a8871b23590d2e049846915e611ac581846d0b4e256c1098b1d01121dcc3ba83290926123c8e289c50306) (ReplayFast.packedGroup 6 0x2b0457e833714ba24ac0c1890712462e1c42d8969090218ae39d87c08b8b2c14047813f15f62c040038fb503621e7c560866115f9161e003928887eb29742d88181155500b623e85b1011e2b9c719802d15820fd452e813f15f62b9c0708fd5044e2bf21fac13f15f6131c23e85b1011e2c14645880b11e63ed41e4c3f515f900b6047813f15f600b457e83c9160a06c45808669176a2aaa1e4c13f08fa16c402a8aab059e2972016c6610b6211f43cd8807005a030c1e4813f07d620fc1fac0db14b90fae403808f1066306c01f803c805b023c5738793098e16c4719847d027e2bec3c689a5005a23d45fd8bcf17d2244c4ba8e431e620f245828c8b05e246342e387e30f810f265e38aaa865f1b9c3ff419f92522fec4768d6f0c8617a43c689a50f2a2e5424184a91c862ee419880ad015e02cc0638253033e060c6ba413f94f2161c555881f106618ac009813f065e20a458288070592001c67e86cd052e04f2197c587155620a4582881f011e20cc4038a5d07d60cbc3c88afd000e33f2197c587155620d457c881f011e1af42ba85730c562b5452e83eb1c362b0426988331602111c01788291916024c5828807134a195436488930ace16844b3896912d622ac4768d41122e171419786ff02be132a197cd4109a6111c358832f06660fd465d83c88d933c3c6878f548d7b18ac56a8587155620d457c8a5d07d6386c56084d31052322c049883316022c1440f8807196e244c48888ed17d21af431ec28d0f410fae2c38aab0c56207c419803f027f161c555881f106a38cc57388290c56322c56a8af910662c04582917b100e2b041f58cb70cb204fa315c587155620d457c88331052207c4cb8b050c56196423483ea8c57161c55588291066207c41a899715822be45808b05011e1e7c26e8ae714ba2a6457f86239c5240a22c3c587155518862d188d48b971ffc6b9868c8b0f161c31085cb14f2175682e801d05aa1c8a2e5c60915fa172c5608587003a2be457f8a790dba1e742cc85d48c43182457e85cb1582161c00e8af9116e2bfc53c86dd1a461e742eacb01160a203c86c869b15aa53bc26e8ae68b9b2bfc57c8b010e7a029c32a869b1999172e2c385a98cce500a2c3c5870dba2c022c3c60915fa1cd42e58ac10b521e7481d8be1098a2be45738e3306ca161c76888cc8b97188c00945a9960616a45818a5d0f361e742e5921f14f1172e029861f1c0e29e22d4c60915f9166600e805505aa348c3ce8b5f244e243425c822b201d157603d80770b51156e40c87d50fa652a440c8e988aab10b42188e6e8a6704b431e4493a4864f64577448f94461a4431890068917228c47a446f98ae3c7465643b391e2242a1c3c3651f4d0a9640d896e84e71a6c407833a841f456405c41f9862a0f943b0820e830301542e640d9854a2a0a062cacf0f122b12044c04d118501c602a8ab4808b02240498181018a03640388045074a07e41c3846f04e60cd64b18ab884e72b3c58984d92632049c3bb8585066a49d4283819904e50cd65678b1309b2024c00a8335076511be06c807103f22b3c1c38b1309b201141d280c50302049c044940909160054582848f0b0a0ecc82d819917f6260c48981d908dd123e06c81f9030203140388045070e122c04984dd1ace2ae2245cacf28122c4c26c8127012610dc0e74387808a01c40c080c50126139c201906e83f3036402283a5018a060409380710112024c3c48ac5070e122c584801d09ce11a47b9808f1f3a16140ec81f908d62bea245d4090f122b1409385b1101e122c00a8afb13a6123c2c282a385463f4a247c789012613746b38aae891750243c48ac5024e024c0478ef90b0a10de3368be4870f1e240938093070e023c2018b0909b207ac2c28963155d100e273930083d71ddc3ba880b0ade30e40f58506870f049c0498777002a007440d8b0917c213642c28a2f0a0e0cd62d3819905cd0a967c68a7084ab005400e8a7914f6362453b84dd049b359c5384045808a060403880c514a229cc53f8089012611ac2348a7914ee0d94268825515023e9c047824d003a2a0c6c48a7a849b198c1268c0484ab01c40228a7301262944062846914ee13440c08a7f06ca02241de8777016e1a3449c86e70652211a022c0c503020ef4049833508d2011405b869302fe1192120c2550e42252a022c093018a0cd4234846b00e203640c080890eee1dcc3ba80450482029c152818f23ea093c05d848d09261e7430d944f100e1a5c7a88403070e10dc6b38ce505f2023c79a819904b61fc48dd8fb71e8a034c6a38d1d12ee25e409989b1158e2c2c11b8d41122e3c443104437857220fc5d782df02fe122a1c3c0c50f3a201c04980bb00360604038838701b202241de801d1ee6023c2ad82b91dda06640bf848b286a10dc2b190ac891720f412d42a5814e024c52b8a5b14c60d9452a903b124909060628663012625c419a846900e20604044824129360a92120c0c50cc6024c7c68469180a206c126848a808b2ca45678b3115ea50f458284d11f4e023c00e848f0dce01147c6866310360902247c77716522b3c57a8b5521490a9652f87770549122e062809309ce297c2628071030202243bb8a5714b6298c71e90a513021b9c120c07504810a9652b8e3d05490ece3bb8b29159e2bd45aa8506866b169c0494071818a)) (q (ReplayFast.packedGroup 6 0x362457a921f150d06c632c9403157103e63679442805306d40d8802901f238cc1d681418cb21e7c00984ec820b0eb432c93c881f3108440f8015005206c43cd86090c82199c0824029805211040d8834b0d36029c0da809300fe108410f87b70db605040478015103e04f46f285571c7628bc69085eb12ce25a46b788ed126a19fc1de80f90f3a1e6c262864108fe28dc8c58603065202b421c818308164cea0d8c1b504261f7471981b10759084e04784210ac620cc1e441b5805210840da8f8d065906d60da8f34828300a40a041b5805211041a5869b014e03e4210821f002a019440f8d67280604f42748641020a196451787890aaa06d4499896709e906d66b781b51de5041609e802908820d2c34d80a700fe087c22a85f10426011433f8933126224a44a0849d0e8a0fd408242138d36087c29889290622290c109431195d2255c55f41418282495a014c4210ac622dc719846b0ac6108445b8e33075a00a40d8c0db01f100a607c834b0ac6108445b8e3301aa023c01492570d56167c15591e507a606c41d18079267a51440e241b18ac6108445b8e330f6e00a41a5808f24ae1aac2cf91e507a60354a5e9387174505063ee8e33028233fc017414184c605041a581b1248e1f7432880a708821aac10f87b70f262684574803d0aea387408d89411ca632ec4cf948c82830d2c0d892470fba194422085eb014e1aac3c4821f0f6e4c6c12291cb0aca38740e28feb0462250415f814121ee3dbc12c825b01ba069446e89a30d5a02b418882c7170652347438e0c86230c4410f834b21ee10843ee8e3309e6267c8ac948d028e3c1418283c5051a2dfa2cfc015011e495c1a581b1248e1e24210859f0c821984128824f291a3a1c05681832836173619b8bd51d95167e1d6801501b6093c8d3817b007e41f22b2c34b043e110405387471c3a25022aac789027a158c64f874712822fa449884f58d0613d45c6434b86962c3a298c69b0f4e24cc4b38a0709ea1ef2090c12102991476574814315e104de12882df183204dc12d4481a2b24ed222acb0b07ea2bb2220cb0d15de0fd62b78565011e005409e421f8842234c403879b11a6087c3db92df1c6619745b443c990021ff438b8cb2843f201c2b1880105aa07120fecac316f62c2a0cfc37908aa0ee209fc65f0e22087c908413d9556038409e8b05079204fc52e816b803a167c0b582f103f904f61e48b0101c2007457c813f15f61edc3c4873d0d5604f4555905d116e2b9c2b183f515aa322c2638a5d280601940db8683227e259c5608661033e2bf21fac13d01c22aac1e4813f14ba054645b881f2806359c03284e90cda40dc16c8555202d04f655583c9014e2bfc03f8b01027e2bec35580e1003a1cf409e8af902a232844b389691ade350428e8ef282a3038452e8065005e359c40f813f15f62bfc2f583c9014e01fc58086ab003a1cf43c4813d15f226946c08be1088e17340208ae71b6a462c4a1894105220a3c2958d6f1ac624c426589fb181a19fc46b885080cb207c00e8bdd271201940a88bf487930384555801d0792114c53c43c981c22aac13fc81b118104f609f8afb2242191c1e48b0081c304fc09e8af901c244842208b0081c32aac13f80e11602174c09e8af9027e2bec1fa8ad514ba3dcc14f88b5098a2bf456085e917350fd609e903b15f109fe2e9813d15f204fc57d873507ea09fc6248aab10a62bfc2f58a5d1ee640ec26284eb15aa2e6c56043f5811e1e4c1fa8ae684ff04f457c848104fe40ec55544818ba604f457c813f15f61aac34c8b0510a62bfa13fc481011e2974298802f048a0fd413f45318e6a00fc555427f84fe2b9a1fac13d15f23f0c555427f827e2bec56a8ac109ae174c240802f027a2be41fa808f134a34cc2988b0510a609fc0568c591555174e240802f027a2be41fa808f027e2bec4d28aab0ba62c1452e928d20763f0c7b9864115aa22d457384c515821e4c35e8b0118921aac6998531048b1be412246bd827e2bec09e8af91556297481d8ad50ba622d456083371ee613147e18ae7251a19045828789053e2bf42f48eb50c0e233a2e9caab055a2972296c29f080624aa240c48114b91436964845708ba174c7f744d598360b244579220890304fc09e8af915560a5c305903b1d75110609f8afb0ca644d456043f5811e01fc8bd887b1c6904f60168ad5027a01fc8bd91d5155504f652e813d1555053e295852d0d7104f6047813f15f6053c0708b050f122c0440580db15fa1e4432385e9027a00bc0168ad50b6226947f0883312c61e745608ae71c6613141b28d611da211044b08a4b198a1cdc11988f7135504f60a78b011556297406d829714f20b2409e428990161e24a41414f95562974047813f15f60fd458281b115fa00b456a899f1582120426a80e7052e169c7ec82891c52053a26acac1088e023c09f8afb07ea2c143558789101a44840168ad50b622694017846915ce38cc3c98ddf0d921bdc26a850d0c5218bc48787cf0acd17164068941127e2fa45e6862f1bde159a26ac80d0dfe36cca40448195fe2a642348ae687eb00b456a808f027e2bec555882923aa2bfc34c879d09ba36044228ae6805b00b453c42f180aa20a4156857722da04a43c7402d8b6211f401683f5160a1354047880b05e2322c09f8afb0f1a2aac2e28d9502fa) (ReplayFast.packedGroup 6 0x225a0dfc9a9136226642b48791118d01963cd879d243e182482e80650e6a11f40358667037e0a1692f8968837f11f4049873519ee1a0a082c50b234d0386042882701c2028c2158a5519fe0a7426a40e1810a04140df828501c2257453040e1803a041c0708f53011e209c02a8f73251a3f0c262864106de2b145758b1914fa0e1c0b0834b162d0dbe7b9882700aa15dc2eb816717de24da142cf5300aa17ec142903b1ee64a3404984c50c820dbc0b08c5914ea29cc8098183015a17321b7cfc3251a3dcc2fd882700aa0584336834b8aee33ec2eb9229126d0c462fd8abf1d822e6c5694285904e3e040178a5914ae007408380e100aa3d4c053808f1f8617ec62f87af14b61e4c26b80930bf626245328e4920361cc44b28e0d123609240598284837f209c0df801f07e629520dfcaa5005e0074413805501c229542c58ab3037e2abc83c895f154e135c00e808f0f3a1e6c2708ea7070e2aa2142c92f10f219fc3408247039f0f0c1df81ce837f209c2c58ab300aa029c00e80e1132a2ad4552808f0f5e17ec32786990bd60fc4553850309ae383448d80af016624bc2ca8b8f07860efc0df81cf83762272082d11d010b02140828669039d09fe06a82c7007906c63c988f517f62f3c4ba847f09060cc443241058362021408282c714d503f607e8284846f1b9c31b423592e6228c4ba88ed0a42120c08584fa810b29ac5678105036208dc0428b1f04fe036c11a90a7150e09fc0428105044d09fe0d8823701c22cfc567810515c6135c5948a870126021458f86451c2e17a430388f51a862bd4495818307ee429c645423794d62a1c082806b010a11c41134235966e4b7c5718b13191608dc61e8d96820b2a1c082823508062c4a11ac1b1167e041413f8235098a136486e8ace84ff11ac8bc42358b6208d459481b1264604140428b1f04fe4f5c6b28bb51fc21374320943d24ea0c4447c8b730e8206642328a6b04ba0cd668286ac862306c457a82352646129213fc10504fe0cd457a427f810a2c7c11a8b2903624c8c59f849f0ade09fc2748acf287a191447b8975182e0afc12d80c3095a23e45b98b470e8109fe0828d65157108d6082865d039f2ed455c419d882a159ca334105836204144038f8125bd041623481050d3e2a1a082cb37010a2c7c0d88b3f13822ca445c85e90c8611ac070917b157211a457a8f5f075625d40ce819b12524a949d1903b05fa2c4c2678e84810b2ae413f823503620c4459481cf010a40ec5714085862206c49468663117208d45678b290c9a09fca1e810522f62cfc0428af50f26525447c8bfb16e625d43f9862d057e066412c8a8686230c4454342759226243c5fd8bcd1bd609d477043118cb21e6c41a82350cb21e7c13f898b09d904162358104839f3e3457a8acf162613340e78b36820b01ac32c928d046a041413fc27f1f1a2ae213fc235159e2cdc23490a704fe2c4c0d880f715c62cfc9918b2900d6322c6818e8c84ff2cdc11a8acf0caa11a457190a71626134c7f181b125be010413f8d4118a648c41ce835b065239b41f786e723a109fe59b8469214e06c496f8235159e2454238823796262b8c6458d03196d08d60d8823509c6064c55c4235836208d455c8f8d133e004a11ac1b1167e2bd43c9866715721e6c7c690630326201c4cb88b9162649d4262809300d62b8c07b87e9046a25d44bc8eff122e16b20c9cfe5032508d64cb8c8a8463088c6f041b1986e1e6c54381b10cc219a43338ab9103e0ddc109c213043f175445b421385aa207c00e922682570054109824f04a606dc09582df175e096c0d5814d1b85084e0fa94ed04b21fdc34a868f07fa1b920dbc015049e094c09592af29860ae47a8872103ee34ec34941b1803a2c4c00a8acf036206dc5aa8af5099a084c32086630cba2c7c594900b03322a1c4c18ab8842733a40d841b7957209fc0d8cacf003a2c4c00a81b109b22c7c0db8ab9103e084c82e90e917c2322c25b8ae284272ae440f81b1163e06dc2f48b37159e193c00e801516aa2bd48528311065d06de00a8b29042627340db871b17ea2ae2109c21f1652084c56781b11572207c1188b310e360d2a118c041003a2c4c00a813d0a2e146c59b8b1f0c9e3f8c4e086750d32029c1188b8f126624c46b1836f12821c9439384690e923fbc57a8237046a0f12118cb1f0d32010400e8b13002a04f428b851b0c9e27041188d19126624c46b1836f12821c9439384690e923fbc57a823704160f160998c0d0d7108c61e28699103e00745898015027a145c28d864f138201141e183c109ee1104603894104621d22220c6990bd627043018a6b030605c43a6806508d200bc57a81bd04920bf464e8868878b1a6440f801d1626005409e851b0c9e27046a089350e922e3c68c823194d608c411b820b097604cc54382d52405087e5948213166e2b3c0d88b1f0c9e0074589821f014e43a41e28d41199a4c44a01836f150e18c44c143c59652084c00e8b13159e13640d88fe3002a245455c881f078a1c9439394bb08d22d542de815b07930c347b88308878b0dbc594434b8ffe0c4616a8a86843f007438d8ab9103e2fd423a8a8684272cdc56781b1163e193c00e8b1309b23f8c00a809319162b8c43e8e171f9506d634b83ee83632ae459b8acf003a2c4c00a813d14d6500c0d88d671652))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24444768be908fe234419481b482b33a1c67d84ed19fa028412d82bf182e0dfa06fc08f17fa1fb467d84ed057e33f4050825a81070204003802900ca023c40587b708fa03dc293878b00d641ec09e82c71d0e05640418acb164a2bc413880df07fd056623e806b00520194047880b0f6e03dc293878b12ea25cc4568be90c55020e83d92d10fd20afc378825b158e2bb40619307196d001e032808f101611f4041815900d61edc16380070f3e312c33641598102020c032808f10161edc23e80f70a4e1e2c0c68b4506a611c409e800702b21e74030929f107e16ec7f682bf05f21fb43bd825117fa1ce4056923686a70194047856908e200b207fc0ff011d020e041818d0d9905663db839d02b1020e3db847d0106004c895408388fa01ac09e8065011e202c0418acb00ca023c23e806b027a15a43db80f70a4e299c0d4ca630f223a3207fc13d14ce15a4052ccb714ad0206032808f10161edc23e80f70a4e1e2c0528081035200b404580ff14e60d4c5fe80a719ee4a8a1a9c47d00ca06a40168e9500d503fe23e8065035200b406a802f00d6023c405878b01fe036c08940ff88fa02940408065035200b4045806b0cb2023c40585270f161edc07f83ef054214fc4b48d4114e62a0c65d8a8081ff11f403281a9005a1e2c06a802f011e202c0898065011e0e4c2b980290ac611f40528081035200b4045806b0cb21edc1a9878b01aa00bc7fa881d1f6231cc1c0851101fe3fbc1048a83131a29cc5408cf70b8a32ea1c9c47d014a020403281a9005a022c035865923c2023c3db80f70725022e03580d501150e4e4058527219a283a0d4c081014a0194047880b0f6e11f407b852703520e4c32c91e121990e4e0328527011e1e2c0d4897317d223443db847d01ee15a445184f907ce202c3e081ef09f604344bc891712ea24a404085fb075e0fc40138315009a230c19e84d3196e0e3c6a28b2508320e4c39543f1835225d44768065014a11f4293878b07e10ebe0d4897511da25cc04080a500ca149c3c5847d07e2198c293808f0f162fa462788d08353019404785690102029440587b708fa03dc293878b075e06a41fb847f06520ff4a828f8d22ed0ff67c9808e87ef11f48f041a980ca029404083af08fa149c3c581a90d2e0fbc19483f1a3c211fa0d4c08f1016149c3c58dc712d6245c047856903510ebe047856910161edc23e80f70a4e1e2c4748bcf11da227c488896711a21f040438b6d035329cc65b83aa810f07bc27d810d0d2e13e41f383bd0fda1fa410b813b0dce19e420d868d265102060528065011e202c3db847d01ee149c3c58081027a15a404392cb131a29cc53e8a7f075e134c2f484b70c8a23a44768da11ac21ad435b8bcd113e13f43f6821709f604ec2d0408780ca023c040813d14e202943db847d01ee149c3c580870352259c47683af94e6365c53e41a99066197440588d111f61a5c3848f850ece30c478381a902fe1a42043c087011e15a4405878b0a4e259c4b588ed122e330425840618a4e1e2c4ba897312f223b45f48917096232dc0304081814a0194047880b0f6e11f407b852700d629f452880db01022a0a1d5ce951505043e56289ad196e0eba052ca71014a23f408742cd979a227c7ee410f88fa1edc00993ae814b06341d58a710cc20194047880b0f6e11f407b85270f1600a46d38e95014a0b1c01e80d5059a0de41ba810f0fd2448c3738639253207440d4410f88fa0194047880b07563a543db82c7007a0354087813c859b048c31b863b02fe1b9c38e8f751b3a0b321e2c17f25310eae538847d06b33e3400942dd858e2952052c0651016149c3c5847d014909ee5a982972585043e4b98be9010f021c541406594be019413d847d0f6e0b1c03282dd0cce043a16ec27b00ca11f43db82dd0cc2242452f8a7b155a308c2b8898285bb09ec3db82dd021e242216eca5f04f62c3c58486ab08fa0b746f280650f3e138c53d84c50b661e2c67d8c6d0f7a259c4768c0b19dd0b76032818d04f61edc00a92df011e11f413f806484f72ab447e8064811709ec2a1934107dd0196032813d14be34f453d406581162c3c556847d0a3e019458a8d6709da41741d58d0917a63ac2045caad14be11f45a28ac30b6626a43c587351f1a20cc6b280db16120d6417984ed00d62c2c6f285e900823ac46bd84b711d223bc0c181870d6a2214629860b072e104416e901f005e2384965886080db2fd440f808b186a306c21a904880cb2ab4404851f08fa01944b388ed00da3ac467e84ed07570d8c53d40659012147c3c585b30f7a1aac58487dd09e61cd423e806519fa001c276406587562c542d4806514bd0eae23e87350fba004c036cac308fa01ac09e8b4500d90e7632c8c6d28061a2467e406588fa00546f2881f1ace0194276406d8f4e147c6b88b09161613cc39a87dd04d22ba40368a5f1c42001c3cf406d961609a457487910e6a3aa43d3851f135211f4049896712ea45447fb8d2100da28ac3f586b3051a2c3415f836f005e0dde6de91f086df0a44119434b92ea25dc47689291a8206fe7a18f331121020e3d3851f037e1cd477d847d168a13cc3db856906962b1c2238cb70082244c4888d6301060e6a1a5c5690a3e1e9c23e80930de21e443f4897512e625dc476892917d2228c6a0847f09063d0c0368f33015e) (ReplayFast.packedGroup 6 0x2a4442f41378102294206bca710103020400380d7042605dc0da8137103e200a109d02b121906d623e80070102035c09f8a5482ef1c948ad894b1b4647c209fc13f02b3252c3928136827f096c12c83631fcd04de41291f081af02040038015027a1e9c03285270f1611f408980d702b23fdc3de828d0d2e04fc0bb91f3049e04dc50f8c1f0e361a3a0bbc007010211f40898a5482b3044c3db894703b1035e23e80070102044c3db80d703b204fe06d8a5481af11f4003808101ae044e6b384ed0cc2500a06bc0650a4e11f4933802912d6245c2dd84390102001c06b8ab510361974671813f09d9035e032852712d6245c23e926700522aa42dd84390b7e1e2c4b388ed090611fc1948bfb0102111c06b86eb154903fe3a686028103001c03285270f1611f4040802901fe131408984ed021e056440381b502ee03fc0ac80071036201c040847d09da043c00a813d0f4e0194293878b298105de0ac88070102001c00a813d08fa05dc02982131fee0a34128900904ca1202109c0ff02b2001c403808108fa13b40878113098a00a403285270f1606d64b3896b122e16fc77f8aa882ef03fc003808108fa13b40878a5482b3001c0ac82e5010211f407f84ed021e1e6c3338a55125653b417381fa82b3001c040847d01fe13b4087879b0cce05dc52a413b97d204ea0a0c527101e2e0465b413b9036005409e87a70f8a1a5c4428c430e16172a089c00701fe020423e84ed0226043e40f94030cd2084a07fc081000e359c07f810f02271bd455440ff800e02046b380ff00ca044c52a80df851a005409e80df049d044e0038d670a6a00a403285270f1604ec488811282770a3429a8015027a1e9c5f488a30f7a13e427d8697077a038c60c8a55183e1e7c12786111239043e0878007002a04f40328527010200a407f8d670a6a3fdc4b5891702272ad465b89931549043e04080ff000e359c3db8ab5021e534c6c2879d038e04aa087c007002a04f43d380810052019429380ff1ace14d47fb8961113e13ec3c58879013a13e44b38d6f14aa1e7c320810f098e2bb44d08aeb0a3a1aac24a94610312061c18a884b0495043e29385351fee259c476878b090602b406f825281ff043c0034081800e020407f810f90361e7207fc0070102359c1b18015027a019423e8a551256037e0c180a5956a2abc0a18ab081030d8c0038015027a1e9c03284e30102201c40d881f0107149c55a8aaf18f22a92040c007010252fc5c5897a81030d8c00389b3110a361427184c5002a04f43d380650a4e1e2c23e87b7014e020417685350962120c47d9325015a259c4b482530f3635bc6a081830c8233343018ac48103138c039c66d2805018e34d8956805b0a94003c07300ca149c0478081000e00b40318a5480e70194293808f0102001c01680630f22036c55840638f221df423e8d65176a3e3426286410cd2197458b8ac7066e35ec6bf8a62805b001c0408065011e202c3db847d01ee149c3c5802d176a1974035813d0ad2018c089807280c70194047847d000e02040168bb50cba01ac09e85690cd2359426288331f1a202c3db80f70a4e1e2c94f85bf02b60ec403194ed04b20afc3f6897512e608d44768be91146345423f88d10f8213e486b83e50bfa07bc087406380ca023c23e800701022ed432e806b027a15a4334883310161edc1278253072e0a340568ff7115a259a016c00700ca023c405878b08fa020c016806b01aa036c0314083932a001c39a8065011e202c3db847d01ee149c3c58569014a020c5e6889f0fda1fa410b8def09f213ec20d80f104de168443c867d06361f6c2fa85b881070194047880b0f6e11f407b85270f16020a052c065011e15a440587b708fa03dc293878b00c2020e47489610f820a3452a8251015a120c26284d324d62a92030cbcd113e1fb403087e880e711f401780d5027a1e2c41984d5051a3fdc0f48961179a227c3f68061842e13e427d813b083621d2003c065011e202c3db847d01ee149c3c5800700520184035813d014a020c4b9807317d2228c3e084fb051a3f6a041c065000e00a4041806108fa023c83d880b0f6e03dc77387e8814b018404187b722560194293808f0f6e11f407b880b000e00a40418061057e4b44533801312f2245c0524073800e0184047907b01060194405878b00c7044c0174061800e11f40a08061057e11f40328527011e202c040800701061edc07b878b007a0b2455a806312c22f3460b8aa880c301cc04087b7000e11f40328527011e202c0418659007a018461a8631034a306c06a813d0cc21e2c05483271f7a371c4b5891701fd0186032808f1016198432c8007005211f43db8527010600f406a813d00c23a1c07b878b156a06d4031837f0fd225ac48b86a280e711f40328527011e202c00380290f6e1e2c06f883f0f3201cc2768013156a018c4b3896b122e16fc55487931dfd037e04087b708fa0194047880b000e020c12c81a5034e1e7c262879b01ee037c009827f07d604f4061827100760dd40ac863684e316bc0acc6e71d0a296a06fc47d000e4f22041c00700ca023c40587b708fa03dc293878b058e3a1c041897512e623b45f4863d0f81020e003847d0f6e0b1c041808100520194047880b01ee149c0ac80de836b023c40587b708fa03dc293878b0f260dfc55f8cb71226)) (q (ReplayFast.packedGroup 6 0x1c00e808f0102008c4048a670056298c52b8a5514c2447c7e18a5a8057008c4038858804704b40408007003a023c3c5847d02d220d47e1928d275a190401c860900d649f409e851f010e259c4b4896111da2fec4948d41179a008c0608579146600ac80e938c81832bc45768abf0de206fa043c47d01ae05a4003883500721824035813d003a023c3db8fc3025a020493e928d0c8203dc7fb9151051a07bc12781910d0a059c02e83e1010e2bc45768abf13421bc41a58a2b0fd60afc1b7827b005d021e146847d01ae001c0b48fc3106a00e4304806b027a007493e8081275a023c2bc808711da172451b4039800e035c0b48fc3025a1edc23e801d01ee023c3c580c1135a2c6c727819500d60354082802f00722c6453e8cfb1fda11dc04882bf0fd625cc8e58be90bf217dc2d1886a832b035c0038fc315d604b458d8081158a26b43db847d003a03dc047878b027a32643d98269162e0654481896712ea13ec27c8ff70056099c4374195827a4eb44768e4b13e629f2060c00701ae05a4946864101023f0c9d6812d003a023c3c580c1027a147c0ca80a70cea06b44b388ed004611fc19b8acb157e1e4c03241ad8a3e4eb43c58ff722a20a343558acb17fa2bc419b8b9b0af211fc2f481b111d233443ed41958a3e1e2c0ca91510d562b2c578833719523b820cac96712c223b45e6847f1dc20a62060c169025a035c003801d011e11f408280390181041641a806b01aa0414127868502ce4d6c128410585524794155936907a604141d18077257e090a060c47d01ae001c035928d0182190409680810f6e221436d81951ade09f40c1824f23ca06b41d083cb08a2518a0d6ca83150228fc539419588fa035c003806b251a19040408fc3275a04b43db801d01ee023c3c5896712ea275c1468195150229cc2f58b9a832b3fb415f87eb0f260c420b4c169032a11c409e4195832a2abc28f812d01021edc23e8007003a03dc5528ab5026e35c20b4caa9025a2ad406b8a71032a11f40d682bf04b6030c0b4813d044e01aa0b4c007003a023c3c980810f1615e40b484c9133201f45624169800e00740478a3302d223d20d6c195155e001c00e808f0d5606b409e819508fa01ac538822701ad06b624b802a832b29c406b87b708fa04b4003801d032a19648cd81af027a2aa4003801d011e1e4c0d641af80a6469a0d6ccfd098a19643db847d000e007407b808f0a3e05a42bc90cd11ea1fb480e8a32832b04b455a847d00d604f406b808100a6001c00e808f23e206b20b4c0d7179e2fa4250413789ae2a92096c007106225bc23e80d7000e0a7c035813d0a3e20c404087b7003a03dc047816904521e6c6b28fc3098a49f411681370d2e22140d7890312ce25d47fb828d045e09440968195049d08be02d823f0a1209c415f8d4d259104b66c7828d106200740478fe9292200bc0b3812d045e0c3c2b187651f7508b614f822c845305a400380d7053e11f411484e114e208b629694ed04ba11940504229a602001a0b4c00710620a7c23e806b027a147c3db801d01ee023c3c5807704521b9c387822b045a23ec12c896125962f343f48ee10ac629dc2708e191f861d5c0b4422980ee01ec23e80d7000e0a7c035813d1062020400e808f045235947e1823d098a09c43b68697026e14b4a2880d3245109c62ed845d22c508a60038831212601dc03d80d708fa29c487a80d3014106be09e851f01021e2c476847f1b3e29f209bc51f0f16454491b89671ade23b423f8a7d06620ce419b80af01661d2c5634113825a179a06bc113027a147c09b8a51000e20c439a80d70102007404785b10f1626245308a57066e194c26b804108fe23bc4768c5312ce3a8c8a88ff707da1adc146841111c613f4148802f09aa2952089c137000e20c423e811283470cdc767413781ae001c00e808f08fa1edc09b80d5005e068c01e41378102295c26b813d01ae1edc23e8007003a03dc28f8a611ae2299a089c85900d5021e28f87b708fa001c00e80f7011e1e2c481896712ea021c50d40d781ae04f40408007003a023c08986590cc604dc52b8a5b14ce303c53141ad954a2aa46078ab0826f44240034113800e4a3452a40d7800e11f40358a55010719649464081800e13ac4c98007003a11f43db9135058e020441a801d208244aa040c007003a1edc23e913505b901962bc807c805b06b40d78229045638b2003c081005a2a0c06b800704fe41741388065101e00b409b81130102005409e87a708fa1edc041905d016e0a148f8801b031e3cdc02c92af19e10a168f881d31f8e1a3c11581ae84ff0204540802d04e20194407811301020a145a0427181ae020400384e30499008e0138023090d08d66c78fe88423103c20d918a836b33dc19d40d781ae001c6b384c52806019400a813d0102044c0168a8324c211f4276866714ee1e2c1088a7c82ef11f493385bb155210e466984a4805b001c01686690369032e40d905701963732016c00708fa00b40bb84ed180905de0408113000e00540bb802d000e04dc40d801508fa310c38587ff02ae373421682350d7e1a540fa847b216e2eb211acc43085a1c2c346402d800e020423180070226020400a802d02ef36144428384822705dc003847d0226035a0dad40301ad05de00380d7103e05dc39287271fde0b6493c4177903e) (ReplayFast.packedGroup 6 0x38b42d340d982962a2407b8a8700260364538880b207629ea06cc0d90022004c0a5899714e6054453b84d1151229fc813819482a311a4009414b80260044021814b14e6199c27484690561052e152812d802229fc0098255150503de009801114fe010c3db805501c22a0c53d812d14e603dc00a8a791b1211a453b412d8f6e038402a839481ef03dc3db80e114f601545418a73088e1364020801114fe2a2437892cb0c961e0403f841d00a20d9453b40f78f6e038453d8a7309b201545418a89101a004c0088a7f08d229dc0e28d348027004453a8007150e0154096814b002603dc539414b802229d40038a8714e220a402a90c114a104b6538801114ea001c543805501c201ac1678a50820b269c543401194e2004408286611b2a130a082c011020a20a4543800708d229d2082c011020a015432e8a871d3a04b2082c1af002205440828a7b150629cc528846914ea001c6048a871502041c178410597ce138441a873f0cba2f8a008c01101c2001c53a84e70fe90046538814b0756004453b8a7b099e07140b58a75000e2a1c71b8a7b038a29dc26780110756052c0b5881f14e618240828a7c82d71cd440f815105b20cbc81b801514f20b14539865502d62a1c28c81b482d70054528875502d5052e1d5814b150e06b40ba865919a906b639a8a7114a22f6401f84ec82eb052c5438a89075605a471b8a7082d31cd453d8a7714e629c44148e4d1502404c422414b95120eac0088a7b0f6e001c53a814b14fa0e943558169133e29ca0b4c007035a29d20a5c00714ea0eac5388a8914f629dc32c899714e62a64540862314a100460a58a8300aa1974543800702ea29d4008839e829729c44038a7b02a21cd40df880d150e2a2416c8801029615dc52841519d2a2a0c0a8880714e206fc54380e102d2041c53d880d1512261c3928c13086239b40b58a50837f20244078a89003a29ea0b4c15114e23a545418a8701c2423c53d880d1511054674a8a8314e2054453a8007150e0384414810714f629e40b48ec9211e29cc5448db1213206be3048a7c82d3054453a800701c22a1c5388e371f1d05464cf8a7314a229c474a8a83207629ec2348a7702a22a1c5e388291c9a041c32c8a81202605ac4228a8882a33a545418a7108d229dc81d81c514f6111c26c86550082263410a81510cb2526ca0181231512369c1ad839b119a314c6b18bcd219224544a182170dfe18a20a8c7b71d2a2a0c538846914ee40ec53d8a7d074a1aac0b48151151206b646c819588d604f20b4ca8314fa1aac3db83a50caa2a040538a9912ae05a20baca7b100e29c44058355151100460088a5082d3253409e412d800e29d2082ca75000e2a1c02a8a8301c229ec2238a771d2204f400f83f314a103de5448a75000e2a1c02a8a8301c229ec53f806b259629e48cb8db10f5a3a3206bc7a31226259c4ba8da10b761ef43e085c707da1f8a045c60f18b502061bd865f0a75012e3bb80450cfd00e622e845724321422015c6d519cd008e00e808f098a13846a18ad2800f035c003803914a9001e0038105098a03dc01580d7110a007404780231012201c040878b025a04f428f808b02d24a34320804b14e6253c53e404b81ae00ac003801d011e008c4048b2d01b6012a0b4c78b14ae29845328653129d022e09e851f01ee00ac06b8885000e007404780231012020423e928d0116299c32e93608117001c07b80d708fa089c045822d00f60b4476980a128a104b623e806b025a4a3442c864115962c6c5338b2d066e17ac67d8c0b194904b623e806b053e2a0a082cf73000d03de7e1800681af001c01188072126001c00e808f0046201c06b896f2581035e06b8f8d0117001c00e80230102537c9d6808a81af020c003408b800e00740478023101200ac596808108fa01ac69f8efb252e3e9c09e402b800e00740478023101202043db847d01ee1e2c33a802b0bf6022c09e851f01ae1b2c08293ad025a3e3456589b91a7e3beca6f8041252e15e46a18ed110ae217447a88f9119a02bc199832b11462dcc27c817512aa0f1c09bc5b711b504b60408007004604149d6802b0bf60074047880901ae1b2c23e808b027a147c3c592c1154a2aa455895050af20d94194885c820b00ac0118007003a023c2708fc310fe4b0206bc02b0046201c304402b8cea001c00e808f0046202404087b708fa03dc2d8878b005600e47b98fc3251a1314320804b053e2b2c5fe8b1b020a537c19b813d047615e423f885d11d223bc1ae8361113e314c27c8ea307c611341e3404b800e00e47e18f730102007404785b10f1611f4035927d027a147c0258ac5162e31dc64c83ff14fa02b44d1808799c21192025c47d00d604f428f80070072007494680810cda19047b984c50f6e03dc04785b1010e26645638c7501ae246c49180c110b6012a06bc5e90a3e1e2c3db8a4b28c203044748e4b08fe02b405780b3110205bc4d140c18af217a45d28bb3113e3b4494e92a519ba13e41b382ea810f11f4035813d0a3e001c7e18f73098a02043c5833708fe23a44778bb3170e021c09e801d011e2bb46948a33271a030c4e5852c810f0cdc0038fc300460074047878b223e241c0c1852d14ed00e60038023003a023c04087b708fa4b045528aaf026e0a7c19b865300d62ac423985e91af6060c2968a708057))) (q (q (ReplayFast.packedGroup 6 0x2f0423c41b185c205de24f82e504d201540bb86590f3e076c276417780aa2ad41728aa705ce2abc02187e1027a198424f82e504d2499c04988a90536145433083f5093e09a43c981b102ee095425242e7893e0b9413492670fc204f4049829b07ea2a9c28a8117122623b478a42e5893e0b7634f801085b7268c213900885b309741738334855f320c15742b3858a2ad416c82d705650b665528ab1058a09a404782d917ca2f843369079107d0b663c88013005e43ac553806b027a15a428a8e8c85af204c5f0879d059f12d411d42c580aa0ace042800708d22a9a158c5731ac10a7e82c874e85372ab4134c0e1000e09a44038f81154d09a60708007154e139c9808ab508d604f414d8aa5053e139c00e808f056617ec1348ea70f3d0a7e14d84e70f3e19b423484b2853703843db801d011e265c4cf9398819700740098c430e1611a406542738dd209ca009c01300210a66554842115662ac455a8edd15490a162748667056109fe326850684f702ec20f4257a1d2322c0038adf10e22e0c8c541fd810a07ce0038aa683bf15a40da8e70822f16ec2238aa481cf2a9c28a8aac81ab08c491c828680c34644254401380c211ac03085a700260b7c12d801301470b7c5d7817f0242372a009c01301460212036c08500aa266c3d2864b162d004e0098c1b186a0b2403085a702fe372c14592490536005a009c0d50f6e023c0099399002601b406a806101ce11a408b41b597d2228c0da4117910a1edc0479353027a1eb4210811712ea25cc4948be9114606d44fb8b6703f906d628c8dc7028f011427c4117884249f444287b7011e4d4c09e87ad0fd21fb44fb85ab057e1464468825b12ce030c5fd8b67022e136443940e78f6e018407384850026039c8d580610f6e01b4047935301aa04f43d68697028e25845e6846900c21edc047935324fa108489185a681cf018407386bf216a1582073c0610b4e039c9629435036a096a009c0d50f6e01840ef80b7090a169c009818f1cf1077e3db806d011e4d4c06a813d00c2077c4cb8efb155a07cc5928b2307222b1a0f9c7b7011e4d4c13887b7011e4d4c09e8aad0ad21e449598dfe83bf0184331898514a9035603080d5204630d20a3cdc714bd035652a806d0f6e018406d8343107e2f8434f406d80c240ec03680d5155e01842738cfc81ab018481d87b701aa295403084e710fe40ec4cb8efb03b204f404780130b4e47d42348eed028e06642bc90ac828f2bc403085a708d211945768aef02fe28ec92480d28027018405b80e70b4e004c39440d580c240ec557806d80c240ec047806d1062077c234869f00c101b67c08061814602140038aa7183630d416480d504ae09ec23d806d1ca6023c189813d0f4e024c131808d24423fcc145828d035605f40548adf03e645644048147061a20d4645806104fb25843e0427b80da028c042800701aa2a9c13e83430d9909c62c3808480db028c042800700d9095e0518085000e095c036c06d154d095e051808504e209ec047800701aa04f41318aa71f860d0c6458f7b04ae09f60428007031a386c6ca87ba84af001c56b8add01262af412b8adf0d36236212bc007154e095c0be92da84f7001c97d92d284e3023c0518085000e2b7406a813d04c62b4c13d827110122a9c56f8bb51ee6509c320865d098a2af41c38ada84e3098c06a80a3010a001c0478313027a09c452c8343082509c60038e5304e2023a13dc085000e394c0478313027a322c96982718ed6095e00387a70126018455389611f1a23ea051c0a30c6629520bbc177155109561ad823682ef145423e926701261e4c770897512f223b45fd891708fe0ca40bb424d80aa299a11dc25d19c24022117c4fd21c908b6844890c845320648448c13139d085640c86d9103248ba101c4451e7100ce4108033121a1c6484240339042422c01941ef831e3ffa0e5c25b060a033c8ba41c58f8e24320dfd1f103a64b12045c2d51032403c0aa808a827b04f458141b585b60486090828a835f20dc6fe83b281eb117c332876681d320dc07488f10a9e117436985e305fe1db2074c83701d203d461287631bad03d622e883722860ecc3b2941c81d320dc01587d71dfa3092024c1d1039603d47f783cd01d201220d6c2cb236d0656169850882eb1ad427e416b9046443c6aa82d70e4a3fba0b4c82f1ea62e9c49d820318f5054690c830522ea051ca28414b9eaa04b62b3886a820b22c4421400f801e2ddc4a540f785fe095a06cc0d9132e2a1206cc65b20460452009c6930d1e3d6c2178f74802326340088a7f0026036453e85e90c8e03dc5448015003a29e453d8105150e0e9410a85190296131426e84e914ee49840e28a7306ca416c8058041025a2e1447a88f903360e7c60388a318a619d466284f909f6330c60683c7013a04da0a5c0f7049a2a22082c0f71512004c409859d00aa2a0c07b8a891026007453d801514f20364009801114fe29cc3368d891d3a29da07bc0d9002603dc54380e100aa2a0c08284dd09d205a2082c10501ef0364009801114fe1edc7b6840301b2004c0088a7f0f6e3db407b8a7309d2437207bca7b01b2004c0088a7f0f6e3db41cf8a7d042a2db44c680f714ee258c53840f789b2202c3c486470bd20d941fa84611da23584373891b1496331447b89751b42305c11982bf005e) (ReplayFast.packedGroup 6 0x13b493c8598807f00fc008801f2806359c33084e3021d00fe006803f06b2007a01fc00d007e0314072927d003e004c01780a5178e141404280cb2635029606280e524fa00fc0478093002600bc33480a50f6e038405e403f803e23f401f40e5803e38dc07280db058d039600f8e3701bf0214069c00714b1032e00392d2818b138c00f8bd9031a3f94052c085000e1eea006c00d014a11a44cf80c509d2007c7f08bd9003e064c30640c589d203066b3801e814b00342348abe801b007c00680a520762b0a052c99f003e3f84274801f1326359c3ce8bd9106a2422006c011001a127c2d880a5027a007c2748bd91326004c017899f1ace49f43ce88072636023c7f0807f05b6133c00d846502f605fc12782f904b6030c0698e8500f23d6c94c80a6814b007c2748bd91326004c017899f1ace49f43ce880726361e7c07282db0aba53e4232817b05f2093a006c01f002216c4006818114ad0036172849f0d162b1c042801f002216c403f8013005e133c0528ac5018a0bcc0068453065a023c33a880b26360b6c5b4846502f604f4954824f0a320f8414680c104f9029624f801f002216c47c680a5103e0b5410f9226814b021400f8f8d1596203c77d849f0d162b1c4cc808f0de225644ba897312ee24a44518d4127463d0c1018f33014a02fe235813c814b0fd403f8013005e14640d9400d810a2b2c407849f0d162b1c4cc83f5003e01fc009802f158a4a4406286ab218a17a42488015027a207c16a8519036a40e47c1832f21fe317447a896904220c64123800d277e0bf203fc013005e1ed43d784bd027901c61b28b8480db133c036401f803e2952036c4d9157d014600a813c803f0044038806d014a0b1400f80850536014400a813d0a3207cc13482a505b60b640bd93cd049e0a3409d88f5027e2ac2028c07100da0294028897f05e50146038805100da007c04280a5058a023c13485ff14e249f4009807f00524af44b9897512522acc05f8ab10df605dc1d684931c3a066424c825d04b2341413d90b3011a3a2412889ef23324abc1ef8510817f19043318e1d25410296008829b00da01c4028826905660a6200fc01100e22ac4028801f027a032c4098807017e01b403880551df641e405240cb817e0144036807100aa09a45f08298817f014402a80a7003e01b40388269017e1e7427682d71562023c2ff8791044d02fe02a88071026023c882822680db01b4333879b132e07f402a85a480db01c4558807100a2361403f829b04d2004c01780cb027a02fc23e80070a2a024c0428055014e0044495823b00da02840b783a919c2096423282bf02a60b5c65e82ef011e08242b48791023a44bc4ba8973049236446b788a3111e13ec27c80ef0632105c2c740cb80a201c41348015075a007c5b340bf80e201446c2807f053609a4009802f00222a9c274879d0f3e201c3208669014a204c04290e90a32037c3e1896712c235bc44f907f155e1e2430186010306094c12780bb057211a40ee85a7084213ec27c816f062a0f9442540a580a2029c0388d8500fe0a6c009808f0ad21e4408e89751252189c0cc825d04b2054c23480d305b5014600880a500a201540fe4051817e01c4052826900a2032c073881303f9039e3ce89b309d9032e035813d04d2039c0654051817e01c40528053047609940fe805122b202a2065c29b00d604f4047856904d217fc8f08013005e1ed40498aa7211a1e4408e897512f223b448b8117096102fe03880a500d607f406580bf00d611ec0fd40bf8026199c05f40cb814a01c40fe80131c360b5c11d80cf02320282052c07100260294274804308d20a14538879d0f3e0b6c334846502f605fc0d08253049e02ec5ba824104b6034c7ad88130255029603880a500aa032c028843681970294038801100aa41e433682db0f3e12346468464814b01c41348013014a06c42ff81d901960a9416d83a9036d06c60528071002606c411b80cb054a0b6c16c817b036d08de0428015027a01c45588aa904d200a4552829b0a32226455a41b1836202965f08269014a20fc1628807014a06c60428269005201c493e808f05362ac45388b69027a14644ca8aa9154a1934267905b03d62fec06b4177853604f40388ab112ea2fec09fcaa920b62a92052c13f0306206c00a813d00e241dc04280a5053504fe129824f0176005400992af057211b47a881f7063e02e2038c177036204fc3738055014e3c94028846900e209c44098177036204fc11b86e700aa029c792805108d201c4138879708e204f414d91e1012609a4009802f011e17fc3d78569154e145408b8913122223b4451848309f202b41de82530fde1a5211bc6e700aa029c7928013046e1cbc31c838108e20f141c1413f836205dc09f8659197a41e47174227853604f42b491e1002646544bc8917154e145408b8ab4827f05dc02a813f156901c60388176827f089c0d88177031a0abc00f813d05c20954248813f002109560d8829b0fba0952170c05504d2201c28042af836205dc0c68227053611c409e8271100e204c0478569154e2a9484c8aae84e306c4238813d0536320c12acdf9154d089e23481b083b71824113417782ee2aa453881db08d204fa0edc0db04d20764238827083632aa40bbc2e503fa127c1728269002601540bb88070bfe0abc0d884ed154a)) (q (ReplayFast.packedGroup 6 0x124409c881f1ace2f84262801100522bc45748ed9043e09cc577400b803a00341c5861f007e19b403580850c9a007c003903b093e13443ca80290016124440f8ca3002223e44c182d5043e2dcc0cc832f0925002e00f800b000e40ec24f801d001a0e2c30f803f0cda01ac04280290f2a0d9426880410c9a01fc3ee92df1da223341cc832900da01544ba92d123763e4c15f80b704b6186c0c7842680ab003400e838b0c3e00fc336806b010a007c003903b093e0152036c00d0016001c00e838b0c3e00fc33691f50b4d01ae003800b003e20a415682010fa900fe006861f003a007c003903b00fe500c3cd8bc717ca023c403808524fa00a401f806b1d524c4c3f4406b801a00fc1b2801f000e40ec5e3808517ca00a4a01861f24fa1e7c262879b100e023c020864d003a01fc009802f1df226e47688961119a10ec03589751bde3e4c10b856716d207ac379813d051e2f2a035c00d007e007c003903b178e02145f2805580523a7a01fc01f000e40ec5e3808517ca00a4a01861f24fa1e7c262879b100e023c00680410c9a007403f8013005e2bc44d08ae90de2111c3f486c912ea25dc4bc8d631a82245c21d8f330c5100f600f800b000e40ec0c04023820e021200ec01d0016036c5b4401d803e001c005896301b6007493e808f027a3594262903b00aa02140148f8d0e6a004c0118b0b13622bb409385191016004419680d705b619d45fd8465205e05ec3ed824f12c24832011c01f000e002c4b180db003a49f4047813d1aca13145da8641207601540428029001a3e3403f8013005e008c4d08aeb15d23b643d485851016035c23780111ade24a444382db14963314123824908ca132c0cc85a306be1d02011c01d011e04f400f800b1aca13145da8641000e40ec02a808512c600a406d800d1f1a1cd46a1838711ea2fa4451801105b611940cc900b0a0e26b458487770831007600f800712c640ec2298010800f002c00e801f0046001c04281810021008e006838b003a2d14049801f001601fc009802f133a2b5c01180551f1a2ed406d8085117a2b64320806b15b6379409e803d011e4b4c7bd87911ac2035c6b78929198a292c94e803f12c225ac5e689170fda32b4119403f80fe004c0178737109a13f43f685a112f2245c82c403d80460074006838b003e359401984ec8047007456b8093001600341c5801f15be008c2488015027a359ca0184ed0c8241740538add00c602140528f6280470074005801f004602140c08a748047007409a87dd001a0e2c5c18adf15ae26745a28093002600bc011813d24a2236448989110d561acc3588d6317d21cdc27f88bf0caa4892011c01d026a00341c58b8315be2b5c4ce8b450126004c017802312ea25cc4bb89791ac62fa46a089170c5e11c40148ad309da170c3cf815d0c8201046068f0f0acd008e035801d026a11c43ee801d001600341c5807f0052394c27687ed19fa0ad4008401d8022002c00f8fc3106a076c01e800b01c2001c00f8fc315a600740478f73251a00340358adb047604f40118bfb12ea02843318c4d15bd00f6005801f1f86021a005c03d0016034c070400b80da00f4005800d003e020c047808b020e20a409e8a670c12297c52c85690a2a00fc48988ed1b2e2982045c03d01bd020e008801f103e0054005879b05aa18243209037065e020c04280a50115020e036803d012600341c5807f0f6e095a036c03d00aa037a01ec00b003e05f400f903b0022299c01e84690016297c407880d010a022c248403d801600f40be801e807b299c00f903b14be020c006838b18be11a4005801f088e00f408391d5105201b4528808b1c6603042e1815b017a0afc89283c8817b003400f91d5011e020c053877b017a25da060c0a70106003448a80bd9a82406c666408b8116007a01ec469010600341c58013005e021401e80290922005409e851900da3cbc9bc408b978e0b541148b5f0c62022a052c22d0451020e0058f29003e002c0418a5f14b6002c00f800d014a201c4148085103e023c67e84c51066299c223846b027a09d46a240a58c12002a039c2290109002e5b4800b14b2007c0628491103e01cc8ea80bc80e7031424880a500e616c404280c101ca032c00840e580e6203c53340c1827a01cc0428519014a16c4014800d018a124400880c10197114c00f40c5803e0314006838b00e616c43ee8055014a475495840c5803e029483d87dd00e616c4009802f010a202c0628f8d26350316039800d14c6299c77c8a5a8183298c52d889914cd0296531813d00e6007c26e8bd9010a14643ce88071aca02940478569001a01fc3c888c714cd029626e80c080e7002c00f8a5f20762962005c00701c2297c00580a5003e001c0428055001a0e2c039400b800e0214052801f105211f400580bd8b320042052c13d0a2a003403f808f0ad206a4003824d010900fe4068cb6801b00fc52b80a5003e003401f8abd000e0214083813d00aa2b2c0708ac310522f1c3ce80bd158e39dc6fc84ec817b007c006803f157a001c04288290f3a13145e38641055a0384561805515960294047880d020e04f48fe8515012601fc00987910de246544ba897312ee25e447688a31a82245c23f93e909f210fc0e0831707ca3cec73a8760814b007c006803f157a001c042801117b20b5441480e101ce) (ReplayFast.packedGroup 6 0x3d9404d829b08d2023a14dc0410be210a2140c18f010d090e32b80871c520af2100c201007e1a5c13487d884030a140418201010d08ee8f881808453090c14d4097812e00fa0f9c34d0f99025e04b802e833715a406b4097850a020c0538229001a0074043800d0d2e0a8415280971c5202a62d391cf12a5025e006877f0ef21e0c06080bd0116014c8f8808f030202dc04b80150cae12440828fc501ae244488a409780a647c4047808b008602f4020823b012e02a404d83450cca3e6a059c45b0639025e3bf87850ef2193428381f306ca066c059809705022172152c0c10a32149c05f808a8543053423480c485030cac3104229850a020c34b808717521244156877f0f06030414082710fb223ac28982010a66022c0a6895327d208a447485691c1507361648283186a48cc1838dcb03990a6e114805c853303042b48e75100e373c01f42898fa61f4411488f0850b17ec139c04f0d2e09cc1324281900e2e9c01f427d8f561454443912f12060b0416188cb09f109ee2948f2c84e709cc01f427580c60602139c08704e320b45d34269855a021a076c0ed0d71084e00a802e801f003c01741f7810e1a5c5d4803e838b0d9c198885c80bf237c41081b30389005600a82d5007d005602f801503ee084c132c0a7014a1a640414213902a2fb20fbc1f7100a12fc12d41f7810e1a5c02f81a700a241e4129934f0c2a0c84054825a80bf005402f81f70dfa20043ff81a70e4a27bc12d41f792961c9460984310426013a02fc015010e017c3fb894b05aa1a5c0fb8213084a099400e8ab884cb195c5cb8840842737b400e800c83ef221455c41a784263e448ab920f1fdd017e00a8259034e017c388880500ea18dc975825a80eb195c027405f84b2069c02f88b1014212fc611405f84b2069440287250c623dd4150832113d50076053869b0149005604391f30d2e3afc38d8049002a017c80c82df003e2fcc00e405f8e361a3c75f804900a211d400e832700ea252c09e805f04b101d638d868f1d7e10b48ff83cd116645c4a3985a700ae2ef200ec0a10256308c4868ec6802b1a5c38d868f1d7e01240b58015246a22c400e8fef23d622cc8b88a1f03ee093a00ac71b102e48ac00a9036801f205400780751219097638b88de822b069408a406b8f1201aa0efc80b03bd007e6a9801e84af13cc2af425589e6156200bc4f3002d0066279801884a713cc23d413d89e60f72081c103027909361ea813c8487151c09e40fb81f604f2080c10102790906287813c846f150409e422d879e04f2114c5450279089e2c6813c844b162409e42238a7a04f2110c5390279087e1ec813c841b0f2c09e420987b604f20f1c3d30279053e8d3813c80c711c409e40478c921a6c40787b70dd200442238745128224c4503804500c60144248820d0c3e045c49f8bcd0fd215d442a80bd0442011c0f1814f231501ae295806a824b1d74092407780ee090a101c7930ad907f63d38f8283f70a2442641df8f4e077a0fcc28f06dd07ce3ca83fe83d71ebc44a41dd8d423e820dac7a70369076e1f4844a83471e340d140b58f2602d2010c02105f907663d68e84804f009c44041c1804e218a0cfc65f033d06de389914c8367208434e41b189ca277a0a3c775028d06a636382b682f705ec01f41498292321a0d0c5110279065e05280410c9604fa0c9c7af0fd9001e0038d6c831b001c2cd4181800e234a0bfc0070ab50096003802482fb001c789417b800e35e20bbc00722d105be003913282b7001c23340d1800e03420abc0072435054e0038356829b001c9c9413f800e241209dc007032d04e60038bba826b001ca6e412b800e331a093c0071c2504860039280823b001c97c4119800e4bba08bc00725e5043e00392d4820f001c9744105800e4a9a073c00726d9039600393c281c3001c8f740df800e46d206dc00724b5034e00392aa8197001c8c440c5800e26da060c007162102f600389bc816f001c27740a7800e2cba052c0071669028e00388388143001c421409b800e2b32047c00715e5022e0038ae0810f001c5344085800e19c2041c007163901fe003867280e7001c335406f800e19ba036c007168501ae35a81b51f0624441f185ba80ab12a404d80991112223427d4049800e1c2ca568ab68083001c5934015802a35740ab88b100de0894513828106464a6201fc007156d00f600384f0805f001c5424029800e005409e88d300222cec71884f880470b7c12d82df002a008c09082828047008c16f80150052088c5d74029840e075c02b814c804700540514011800e004409e87a71675007e34780490d1900760039037020a48ea009c0dd1279004600a800d0f461242006c0071675002e6fd8766800f001c005802305b9002e00380bf0016021401e80108017002c0098b1700462bb400e8b25003e001c81d8b0b001a1b8428c92e52071004e005802315da007c003903b16160034266801d164a111c009847d071601fc2fd806b1df6021402086e10a323f4c48989111ac6228c0da8ea3181a13e434d81f8804711a40034013800e11a42b1800b003e001c81d802908aa01cc00f8007207600a40118e328017007400f8007207600341c58013005e187c01f866d00d6002c02a87dd0f224b7c244405580160074006838b0c3e00fc336806b010a193400f80072076)))) (q (q (q (ReplayFast.packedGroup 6 0x1c441b802f0d2e178c2f081af08ae136c0278097106e178c22b921908ba0c2c11e81f6805705540388837005e00ac02a82150bc50156074869700e220dc01587d7009e00bc0b3816502f205b416a82d124320bec4368457259210bc043824f1f16254a015c07102b603a40388837005e1a5c02780550056195c427921903d9015602780e902aa01c4017869700aa026c0798087135e093a079c0a70082023c26480f901e619040978759283e0b5424883870442088c100412f906e237c7bc8491070e0426110822300b903e641b845d08ae176490c830b047e1d6c326805d11be088c1c3849081e7010404783650992038405385f10a2611f404988370ee21d9c11e86e70c9a0fe4493892d179e222c23f84ab0652030c30e94ed01e60974248823b070e088a079d21904c10156020804f01d211f40aa8071106e00bc053869708be199407a804301f2023c07080e5025e175c02a921906110156373869708be17c400686a70d520044289847d012602f4206825d086612445cf823b06520424111847f11aa13f42bc88e911062f345d9889f0fe640bc02a84fb0c2603ca097c3b908663e5207cc665106e117c3b8823d008603d40d984df13b103a60aa8071005e1a5c074814901f204bc1548086825f04bc200805d08ba11f441b816d05920bdc15d82cf0bc903e60388401009e1a5c07c4149805e03a40a481a70d0e24020d3c14900e220dc01786970366069c16882f510d9069e34b8071005e05b623e81a6829305b4074847d02aa01c401786970cae052490c81a7906e021c01c892b04b2069ca764149906e115c2f185dd0292325a0b6c269009d03a623e815500e220dc34b809708ae05b40f281270bc6013c0a482ff11e230a40749391085e102a0b6c69700e2055404b807902da00bc12e8491011e04bc0158041000e08ec1098401009d08ee22b88371c221d9c11f843300ba08842028579173e026c32690a484271904332809b217a088403ad1e5010d00ae0388457106e1a5c389802b00ea1d9a0b6c0a702fa17c40bc804081f304bc32b8e8f01f24c3204bc0970d2e022c04382ad23ca013c1a8891e812f00bc03881b308fa023c0aa802f00e21a5c2488087055a00e48f2804f001a025c0f280e502d9079641b85e3024e0bfc698416d892220dc0538221080a15e46968213184e1d9c11e873282ab01c40aa804f02b720ac043415580e2055432086650cae01040ad802f106e1a5c0b68215034d05b601781550c82199432b80412666056e053809b00e222c401b8491011e05b47f7815b044905b60ad822682ab00bc34b8071106e07940aa816d1fde08f43b882158072021a0f2c457086a1d9a0b6c0a7008220dc2cb82270b263abc248808f01ea07920adc15b070d0556427816d02aa096a109c6410cae19940208e7d013507de0fb8213243107de0fb8fef0427115c77e820192a6021a0fbc83703db059418441e58136056c0edc64d070d069e11e822b0ed905e632b884e8267115c11285e28217117c6984097803a01c441b8885014e02f434b86e7000e195c42787690ece04cc11f845d1092017408488d480e305e42488071003a07dc00640898f6213e427d83c3067a042c0444071814e079402085f102f2124402887b1012e0a1404180c10e6a00fc0f680930116145410087b71a4a00cc478808f0302038493381db034e0f845ae807110220e2c380897c840305e424881ed007e029c142809703ca08040418051008217c43d88665018201440458515012605340218033011e060407081a7016e30fc5c24201814e05e4248805103da024c01f809703ca01042f887b10136080433c864d1dde00cc04742018136080402041ed807e0a140bc849103ca01040418697042a07b40228f650136080601980510182023c014848b20b507b60bc8491007e0a1404180a703ca01042f880510f62025c34b8f6500660384038c1810136023c069807083b703040458515012601040478181026a038493381a716ba244c5c2910706ca0da40ed41a781c2499c7b4415982b2069a0f2c179042612420bcc28501061a5c0bc808703ca063c747801d001a058401f41e5850a025c0538201011605e404382430106053404987dd04fa0294073823b23e21f740608697020e07940f68329121e1f3465b809a84fb0a1404b80a70402022c0bc808704861a5c041814d0126195c30a832923e206040f2c7ab0fba1a5c083847f1ed223a433d889f03da13e40f2803e8487030434b85130a4e00343ec82ad007d07b63d58bcd10f219dc3f441e5900e0a240824179807e05e406480a700821f741008093012e1a5c0f28807020a0a6414441e5814e01041008093012e03040f28e750ad2018a0f2c1811ce905e605380c1012e0804049808b00821f7408b800702f21a5c121803f0512201c14d41798be21eac05e85690a2a221c3c3912f04fa240c16182c103da079427d84f901e20f0c1e084af02f2009214dc0410be21f7408b87ab0182221c4ba863504ea36fa121c2010116024c04b8285010603040538697001a037c043801d0d4e00fc121861506520a6c04d834d068a47940b189528537149c02085f10fba045c3d584d31ed1090e02085f10fba045c3d580bd0c82199404d82b11f5a149c80281f9282d080614280830182029c34b803f0402003400e8243000e) (ReplayFast.packedGroup 6 0xae62b1812680e3061c80f80712069066e28c819a856f1ac4221827881ab03540e8836c82bb0b0c0ae42898b060b0c0c9422f8a3e05544b0889f032104a638a91f8807b195c38a91f9226237b401e8fef06fa10c48fb85dd0bca1d9c09486d08423125c0cf420f82ca20dc22f859309be17920aec57f032503f628c90f7042207f2033c06702ba08bc2e040d5a442035431f8e152446482c0d680fc802300441444001802200020d7c011041d025e00881ae801f003c04b416d802205b215ac011185900c6007803084af003c12b406b802201aa014c00f00510676008819c8423004410840b5802202d2159c00f26890ac60088d00855f004447d42038022080a0bdc00f02f50ab6008912e82df003c0b742178022085a153c0110a6d078600881e0854b00446da429b80223da214cc0111f890a16008912284f300448c54135802204d2095c00f025504860078120823b003c08e4119801e0462087c00f021d0416007810481bf003c06f40db801e036a13bc01121fd09d60088d1884e3004479542558022433211bc0111a6508a60088bc8843b003c371421980222ffa109c01110ed0816008888683ff004443c41ed80220e9a0e5c0111ae1067e00887e88323004427d417f802213e20bac0110fe505a600887ec8147003c051400d801e0032050c00f01410586008827882b700445c7415580221ef2092c0110d010406008867e81f700443e240e78d6e05d205dc7bf007d00d6272865f08be02ec0739185040a07fc3b7871502ca00d2009c01117662f342bc8ee117f2080c10b801281cf20dc32f80bb08be3bd48c240bb8cbe139484080430e2a067c6dc823d1fdd01162978276804f03ec6fd810080230044007c03f004e021c0bf810702c226bc043802702fe041c23480bb004e003c043817f005e00fc0b08117056a0ab407381250426003c0c680270106021c01f817f02c2060c24880a50efa013c05388eb008a1dea092c0c1010e05fc248856904e902ee043803f02d20582056c5151f81003e01f80871efe00bc04380ad004e045c00780e0804f009c04380bb007e20bc62c842302c102ee0ad8026809706b40f68fee804f00bc0258087017600fc416802721da09c4299840904a902ee01f82ad105a38a415340ad807e058413881250509012e01f80bb010e05840c791f10182021c0bf849102aa029c052804f01ce06442b48cdf11d61eac4b98931009625d447680bb007e316405690790182022c9338e828323021c05d803f02c2063c0a74155810e05fc24880e7017600fc0b08191031e316405682ad018234bc83c85130452024c045829b052a08dc4749267090502ee05d817f010d02ee041818d0182029401f80e70922021c1568161030602ec475804f014e05f40228cb91abe023c15f81cb043a0962022c97512e635bc4988603008a165205dc491010e00fc0b081f5053203243d7818318b20ab40738083031a0304052821300821bc405d808f08d2024c045814d02aa018a05dc5e9015a00fc15680c1093e15bc3f489751ade23b45fd8929253a3d0c9d192a5043202ec06280211465086624f809324ce0864045417f807e0ab40bf40618f5a15e403042a182ca0b4c18641558de21eb42b481550a2a1fa45be93e882ab1eb42b48154853b42ec066429b807e0ab43618d2f22e614cc1fd8254846f00fc14e82c906ed03ce90c80f2843b087482f40bb807e0ab405d82371b25084e109921902a2449482f421383ea4b141099228853300fc1649254852b145416642898af228cc80e87f2850b045491440898a2a120c2d880bd011e06047e98269011109f631b8639070208c495c421f8e363afc3478231144e453c9a0821f1ecd09be384915284d314947a642618bd61a941304265822a053a130c1890c05009e8e9923f0451000619880270b6e212c290800109f5097e3d6857d082e13e212ec25d04be1c7c01b425f84ba1fec78f425d86f6090e67991f08477023c0728cdc843f47348f84103844e3fba009c0130e0d040608181010e1d04f609e8694842722cc2a9420f84de13ea0e7c7b10cea013c05e867f039e1a02104c37b09be197c22f920083ef013c053809b0106022c09d8c930345044e02e8251007a044a0f2c2210212479411f86c10fbe0c3a0f1c1e30d2506be28f90fe834f007c5a9410381f6069c6658102834f082434641498e3a05220b6c43d0dee344405a4031801a026c05280c101b6060406984470a3206d40184137826e21420aac5e90de239ca0a4c21f0d1904be7708649195e33e2038c5b711c9013e0278071003a0034097804f003a003413280710a9e1544100803e825f1a5c0438937007d03e60c8808680a7014c04340f3a24a3e2412d40e98af2525204bc05b00ae095a02ad4ed0c35013e01f802b8056022c03880550a96013c2a6854904010156015808b02aa01c4017869700aa025c168921905ee0bec22b82952592013c217833f03ed025e038802b01161a5c832802b011611a404b807100aa059441b80e922523fba074c0970d2e01c4027805502ca05e4015808b005e01ec043824f04a253b40c7820f04bd025e053869700e2013c02a816502f20104015808b02aa20dc84a809b005e0bfc07485dd0ee2131426d8641011e025c12e8491070e02fa074c0710056022c22b8469012d0156015808b02aa)) (q (ReplayFast.packedGroup 6 0xf601e802e807302f4006808f0116024c06092670302149c4ac80d704aa2fec33294950135008605f81670015003e006808b0126149c8c689ff12d20afc49a800f0505006e00685f10116024c293918d13fe25a449a812504da09da007c1b90249002e01f8067106e003c005802f02120b24a2b9221060e0c240fa8d8f01ed003e01c80c90016003c0068491011e15e402080830c8e022c28f85e9023a045c07281c500de355c1b480710036084c0308b731e860082038c2c1253a32bc0ba406f801a02f4020808f092215e408b8083023a147c0e285e90e061c1400d813503fe018414d89031236031c19c8191149603b200dc00d0af2147c12482470042009451980ef11ea228c0c8400f8072002c0648067022e00bc00680bd0082020c323808b0a3e16c42f4811d0e6a003c04d813b02ae006c943847f096e092447786b518a601c200dc08b0136055c153400b80ce00e42488469011e15e401780410106191c021808f106e17a410a81370036026c03790a50dce002c00340678386019a073c8ed0335019e01c8735092203040828041022e00340418647019215a428c85e9023a039c0ef819f03d225d44b98979051a35bc49488a3122e093c94e86250306097c483838f00cd039e05e800d019215a428c8083023a1c0c38280e70d6e1ad403384d902be064c4b9897917d2245c14f8bca82bf02f4006823303f2057c15840e7801a020c2b485190bd204746e381b512c225cc44f8169035e07fa033c00d017a020c08e86b70d6a06fc4b9897917d2245c39b806701cd06fe00680bd0d6a1adc6f78169033a07ec119896b02be3cfa01cc1bf007202e60178027021220dc0e64039805e02f400680c9017e022c0df8041010617a408e8491022e00f4053804f000e191c031808f01ca02e42c185810072249c4b9929d173a4e8c0f584af1156092409a822912664a4c5c6403d842a02dc41b81e500c600f402e80cc837f06fc0e1c297005d06fe00680bd019204140608041010617a408e8491022e02fc04585270386018c047926703021f9406b8205043237bc10b88ed0492091c13d85de828b023412d401982120b240bb8251049e06fc60d91250502417c9da81d7060a0a1c0a2801883a70944029829c837f016c07c821a822707440df8238802f0144089871b0b4e0acc71685b505c6005a06ac109029e074c7f48dbd0482154c0d6401f8212007c6a980d481cf039c2d042978212515c0fa824e83a30b2c0e8829682271c6c6a985a6810f044c04342bba39a021a0f2c1e5010d069e0d3808681ef03dc04341ef83de021a154cb91010d0a5e7ec808684a30944043425786d6021a127c24f010d090e5ee8086847f40a4043423d9786021a112cc95010d086e85b8086841f3fd404340d181a2021a106cfc7010d07b691e808683c7513404341d5a552021a0c5d0f1010d05de733808682a3526c04341379c52021a084c297010d009e0a78087004e074c7f490b50d7e078a059c0b302a1015604389831c52254c3688ca706a20152081c6c50291020603d871d03a901e60438129010201e416994510a1200ec1a083752095040607987130702090a066c70f1bf61db201ccc07171200e205cc5e91aae0da41b3803911ea249c4b984a9221636bc0ba4039980e24c40f686010202092412381368037021c01c84e5003646142a482a90a124aa412892190316126c46280b88037021c41b90950b4e006c60081b123ca4adc128405d810e02dc41b823d047e00dc084805d02ee00f417f8fef041a4b0c0d04037844a040a007c087008611a426f820f06e63f7c01b800f080a479412b821b26e100de04384df041e0dcc0218fdf106e516c62a803724323b4c2848341019908e67c49450843f087c0434077810e208c03b4231923e021a113cebf0e361a3c23482311ece289a10ec21d05a60c22093c063024d087604386570c2a4794644834706021c4c11c871482a7054c043407785aa260c03b8df48353148c15d4127810e00e40938227044a173a065c1190176032a09ec08700a2196c38d81a91c02453c31b8a2306f20dd409e418f810e196c0a781a5031e453c70487288293052490c8259034a053a0cacb97010d020632f8715109e36e410e823d047e01747f78407089d00f641b8165044e05da01ac087106e00d4040803d0f920652167c711200104a632f81151d5a06dc09482cd86ea08e601d945082a3021c41182d51306308c15e8ec506c643c44a98239054253b41a6915900f608ac1c485d1100502ce043882318460af44a9854908b2139425f85dc80bf017c0a880b280bf208416a89831846017c06782e91ee90aee14880fa8557208416a898303321f1c92186e711be017ca7c4167810e1aec346814f031e473430b86652681058e0438e2912a6021c1a886c5123d0166043805900ae059c15581128217021c01c86650086042c02c82ab02c614241a2921906e20ed2085c0870086199401c88370da2254c07a810b069a08f41da8f19132102a60438e290da202a20a8c0871c521b447b24133810e0d441a48611057502de043883700b2059c111850902664862059c665016e010c0598087008619948f2895302c60d141dd8a1702a21852163c0870cca526c0a742c59896021a116c22d03410af60438057055648f498e41518ec6054215dc0b92675) (ReplayFast.packedGroup 6 0x60409f81b5124d002e017800f000e0034009805100160384036811d0082007c05386e90be2007401189830192066409f892717d224c478b81a90492091c0e7400b804211a40054021805e004c61180cf06e637cc007800d000e01b4041811d0082007c05386e90be2007400980510182036c28c827903c210e419481388017001c0368083023a007c053801300a2022c09d81570015007e0178007001a003c0098051008205ec63e89830182146400f8363011e071c15181ab0136054412981e3069e08c200fc00f000e003405e801300a231f4060851905aa308c0bd8041023a020c03681430d5640e42f4896112d609c444f8917065201cc0c48187003e03840478029056a0f9418a827710960274125401f800e003400780510a3205ec067804310ce20142b184c109723a941db809a8027001c00780210026026c02084910de2046400f80a7005604bc047402b800e043c009808502a247c2013c137047d0086003810f002602140a8814e802700bc007800d000e0084009804109221bc40878119022e007c00e80270126022c28f915113fe259c15f892904b206640cb402789ca04dc021820108b206c42a484690b4e0c941408c010606093a00fc007001a003c010804109221bc40878119022e058c049808b0c96147c013808f0af23b8410881e912ea25cc35986b11252228c00f402782c60b12010c007021e02fc029814e8027001c007800d008212443788119022e030400985690a32077c0cf86b30d6225d44b989291146051c32581e9003f3d0c00780bd028e1bc40c8810d0526099c425826b0be60ab2009c00f000e003405e80c1008212443788119022e02fc049808b0a4e018c0c0926702de035c008c28d11da2d5c128400f814a001e01f802f003e004c41b80070022195c0078035042a083c02c86d102f2059410e401f8026001c0088657001e082410791f08027001c00982cf005d004e05e800d001e022c0608527000e004432b80930e6a12440828013011e041c0c092670532035c12a88f5122223b410b8203094a413c134838d0339004e0068491001e022c0608527000e00440498013003e46344b388ed08fe0ca40f791f0803f001c0088657032a1a5c01588a70e1209bc00f8a228027003c0a64011805e00fc003802d001a003c04980130116008428f80110136009c4b380fb120604ec04180070fba040404781070af2132442e819102fe11fc329835d021a23a44778bb3170e314c04c86050e9a0f8c75140118022001c32f82cf022a0414021807880230034009800f0116008428f8093000e05544b3802701360044016c2cf0921009e4768027014e35bc0098083001e068c0454011801a1f74007808b0a3e024c0aa8961179a259c5fd800701a200b404781071bd600441ad86e7190100b600381b701e5009e006800f0116008428f8093000e04a409d80d108fd004e0068007001e022c010851f01261a5c13980150e1204a4248809b0276004c40380df0202085404781070ece3de42bc84c908fe2174474835b1766227c679863f146605fc06183bd1836123a009c00d001e001c13981290276026c00a849101061a8404580210a3e024c30f8735004e023c08384c908fe004c47440278202001a010c03f005e003c0498007004220dc05b8101042a023c67d805d00860a84066807903ee144c0934021801a01442488083001e022c0498007018204142938021013604ec269865303ba029c0a4869712424632010c0070cbe0992007c02f1232001a005c00d0a3e4bfa003c03f000e0084017800b004e499c003808f0302003c0208049014e17c402f89830136066413f4027800e002c013800f00aa00ba013c55d28bd003e003800f004306cc017401b804600ba007c02f0082020c323800b0302023c07080070092029c61182ab01860314496888b0951002e0198007807e0084045800f0922010401380a70036023c030800d001e1244013804f022e001c0ef80c1007a002a00dc00b0042006c017810902ee074a013c01b02120084007800b022e07440138837005a00e4386804a807320dc0e886bb02121a340e481a70a1a03d40d682fb08ae0f34043402d8016006c35d8113005a08348f84027801a02f4084808b0a3e024c1318491018204140138569052a026c4748961121e134c134918d1fee16fc08887e2803700fc00680210116003c0058491022e010401c808f0036029c027800703be00bc060810b00c3026c26481da8037003400784910072023c2bc800b0042022c28f8093022e010435d801b01361324074836511ea2174451832902fe0aa415d83bd22e5006e02081170016003c0108039003600f6085802e803712440828027003500e600580210589009e00680bd0182022c28f80930cca3c64194814d01ce11fa010c03f0152002a00dc00d017a023c2bc809b0182034c28c918111ea2fec45181470335003e01f80bf0036124408b80410042009c053804f001e02e406f400f8be2042400780b90181009e013801a8043006c2488027000d006e01f84910082008405380070be202fc00d803901bd006e05f80410042029c2f88491000e013c06481170036030401cc02f00c6023c0058041016e0b1c10a82010136088432682b92149008624880bf004200f406f402180421b9c05f800b00c6124408b80410072))) (q (q (ReplayFast.packedGroup 6 0x23c06480010ea6009c04b401f805e002c34f80038022003400780210016005c003801d023a000c04d8c5f12ae03040b5803e8007001c0c68009002e006c004800d0042004400a8017001602f4041811d08d2022c28f82af003a05f44b080c90ea6007c0608003005d007e00a800d017a003c010856b02350076003818d001e002400b80150022003401080bd003a022c041811d0a3e0abc4b38d6f12da1bbc376817d196a09c47798331003e1dfc012808f005e008c0648261030e212c1178027894615ec04f85a0804b00bc0058159002d007e00a800f0022003400480170042020c00e808b02fa147c138811d055e259c6b78ef3196a258444f86ef012e007c047801b000302f40108173019209240c48000803f008400680150012005c008800f023a0074045851f055e259c6b780831de605f404b817304e20cc451f809b12d6245c37786ed0036003400b800b0042022c28f80c9005e09240018025018203442b590ee803b00fc00a800f0dde00744b3896b1ade245c00f84690012005c003800b002a0034010800f017a020c08e802f004601dc06480c10302031423782610a321b5a00fc00703190076007800d0042020c81c80c1001605ac00b401980ee00ba00bc02f007e0024003800b003e007400c8016803f002c00b814f034a30d401f401d807e0a5c00bc007002200340078015003e005c08c8491003a022c8a88961179a3d64162808e803f00fc0048015017a002c0038011001a003c0648017003e05f4041811d092223ac08c80f308d21034045851f22a2259c4b489611ade24d43a98a3f024a09d42bf8569037a06ec1df84bb01ba0a44473818d08920a9200fc0070012003400a800f02fa047424888eb0232023c08391cb1eb1005e01f8007001200340088015001e032400f80bf0116024c24888eb0232018c0478107002e17dc2fc8027013619546ef816d048a030401980531fd600b40154033800e003c05e800d01160464248897512e62fec5f4823b025900b60058221057e0b0c12d9125004a023401b822d012100ae1008075044607b4128823d023e00ac1689219006e09340d0402b800e015c12c91e70449009e005865b04c9007e00480c9023a05f400e808b00c6005e0038009001e003405e8015002212444758119011e041c8e580b505123fac0a5896712d2081449a826d0249005600480a68023013c004c03f005e00240088109005500260088109001247c4234823504ad004601f800b000e00540048011027a01443dc801f006100560058009002204f434b8015002d007e005800900221c6c0ac827d03c6002c0048011027a005e113821e802300bc01f800d000e003c0058011003e026c24880cb004e022c016808f020e132411b8033002e1b9c38e81d90186514200bc00d001600b404780330af2022c28f80930192002401a81e3002e0aec3968cf2802f002c003800903c6005c90c945104b244940c58fef01f2417c0b2803b091e0c141e88074802f002403d80170402075403a8a1f04a21a441eb823c806b001c005800f001a02f428f80090196095431b815d06b6052c6ee8dea8067002c004814903c60992016c2c50011009e0058009004e11a467d81e3026608c200fc007001a002c24880090196196c06c818f04ba022c28f808f007e054400986e71dc2054c12a4013801618dc8fc83790599004600384910146004c01f800700160034007809b0182002415e8201020614642b4801f0126022c0a680ad02820044489401f801208047d283510461005e005805b0101004e00380a3007e001c0058009057a08047d281f28013002c00480bb000e002c007800d01061aac065811d0012014400980170116147c0aa8961113e1c6c017800b000e030402881592032023c05082b501c6090a009c00b001202ec007800d0012014404180c12072258444f802f000e002c38d8159025611d40e380290ff20ef412d92eb1cdd0026017800f001a001c005801f001201fc04d80830196004c045851f01a2072a009c98b0015002601f801f00120304009802f0016042412e802b8592051491040098016001c007800d017a004c24880830d56063408e80cb0cea40e428c8569036a259c4a089731ade00ac045807d045e07f407e877d03c201143018331078e061c0c488dd001203ac026402b800e003400584910ad2032c2348107050a169a00fc03f00160354009c00b000e02f4006800f0922020c355818d023a032c33a80c9003e022c015809b027600b428f9151002644dc4b389610f0a17b42f7807d048a35bc47688a50afa15fc3578ecb090e159c0348025012a02c4265889b056e3ddc3f38160805b001c015807f005e0994005402b800e002c00780bd001a007c04584910106047406580210056023c08380648057124400f8021019200bc003800b001e02f4006808b01061aac065915112ce23b46b7851f031a047412e80c1029a15a491b847f00d611bc03e80af06621df407f402180c600bc0058cfb029d007e017801d9232002e005803e802700340078083011604ec28f8270801700bc0068007001e002c00f80a70026010461182d51306030c00e809b008e0304411808502a206ac11588030ac616448af808e803b001c009800b0166003c003800d0082002c009864b1306066400f801d00a2030406d836301c2) (ReplayFast.packedGroup 3 0xe2c2fd816b018204840a681810052441c15a82690112129c1e1874301e20704147818503e1000e017800d0012005c003800b004200540078003000a000406c80930116147c690896b122e258444f89691a82259c47685fb1e6600fc03b80c10242053404440058042005c00a800f001a002c00080d90116147c32d80051c720dec0a987270c7634dc19490f90c31000e017800b0002196c373914f034a004c01f4001800e063400480170036002400780150022003401080bd003a020c08e801f0116147c1578969126a09d41e089671ade3bcc6a0883b03ce056c105817112c2227c0be8271066209e41f4896d0006)) (q (ReplayFast.packedGroup 2 0x600b8007001600440108003000200c400c803e800300bc1b180008007008400480170016000432d80d9000a000c011825302460de41ba94410156081c098828a8007032401f8009000e002c00b80bd002a003c010800d0022000c002808f00020364049808b0a3e34844b5891712c2227c4b388ed12da) (ReplayFast.packedGroup 0 0x17803f0016001c0008077002d0006000800701b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h12 h20 h28 h105 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3260 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1100 70),Z3971,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1946 70),Z2562⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1468,(R Z4072 u27 27),Z1468,Z1468⟩,(R Z2139 u41 41),Z2722⟩,⟨⟨Z622,Z3735,Z622,Z622⟩,⟨Z1628,Z4136,Z1628,Z1628⟩,Z2304,Z2821⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3896,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1789,Z2399,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3299,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1978 7),Z2595⟩,⟨⟨(R u65 Z396 65),Z3540,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1513,Z4088,Z1513,Z1513⟩,Z2188,Z2758⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u105 (R u65 Z1675 65) 105),Z4152,(R u105 (R u65 Z1675 65) 105),(R u105 (R u65 Z1675 65) 105)⟩,Z2336,Z2846⟩,⟨⟨Z935,Z3919,Z935,Z935⟩,Z1827,Z2424,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3315,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1210 u84 84),Z4007,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z2022,Z2647⟩,⟨⟨(R Z473 u76 76),Z3637,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1549,Z4104,Z1549,Z1549⟩,Z2214,Z2783⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1720,Z2361,Z2875⟩,⟨⟨(R Z1025 u5 5),Z3935,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1866,Z2459,Z3181⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4056 u26 26),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2059,Z2681⟩,⟨⟨(R u12 Z549 12),Z3689,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1575,(R Z4120 u60 60),Z1575,Z1575⟩,Z2255,Z2803⟩,⟨⟨Z768,Z3873,Z768,Z768⟩,Z1751,Z2381,Z2898⟩,⟨⟨(R u6 Z1063 6),Z3955,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1905,Z2484,Z3219⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3266,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,(R u70 Z1951 70),Z2566⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3460,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4076 u27 27),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u105 Z2144 105),Z2736⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,⟨(R Z1636 u92 92),Z4140,(R Z1636 u92 92),(R Z1636 u92 92)⟩,Z2311,Z2833⟩,⟨⟨(R u20 Z858 20),(R Z3907 u26 26),(R u20 Z858 20),(R u20 Z858 20)⟩,Z1798,Z2410,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),Z2617⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3593,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1518,(R Z4092 u32 32),Z1518,Z1518⟩,(R Z2193 u41 41),Z2762⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1693,Z4156,Z1693,Z1693⟩,Z2342,Z2853⟩,⟨⟨(R Z945 u84 84),Z3923,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1833,Z2430,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u57 Z1235 57),Z4011,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2033,Z2653⟩,⟨⟨(R Z500 u27 27),Z3645,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1561,Z4108,Z1561,Z1561⟩,Z2225,Z2787⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1727,Z2366,Z2882⟩,⟨⟨Z1037,Z3939,Z1037,Z1037⟩,(R Z1878 u5 5),Z2464,Z3198⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1433,(R (R Z4060 u26 26) u60 60),Z1433,Z1433⟩,(R u121 (R u105 Z2093 105) 121),Z2690⟩,⟨⟨Z586,Z3707,Z586,Z586⟩,⟨Z1581,Z4124,Z1581,Z1581⟩,Z2263,Z2807⟩,⟨⟨(R Z786 u76 76),Z3877,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1763,Z2385,Z2907⟩,⟨⟨(R u6 Z1071 6),Z3959,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1918 6),(R u57 Z2490 57),Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3286 u32 32) u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1120 7),(R Z3983 u26 26),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1965 7),Z2583⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨Z1491,Z4080,Z1491,Z1491⟩,(R u105 Z2150 105),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1640,(R Z4144 u60 60),Z1640,Z1640⟩,(R Z2326 u125 125),Z2837⟩,⟨⟨Z889,Z3911,Z889,Z889⟩,Z1804,Z2414,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,(R u71 Z2002 71),Z2627⟩,⟨⟨Z428,Z3606,Z428,Z428⟩,⟨Z1523,(R Z4096 u32 32),Z1523,Z1523⟩,(R u105 Z2197 105),Z2767⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,⟨Z1701,Z4160,Z1701,Z1701⟩,Z2348,Z2857⟩,⟨⟨(R u20 Z952 20),Z3927,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1846,Z2435,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3327,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z4048 u26 26) u27 27),(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2039,(R u20 Z2660 20)⟩,⟨⟨(R Z521 u76 76),Z3654,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1565,Z4112,Z1565,Z1565⟩,(R u12 Z2232 12),Z2792⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1736,Z2371,Z2886⟩,⟨⟨Z1045,(R Z3947 u26 26),Z1045,Z1045⟩,Z1884,Z2470,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1445,(R (R Z4064 u27 27) u32 32),Z1445,Z1445⟩,(R u121 (R u105 Z2102 105) 121),(R Z2698 u84 84)⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,⟨Z1585,Z4128,Z1585,Z1585⟩,(R Z2273 u76 76),Z2811⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1773,Z2389,Z2911⟩,⟨⟨Z1079,Z3963,Z1079,Z1079⟩,(R u6 Z1924 6),(R u57 Z2499 57),Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,Z3987,Z1132,Z1132⟩,(R u7 Z1973 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1509,Z4084,Z1509,Z1509⟩,Z2158,Z2754⟩,⟨⟨(R u6 Z653 6),Z3763,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u1 Z1653 1),Z4148,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2332,Z2841⟩,⟨⟨Z898,Z3915,Z898,Z898⟩,Z1823,Z2419,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3311,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1191,Z4003,Z1191,Z1191⟩,Z2011,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨Z1531,(R Z4100 u32 32),Z1531,Z1531⟩,Z2203,Z2776⟩,⟨⟨(R u7 Z695 7),Z3823,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1710,Z4164,Z1710,Z1710⟩,Z2357,Z2862⟩,⟨⟨Z1004,Z3931,Z1004,Z1004⟩,Z1850,Z2449,Z3172⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z4052 u26 26),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,Z2048,Z2675⟩,⟨⟨(R u12 Z529 12),Z3663,(R u12 Z529 12),(R u12 Z529 12)⟩,⟨Z1570,Z4116,Z1570,Z1570⟩,(R u12 Z2241 12),Z2797⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1745,Z2377,Z2892⟩,⟨⟨(R Z1054 u69 69),Z3951,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1892,Z2476,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3410,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1454,(R Z4068 u27 27),Z1454,Z1454⟩,(R u121 (R u105 Z2109 105) 121),Z2703⟩,⟨⟨Z612,Z3721,Z612,Z612⟩,⟨Z1617,Z4132,Z1617,Z1617⟩,(R Z2297 u41 41),Z2815⟩,⟨⟨Z814,Z3885,Z814,Z814⟩,Z1778,Z2394,(R u57 Z2918 57)⟩,⟨⟨(R u70 Z1093 70),Z3967,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),(R u57 Z2506 57),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1102 70),Z3972,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1947 70),Z2563⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4073 u27 27),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2140 u41 41),Z2726⟩,⟨⟨Z625,Z3737,Z625,Z625⟩,⟨Z1629,(R Z4137 u60 60),Z1629,Z1629⟩,Z2306,Z2823⟩,⟨⟨Z845,Z3900,Z845,Z845⟩,Z1794,Z2401,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3300,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1988 71),Z2600⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1514,Z4089,Z1514,Z1514⟩,Z2189,Z2759⟩,⟨⟨(R u70 Z668 70),Z3782,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u65 Z1679 65),Z4153,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2339,Z2847⟩,⟨⟨Z937,Z3920,Z937,Z937⟩,Z1828,Z2425,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3316,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1212 u84 84),Z4008,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z2023,Z2648⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨Z1550,Z4105,Z1550,Z1550⟩,(R Z2221 u123 123),Z2784⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,Z1721,Z2362,Z2878⟩,⟨⟨(R Z1027 u5 5),Z3936,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1869,Z2460,Z3182⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1428,(R Z4057 u26 26),Z1428,Z1428⟩,Z2060,Z2684⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,⟨Z1576,Z4121,Z1576,Z1576⟩,Z2257,Z2804⟩,⟨⟨Z769,Z3874,Z769,Z769⟩,Z1752,Z2382,Z2901⟩,⟨⟨(R u6 Z1065 6),Z3956,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1909 6),Z2485,Z3221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1113 7),Z3976,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1952,Z2567⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3465,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4077 u32 32),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u105 Z2145 105),Z2742⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1637,Z4141,Z1637,Z1637⟩,(R u105 Z2313 105),Z2834⟩,⟨⟨Z876,(R Z3908 u26 26),Z876,Z876⟩,Z1799,Z2411,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),Z2618⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3596,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1519,(R Z4093 u32 32),Z1519,Z1519⟩,(R Z2194 u41 41),Z2764⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1695,Z4157,Z1695,Z1695⟩,Z2343,Z2854⟩,⟨⟨(R Z947 u84 84),Z3924,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1837,Z2431,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1237 u26 26) u27 27),Z4012,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z2034,(R u20 Z2654 20)⟩,⟨⟨Z512,Z3651,Z512,Z512⟩,⟨Z1562,Z4109,Z1562,Z1562⟩,(R u12 Z2227 12),Z2788⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1730,Z2367,Z2883⟩,⟨⟨Z1039,Z3940,Z1039,Z1039⟩,Z1880,Z2465,Z3199⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1434,(R Z4061 u26 26),Z1434,Z1434⟩,(R u121 (R u105 Z2096 105) 121),(R Z2695 u84 84)⟩,⟨⟨Z587,Z3708,Z587,Z587⟩,⟨Z1582,Z4125,Z1582,Z1582⟩,Z2266,Z2808⟩,⟨⟨(R Z787 u76 76),Z3878,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1768,Z2386,Z2908⟩,⟨⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1920 6),(R u57 Z2493 57),Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3291,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1124 7),(R Z3984 u26 26),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1502 u26 26) u32 32),Z4081,(R (R Z1502 u26 26) u32 32),(R (R Z1502 u26 26) u32 32)⟩,(R u105 Z2152 105),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3760,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u1 Z1644 1),Z4145,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2329,Z2838⟩,⟨⟨(R Z892 u84 84),Z3912,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1811,Z2415,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1164 20),Z4000,(R u20 Z1164 20),(R u20 Z1164 20)⟩,(R u71 Z2003 71),Z2630⟩,⟨⟨(R u12 Z434 12),Z3610,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1525,(R Z4097 u32 32),Z1525,Z1525⟩,(R u105 Z2198 105),Z2768⟩,⟨⟨Z686,Z3805,Z686,Z686⟩,⟨Z1704,Z4161,Z1704,Z1704⟩,Z2351,Z2858⟩,⟨⟨(R u28 (R u20 Z959 20) 28),Z3928,(R u28 (R u20 Z959 20) 28),(R u28 (R u20 Z959 20) 28)⟩,Z1847,Z2437,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3328,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z4049 u26 26),(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2040,(R u20 Z2663 20)⟩,⟨⟨(R Z522 u76 76),Z3656,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1566,Z4113,Z1566,Z1566⟩,Z2234,Z2793⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1741,Z2372,Z2887⟩,⟨⟨Z1048,(R Z3948 u26 26),Z1048,Z1048⟩,Z1886,Z2471,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1450,(R Z4065 u27 27),Z1450,Z1450⟩,(R u121 (R u105 Z2104 105) 121),(R Z2699 u84 84)⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1586,(R Z4129 u60 60),Z1586,Z1586⟩,Z2276,Z2812⟩,⟨⟨(R u1 Z800 1),Z3882,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1774,Z2390,(R u57 Z2914 57)⟩,⟨⟨(R u70 Z1086 70),Z3964,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1925 6),(R u57 Z2502 57),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1139 71),Z3988,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1974 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z382 1),Z3524,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1510,Z4085,Z1510,Z1510⟩,Z2161,Z2755⟩,⟨⟨Z656,Z3775,Z656,Z656⟩,⟨(R u1 Z1659 1),Z4149,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2333,Z2843⟩,⟨⟨(R u20 Z902 20),Z3916,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1824,Z2420,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3312,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z4004,Z1193,Z1193⟩,Z2016,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,⟨Z1532,(R Z4101 u32 32),Z1532,Z1532⟩,Z2205,Z2780⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1715,(R Z4165 u60 60),Z1715,Z1715⟩,Z2358,Z2865⟩,⟨⟨Z1013,Z3932,Z1013,Z1013⟩,Z1851,Z2456,Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3337,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z4053 u26 26),(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,Z2049,Z2676⟩,⟨⟨(R u28 (R u12 Z533 12) 28),Z3665,(R u28 (R u12 Z533 12) 28),(R u28 (R u12 Z533 12) 28)⟩,⟨Z1571,Z4117,Z1571,Z1571⟩,Z2250,Z2800⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,Z1746,Z2378,Z2895⟩,⟨⟨(R Z1055 u69 69),Z3952,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1895,Z2479,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1456,(R Z4069 u27 27),Z1456,Z1456⟩,(R u105 Z2112 105),Z2706⟩,⟨⟨Z616,Z3722,Z616,Z616⟩,⟨Z1621,Z4133,Z1621,Z1621⟩,(R Z2299 u41 41),Z2817⟩,⟨⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1780,Z2395,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1940 70),Z2541,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3263 u123 123) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u70 Z1103 70),(R Z3973 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1949 70),Z2564⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4074 u27 27) u60 60),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2141 u41 41),Z2729⟩,⟨⟨(R Z627 u69 69),Z3739,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1634 u92 92),Z4138,(R Z1634 u92 92),(R Z1634 u92 92)⟩,(R u105 Z2307 105),Z2824⟩,⟨⟨(R u20 Z846 20),Z3901,(R u20 Z846 20),(R u20 Z846 20)⟩,Z1795,Z2404,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),Z2615⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3589,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1516,(R Z4090 u32 32),Z1516,Z1516⟩,(R Z2191 u41 41),Z2760⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u105 (R u65 Z1681 65) 105),Z4154,(R u105 (R u65 Z1681 65) 105),(R u105 (R u65 Z1681 65) 105)⟩,Z2340,Z2849⟩,⟨⟨Z939,Z3921,Z939,Z939⟩,Z1830,Z2427,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3317,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1215 u84 84),(R Z4009 u60 60),(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z2025,Z2650⟩,⟨⟨(R u12 Z478 12),Z3642,(R u12 Z478 12),(R u12 Z478 12)⟩,⟨(R (R Z1555 u27 27) u32 32),Z4106,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2223,Z2785⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1722,Z2363,Z2880⟩,⟨⟨Z1032,Z3937,Z1032,Z1032⟩,(R Z1874 u5 5),Z2461,Z3183⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3376,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1430,(R Z4058 u26 26),Z1430,Z1430⟩,Z2061,Z2685⟩,⟨⟨Z583,Z3691,Z583,Z583⟩,⟨Z1578,Z4122,Z1578,Z1578⟩,Z2260,Z2805⟩,⟨⟨Z775,Z3875,Z775,Z775⟩,Z1754,Z2383,Z2904⟩,⟨⟨(R u6 Z1067 6),Z3957,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1912 6),Z2486,Z3228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3272,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1116 7),Z3977,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1958,Z2579⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1481,Z4078,Z1481,Z1481⟩,(R u105 Z2147 105),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3757,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1638 u92 92),Z4142,(R Z1638 u92 92),(R Z1638 u92 92)⟩,(R u105 Z2315 105),Z2835⟩,⟨⟨Z878,(R Z3909 u27 27),Z878,Z878⟩,Z1800,Z2412,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1999 71),Z2619⟩,⟨⟨Z421,Z3602,Z421,Z421⟩,⟨Z1520,(R Z4094 u32 32),Z1520,Z1520⟩,Z2195,Z2765⟩,⟨⟨(R u70 Z677 70),Z3791,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1696,Z4158,Z1696,Z1696⟩,Z2345,Z2855⟩,⟨⟨(R Z948 u84 84),Z3925,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1839,Z2433,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1312,Z4013,Z1312,Z1312⟩,Z2035,(R u20 Z2657 20)⟩,⟨⟨Z516,Z3652,Z516,Z516⟩,⟨Z1563,(R Z4110 u60 60),Z1563,Z1563⟩,Z2228,Z2790⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1731,Z2368,Z2884⟩,⟨⟨Z1041,Z3941,Z1041,Z1041⟩,Z1881,Z2467,Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1439,(R Z4062 u26 26),Z1439,Z1439⟩,(R u121 (R u105 Z2098 105) 121),(R Z2696 u84 84)⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,⟨Z1583,Z4126,Z1583,Z1583⟩,(R Z2271 u76 76),Z2809⟩,⟨⟨(R Z791 u76 76),Z3879,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1769,Z2387,Z2909⟩,⟨⟨(R u6 Z1076 6),Z3961,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1921 6),(R u57 Z2496 57),Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1127 7),(R Z3985 u27 27),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1968 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1507 u26 26) u32 32),Z4082,(R (R Z1507 u26 26) u32 32),(R (R Z1507 u26 26) u32 32)⟩,Z2154,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u1 Z1647 1),Z4146,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2330,Z2839⟩,⟨⟨(R Z894 u84 84),(R Z3913 u32 32),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1820,Z2416,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3309,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1170 20),Z4001,(R u20 Z1170 20),(R u20 Z1170 20)⟩,(R u71 Z2004 71),Z2639⟩,⟨⟨(R Z446 u26 26),Z3612,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1526,(R Z4098 u32 32),Z1526,Z1526⟩,(R u105 Z2200 105),Z2770⟩,⟨⟨(R u7 Z691 7),Z3806,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1705,(R Z4162 u60 60),Z1705,Z1705⟩,Z2353,Z2859⟩,⟨⟨(R u28 (R u20 Z962 20) 28),Z3929,(R u28 (R u20 Z962 20) 28),(R u28 (R u20 Z962 20) 28)⟩,Z1848,Z2443,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3331,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4050 u26 26) u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2043,(R u20 Z2666 20)⟩,⟨⟨(R Z524 u76 76),Z3658,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1567,Z4114,Z1567,Z1567⟩,(R u12 Z2236 12),Z2794⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1743,Z2374,Z2890⟩,⟨⟨(R Z1051 u69 69),(R Z3949 u27 27),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1889,Z2473,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1451,(R Z4066 u27 27),Z1451,Z1451⟩,(R u121 (R u105 Z2106 105) 121),Z2700⟩,⟨⟨Z609,Z3718,Z609,Z609⟩,⟨Z1615,Z4130,Z1615,Z1615⟩,Z2278,Z2813⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1775,Z2392,(R u57 Z2915 57)⟩,⟨⟨(R u70 Z1089 70),Z3965,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1926,(R u57 Z2503 57),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3296,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1142 71),(R Z3989 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1976 7),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z385 1),Z3531,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1511,Z4086,Z1511,Z1511⟩,(R Z2169 u122 122),Z2756⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u65 Z1670 65),(R Z4150 u60 60),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2334,Z2844⟩,⟨⟨(R u20 Z905 20),Z3917,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1825,Z2421,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3313,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1198,Z4005,Z1198,Z1198⟩,Z2017,(R Z2645 u123 123)⟩,⟨⟨(R Z469 u76 76),Z3633,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1533,Z4102,Z1533,Z1533⟩,(R u105 Z2207 105),Z2781⟩,⟨⟨(R u7 Z701 7),Z3825,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1716,(R Z4166 u60 60),Z1716,Z1716⟩,Z2359,Z2869⟩,⟨⟨Z1019,(R Z3933 u60 60),Z1019,Z1019⟩,Z1852,Z2457,Z3179⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z4054 u26 26),(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,Z2051,Z2678⟩,⟨⟨(R u28 (R u12 Z537 12) 28),Z3670,(R u28 (R u12 Z537 12) 28),(R u28 (R u12 Z537 12) 28)⟩,⟨Z1572,Z4118,Z1572,Z1572⟩,Z2252,Z2801⟩,⟨⟨(R u12 Z746 12),Z3866,(R u12 Z746 12),(R u12 Z746 12)⟩,Z1748,Z2379,Z2896⟩,⟨⟨Z1057,(R Z3953 u32 32),Z1057,Z1057⟩,(R Z1900 u69 69),Z2482,Z3211⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3430,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1457,(R Z4070 u27 27),Z1457,Z1457⟩,Z2117,Z2712⟩,⟨⟨Z618,Z3724,Z618,Z618⟩,⟨Z1623,Z4134,Z1623,Z1623⟩,(R Z2301 u41 41),Z2819⟩,⟨⟨(R u65 Z824 65),Z3888,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1784,Z2396,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z1097 70),Z3969,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1941 70),Z2547,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z3974 u60 60),Z1105,Z1105⟩,(R u70 Z1950 70),Z2565⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3456,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1478 u125 125),(R Z4075 u27 27),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2142 u41 41),Z2730⟩,⟨⟨(R Z628 u69 69),Z3746,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1635 u92 92),Z4139,(R Z1635 u92 92),(R Z1635 u92 92)⟩,(R u105 Z2309 105),Z2829⟩,⟨⟨(R u20 Z849 20),Z3902,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1796,Z2409,(R u57 (R Z2929 u41 41) 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),Z2616⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1517,(R Z4091 u32 32),Z1517,Z1517⟩,(R Z2192 u41 41),Z2761⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u105 (R u65 Z1684 65) 105),(R Z4155 u60 60),(R u105 (R u65 Z1684 65) 105),(R u105 (R u65 Z1684 65) 105)⟩,Z2341,Z2850⟩,⟨⟨Z942,Z3922,Z942,Z942⟩,Z1831,Z2429,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u57 Z1234 57),(R Z4010 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2028,(R u20 Z2651 20)⟩,⟨⟨(R u12 Z481 12),Z3644,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨(R (R Z1556 u27 27) u32 32),Z4107,(R (R Z1556 u27 27) u32 32),(R (R Z1556 u27 27) u32 32)⟩,Z2224,Z2786⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1725,Z2365,Z2881⟩,⟨⟨Z1035,Z3938,Z1035,Z1035⟩,(R Z1875 u5 5),Z2462,Z3184⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1431,(R Z4059 u26 26),Z1431,Z1431⟩,Z2062,Z2687⟩,⟨⟨Z584,Z3696,Z584,Z584⟩,⟨Z1579,Z4123,Z1579,Z1579⟩,Z2261,Z2806⟩,⟨⟨Z781,Z3876,Z781,Z781⟩,Z1760,Z2384,Z2906⟩,⟨⟨(R u6 Z1069 6),Z3958,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1915 6),Z2487,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1118 7),Z3978,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1962 7),Z2580⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1490,Z4079,Z1490,Z1490⟩,(R u105 Z2148 105),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1639 u92 92),Z4143,(R Z1639 u92 92),(R Z1639 u92 92)⟩,(R u105 Z2320 105),Z2836⟩,⟨⟨Z880,(R Z3910 u27 27),Z880,Z880⟩,Z1801,Z2413,(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,(R u71 Z2000 71),Z2620⟩,⟨⟨(R u12 Z425 12),Z3603,(R u12 Z425 12),(R u12 Z425 12)⟩,⟨Z1522,(R Z4095 u32 32),Z1522,Z1522⟩,(R Z2196 u41 41),Z2766⟩,⟨⟨(R u70 Z679 70),Z3801,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1698,(R Z4159 u60 60),Z1698,Z1698⟩,Z2346,Z2856⟩,⟨⟨(R Z949 u84 84),Z3926,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1842,Z2434,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4014,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2038,Z2659⟩,⟨⟨Z519,Z3653,Z519,Z519⟩,⟨Z1564,Z4111,Z1564,Z1564⟩,(R u12 Z2230 12),Z2791⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1733,Z2369,Z2885⟩,⟨⟨Z1043,Z3942,Z1043,Z1043⟩,Z1883,Z2468,Z3204⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1440,(R Z4063 u27 27),Z1440,Z1440⟩,(R u121 (R u105 Z2100 105) 121),(R Z2697 u84 84)⟩,⟨⟨Z596,Z3712,Z596,Z596⟩,⟨Z1584,Z4127,Z1584,Z1584⟩,(R Z2272 u76 76),Z2810⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1772,Z2388,Z2910⟩,⟨⟨(R u6 Z1077 6),Z3962,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1923 6),(R u57 Z2497 57),Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3293,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1130 7),(R Z3986 u27 27),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1971 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1508,Z4083,Z1508,Z1508⟩,Z2156,Z2753⟩,⟨⟨(R u6 Z651 6),Z3762,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u1 Z1650 1),Z4147,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2331,Z2840⟩,⟨⟨(R Z897 u84 84),(R Z3914 u32 32),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1822,Z2418,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1176 20),Z4002,(R u20 Z1176 20),(R u20 Z1176 20)⟩,Z2005,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨Z1528,(R (R Z4099 u32 32) u60 60),Z1528,Z1528⟩,Z2201,Z2771⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1707,Z4163,Z1707,Z1707⟩,Z2356,Z2860⟩,⟨⟨(R u20 Z974 20),Z3930,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1849,Z2444,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1321 u92 92) u122 122),(R Z4051 u26 26),(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2045,Z2674⟩,⟨⟨(R u12 Z528 12),Z3661,(R u12 Z528 12),(R u12 Z528 12)⟩,⟨Z1569,Z4115,Z1569,Z1569⟩,(R u12 Z2238 12),Z2796⟩,⟨⟨(R u71 Z732 71),Z3847,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1744,Z2376,Z2891⟩,⟨⟨(R Z1053 u69 69),(R Z3950 u27 27),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1890,Z2474,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3407,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1452,(R Z4067 u27 27),Z1452,Z1452⟩,(R u121 (R u105 Z2107 105) 121),Z2701⟩,⟨⟨Z610,Z3719,Z610,Z610⟩,⟨Z1616,Z4131,Z1616,Z1616⟩,Z2285,Z2814⟩,⟨⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1777,Z2393,(R u57 Z2916 57)⟩,⟨⟨(R u70 Z1091 70),Z3966,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),(R u57 Z2505 57),Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,Z3297,Z35,Z35⟩,⟨(R u71 Z1144 71),(R Z3990 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1977 7),Z2594⟩,⟨⟨(R Z391 u41 41),Z3534,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1512,(R Z4087 u60 60),Z1512,Z1512⟩,Z2170,Z2757⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u65 Z1673 65),Z4151,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2335,Z2845⟩,⟨⟨Z911,Z3918,Z911,Z911⟩,Z1826,Z2422,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3314,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1204,Z4006,Z1204,Z1204⟩,Z2019,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z471 u76 76),Z3635,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1534,Z4103,Z1534,Z1534⟩,(R u105 Z2209 105),Z2782⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1718,Z4167,Z1718,Z1718⟩,Z2360,Z2873⟩,⟨⟨Z1022,(R Z3934 u60 60),Z1022,Z1022⟩,Z1860,Z2458,Z3180⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1373 u92 92) u123 123),(R Z4055 u26 26),(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,Z2054,Z2679⟩,⟨⟨(R u28 (R u12 Z539 12) 28),Z3675,(R u28 (R u12 Z539 12) 28),(R u28 (R u12 Z539 12) 28)⟩,⟨Z1573,Z4119,Z1573,Z1573⟩,Z2254,Z2802⟩,⟨⟨(R u12 Z752 12),Z3868,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1749,Z2380,Z2897⟩,⟨⟨(R u6 Z1060 6),(R Z3954 u32 32),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1901 u69 69),Z2483,Z3216⟩⟩,⟨⟨⟨Z315,Z3432,Z315,Z315⟩,⟨Z1462,(R Z4071 u27 27),Z1462,Z1462⟩,(R Z2138 u41 41),Z2721⟩,⟨⟨Z619,Z3733,Z619,Z619⟩,⟨Z1627,Z4135,Z1627,Z1627⟩,(R u105 Z2303 105),Z2820⟩,⟨⟨(R u65 Z830 65),Z3895,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1786,Z2398,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z1099 70),Z3970,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1944 70),Z2561,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
