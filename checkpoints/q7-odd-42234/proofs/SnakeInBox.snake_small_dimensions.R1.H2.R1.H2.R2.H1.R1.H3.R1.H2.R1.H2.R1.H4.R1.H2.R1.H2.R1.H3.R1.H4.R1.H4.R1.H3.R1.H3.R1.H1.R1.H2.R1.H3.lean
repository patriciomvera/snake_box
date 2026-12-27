import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 61030076833839) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 12214255633) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 136903762043033)) (node (node (lf 927837191354318982) (lf 544999333566283832) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (lf 125908377215173) (lf 69825498701915)) (node (node (lf 1253401) (lf 3178761) (lf 1253401) (lf 1253401)) (node (lf 4279896855820162596884) (lf 117661971955796) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 6107619411) (lf 8855486620552901755048))) (node (node (node (lf 565253) (lf 1974385) (lf 565253) (lf 565253)) (node (lf 57727112241161) (lf 15301640209) (lf 57727112241161) (lf 57727112241161)) (lf 864796144299327662) (lf 1794139)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 123710025162959)) (node (node (lf 101715631349897) (lf 3227927) (lf 101715631349897) (lf 101715631349897)) (node (lf 252231819058266134) (lf 136353804124246) (lf 252231819058266134) (lf 252231819058266134)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 123708011454621) (lf 16644087928) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 121510330671253) (lf 131407411765419))) (node (node (node (lf 79791760533807327459983364) (lf 1085498367919390896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123428) (lf 100065759117336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 51133398294557)) (node (node (lf 117110136283283) (lf 69826438225983) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 48933166964805) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558553) (lf 138553498501216) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 62129454227529)) (node (node (lf 55528894275619) (lf 12885426183) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 14564384919) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 8121131061) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 100066832859176) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 47830836371475) (lf 8389533761) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 128655746220096) (lf 3959873587) (lf 3959873587)) (lf 114912455598217) (lf 7181459523)) (node (node (lf 14832378013) (lf 1089543) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 15704506474) (lf 106115288719541) (lf 106115288719541)) (lf 114912858317001) (lf 132506789404841)) (node (node (lf 6641602578041397330052) (lf 15704342535) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472885) (lf 53332287332377) (lf 139104396091565)))) (node (node (node (node (lf 1597573) (lf 69826438291503) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 12885426193) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 136903762026697)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 69825498701903)) (node (node (lf 3246879176145877778452) (lf 3178765) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 14966841503) (lf 14630821978) (lf 14966841503) (lf 14966841503)) (lf 7084382990303170461848) (lf 6107586579) (lf 1925227))) (node (node (node (lf 1613957) (lf 132507192107217) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750325256) (lf 15704342545) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 860289795624386718) (lf 122610245001371)) (node (node (lf 29138736029715) (lf 8389369917) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 1008928926708908190)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639127) (lf 125358956118106) (lf 12416639127) (lf 12416639127)) (lf 14832738507) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 1089662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 120960574849172) (lf 129758144315562))) (node (node (node (lf 7379382255801213173892) (lf 958563) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 116558433779736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305052832) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 8523849825) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 128655343566906) (lf 132503030833321) (lf 132503030833321)) (lf 3837283095438648967176) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 131956697071716) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 57731139051561)) (node (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 95509714830349899919622172) (lf 53332287348821) (lf 139104396091627))) (node (node (node (lf 385041) (lf 7852564565) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 116559507521576) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 84023517438318590189256710) (lf 8120967233) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 12885934144) (lf 3959840787) (lf 3959840787)) (lf 128107132035209) (lf 59930430971941)) (node (node (lf 8117414157133615939732) (lf 10201636888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 138555109113976) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353743) (lf 136905372803301)) (node (node (lf 8412526040113757855876) (lf 16643981319) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 66526963769417) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335443) (lf 132507192058063) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 14227767313) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 123709622395033)) (node (node (lf 1712273) (lf 8389615707) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366442524820) (lf 138552693194836) (lf 103366442524820) (lf 103366442524820)) (lf 129207314768067) (lf 495453140528414758)) (node (node (lf 87046201075363972919820304) (lf 15301910628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9150449853405433495704) (lf 4280059004650550607940) (lf 4501501009324950700106))) (node (node (node (lf 581639) (lf 132507191877809) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 16643981329) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 16980476124) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 6510321745)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282290327) (lf 136354072559706) (lf 12282290327) (lf 12282290327)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 3615787041520735256611) (lf 11274616839) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 48934106488855) (lf 68727060930667))) (node (node (node (lf 630801) (lf 1007699) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 123709890978005)) (node (node (lf 7822230220957683957892) (lf 8523817025) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855234388183685070992) (lf 12483280954) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614661) (lf 1013430876934635680)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 128658296356966) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 66527500509225)) (node (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 53332287348809) (lf 130307900350669))) (node (node (node (lf 1433745) (lf 2040023) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 125355600674856) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 9298167940976811344076)) (node (node (lf 100615985504407) (lf 3162371) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661834789) (lf 123158724870216) (lf 33538661834789) (lf 33538661834789)) (lf 8560262138234951729288) (lf 4280131071041755430948)) (node (node (lf 4228112407) (lf 12080685108) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 132506252353737) (lf 136904835899561)) (node (node (lf 30239724216359) (lf 1032199) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401632412) (lf 119311441764553) (lf 9298240007367613317292)))) (node (node (node (node (lf 1089541) (lf 1080995317913796814) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 14630469649) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372719) (lf 8265118743802991411352)) (node (node (lf 1812127763) (lf 8523833403) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 105785658228184424664121374)) (node (node (lf 101715631349909) (lf 3260687) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 16040927463)) (node (node (lf 123705863954585) (lf 15704563818) (lf 123705863954585) (lf 123705863954585)) (lf 4501275802401721630746) (lf 4280059003001081724948) (lf 4501501008774590709802))) (node (node (node (lf 1630343) (lf 132506789224625) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 1032209) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 53332555817045)) (node (node (lf 99516071190675) (lf 139104060407996) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 105565599039546) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 123710025179345)) (node (node (lf 102815008792731) (lf 3260721) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 126458870415456) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 66527500755017)) (node (node (lf 93469629776035) (lf 12214255623) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860085) (lf 396364601467912214) (lf 68726792478797))) (node (node (node (lf 1679505) (lf 549502932790951986) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 8389599345) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 15436071014) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 99517413531813) (lf 15301640199) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 48934106505241) (lf 139104396091621))) (node (node (node (lf 1695879) (lf 1761463) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 7895918115861830975622) (lf 3227907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 131954818023496) (lf 33538661720085) (lf 33538661720085)) (lf 58829979623499) (lf 4280131071041755185188)) (node (node (lf 10805829783) (lf 12885426181) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 5839167571) (lf 132506789159081)) (node (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 136904298930391) (lf 69826572574823))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438324303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 12215001142) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956087) (lf 123709622493385)) (node (node (lf 139273) (lf 16712016089) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 105565196386356) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 31337759301641) (lf 3211529) (lf 31337759301641) (lf 31337759301641)) (node (lf 4279914870218672078868) (lf 119860995244116) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 129206509478091) (lf 129757943210180)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 5839151171) (lf 9150634525732254580904))) (node (node (node (lf 1122437) (lf 62129856946257) (lf 1122437) (lf 1122437)) (node (lf 2066251531580122365960) (lf 15302008932) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 864796144299327646) (lf 122610379350219)) (node (node (lf 10403111059) (lf 8389566573) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 123710025162911)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 279253966913847318) (lf 138552827412566) (lf 279253966913847318) (lf 279253966913847318)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 123708011454617) (lf 16912449541) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 120960776315076) (lf 130857723322570))) (node (node (node (lf 79791760605864921497911300) (lf 1085498367650955440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 102264782405656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 572024230268092478) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 123157785346106) (lf 132503030849705) (lf 132503030849705)) (lf 48933166964745) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 15033417824) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 62129454227497)) (node (node (lf 29140078370853) (lf 12886007872) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 122609976533143) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 8389566565) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 123709890928845)) (node (node (lf 47832446984211) (lf 8389402689) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 131954281152576) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 136355548954736) (lf 101717107974313) (lf 101717107974313)) (lf 123709085573325) (lf 136904835915977)) (node (node (lf 8412490009117514285188) (lf 15704580202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472877) (lf 66526426865737) (lf 139104127590605)))) (node (node (node (node (lf 1204359) (lf 132507192090855) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12886089792) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 1187977) (lf 136904768684216) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 3246879172297385738248) (lf 3195149) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 101716973625493) (lf 128657088397396) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 15033171973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594024) (lf 1744981) (lf 61030211084387))) (node (node (node (lf 73735) (lf 132507192107185) (lf 73735) (lf 73735)) (node (lf 3837174995301750308872) (lf 15704662122) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1581121) (lf 122060556427466)) (node (node (lf 46730922074131) (lf 68726792364093) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 1008928926440472734)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 62129454243941)) (node (node (lf 8265006124671624741008) (lf 1187975) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103366643761306) (lf 990910679573102740) (lf 130857655943338))) (node (node (node (lf 7379454313395251101828) (lf 958547) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 869299194036617376) (lf 68725718556749)) (node (node (lf 6641530511650192507012) (lf 8523849793) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 131953878499386) (lf 132504104607917) (lf 132504104607917)) (lf 3837319124235667931144) (lf 1013431976714764448)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 136354743648356) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 66528037642313)) (node (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187765) (lf 48934106603593) (lf 132507057873101))) (node (node (node (lf 647185) (lf 7852564533) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 117659019165736) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 7584096321) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 57731139018789)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 16644030584) (lf 106115288719513) (lf 106115288719513)) (lf 123709085556937) (lf 132506789388489)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 66526963769369) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597587) (lf 132507192058031) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 14228267092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 136904298930329)) (node (node (lf 1204243) (lf 8389615675) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 101715094462613) (lf 3162383) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167217803412) (lf 14228111444) (lf 101167217803412) (lf 101167217803412)) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 106113677910173) (lf 15435874309) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 3394597273064513765396) (lf 4501501009324950700074))) (node (node (node (lf 1122439) (lf 132507057856721) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 16644186232) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421857) (lf 120960977551514)) (node (node (lf 46732801155093) (lf 16980476092) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 138553095848026) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 66528037642343)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 47834326425623) (lf 68726792478821))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 123709890977997)) (node (node (lf 7822230220957885309060) (lf 8523751521) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125765) (lf 6913040483)) (node (node (lf 4093878293) (lf 3178857) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 108807751488355205487591464)) (node (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 66526963769431) (lf 130307900350637))) (node (node (node (lf 1695889) (lf 2039991) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834773) (lf 125357748158536) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443769480) (lf 3984965149814424109092)) (node (node (lf 6375596055) (lf 12214255621) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 8265082710607389065360) (lf 128108474212521)) (node (node (lf 56628003282983) (lf 1106046) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 136903762043093) (lf 1957999)))) (node (node (node (node (lf 73733) (lf 1080995317913796782) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 9150593986187843240088)) (node (node (lf 3422740499) (lf 8255266907) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 12080627764) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 119307817394325) (lf 3326223) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772698647) (lf 126458199326806) (lf 31339772698647) (lf 31339772698647)) (lf 5167996997) (lf 131407277777063)) (node (node (lf 123708011454623) (lf 16107044869) (lf 123708011454623) (lf 123708011454623)) (lf 4501284809600976371738) (lf 4280059004650550493204) (lf 131407546245323))) (node (node (node (lf 1122313) (lf 1085498367919587536) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 1187966) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 68725987057755)) (node (node (lf 117108257235091) (lf 8523735135) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 109963645616186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8486466157489772093574) (lf 123710025179297)) (node (node (lf 120407194837147) (lf 3178809) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 128657893703776) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 66527500754985)) (node (node (lf 1351717) (lf 12214919222) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 423386749323493398) (lf 68726792478765))) (node (node (node (lf 1286277) (lf 8389599349) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 138548666662936) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 8389599329) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (lf 128106595147913) (lf 7181492323)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 131957099724906) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 128108608659625)) (node (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021021) (lf 66526426882073) (lf 132507057823949))) (node (node (node (lf 1433759) (lf 136354878636214) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 7896026202252887867526) (lf 3293443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2213861519564692815892) (lf 136352864600136) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 12819112095) (lf 12885991488) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 6107603027) (lf 136904835670185)) (node (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244511) (lf 123709622509721) (lf 62129856897103))))) (node (node (node (node (node (lf 1204357) (lf 69826438324271) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 136904298930389)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 48932092846103) (lf 3227913) (lf 48932092846103) (lf 48932092846103)) (node (lf 4279914871868140847124) (lf 123159530176596) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 5839151123) (lf 9150666052579047833768))) (node (node (node (lf 1220741) (lf 62129856946225) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325284) (lf 15435874321) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 864796144299262110) (lf 122610379350171)) (node (node (lf 84672462880915) (lf 8389501021) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 279253416822489110) (lf 14362329174) (lf 279253416822489110) (lf 279253416822489110)) (lf 14027432139) (lf 15503777959)) (node (node (lf 7084274890716363292816) (lf 16912523388) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637226) (lf 120960776315028) (lf 130857723322538))) (node (node (node (lf 110512261243017) (lf 1085497268139327664) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 105563317338136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194305118384) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 8523849849) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (lf 3837319128084159971396) (lf 123709622460577)) (node (node (lf 120407194820755) (lf 3342663) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772715033) (lf 126459138850916) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 66527500738633)) (node (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 999917878962077846) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 8389566549) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 105564391079976) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 47832447049751) (lf 8121098337) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 136352327729216) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1876069)) (node (node (lf 14832345237) (lf 1089553) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (lf 123709085573321) (lf 136904835915945)) (node (node (lf 8412526037914533249156) (lf 16107044871) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472861) (lf 48933972287513) (lf 139104127590573)))) (node (node (node (node (lf 1335431) (lf 132507192090831) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 13422362641) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 136903762026649)) (node (node (lf 1319057) (lf 8523849851) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 69825364451415)) (node (node (lf 3246879176145877778440) (lf 3244301) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 1892455)) (node (node (lf 1318945) (lf 15033475168) (lf 1318945) (lf 1318945)) (lf 9150449853405433594008) (lf 51133264076869) (lf 61030211084331))) (node (node (node (lf 188423) (lf 132507192074449) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 16107044881) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260897) (lf 999920078253801626)) (node (node (lf 46732801122323) (lf 4612235521360850026556) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 1004422578034032798)) (node (node (lf 7969822190145161560200) (lf 3162407) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292327) (lf 128657491050586) (lf 12819292327) (lf 12819292327)) (lf 14027432133) (lf 66527500755045)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 1761367) (lf 1941613))) (node (node (node (lf 237585) (lf 958515) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 68725718556701)) (node (node (lf 7822122132367603810436) (lf 8523817073) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 136351925076026) (lf 132504104607913) (lf 132504104607913)) (lf 3837319128084159971336) (lf 1013431976714698912)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542169) (lf 138553766936676) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 66528037642281)) (node (node (lf 95119098552483) (lf 14362001415) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 66526426882133) (lf 132507057873069))) (node (node (node (lf 9961593105864873607174) (lf 7852433461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 119858042454056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 100615582834835) (lf 14167666970339222224960) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 16912466044) (lf 136902151184567) (lf 136902151184567)) (lf 132505178579145) (lf 132506789388457)) (node (node (lf 30239321546787) (lf 16912449543) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401697964) (lf 66526426767385) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 14362001425) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405487) (lf 136903761928345)) (node (node (lf 1543675923) (lf 8523833451) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366241058964) (lf 119861129461846) (lf 103366241058964) (lf 103366241058964)) (lf 1053955576194228418) (lf 495453140528185382)) (node (node (lf 123705863954589) (lf 15436128358) (lf 123705863954589) (lf 123705863954589)) (lf 4501284810151336230954) (lf 4280059004650550607892) (lf 4058770143806306730026))) (node (node (node (lf 1237127) (lf 132507057856689) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 16912449553) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 122060489179290)) (node (node (lf 46732801187861) (lf 16980345020) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 14630764634) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 62129454243913)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 423386749323591750) (lf 59930565189709))) (node (node (node (lf 9887797121271134814212) (lf 811059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 128653061865496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 3615931174303144902723) (lf 139103322218715)) (node (node (lf 1237015) (lf 8523751489) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 116561118134336) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 7181475939)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 136354877866086) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 125905692565667) (lf 15033171975) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 53332287348761) (lf 139104127639757))) (node (node (node (lf 1302663) (lf 1892567) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 128654135607336) (lf 4094009387) (lf 4094009387)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 126457259802696) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443753096) (lf 4280113054993776934948)) (node (node (lf 6375858207) (lf 12214902838) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 8855378520966094717072) (lf 136905372803273)) (node (node (lf 56628540153895) (lf 10200743953) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808193998979228) (lf 119311441764505) (lf 62129856929895)))) (node (node (node (node (lf 172037) (lf 1080995317645164718) (lf 172037) (lf 172037)) (node (lf 31338833174565) (lf 15033171985) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 9150562459341049888920)) (node (node (lf 5570224147) (lf 8255266875) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 279253966913945638) (lf 128657222615126) (lf 279253966913945638) (lf 279253966913945638)) (lf 6241755211) (lf 15638257863)) (node (node (lf 106113677893785) (lf 16107217008) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 121510599237829) (lf 131407546245291))) (node (node (node (lf 40134926082057) (lf 1085498367919587504) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 106115557171361) (lf 51133398294605)) (node (node (lf 99516339626131) (lf 8523735103) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489704943750) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 57731273269289)) (node (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 423386199232135190) (lf 68727060930661))) (node (node (node (lf 1679493) (lf 8121131109) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 10201579544) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 8389599297) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (lf 119311039013061) (lf 6913024067)) (node (node (lf 10805813397) (lf 3178881) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 136355146301546) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192777) (lf 136905372803303)) (node (node (lf 125906229469349) (lf 15435874311) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138605) (lf 53332287332425) (lf 132507057823917))) (node (node (node (lf 1695903) (lf 2039929) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 11275321384) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 1826911)) (node (node (lf 7896026205551489900678) (lf 3326211) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4279914871868140961828) (lf 138551887888456) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 5704933443) (lf 9150666052579048063176)) (node (node (lf 88859811084653856798556166) (lf 12080021521) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956091) (lf 136903762043081) (lf 69826438324327))))) (node (node (node (node (node (lf 1335429) (lf 69826438291535) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 123709622493337)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 3246771085906328846344) (lf 3260681) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 6107586627) (lf 9150666052578913616040))) (node (node (node (lf 1351813) (lf 132507192107241) (lf 1351813) (lf 1351813)) (node (lf 3837174991453258285064) (lf 15436226662) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 864796144030826654) (lf 121510733373595)) (node (node (lf 1220629) (lf 8389500989) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308727) (lf 123159932829786) (lf 12819308727) (lf 12819308727)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 8264866511433774596240) (lf 1032197) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637210) (lf 118761551593620) (lf 1071986469458493610))) (node (node (node (lf 6198790635083801870468) (lf 1007733) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 109961363914776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118368) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 8523849841) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 3246987285079943315464) (lf 1013431976714764496)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 128658162139236) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 66527500738601)) (node (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 1777753) (lf 132507057873125))) (node (node (node (lf 253969) (lf 8389566517) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 109962437656616) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 84022336846697872777953286) (lf 8121098305) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 138551351017536) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 59930430971973)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 16107159664) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595529) (lf 128108608430249)) (node (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 66526426865689) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597575) (lf 132507192090799) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 13422960712) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 136904298930377)) (node (node (lf 1450129) (lf 8389615723) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 52232909938719)) (node (node (lf 3246879176145877762056) (lf 3260685) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 103366442524836) (lf 136353669906516) (lf 103366442524836) (lf 103366442524836)) (lf 129207314800843) (lf 495453140528414790)) (node (node (lf 53330676293657) (lf 15301640197) (lf 53330676293657) (lf 53330676293657)) (lf 9150418326558640242840) (lf 48933972254741) (lf 59930565173291))) (node (node (node (lf 319495) (lf 132507192074417) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 16107315312) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 122060556427418)) (node (node (lf 29139004497941) (lf 139104127525053) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 1843297)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 12819292311) (lf 131956025983066) (lf 12819292311) (lf 12819292311)) (lf 14832771277) (lf 57731273498697)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 52232775721031) (lf 62129722712165))) (node (node (node (lf 368657) (lf 1007715) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 123155503644696) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 105181121531399715726917660)) (node (node (lf 7822230218758660702340) (lf 8523817057) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7084346957107568115856) (lf 138550948364346) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3837319128084159954952) (lf 1013431976446263456)) (node (node (lf 981886983952629915) (lf 3318163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023605) (lf 15301853284) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 62129453998121)) (node (node (lf 99517145063587) (lf 14362402902) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 48934106603545) (lf 139104127639781))) (node (node (node (lf 1302673) (lf 2040039) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 123156577386536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 14167657960940944228416) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579221) (lf 119860189937736) (lf 31339638579221) (lf 31339638579221)) (lf 8560226109437932765320) (lf 4280131071041755430980)) (node (node (lf 2080595991) (lf 12080021509) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 132506252353741) (lf 136904835899593)) (node (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697948) (lf 123709622509781) (lf 9298226494919463764140)))) (node (node (node (node (lf 873787397950718084) (lf 131407411994799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 14362484822) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405471) (lf 9150593986187843240136)) (node (node (lf 3422724115) (lf 8523833435) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 101715094462601) (lf 3244303) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 495452590436827174)) (node (node (lf 106113677910169) (lf 15704342533) (lf 106113677910169) (lf 106113677910169)) (lf 4501284810151336230938) (lf 4280040988602572242964) (lf 4501501009324950503466))) (node (node (node (lf 1368199) (lf 132507057660081) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 139104060407996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 12214845494) (lf 62125695672361) (lf 62125695672361)) (lf 8486430125394151096454) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558581) (lf 125359358771296) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 62129454243881)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 423386749323591702) (lf 59930565189677))) (node (node (node (lf 1286289) (lf 679987) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 131951596797976) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 30238247673875) (lf 8523620417) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827363070096) (lf 117660629778496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 138553901154406) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 125906229436579) (lf 15033491552) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 66526426882121) (lf 139104127639725))) (node (node (node (lf 1433735) (lf 1892535) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 131952670539816) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 128656283091016) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 4280131069392286416932)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 8855446076609906966672) (lf 136905372803241)) (node (node (lf 56628540137507) (lf 10201735192) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 123709622509769) (lf 69826572574827)))) (node (node (node (node (lf 303109) (lf 1076488969238724782) (lf 303109) (lf 303109)) (node (lf 31338833174537) (lf 15033573472) (lf 31338833174537) (lf 31338833174537)) (lf 105015911309471) (lf 9150593986187843141784)) (node (node (lf 10134659219) (lf 8255135803) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 119309428007061) (lf 3211543) (lf 119309428007061) (lf 119309428007061)) (node (lf 279253966913945622) (lf 131955757547606) (lf 279253966913945622) (lf 279253966913945622)) (lf 7315497035) (lf 15638257831)) (node (node (lf 123705863938201) (lf 16643981317) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 119311307415701) (lf 130307900137643))) (node (node (node (lf 79790579942186610048679940) (lf 8892402629997261095088) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 68725718605909)) (node (node (lf 117108525670547) (lf 8523604031) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558569) (lf 136354475212896) (lf 35737953558569) (lf 35737953558569)) (lf 7449731147) (lf 66528037642341)) (node (node (lf 55528088969251) (lf 12483354682) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 14967054551) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 8121131093) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 98967321215016) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 8389533793) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 12684894365) (lf 3211649) (lf 12684894365) (lf 12684894365)) (node (lf 94300641436780481776779288) (lf 138554169589866) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 101553901350691461298487312) (lf 132506789404873)) (node (node (lf 125906229502117) (lf 15436144742) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138589) (lf 66526963769429) (lf 139104396091597))) (node (node (node (lf 1695919) (lf 8121032793) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 100067638165556) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4279914871868140961812) (lf 13422805064) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 5704933395) (lf 9150666052579048063144)) (node (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 119311441666201) (lf 61030076833871))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a64628a3a88d311a43774ce787f20c7a672c1f50e25338e2be857f1741338636a87b508da1bba66fc0a70625337644e8b8a99b7217436a87af0e7e1bba47ac95b11e9242e485806c99b3123c2dc479981be0c8228fc2d9063d13f63cc87930a3e13f266bc0af05fd30ce0598c3299ab0d3c16d83b11725334e2bd86390b212426484805499a3071c5f74ccf8af23336059859491e71d1466148f191e623c2665c4990b6933261a98bf6998f02cc17f4cc58f66330e23586ee99831b5465fc7b30ddd0fbe22c852709150fb61f7805f07d930b665e8c170fbe30b265ec8b5116619bc62a4cbb8da61b545aa880b16b9315e2b78c56982f0f9460b4cb98a6214b43814cb3996632de33487e3116132ce6178cb2996b068433586ca996722c4459866b182d32c65e88512995f14dc032866b0fdd32b6299848499572cdc2fc8b18995332a457885f915d932a62fe860f162d329e299848a994b02340488a17143e17e43674ca390e2261c50b8b25162a234c4648b1f19362c8a650caff0e922d3a64ccc950fc61f9464c4c9f945e234c51d4c9d8e52009c014897f0e921c1c4c84c9b992a1f843ef8c999762019464bc3e51169325645888b307c62ec2649c351007a043a648cb250be62c4a647cc8d15ea1d245394c8d8e5e1cc45334bb18cc22ec2645c5510a8a210a644c381034604aa643c6110d9d32161f08310990718dc2cc4c818d421b1a623c1610a6e311a63fc2cd088931f6161884298f70ab41234c79908a31de151883a98eb0a2c0324c7383fe091262ec7ad0e05266e144806492e722d4459831102ca2e5a4b1c1f51237100c18e46f989321c4a082c973133e04141aa896f12c6269a082c91b12e6267c08289a718ba25bc43088cd119e231437c899a98bb25cc4d3899f12c7233446788c51336262c4b189a2987b07743b687048df31be44d1898b12c625bc00f801d0cca30f445a496392c6006462e86690cd60194630c7e118bf0f9c4594c5d92c6006445a88b107d20f9c62e4c2b89321c3a48dc9851236317c4b9899f06aa2184615491b930a246c62f496b8b420c5248dc10512e6267c4b78c6112f20d244c28963003a006c00c88751326269c48d896b021e0dd40c68c7313460f8445988b5089a0c4429b82c702ca0192639c973118a267a638c3751875309e1ba8c2698bb1f7c0324c2987960c3a48dc1f5185123fe03688ff123525ce62e80df10e625ca637c3b9072d2fd64338bf498db264c604898e98d7215c2cb4c4d88ae12da082cc4d020931a61eb88b698c705241d64105930a31744cf8c63020a25e260ac3d1116926063ed8064820b269c2f5898b0bda25f460a85e71302041443c8973185625bc46289a318cf1994632c3e11169318e62e899f18c323444d34c5f90f225ca62ec87113093026010801f1811316e240870298b31f7c4224c578fb6211262ac7df188d314e3fc8c518da61c3a627c499186f1b4c38946f9986e2602379c6f310921be2626c0df12e6176c439899e98970aac0404c498d22200c4614c1590ba30544c74c478fc20192622c7fd0e2d310e3318c4188fa168a492c2e10639166e4ac89248b27164c425859a987f0f441d34c3d875e0bea61dc2cd089530e61eb83a6986f008400e8c32986b120c0324c338af2165a618c4770b4530be3f2806498531cec6144c2d8cda22c2615c01f003a0b641804c29803e006c1134c27859a1132612c8610601308e28886349843007c00e82fa983f19443174c1d8706306e1668246983319f44614c1787c6019260ac5f710be216c4c089a31827120433285a2982307741874c0f90ba2202606c85d0de9302e24b870e98131b4c37a492f92ae24ba182c86d06010bee17d884d0609301e3b5848109e930161bc844c98071f3c4594543893a16d42a1870e9803123c2da494392ae250a5ffc85f11012ff61b08bfb87c211325fcc3e111652fde430888097eb0b6c1dc82fc97e70b6419c830097e314cc0324bef90d211ac37a4bed8da61bc25f5c3dd00c92fa644d8be78af621625e8c52917a12f9638387050a6a1f740324be38e0e1c1429a848497c309a43d54bdf90161eaa5eec6d50f661e425edc52b050201925ecc7f516712f5e295863297ab07d43884bd38c562f4629588b0979f1ebc3774bcd83ee07e45c7cb8f00052f2e0538594979306ec3844bc7814e0c025e2c88d16852f0e1d381890c5d2f060a4862e977f037c18f4bbd83ea0c725ddc0df0b6d2ee65cb88b2976f11ac5dac5cb0b212ece38487030ee207825cfc00303922e7a5d8c65f00c92ebe1ed8b96975b0f6c1ec806497571e943d5828d0a5601925d4c2ab0371245644b8b429217245447bc05511ee242a5d3c7f50e2123c64788002974b14443d44ba3815a02d45d0c003173f0154478895912112e7639f86f097370a041d24b998b6a123c22e4b978fae1f540324b9587960e9a5c9c86105f92e46251850b08b92e3e03688f512b624525c6c91500d92e2e1708858971311643d14b878182169a5c2c1cf06252e0e2408b81818e169a5bfc34f153d2df6584873316192dee5bc8b170bd22bb25bcc5d30bae2bc25bbcb75153e0d3c53f4b75867a0d0c5414b7396e62d2c5aa872b16c52dce5b98b450e662d225b9c72d0e7e2d4a5b7cb6f16e22c042e98b0496e3177c2e68b1696df2c3c59085c9167d) (ReplayFast.packedGroup 6 0x199450f8a2b11ae282a67ac091011e01c40398d751ab22112515c6770cca287c4698a2f1456286c34088971186023c04683f719ea34742254a2b8122023c3f988411ae61f2451387fd145533d6047808d19e9374e2c08d5c8cef32944b18091011a015c02c86cf0ced374639a870e9a73176469c4dcf8b0219fc2e985b49b9b327c50f4dcb8ba212646e2c55d0989370e1eb88b29b531a342da4da78d9e19ca698c5130f51329650d896300ae01646d386af1a62285c65285ef146619e431b85c70bde284c2fb8a0f0bf627dc6d4857b1b8637145114dc983ba1d6c3834dc5947637146e3c8cd145d37165fe8091011e1f646d988449b87171c6954dc190d234aa6dfc341063d34c66988a331b4e184c4fb8a1b0b02171c51d868d1a712fee047808d06f22fea6dec2db05fd34c650d8d310d1a28ea6ddc76b108936e61d788b29b6f1b543784db58eb61c0a48bc91700d936c624c85b89a63369c50d8a3b112e34c46d485c7119a23444628a2f141628dc6d88db38e5222026d8c091011e02344228d75115e1fcc2248daf87ee230a6a2c7550e0534c651d8da70b8e0244047808d066a34c43328a1317fa27dc3088a0f119a23445178a0b089a22bc1f0884513fe0d4c4fd87611a892ff61ad834906aa282c5018bfd13fd36b606f8d329b57171c4404da990b6217c51b86651425369e50d805700b219cc50f8da5146618242f98a0f142e160433f886f0b8e332c5134da59b3e28ea6d1c3e11b431f644594d9f919e287a6cec5810b6d366e2c0867f0b6d366600981491a15365e0dd86f09b2b16045dd4d9391260ee44564d91911e22b26c7c1c7044d361e0fa832092c7361c4b1807300de1aac32886ac9b0f28ec6c38a37118a359a6c6c03d044d362e40e87a29b13031c0964d8792c601cc037865b0cca1aa26c2c7f51b071b6c3874d8187620bf26bfc3af1afb0b6417e4d7b83ea0892691c48f1a4535de060831487170e2c063839099f321ac0e38bec92c7258c67c8d77143d35e60e386f49aef28ec4678d669aeb024404788429ae70244047875d108535c63ab881c9adf1eb43774d6d81660c026b5c7290ede1dec51189fb1ad31b4c5ea4cf992c633e46b3c8711465359605985e508d6164a6b1c2d910b135860598d5f8bca16526adc46b0bca16426abc8691aab071c17e4d4988d61bca6a3c1c70de533e631b8a131a8e28ec4b1869b143615ec44b8d4913fe1acc4688a0b1aaa280c19e82d91aae27dc42f8cf90bc6283c4668a2f1ab61d7c3b58a271446357636988589ab70244047808b00e601c42798845108612b46acc7c9103d33e6048808f011a220439488cd145e211445787d9089a288c1c08cf89aaf217c6ab4d5590be18dc6aa89f71aaf179c6664d55811a022c6a9c0f506d604aa6a6c85f1a9d35265098d471476217c047808d1a92280c6a688d1119a282c51783e1184e22cc22689fb0fb20ddc51189f71aa31d1c6a7c5e711013536047808d066a0d0c5fd8a0a9a97029c2cc4d4997fa23445054bfd811e02345fe4d4792c6016402b867b0d3619e24b1c07300de28ec35586ad0d6619544b18a37118a28ca6a2cd41144d350e22f85909a8315e46654d31918a28da4b1ca13011634c40468963025627dc50b85cf0af234f633e8d3990e62eec5014963942e284c33e8637066a34e44ff8d3d13ee0dcc1c38385140627ec50582d910de289c4b18a3a9a7f071c1804d3d9a7234b44ff4d398af221cc1bf8a0313ee34de06f85cf0b6d333e43685c9199d34c606a8a13142e15e433e8d31142618dc33e8d3713fe21b450b8d3913ee34ee2e78cce9a7327fc046808b00ae259c69c80ed06e603440964d3981aa0234045806f1356280c07f82d9013e04b419a838713f60c840fa8d049a6f0234045806f135634dc69c8a3310e603f41bf812c9a73035469a8a169a6f035450b806f1356027c07f8873146634d62e68d338af216da696c5cf1a5934c651985cd0b6d34be0538d189a5b21b46674d2b88d61642694c3af05f9349e3d986f09a4b15e42c84d238fe61c3a690c6371a31347e36a87af0de134761b68a029a37117c2cb4d198af2165268bc2e11a2b15e442c4d138caa22d2688c6ad0d9934362bd8594973b21745ce4d0b8a2a18d2479c85d11e5342624c8d078ffa1c3a682c86f144d33ee2bc86470b2933be5158cef1466341468486d5037633ec4fd81c713fe282c2e38d0b014e343450b8d0713ee183430a8a13141e21a42bc846b0b2d341e50589fb1a16029c6868a1706ae341c687c0df10e6280a686c5c70bf217f43008a1f141e27dc0c7803d06ae043a685c1bb0625342667788871465341e2e3810b021200f40c78a0f0c1e287a682ccef146634141c1837913f6071c4ff4d05945606ec36a8cef146633ec4fd81c713fe30a4681c08f011a01c4037844b1a0321cc2144cff81be33f6170831e99f7023c045823f049207ac39487770eca28bc5d38a2699f31d1c4fd4cef8b8e33bc67bca0b19e7234451d4cef837628ac6758cef13f6217436a808f011a022c679833506ea0da444089ff14061ca416c824303d60c7451d8cf587ee102422483d1140d33ce047808d011608fc12481eb0e52220422683e113fe0cf45018a3b0412289c678c7fd0e2133be42e808f011a071c3a389ff07c2220419a844c99db0d842264ceb946e)) (q (ReplayFast.packedGroup 6 0x22d46148e230a6e07640324eb789323a3a75ac7c911653aa61e88c4708993a160ce844c9cbb155c2a488429c9720f42a588449c8b143c40a87a29c872eec5244e33808a13ca629c50f0ab12df671982cd058e2c345be8ea91426260c47288d9160a2c441e88e8496fb38cc1668c5316122df475a8b0f1cba2baa719ca13130638cc4378b13161e233446288cf1c962c32719cc530e52284c4c18b091d6a2bac7228e5d161e2df475c83811c8615c4719884508920f3c3f44e4394262c1475b8e429d73284c4c1844508960f447198b1111b62c1272ecc530e52284c4c183831cba222c5888b130c1e39364648b049c8b2c2475a8aeb18a61ca472689cb1426260c583872d161e0e0c740888b0c1e391275bc8db07a22c4275acc530e52284c4c187350e721cbc5868b0f160e0b341c18445079e0f3403287e919722112759c04502593ac60ed82489d5f1a345814ead83b61c12755c155088d3aa64378b0e9d4f09641584ea58fa21e8c29387029c6b056c1d34e3183060e9a629ce3115d6314c5878b131c6a0cd41c0837514922a1c2f68bf69d4716045804ea18ade1b32623c8b3188e22d274fc7cb0f9a019274ec2610749244e489806c9d37140c3d14e99850209b26c1c4991b050a6e14d829906393a5e05783c705fd3a560da83a49d1f1a34734c5810b6938be31d8b0298a738c47268aa31396284c4c183831cba2c446298b131c5e3a3c58682cd088a112c1d783cb150e232458281a31492012419d8e689d271b144224e91907a14c44214e2f90c6219c7174e8f9626260c50983831cba3a364638b109d1705f42254c5390e22c047188aeb0ee21d943bb8b0716122c3424c8c53162539b616c80df1cd939761e888b3116a111422382870a6e05840324e4b96222c141e88e5d116538c6718833507062c3c1c08375150e392c58682cd0ef221845248b131102284c4c185eb160a15c44228e5d1d1323145884e5d87a23154728c1a10891392e7188383161e233458948f591ea000a721ce5d0891390609c83a69c6339345518e4b1c821dcc7168a871c86292419d8e51059a2c34718888b0c1e39f658988d3160938c65878e311cf139467268aa31c8238b45438e4314920cec72587731426260c222844b07a20f3c1e68b1100ca219c23f8e79161e222c30787030e0e39240d387d103a20eb403d826c9c8739345518e411c5a2a1c72585ad1d022c3c7218e311d0539067268aa31c9639045248e511cf93a1670b88b49ca3390472689cb1426260c437877b11162c4c3078b051c8a0b344698b0c9c8b111422583cb079e0f3472481a7075a01ec7398e51048139064c18e81161e3a141668b0d1cee01147208e449c8701144c18b6f1c82390a743c3d111653a167408b0f1c9a2a8c72585ad088a112c1e581a3150e37b45b78e83867a2202740c77b1cff18544454e7d961e38c42ed8e7b8692220273cc5db110139de4728b049c8318440d1812d1c82111a73ac0a102ae0342739c1b503cd39c602281229cdf06dc1d24e6d86760c82735c0450c2a04aa734c2d90492399e0dd82fc9ccb037c5244e63808a13d2720c09f1c81398613e83a49cbf07dc36f87109cbb39241d34e5b84d20e9272cc1bb1725395e23a87029cab0f2c2234e4b9c9e392a729c45f0de939460db82189c9f21c45804e4d86d221cc725cb0f1c6a2c4a719c571034238ca724c17702aa069a723c19b028e062a722c045034618440954e43961e2c042e38b6f0bb629240228c889c7738ec3874e4187960f3c0684e3f8a1a117271ec581160538ee42985b89c7315c44214e378f961e8a71ac8cd118a2c3458882cd07a21112719c7e9108938c642e88611c5f2c1c5438e2d83ba30a2715c47f0e0538a60f580d5066526061d683a502b22eaa3f4c7dd13011f9e3f380630fd1389e36987f90e2138961708409072d388e030805f0fd5388632d88b51c3f18bc315828d02b22f44032442390963872210c42300f6108270ec0df1c3717642dc4e198cde19b40324e178cd219ac0324e1580c2018c1f54e138b923492708c313061e058c0664e0f8db621625f1cbe31c1b00a43834e0b8a6215ca704c6d31985381e36d87109c0b0fe418e4e038376089a700c1d10e0937fe43485909bfb0b845de4dfb88d637e601e84ca989700dc6254df7913e21626fac0250052169a6f9c5dd0af634aa6f8c28507d537be16d82d9153937b6436886b160d37ae39786ee9bd3160442c4de78da61b545a84de582b218ca6f1c1c70de137866ef8acc922725644894ddf85b621626eec4590a29376e012816318a9376624c867f0b69356601280290b5133d603680e7123225544914c9f85b60bf202bc0570cee195450f8cf5193d2fee5fd89fe99eb19dc02b865b1426356432a8a1f0b9221bc5138a3b19ea1a143ba8d41141d015e33b8a3700ae194450f88c91475375e16c8bbe9bab1dd45154dd188be1bba6d3c72b0ddd343e24c8dd080af35644378a2712c60244046805700b2284c33d85790d9e171c309860f13ee283c24c8d0f0b712ede2bc8bb69b4b21a46614d59942e35646b34d75838e2fca6b9c6d30e6235e26accceb147619dc32a8d9e9a3b0ec46ab4ca58702110a33bc9630122023402b8059194a19dc6d34a2b8122022c4d5807309e613d423984bc8cef28ac51986770cca3692515ca3b0cee) (ReplayFast.packedGroup 6 0x21dc5394f57881a102c4854f55934228cc7a58b5c9ea704d45d04f51935228ec5b08f4b15d13d3e2ae84cc9e9b1b5442c4f4b9e8219bc3368f49972e305c4594f47966e2c6433f8b289437286c007800b001a24ca7a2c87314fd3d0e44c889f16693d0645888b507ca2e5a79fcbd108ba14d429988b09e7b191479dc46d0b213ce679c8359069e297a79cca6506a62a0a79bcf37068e0d4c53f4f3794be0cf453049eb876227aa79ac899112e2b02798cf311e662c9c3468b169e671a043428b149e632d0c592867f16693cbe12d87a69e5b15242a984f29e5709a44c04f29936623744df4f2781920f7c1884f2581be16ea791cf2314c20d745204f2386920d1c51e4f21955e1ecc5554f1f969e1d1c53e4f1d82fa069a78dc7e900ca120c3844f1985520ab40dc4f1784d23a7c3d24f159d3e1e8a789c07f0a9e1eac4f1826a9e23224c4478ac89e1f154c2a7845c9e1b061c07e4f0b8bb22eea784c553097933c636d8cf09e0f0ff42048a9e9e0b3bfc781cb610f662d3a780c18302953bfe5b08efd169d32fe6f38cbe9dfb1b543774ee99dd22d6c3d98b489c1b009c7064ce5969e29f45ac8ab70da6339277dc557103a3be603d86aa9def009c01283129deb01e403a86aa9de7224c4468ad09de3061c07c4eef88fa13b276ec47309d93b5e76e8ed69ddb061c07f4bd997b22cea775c7430e9a2d2a025c08b00950d5e1ab8a61068228f21abc357067e2902774c7b10f7a2d1a773caab1ce629fa772ca4d01be2a9a76ecedd162e176c5274ee38b4e05942d14c3f92c6196461f4ee185a20a1c76fc27b0f493b762e985eb14953b6e4db85d3138d3b6622c84771da12fa60088be89daf2cfc59085d514b13b565468a890ba62a5a769c061029516ce2d983209da31e8c4f187f09d9b1c244efc1b513bd39ce0e38bf4987f188c32e89e300c92fa606089f386260c4414481e293df14442848623090e168a4f5c2db069635524f3c51108b9278e3d182810f55277e13e81e093b70b841fc833f177907160e28bec93af21a45f449d390d23b324e5c5cb1a81005e4ce8016938f261c4e549c39306271a4dfc97b138526ee4ba89ba934b26944df49b7931a26da4d9c9a1136526be4d489ae935726644d5495b92fe256a4acc97112b1255e4b4895692ab26544aa494f9322253a49fc96d127d24e64bb89389267262449949cf882630fa496c967125900ce01180328103009c739404b8046012a023c023008d012601180488083020c020403f810600fa021c083008501060158040807f00ac01f40438056010a007c00f0101003600680808017002c040401793ce005a4e5c9cf002d271e4e580169387270c00b49bb9376005a4dfc9ef002d26de4eb8016936727ac00b49af93e6005a4d5c9e3002d256e4e3801692b326dc00b4957935e005a4aac9df002d253e4ed8016927f26cc00b4939937e005a499c9d3002d24b64d5801680ef01dc00b407580ea005a01cc039002d00de01b8016806700cc00b407980f2005a01ac035002d015649f8054800724fc00148fb929e23ea036c95500d923f64aa88fc9257255449c490792aa241a47cc95711f124a64ab892a9243255c490490592ae241248cc95b126524464ad8928921f2564496406d923201b202ac91100a92436486805491fb243c02a400391fa000a47dc8fb000523e647c80029d9f14dc0324be98daa2fa2766c72f1c112f360178bcc988f02346234d4d86aa353274bc8671d2d37563048dd4988b1b6c6224e81870e3a02713c72b1c4d39ae1c38e6a99f31cc467c4ce190d23382074c02d01d10aee04382ba832302140c840b7803a02da0e5c01f0395039e01680e683fb00bc0fe41fb805e07ea24fc031093d128601884a088df008423740418036010201fc01b007d157e044855e8087006c0214bdd911e2f72739c27d1ce53b2e1bc8c289c5b0dd47164e0b8122382a626c039189932b60148cac994f00a465344bd807212f225ac039096912e601c84b8897700e425d44b7807212da244c0290911012e019804a8ae702442b94577812215da2bac0910ae9032e01280ca819f009406740cd804a0332068c02501a10b4604782d0859f023c16742d5811e0b5216bc08f05ad069604681a4835702340d540478066011a024c0330091069e04681a681ef00d407b40f9806a03e207ec03501f903ee01a80fa842f00dc10b4211806e084207fc03501fd1216014848481a7009406942d3811e0b4a0f4c02703d106a604681a8842b00dc10a4219806e0862109c0370425122e014848a890f00a4243448d805212320f3c02703cd078e01381e283cb009c0f241e1804e0782724c08d1c9139d60128e749bbb149c6ee43ef80520fba75fc1cf03b209b25bec5db177525ce509898316fa104c20a8b1312e60b3475f8b1107a222d44598ea918aa0e0c3358b0f1d83233c5824ebf859a272c5098983118a23245878b05070621bc3bb8ec1111525ce5be841315462c4c5098983161a233446388d3161e2c44582838310de21c41e88e8712e622d475f8e1716122c0454386550fae1f9416c8b03161637b42c08e0e9d9301140954ec78a1e18aa762c50f0f513b0e2b084ec9d83184c3078049048e09240d982189d7f223444b8b1116063af61e88d129d77068c3684eb98d9a1b1c0d1861c92e70f4471689731166))) (q (q (ReplayFast.packedGroup 6 0xeaa863c1bb038e4342216cc7505b20bac51d89a914ba037c86390d315a20c7c1fb90cb1626173c084842d05fd31d651d89a910d621b45a78c751625434e16c8ce6a1a31c1c5a750cd910e297486390cd16d9433e1d383ad04fe0fd2866c86710e62adc16c8885066a0c0417f81bb07861c1c5748b4f0706071c53e50cb8b4e168c8058e1921930e9c13f83aca18f029c05985a7162543161d383ab054e3a62861c1dd0e09424e84986eea1831d0c77e506790d6419a85fc85505f942f68378651201618bc4f78632a173199445888b5051a42e403285310d8e1b4421e90bb82fa069285cc16320b942de1b383651dad42d650f800d001626da859c6d905ba21625cfc1c1173d42ae01888f7215542c643683b905fd42be1bb8c28a15b05fc07b50ab8a8205d45c64297863e0a5c19050a98b0612442dc420984120dc412250a781520b7c17f4c358b4a169c0b38c3497d73c9c5f550a58ee6428e02284f0a1432d845ac909f8db62e9a84ec6fd0dfe14e284dc00d001e00d284cc1a30259301e3b58c070902008c2d5870b0cce1fa27ccc3531f3132062b48c80a12f17b42ec8b20a12b1794649509388be168a848c4831a89423e3468b18a11b15bc368508b83460dac09650898fb222c2843c2cb089142161658840980f15c460350598d364162841c73f14e1420614282d0a0ff068c7c5c36b1f1541f60d186caa0f70d3466350798af229a283bc5450ae941d67078ae0a0e70a341f5507189aa115c243506f8ca21692836c45b0a9a12d2835c66b116941a636586d10a9215d2833c1c71a3d419665a87cf00ae22c2706c60f12c61dbc7068cb30cd6325a82bcf410cd6415a831c02b005e363c4ec4c2f8fc630ba830cfc3038e28824ccccb5165a266464c504f82ba1b4265ad04f0f9e009c014870892c7258c65a505f804a00a44c186650b55258e046809112c61b4282ec6650b49416e0d185fb1aa5416632a8e1e9a0f1b6c68350579e822ee41f18e16996b023404886ce931332d400289890caa414c317819b0295415633288b4852300c401685b8845708ac11382910575414e32a869b0d953f8616d83b71fc1414623687bf1a8d413e60183e5196541360cd84488c7b18f42c8409d8bae0272825c35306962b92824c7ad116d411e059859683df1b7c0f78710a02b40543d2504588b2410e2938486a083402c2d4503f8eb2316a81ec3391f8940ee24c84c4920b241448650399712121281bc57b0b2140ae248902aa06b025407450338cb61692818c5270c6540be38287090ede1212816c351198d40ae2c185b4a05321c4798502790f22732812c8791429408e4378f6a894321cc558445388a6128266bc35119ae0ed447b50218c123f9a80fd00b0c5d40762a68514a01b4034315501b8f8e1c0a80cc709202f277c3d4501593be1c12809c7550fb21c12808cb5d0daa2d2a807c879164540360c18632a017055c05080ca9e9f00c40158f4f1389402643c8ad6a00f1f3c45b500587620e5a66bc2db076e335a205c40d08162e32801c7c503893d6e1708f5aa00314942b94fff93fe002c007800d12b138be2e98b2482df191c717413782c204b204cc16f013204da341c1750d062e327fec6d30e621bd27fdc00d127d3fe600689b29fef21c455240e790e2285204ec5bb0b6a02740734ff5814e0c0a7f9c7bd17d93fc6165844a9fdf0b2c4224fed8ffa2d527f5c4810e153fa607a81289fcf12042d14fe5993e0ed40dec1bd17413f8e23d85a29fc302d41814fdf8afe02b42ca4fdd8f8a1f0c5d04f498cb622c445a8f491c3d3f6e54a87f915213f6645a88b30fca2ec27ebc6d90dae23d27eac7fd16753f4e2be857f11e93f4622f87069f9f06dc1354fcd920a07bc02082269f97300c3e7876f11621c141448bb09f9315e45924fc795d20fe455b4fc590e62ada699c6851a653f0e041808704553f0609783969f7f21e45594fbd90f22c827ddc87116393ee63fc8ade9f6f21c458f4fb583d633c27d9c661192d3ec64388986876b0ed40e18c9e932b21bc4ca4faf8afa1b8442c4fad84be1e927d5c2db076e3ea605a82fe9f4f05f42244fa5801e002c01b4fa38f8e3e7a7d0c7d30e113e7e3aa87049f3b21d45914f99838e327a7a4c3e5182e2f4429a86331f3216a2710c8711645387e45a8e1f116137967a0865f0cc23d226acc65b116a22c41468d591c4237943e787e300ca05640b186330b523e6e2a78ddc9bcb196c45a88b1051a35647108de502c601945e886331f3302847804de5851a196c6ac85a50b52182429a848700ca11646f24f97866a0bfa7cacd2b15093e4e43a8b388c8b192432288f69f2318e42bd8f889f1f15f42bf88f09f1b1d245f74f8b81ea049a7c4c5e119993e1e2c488f89f0b21e455a4f83944a27744854f818ea22bca7bfc1f303de2e3a7bec1bb19a93dee3838703051607827bcc7d910753dde65c857299631f3c6588e1911613dd60fa8cf09ee72adc4ed8ae899631f94459828904fe1c243d287a908f615446584f7190de2d627b7c45f03761c1a7b6c7cf116222cc381853302ce19ca7b5c87315593da62bc85b49ecf3d9c58285cb15e13d9e2e485d115d53d963e78705116222cc1448e1899bb1b6c66e4f6399962bfa7b0c7690e0931d638387031dc61f8c63a4f5f870a222a7aec33917793d6e204831e9eb3) (ReplayFast.packedGroup 6 0x435c4d289a912ea44a44ac8989131a348489e833b225e271c7c889c30be637d27c8c86d1f2144f64d48975000a001c00490d7134a3484894895912ee226417089691f6243f42c0860d130621b48a14d2192ea26a400280070012435c4d2912912b225dc44c82e112ce24cc6ac898310da348419d89691f6243f42bc91429a430014003800921ae26944ba89a9131226344b389331ab2260c894895912ee44f469080b312d23ec430a9141a28225fa8a1c0290012001c002802710de220c38389551aba26428a0c6850012001c002886f1396255289ec007000a00244ba89a921fa255c897913990e2271a897c9772247102467f50fd804a008c002838510e204b4094819701fd34867d8898d000e0014004912912b221b417090fd225e001c0028009225225644368d21116926264bb889905c22624832c007000a00248948959220621b442c8007000a002489189ab20ca26443698994a2471b6c4ca5099870a42624c4d1030012001c00285790af6271c49985f90d362622881c009000e00144e1860520bd435e4bb89752272435c4b8910322462682881c8c51351435e4d48009000e001486b90df918a26ca86bd13d135210241708009000e001486b85f90c26440c4c350d7a27a26a420482e121be00240038005070a255c89e82e110e2435a86fc3b9005200940048007000a222c8a090df222545064d48009000e001489fc8c7002d42660128023213144f60128023066a0cec19e8969134244ee3099098a27326a489bc8c9131944d6189842f06292df62c08b7ca26717bc86b5131886e1b2a897c5c91f6144b607285b6a257216c44050678e86419a858c0b32161448e0128027224544a60128027224f0f8418a51259dee25c2891c379062544866a68956a23f0f2c1d2511d85460b42686c009000e001431b86551a1a24ca88dc0250046068c3088124a233217c68c5117840e0b04158507783461b2c366861120ed445610284190665444e2d389c2a223099c3d2510f977a2552886c86110b1442e3a388808b87170c36751098046009c88251078312060c1d45105859a0922881cbbf12ad44061a28dfca1ff1b5c36c88f0860b071c18250fd875e0bfa7f4c02500463fa287dc3c305fd43e636b86d9174143de1e18d54a1bf1da486f8990a1eb18146fa50f3816643c643682fea1df12646c250ed8af234da875c68d177543a6096812902f206a2873c7c90f4543960fa893ea1c71cbc870c6d31855437e0048007000a1ddc6ab893ea1bb11b42328ba09b5b17246d650db8a9e18ca86cc341177d435e5df89869d9f0c4418788b3116a030c1458ecea1ab17bc2d24db7839236da869c7d30fa20192850c1f50dba0c8407188f8a0730dfc80ac0c706213f2e030805f0fdd3d963ba84f498eb126470e4bf1893612745c74bad87ce0fa40324455916622c41f383e917e110b64378b5910e62adc4388b25110a28ec4d4842d08be11545d68a5d070e29f40fa8f65162621b463a8b4f202a2bfc23f8fcb13361f645b387372141266e45988b10e0a059c4cd4fcb9f961f3c6018f6d11621c141448e16a02b12fc24c873d0e261c5436d87f316c23a943e790389ecb2d6455b8a7d03ea117c51d89a9202a31d45a78f6509022d8457f90cd8db6431a80ac1f51092405457f90c78932399e39e8712975b1154216886f16b221cc55b8871164a0cd47338ae9175a405457f8eff8932108a5d6c0df08be0b645d68eff1a522c4a77fcb4f08be28ec4d48ce715a2411c45988b5197a1eb470c8b670fae1cac77f504787b20f6c70c80650a6a22c280fcd590cb622d445883d907b614d40324bad81be117c51d89a91a522c4c240848315fe12642ec85b90b022cd46ac8bad1fb1399e4388b2510e62adc06f82d910de2d6419a8e66a02b21ac4369015169d399e1c18d8714f911565b68e6716ce11541c2868391c22ba222ac455169e2db4433842d08be21cc55b886f16b221c45928887066a29743418d2915fe40562408b129ccf11545a78b6d085a117c4398ab705d621bc5ac8871164a221444383351cce2bfc24c8683070e29f40fa873d0e2a1c4c3f986db16c21f1c80a46838932219c16c82eb147227c44d38a5d01be17646948b1306420a5c18f85b921523c940fb85810b0a23d433e8b350d062d0c8378651203d399e4398ab705b221bc5ac8871164a0cd47338ae9070a0e0c52e8a7d01be361a733c871164a10b422a8b4f09022c4c2bc8b6d10ce21cc55b82d910de2d6444283350786399c38287c716c2223c7074d298af2173c823445596da219c216845f10e62adc16c886f16b221c45928887066a31d41c1838715d229741e18d2908aa0bfa6bfc57109e51ba622b84bc8a7f15c436844558392070406f83c30da6219c16c8a3913e2269c05380b3015e02a458985a51afe0a5c18f87c30dd2100448688f711f22e342c1849b0e1e14fc22a4d7f8c6e22b444888e3166a19445a14d2996da2ba41e1886705b20cd417e4c7596b235cc53e442d90e62adc16c8885066a10b45b690cd10ce0e1c1c28a7d15d2431c5d3c3c305f910b64398ab710de2d644428887066a31d42168a7d03ea431c69487ad1afe434460187d916c22d9c36d8737174d34a653e90c7156e0b6469488b2885b21cc55b8871164a2214443833507060e1c2168ae8a1a333e45a750cb82b6)) (q (ReplayFast.packedGroup 6 0x23444df912912b200a44c8833506d60da44ab8df5127d009619a88808047001c0028009134244a44ac898d213226cc87a899d004a008c0d18123004e3fa449f40278032008c01382cd047e0cac2254fe9805226440048007000a42644d987450be633226fac0b30609268600280070012269400c89a9118a26824c4c60f21ad260e4c489b292d31ddc44545f38032002400380050b8e260c4b49099136637d44e38fe906d617ca6fac009000e001484c89b30b9a44ba4c1c0191bea260c2f389a0a25f270c6fac5c71be944ae40b9110a24b05fc07c511b90521b32182c749060937ee39884991bf527ae43589eaa2131de488451138336112a887c581221d0c160e3830510aa2fba887c68d0b6d440e2b4883aa1fb240401f49a190e62682832c6471a4908263b282089def15e42dc49678c5624f62ab87a2805300240038005213226cc01489a511b2267446e89bf1dee24fc832893d12ce44aa014c009000e001484c89b30052009c87a899d0fb21c2287ac8cd135143964d0909990e60062603c8770031261e1b581a30885259e4b380250012001c00280270b8e42644c38edb0bae17344ad8c07138542662e380191bea260c2f3896906d63fa2832c33506a644927eec19b0d913bde00c83690eda44224bac363062506be0d781ad05f925c63a288808a7b14f42af496588c22e8202dc57918e9006602d8971003225ec4ba8009000e00144b282e112723bdc4d288cb13513bde012802707ae0c524b2c96512ea00644bd8403135125967ee89a100b625c401280271dee0024002800706260df449f896512e93f7600c85f29def016c4b883351ded3ec62bd863f0b29016e00c805b12f626a446b898c877f1fe438a41c3877e070c17e4fa98bea169a673c2d9066e339a69dc2670759343644d885880b700644bd89a9000a0024003805b138e21c446889b2932b0abc213405b80b626a24b2c86f221d016e686801912f625d42018009000e001402d89690b5a184c4b28387127e0b6419b831d03ea26520dec1c303790f0643683c11f51125634a84950b69343600c8009000e00142f989b292cb00940118005126704a409688fd82f203fa2f9c18f12f5170e2e68bf680b700140038009003225ec02d89b3031f23444d441098786219c663405b803225ec0028007001204244d2805b11c62632084c009000e001489c805b131a25d40048007000a175406f8109138623f46cd8932821325d406f85d5003225ec0c783370166042202dc97505b200644bd83370b86440c43680b305fe21c44c385c32206173c059886d003225ec686805a8b8725d416c801912f60cdc0048007000a269443383c30be618142e145f3800a001c00489a510ce21c44c38029004a17cc31b8d3b222517ce00c897b0786219c4ba82d9066e00a401285ab0b87331c4c1405b8012001c00283af078622d44d2401992ea00240038005004e26a42f9805b13423b2c4ac82d9003226941e885c32206344c49988970af641922e1c005000e002400c89a500b626844d48975005200942e190fd12ae169c4c68009000e00144b289828b8726342e18fb0993b02cc18245c38b8e170c4b4860d0c2a45044c145c38d0a0024003800501be25844e188fd1b3a24ca00cc007000a002402d89a1135200644e190f5226d006600380050012009c2f9805b13423b2c4ac8975003226442e18957005200240038005004e21c44378707130e25543b8893f12db07d47364965a27225863428dac8b87016c4d089a912c244da00cc007000a002401385f300b626847658959135225d42e18969070a43944bf801912da327489f49618c26426200cc46b05b225944b080190672071c3a48bef060a351c36c86d7016a02b47ee50e5870a002400380050c2a44fc86bc7751115170e4ba8007000a002401385f300b6268476589591352231c4ce85c312da0e0c64ec7772211170e05988671ae9016e2f98025004e016c4b883cb0629016e2f9897513520024003800500b6170c46289a492ef200c489493d8052009c39487068b8700240038005127e170c4c883d10012001c00288b30fb244f22e1c33d0012001c0028747118a26941e888cf119a26344ce8bf720aa260c2f389690346170a02dc9a9118a016a06dc41101b60c7a02ec76d0e15016e2f989a90012001c00289a507a225dc4ab893d00b622d432a912e80b7260c05985e710c2260c02d805d116a3434339493d916a199489748fd8052009432d85a887930f2447e893c92ef26a40048007000a0e0489e85f307a2008c0038027059a442463f823f0ec2105410c45f392ea25dc86b85f31939170e01480250046002400380050b8e17342f181250b86271a64ed0e512d226a40048007000a26cc4d288cf193a26322e1c95b0ae2170c2764c9d8346001c00280092252256419e840905c20094011831f01aa048c88d81250702171c49f8c9d17ed12462488b8ea25f233c4c6505f800a002400389c30c0e417a872c009000e00144d989a513521024170834921ca270c4c4898d2266417a872c9a9000a001c00489a513660d24894895908120b8401480270bce02cc18e9143225e26443ec8f9f0e1625543b690e4a28700240038005136626a489ec8cd002d44be430830103d6008c01381c712da0b341218d218e522fda4c4c8cf135117ce00280070012) (q (ReplayFast.packedGroup 6 0x21c46ea408b9a0a022c4fdc6771b99022e8d38a0b236228dc8c3808f011a022c22683d11a05022e1b68383140627ec0458731235546c633b88c9143d461e048808f0fe61fe4517884110861eb43ba9186a35f3d9437484f2a35b029c08751ab8da61c428d4c1e9037134ce2e48d32a34f19dc46b8a1ea34b1f0448451a38da646863988bd4a33f220c2d1519d8492091c0d981e6a337116c25b51998f9222c276cc3c305b20bfa71dc299171933ae23d8ed892c7126471d467799d6284c33b8a3712c618146744ceb8cee28dc6758a3b118a258c3098a32a32f05c42db446790ca192c2338590a32b0d0c191519390ca349269ec0a701aa0492675c677146e33ac674cce9146533ae675857913ee173c048808d00ae34f43664dc786820b646774d6781ba1a5c2db4d3983ae0c5267bc45f0e0533ae50b8d670cee33aa679c0cd062933be2018bbe97fb1444315467792c6464c3d68d39146628ec33b8bfd13ee18443038a0f1426233451787d90f92288c677846b0e8a1bca33bc6771a7228cc51d91930fb2371a33bc677116a34e45198cf71a7228cc5118677116a464c4b1885d075e171c4408cf30e7e282c51783d10f92281c6778c9e99ef27fc1f08cf69a73258c3028a130bf2285c2bc861313ee183c048808d0cee1b3433e8a0f1a72285a8c9c8b10cef195433b51918626027c708518f82920eaa8c6c11f01a5462e2eb8ccaa3131eb44e9518793a6283a8c2c1eb0e25460e3de86ee997f218c65f515590d21d048aa5181829218ca8bfc7391101022e047808b03d607d44fd83830eee091a8bec67d177545ee7378210a2f304b4095809f01fd45de06385a4a2eb13cc37484f4a2e71f4423c87a30aaa11728b8c361062145be166883ca2db0f5c1d245b390ae16ca821cb89208545ae54e8ad11eea2b228b4c0130199459e13487a8a2bf0c4c187816322bd4596187916387a60f54032516186260c3c382870702c614d48afc28d00c92ea63cd828b175226028aec267074a0abc3d2515b874e0eb40b3827f00c945661be837f008d455e2ec8ccaa2ab1ebc6614f878a6e059c03245878b0e3e1a8a9c155029545468a6866b1c2e31548a7c3d91165453645a88b107b631528a5c5e317ed45265cb83e91169451e85f86f4a28b15c430186c688d3218c3e18468a007218c8014193a28a111c0c98064a28b0b2c222514394060034005800f137543d60b390f504fe2eaa8a0c2cd108944f632890d4a27344dc57388d116d944de46288dd15d144ce010801f0de544be06080c90299436e86d862e92af27dc006800f0016255a894c2d910d63572890c2d9066e0c72884c163019542fe42490bea1eb015c70c50e5a1a60c7418f81f501be294a869cb1b1bfa2afa22ac4e3195900160028454a03f001480f5047800a411a5f5c00517d52eb60028baca137001484d4c2f800a30ba85cc00521a52ee60028bb89e9700147a55059800a41624cdc005133530d60028c34a133001485c4e1f800a387a7ecc0051fb137960028de4992b001464a4fa5800a3e927a4c0051e913c6e0028f1a9e8300147a04cb1800a32c278bc0051e2d3cae0028f2a80ef001403b4ef5800a3bd278ac0051e2930fe0028c3e80eb001403a4035800a00d203cc00500f100de00280368073001401c4c47800a311a754c0051d5138660028e188fd300143f44e17800a385a4c0c00513013a7e0028e9e9c2300147084cbd800a32f2657c005195d31560028c54985b00146164c99800a3262659c0051965305e0028c169937001464d4bb1800a2ec25edc00517b52f960028be4976700145d94065800a01925d5c00517552e5e0028b96975f00145d7505f875e0c0a82bc535090d37662c08dd89fd31cd48774ecf8a4e144a5d0c159029509c6138828e93231994458498d84fa09aa496c00513220f8403b898d125a0dd41688287116524b64c683e118ca0014496830f06220a0c0b28e191d9e03324c6c3e1116a00141f08ba1125a26345dc8991116630bc29b87eb180f0a2c1874ba1800a0f84496898d1322005c19a837906ea0ddc4d9893f12ae1d344598c2f129e217447289b70cca353c4e1498d800a264400b83e1125a017c5cf844d06f226cc4c68c64973f0f840b088b493230f844c887e1116526461f08991116926a60ae8448932300144c8837913660ddc4ab8375127e0cd449683e11c2e38644db89c30bd6217c45987d92216253a4d0c161034d26760ad814c93230f844c882cd059622cc3ec81e3061d264600283e1188e11324c6ce1711ca26da4c1c16512ff0c4418a837d03c525ee0b283108be7001482b454188da11945cf41c5834a1b320dfc80b0e4d00a62b8875f09dd008e2dc85410b6d00665f681c5037e2e82004c1c105ba0c02003c3690665001600280070012006401189a9213226cc87a88d1133a26fc0148369221100a60038005001226844d49099136623444df912912b200a44c88c0712aa1cb442e85f3127e063e1a988808047008c4bd818f21c9008e0028009000e008c4d0897f20be42644c1898c92ff001c0028009134244a44ac8957213226cc1aa8009000a001c0148991134244a44ac897f0be6009e3a28bf6804725fc4d08029132200240038005213226cc3a289a911a2233c4df912912b2009c0119120804f001c0028009134242644d980191352) (ReplayFast.packedGroup 6 0x3c5e02b8f169e57015c7954f1580ae3c52006c0570019002e02b800a801f015c0074ea980ae3aa270cc0571c311fa602b87e89c2f015c70b498180ae260274fc0571d3d376e02b8dda997b015c65e4caf80ae32ba62ac05718a930b602b8c2c9933015c64c4cb380ae32ca60bc057182d326e02b8c9a9763015c5d84bdb80ae2f6a5f2c05717c9011e02b80468093015c024406580ae01925d5c05717552e5e02b8b96975f015c5d7499d87560e940c0899ca4ff1d7c40884ab0e4d49f6369872d0ddd49ee02b865d0cb2019293cc15f202949de2eb8db09a4f1b5469352758512079a939c057175a22cc938c28b06293fe602b800f1ff149be02b8e190fd949b602b81dd21861c1c29a915ea4d72d9c2018ae2a4d32aa40fa8b38a4cf1b2c367852f0ae9458e02b9162a4cb0a240b383f0a4c70a341458316a4c3030c1bb83109ff7015c0078ffaa4bf056c8e3525da4ba236446d8b3ca4bb2cfc46f8b62a4b7236446e8ae2a4b3027c07b4e31831238c292bc7310da635e64358d78a4ab16942d48603090d494e02b86630cce0192713ce2716d949462e88ccaa49f493c5b688911669493e4468897166549363d487a3055209aa925c0570cbe19845d68bb8a493015c8a488b0a48f2b844688b5ca48b44e45b4524395722344566524180ae233c4628a8d0be62a626f2c0571bc948fe02b87d91c56266a91ec05709023f9c38187071dc614dc14580649ccf07d47334969870625a2286c0150a1a09b291dc0570a12019432b813b0c5d48e600980f8a38f05fc8e35237831248d60c0862ea46705041d5523184c21e92917c72d152148b63fe8a92a4571de48b95229869229fa913c8c5153148961668e5ca447068c36752218ef2211290fc0250889487635b8448a4370b2c22652198d1a230a90bcf37110148560c486cca4273bf4549521180ae20f441d82cb0ade385c60b88b8a41f0614052520d8f5a156c41d51afa35e482e02b823b008d48261c38eb2a0031514800520793a62a12902c40905c20c92901c0eb00e9454e0bf80a322a5480640791ff953647f64638a94a3f720f48fcc27b059d47de3978da4a3eb015c35e81a11d3e21028f9c5dd0b2147c61018244a3df102446151ed8aa6312a8f5c49923d31ff462851e780ae14442848141029201945d48076a3cb1ff48d151e38b96332a8f0c0570c1e232c4638a83152a1dd42b890d7070a0e0c02391aea3bf015c30788cb118e2a0c54a877521ae38e41c28383058a011c7968ffea3bb18fc69251db8b9615e48ecc6d309321cbc66588bb0e1d475e02b87750ae2183c86b86c7070a0e0c0238f6509e6475622b8ca6a3a71dd430784eaa3a32a041708a7ea39f2b2c5628a63224a2b1a8e6cac5038e298a773cee714c1472e19b834b14c1472602f867aa38f028c0a551c58e5e1cac57c509b80ae002c84d4da78da6369a0b7c16f160a18fc59351c393a62be28e0d1bf0c6a18ac0ad852f0cf546fe2a285250aed3716395849908d637128dec3ef0c6a18ac0ad85330cf546ee5dd8a5aa373227c89451b78da634528dac5c91a81375e19b8dd6a3670cec5df51b180ae0034007800b1349469e25e919b89e213cc296848aa30f01141245173808a091a8aac2ad1a3f015c68f51258f7a33e288cc351193943063d790c099df0d046774cbf8f1232fa7f9c33b1bad36de3958ff290371edc6db481980ae055c0324675903201fc40d46718ce2018433a4541803e15025f8c03117e13dfe0178f7ea22b13fc8b94dfb8b9e37ea866c2db21613e6642e8f989a5321b46944f8393263e0a084c34d02113fce4318ff283870d2c0e150b390d642ca848c7db212141463a190509b6f21ac6db4f8990da3e22816c86d20593c4e2ab8f12a0071cc480150ad8daa45527efc5cd22313ec64328fb0801321ac0044fcf90da3f7a7d5c86d1f55389644c8e249f4b0da488a4dd58bde41726e6c2a51f9d367e2a6919a931b06d44c64d7d814642b26b6c057001a002c0078954937f015c006800b001e26fa6b5c0a32249312e02b8c4a9a3f00347d24d05802a078267ec1bb08be1c2a674c2e1064128ee2048924946f07ac49249fb8022075c708408b90ce0f0c038c3371af9016620181f52241015e02c808b00ae01c44588a3680b301644fd4a3383ea4332045ca33011628ea517c9df0749288e34285ba80b3016451187d9145d2fee4368d6c945f01c451b4a2b8026052a513c5ff09e9287e059833b05fd285e0dd8bf48cef031c2d9c37b062502461ba830e811f100c890407180e233a2039c5b3177501c602c8a2300e21da4039407180e201ce33b8a2e80e301645118091011e01c4039886f108a210c3e3881e8cef19dc46f8a1e80b3016451d4a13836a078a507c0a7062d282e13487a4940f0fe467e4a0386f6182c0638eb293ff037c4fbc2d90641023639f885d1a3d016602c8a33011719dc6cf406f86ee405202cd1a714160164431886b17f628da02cc86f1456283c0458a130cee287c5138871142e1a142e8849900b218344fb88731e4a280a02cca2b0dca469c505808b142621c450b867700e601bc35586d300ae023c046807100b221cc50185a3090e11643158a1b112e1604894885913fe0b841bc8a0707961132681c013019528ae0458a1310de289c6818a2f0ff221cc5018871144e18246b58a2a9a07))))) (q (q (q (ReplayFast.packedGroup 6 0x47a283bc71b0e4221bc86d839f116e05041d1807f00fa0054008845f0c561404243806510e2138c272877b0b4a0b540e980cb10e6109c9c7907726f34ddc9bc538f969a2d5c53d925715314de65b3937916c94e365b68b230d0a2d029b5d36b16314e2e53e8b4f16b24e268928a9aa6fb2d9c58f868516790b5603f807d051e0b5421a843908263b2c8bc80ca8e431c6c03f80150e421dbc37f87570ee21214293937ca70f2c8c5af8fe916ad4e1658f937f0b694e0e5b38b5319e22d6a9c0cafd16462d5c8ab8a5aa6ff2d4c24c8af8a6fb18cc1d18e2790e6085c0dc47218e36005424583ef0912018c29684d50ec61dec71387209bcf379c5a386db1689389e34e863307464df40f48c6910e64dec5b28b4d16ae29ec55a81f51c4d4df603f9372a6f74ddc5b3937991922cf29bbc8c726cd4dd65a18b130b922c929b9c1b9065a085a9b3c8df1685223e5b388cb15c51c7e446888f16c11c6e03e93670dfe1c6c86d848109060e8c1cf81410372019438f929d268e0a3c16387848e371c6c34e9371916249729b7cab521da296a38dd367252e1c6c27184df26d31b1c92e4721a2ce19d42ac471ba6d21bfc00a84850e42149c8b386310cea0e8c38d81b8a6d31bfc03f801510f218ac31788750a020e8c24281b90ee6085a9b3c01521b64da428086290a8a121c27186c726ce436a9b6cb210d0a2cfa717cb431c5e2daa9b5c685166d4da631586330d3a4d9e1cf9365916e49729b1c30f062a0dec06653618e3e06e29afcb6516d22d7c66d8b4ca6bb238446f8adaa6b7218c4328b06a6b34d649ad8a490baa2c129adc5c90b9e293a9accb17160217845255297a6b2140494b53598c620e7c45b47218dfe005424285270a5a18c42ac83a309721c840dc525da4ba2d945b488e516814d5e2968484a6ab01dc03a8079119a3fe29a9c14102c60eaa9a8cbcd06394d3e0a088710c5e1a6c35392ef001642d44678ff8a69b01942848f14a6971e943e58e9f2467458c9195349830a05fc1d653478556109a9a2c17f014603fa9a1cb570c7e2caa9a0c06100c60fca99fcd9b16694cf646d8b42a6771dac62d53398bbe17345a1869b164941ae19a885f110244e42f3837714b9101e2028407171932ce8358cb2a66f0d548bf533583e620043885331834617ec1bb9331089a309c16282cb26661b2c3678c870ade012c032816502594cce35186a125dd4cc61bb85fb03464ae41ee856f211a1b3c7c386a30d424bbc162844b25e22102977c00d25dd4cbe29685330da14cb6160932b8832112a994c2cd0ec2091a4e7cbb107c6198432a89cf0826051c222844906d6069a974c8b125d222d2993c8690ddd4c9686d8ddd0c654c8e32d8fd911621f3c617815902c64c8686d86331bba16a298fc8e711b22ba464c8b6ca5d331945d68ae90fbe4ba298ec84110760a7413d876d059d410e78a8e9f208544de89b8ae511962daa98dcd250b2215ec58a531988e213bc292845ca62f019495c92baa62b073c8f853138a664ae2643c571190d4c46301930aa61f076418b530d818e3ea27a9c1311ea54c2e3ac923ca61322c445a83e5185d4c1e1b58332a60b0b0411f44b3896600e2981c5e70bc6291a980ccc716254bc697692f0a5ff1b443508574a5fb104c1d352fb8aea1b4297ccc1711714bde46c8b66a5eb00f408552f385422102978c1890aae0abc977c00b001e26ba976c55703120abc00652eb95d24ba64738b66a5cf210c41d8287059d4b96288924ca5c70a0c18752e182be069296fc00f001600344e352dd95ae23a458b52db9202010a96cc16505164b5e29b8064a5ab0594066453d899614f426752d3808e13ca169c247048a0a0c16952d180ca120c2d152cf85060b422a3c54709694b3630392530b494b2e189831113e6427495c52c983be457c38452c78952171291dc69f24754b1640782c3107d4b0e1c081a3024d3a0e3968e82a58314dc71ace35089205845cd80649c6b14dc1438e3500c94afe1c18445088e0b1c0b0806497ff1d445ff4977900a25da95ec76122814aee0618310a5730f7c1ee8064a56f14d403252b58c5e18ac0a0850900c94ace1b98371008d4ac61ec8e9ca1771b4485d86c6a55f227444d8ac0a54332f495088b311624ab63368baca55709fc13752a987c20c3c4598c65051614dc3f552a78cce3a7a952c1cf061d4a8e45a88b125431f7c5d6529f808e13b2132c26500194a7610782010f094a6e1d5818102994a661e783cd00c94a5e45b929587b64a4e1ec8064a52322d445883db185d4a3e8a68cbd07b238621c5c30f07160c52946c4990d1a2bba945c68d22ad4a26346918aa50f218c4338a8ea50b2034407800aa5074a0c538873b16894a0e396874714e54a065a6874714f52ea659f86391661015e02b8ba88327015c0c950f580ae43d27c3c0571f0d456602b9158a2b7015c8ad515f80ae457a8b2c05722c9452602b9148a2a3015c8a8514d80ae45328b0c05722c117ce02b85f2800b015c002501f80ae407a823c057208d2fae02b8bea975b015c5d64c2f80ae30ba4ccc057133142e602b90b89773015c5dc4f4b80ae3d2a65ac0571969416602b90589337015c4cd4c3580ae30d284cc0572131387e02b8e1e9fb3015c7ec4d5980ae356264ac05719293d2602b8f489e37015c78d4f4180ae3d02658c0571961) (ReplayFast.packedGroup 6 0x1a749d094238eea4deaa10c6331da7003c0058ed30915507e16d8d14a83b2324578941b967250664e58b16a82f10cc3685415974222da9fdc8b127f5504e434885f16955046a088899112a2b22a08cad1113a2d82a07cb4f16c22d9c66d8b6aa7f701ec1f7820f0c660cb49f684e30c560abc9f3845f0e524feca04935f0ef64f749bd86d1086606840a580130916018c4bf91df281b2d345af8b6514f6502e8338a98a3bf231c9b891dea6bf117c9af92f7a5ee4fc45b5432d81420cb2a04d40924894fa69ec93e8a81321cc210540796ca2b9c4758b40a80b238456a540396322efc528540191c22b5a788cf11159e22745af53ff85c24ff62bc8e0ea7f70a8415793e710814fe646393f796264fd657f8b5913962c929bdd37b16da2d944698b40a7e72d3c5898aff16da2d6478189d2a7e3231c5b153ef95ee178c58553ed891212340098ed2a7cf137c296848ca7c714b442050c180c2018c1f8426f89aa115c244420f841e48dc00690c127c64f3413753e38dfe4f52137d0c1041e09bc91b800d264a0e7c45b8141082a0a8415382af002a117c39493e327ce4f949d1d3a327d72db49f4cb6511aa2b9a9d1d3d927454f9e437801527ca4e4c3c0847d00ca074c14753e58eea21042968486a7c74304992839f116e083c91b800d082a4912860c20f246e00341538c4b21821bfc0dc53e196a629dc5588a5712da2c7a97bc8c525ed4f7e9ef885b10ce2a5a9efcb6910c22a629eecb4f16da218c78253db90d61bd29ebcee927ae2d32860d3cd00f609bc00a8011264a052c1968061277a121a137c20f002a09bc86086ff27aa00340a381890c5a37742848269090a1e943ac876b10394f5615591a984c606e2860c26f041e005422f872909160fbc244806322ce18ac0c4800d1896098c20a93d50ef61dd48608c692351430681c8f0527b22d345af8a7b21822d929ecc8c7111d4f5e5af87af16c94f560c4800d082a49149e9c8b7073e18ca9e5c6d50de93c167828b6ca78f2c2c5518b07161a2c2453487f723451c7e38f93c684df083c9e586ff04de37749e6800d03124f3491a800ca79f3bcc44c8acea79b0abc15387a484df09bc9e7818927994f4642d8865161d4f3e316813b279b003462582a703714f2e00a848b07de018413753c996da2ba44708b66a78f4e645b65339a6722c4a81cd35b169a21a45884bcf969a2d945e78b5e84df09bc16ac189030218b2137c0112071083e16a820f04de138c03e801121b60cb42d253c5a76e03240e98064865b055c0a5426f80fa0b5403f8429084a083c00893c50dfe120c97c8877278e1a942a7869d0aae1e8c9b290db065a052c02f826ea78f3b1c03e807f085221dc00890db029621cc43c805f04de0cb294bd29715294f1603e82d5002a004424380610296436a9e1d3c3271d1be65928b590df22bfa9e1d2871e0a4e9c9e0c8c9166d4efe54688c915354ef627185a4a7770b6c637537196b62d245b28a770f66351a94bca9115122a4c7f48a84841f005494b86ff041e14042a2854f205e1214271876b0d8e4dc29dcc129025605740685373961a15e458f529d96161b6c5845269a4d229ba107d2970dfe0b5403f807d002a0044214820f253a40bc030814b0c621a9434e85570f4622c43b793658ed24dec9c3529d85aa4a5c03e807f0852109437f937326ca1a742ab87a3253a11fc97c925ca76f4ae49d6c361061d4e5655f857915794a7600a8485253a4e529b2c07d002a0044318814b00c205640aa848509c6137c3649364841f1bfc03f80151c8a1d641078485272b06e4031826ea6e701f416a807f084a4a5c00a80110ed6326c242806102964e84318529785aa01f41f78011002a122c0309039829618ca211c3ef0c650b5603f82d521b60e8c21186ff0eda1d549b94423a52e436c1cf88b705aa005422f8729272a1dd43bb875d090e018c293852d22ce18ac35293ad037607a481c887327664ed457e8b4d164629ec55a8a5b16ae12642118ffca76b379c9d588630de94ece5b08b6d197e2d3a9d6c62b0d4a1d742ab91670eee1dd486d839f116e1ca49d693b19d964e969c793a5275f4e9c9d553ad8eee01fc38d53a79bce4a1c9d353ab968e2c645a28af32753126468353a78dea32fc54981c714e94e965b693a3a50e3c129cec85b27394e5686d839f116e4e549d0c69d273f4de49cd539d90ba2d329ccc88d112a2d7a9bcd39926f22da29ccc8c5119e2d02693c8631a4d4e5616a90db073e050400a862b0a0215442a284870ebe01949cc88b7272a49129ccc07f00fa21e484284269fdb3fb45ae5397968e1ff45a2529785aa005494b87750ed2122294bc2d5002a4e643b5876d0eaa1214031852d272e0b549cc80150ed6121429387550eda1bfc03f92970c620e8c0dc82170826491689b9244a7372dac99e8b6ca7330b5400a848b07de1224031852d0ebe1de431593978d4a155c03f871b272b104c43d537991922cfa83bcb5d197e2d2a38dc2cf10810cb60dc832d10f50b5603f871b21b60e8c43782d50e431bfc3b88e2685ab1c6c390886f21b60e7c45b81410746004422f90770d4a153c34e9167272a138c272877b08fa169403282d503a64de49c753958e524dde9bb9386a7270df4952538795fa4e1c5b25377a6ee47a29c8cb4f10c63c128f4cb6716a62d6c5a48b1f26fe)) (q (ReplayFast.packedGroup 6 0x22daa25c489285b01e44d2942d26bf1dd43b1881ca46b0abc5c4807697d722c49af923508f6083c91b8423279a1bfc241944b279a0fdc317862b1d8e04bc0a5850f1272056445b89a5112610942148beb27763ffa6b8c7691ae148d6211935f279a083c91a81891e26003c00590310ede1dac00b9487116246c2a43c189001623647fc523588464d7c9e6820f17fa40c43b7876b246a3b1c45894869d8f3b1c0055487934a51ee4d988d9002d40c6a35903109094d7e458820f08464d7c91b93bd287a083c91b944b885221cca3953bd8c5618bc822832d277950f69e68422a843218442e8a8ea7e32dac9f88b68a6bf0fbc16a8d7726be3c4c315535f87de5082818c063249935de15787a2884735dc211888f916e0e7c1ec83db20620192211c20f08461bfc6bb888f26be1ca4a1e847b264a44d40a494730ed21d5c3b8887328c550f610784230dfe35dc447935f0e52512c3b487570ee21dbca35918110e6518c007943d2269518e4dd89ab002e24fc9f48954a897083c21186ff1aee223c9af9449a8e644d2447c07f054e0a846ee91810c6601dc1cf814108f2223aa20c00b0a9e460289acbc1286218aa6bbc8b126be108c89a84811aee21cc214807f1bba510443894490d5551063ab944b281321c430293649aef51b421191350906120423d940926be1bfc107876d0eaa525421482af054201dca208d7727be4e7c34d94431082169435e80a7017651ec1c7844d075e518c57f8b250bae521a6bbd2b91aed51069af944108515256a04935f041e1064a39949497d70d845f5830ea92b083ca048423226a120c31593251bba15442a29431027e524e8428064a9232a64a47d33714b552365ae8afb16aa4ea4590548796d651de57f8a9b16b24ed699b8a5ca6d32bdc53a8b51163a4ed452a51359e2250249af84230dfe1ca49b4842900fe3774a3b87690eae1dbc4388633065a44d4a43548b96be2ad45ab8f7514f552265b6936716cd521ea3c9483290a231c5678b5f16222c8c5ab9481153152165ad8b1f16a64dfc683548395a22d845898a9b16b22c94a40c2db27f951e6a3c8b1110da2a62a3cc86710ca2a1a9ffca8114fe2a4c54393ff152151de9af9369085201fc6ee82a1055e108c22f862b28da19f4394876b0eaa4e7c34d88410ab651dca3f8b0f15f62c842e59478a8ff2314a3f5477a8de51daa3fcb1116462d5c57e947d8af2462aa3dcb5d15f62d5453c8ab314662c82a3ccafb16aa40ec590547795fe2d6481d8b24a2d72b1c8b58a62a6d350249af8423041e1064439947326d151d63b5946ca8e74e7c34e92ef001e002c86fd0df236151c62eb85cd15d551bea338b12a8db4bdc5b68b69119a2d92a35c52708b212129b4c62b1bba149c22c8545090a138c3b59368a1a72a948698a6aa8d34ae418a51938b92191c8c95409916250229eccacd152e0b6c1cb488f851e0192341c88f27b21a0aa33caff0b962c92a17c85f10b62c429dac4991bf14e8e63a8a42a6ef2c2c5808aeb16123fa4586535f80fa377416a500585b64012211c20f08be1ca4211923726be4c940a4839f028222dca18862b274610549da942f1dea1a7400791b11356253c4378cbe9deb1ca43558ef50aae1524239847700ca21bc8429376a85f4e7c34e942f25dd4ed634d86a525de003c8d888c9136d4e8e211935f041e4c940a494310c560e7c45b8141074648dc22f8729289e109c4ca807f054201dc239847700ca0a3ca33924510de4ed43c081d927454ed66f381bb0e521ddc9d993b516462ad457e8b5714f6431e0fa90c6a8cf1a6c43a93b110e221043be5455a5de46c4a29c8cb137d50c66ee845900f14d7e4588423246e50c49bd935f28931814a24544da50e51528e6d1cd1501512ea26862ca45b48b45485431884648dca188429055e5104a2982a1289551965a58b5d15f62c848f58b54a8c723145678ab515320b8419e82fea8c32ad4a2fca9916463fcc52d5451956e0cf454d5431a8a6502491b841910e6514434e9430a8a3108ca29914528a151765a78b2515fe43845ac5453a46e514c214945b80fe0abc1509436a8b31ff4461545786a239caa2acb4d10d62a62a29c873273d5146822862aa89f21cc922544d865a1692a25d44328931694a23c32d2649511657087fd15bd510e35c8840a88301fc6ee862aa87f115c25a40a3814603e283bc8c520ed50ee5af87fd16ad50de9d88840a6bb4d7457188e3167950ce5798b47168a3fa458c53fb952a238454153d386f60c429d8c4df16ff14b42b9442388460fbc9e98b7f08460fbc16a820f28664ec49fd9437084e50ec007943d8d3a4deaa1dd03908be1ca4245848900c61d8c3bd81e31d963c149bd938f0d3a231ca1cc00b002d50de4399432a86b177458b53b1841e108c5bf943307de0b549f3845f0e521dd43bb875d0912123400780630c561a942ab81e310824ec4167541d91925074582543387de0b54a194cdb99b626caa19d3fb274250c6977800b285f46c4a16c8c51ff150ae4d290df135d336e4d5894f19b6005a9fdc3ef0c554fa60fa909e96ff108c1f782af082a0a84319839f116e4fa25bacb7515660cdc5724b7596ea2dfa9f4d3e708be40e4394884127d23c12211d3fb1162108aa14cc950849509e4678b3c9da72d9c5a188e516d5108e1f782d508464fb4769862b284b) (ReplayFast.packedGroup 6 0x19d402594db00be516c00784271d0e0f34765867b0d3a18d42ac83a30d7e1b0c147843510e245e487794d729fb2d4c57c8b1f15624dcc63a8a56a9f753ec3fc87f716a153ee5a987fd16b5516e20a94cd07b24faa77ac20f29f6194432d937b07da4d3ca65820f29f621cc93d85a10ca23b149ee80150eee516c21383cd1dea0794a76c37906213bd610794fb24f60fb49a794cb10e63b149ee845908ae1944a2d842710e2196c32e801500263bd4a7654fb87da532c76293dd08ae11649a7820f0a6612349f387750ec6536c02f8675229e19ec9f58415001e53d634e8558a9b72ec4032865726f5532e1078533269e5214a6586ff29b543be5ac8aff16ce2c948778b60a997083c299934f290a52e424554858ed21dd4243534f87da083c9a794cb290a51b2a66c2a705420a3aa42d34f0dfe0fb4a428ec527ba115c22c820f0a664e7c32b8065299a53b631a83a3073e0a3c41c94ec9d8b11643d493cd17120e8c31a81891d894d3e107934f29ea53e632a94f7992a23aaa7ad34f28d953ce5b288e715cd53c6555833d151d4d3e1079499269d53be13087a8a69f4d3c1f6820f29d7453c5d8534f841e14cc246875f07da521422c845727ce138c9a791bd29d618d2a4dcb13164a52aca4d54ed851e4bcc4178559001d53ae92284132446539c43d534fa90a4f9c0c493a1269e003aa42c20f29325212a74c76d0ef2121a9eec18927b9539e6be85c4a9cb53945a08b6911d22b9aa72d4e515ca238c59f54e591b6237456d5485841e521465354e3a79a09843d287a929c3143c40e54df830a426aa6ec38f089953562e6949aa9972ec45e7c3d91fb10fb61078533179e1bfc1f693cd29aa532c3b494dba97240baa6ccabf12da290aa6ac015084a3c4c0c4800ea90b32b43b593650caa51b2a25c6230f46155c40e44558b3a11529b2ccad0ed6223a680c5c510f5223e9cf8c9911d51ace0bd86ce884b004c288888e87db2f3c37f820f0a660fdc394944b03124d9423a847b282210943b487570ee2012c4388d010d3a195c35b86550d66003c03282a705420a3ca6a947907da10642179483290a45e4a6bc8c728c1535643992b9084134060c48d0091d723aca6a8b3d11aa2b6aa6ac8d311ae2b8a475cb4316ce23ac57454d3a05a2972a64cf8914b910965e793652896062410794c929a61954355807f19321092a69d46d03124e7ca66c69d0d6a4bcc00754c9979e533443c94c8a9a32d8c4698b3ea99f23444668ae2a99b4bc4a2554a98cae01929b2c20f179e52a432884810cb6532c3ab887126c9532e10794992953083c5e786ff0a6618dc656902f0ed651b432a94c910f252a2a64cc99084151d658885791645512e107944b28e94fae34193eaa98f0c5418783650199530e5878b2115f6172ca6154c1a9825316588949b1645530e5878d25164153064628b2529362c4aa5fca7b19922a62a5eca970166164aa3bc8c528ed52ee9db9244a96b05940b38314a8eb083ca3a94b52973196ca5bc65126f5521e03e9486a96b083ca3a865b179e19443b4939ea9672afc06f8a42a8eb2f3c37f820f0a6618dc6568455205e13543b5946d0caa1984a3a94a8a963218442f8a86a95f4ae418754ad886e1b3aa55c5e70b9a292aa54cc99294b2dbc22f94a3294a529e59f8b6311d62b92a52d49b25b9528e5868b0511d62b52a4dc85f1a4935c61708e0e97d70d941894bcf841e2f3c5f581890c4635dc6b88b891d8b155c0074d71979e083c5f586231aee06246b8927b0cb61944299848726f60624762877528e535c665380151e26003a5f5c20f17d635c4328865b29364deaa50c27f0f513b1612f8ec50019526e32d86510eea4e7aa4ac3b907662a0aa11cdfd15652f3e1078bcf0ca2508c0c4949b1a0221c4a4d52f3855e4bcaa11c20f179e196c328949b28465252a4fd2b906215276a4e8b4111ae2b9aa4ec8cb11922b6aa4dc20f179e526632d94978ca24e7aa4ac20f17d714cc8228beb090d51d6a3a88790b8a37740c2948780fe10a2a3ac5c5238e18d2a25c01308b2223aa20cb410ba62c8aa14d39d1696218c5b4542596962d7465f8b68a7bb01f40c08ddd0c692f3e10783ef194e004c2118bcf27ba18d2680c6ab00fe34029eec1892852062432a807f0d5621e464a8420a00f2c3c5a58b210af237fa5e7c20f0a66123465393e708be401c0c48bcf284a003a5e7d0390e524d3c3ba876327ba379c5e78de727ae40e4a1ec8c70dde2d229a7c2a1055e2104a3652f18d364e7a803c20f1ae30fbc6538beb8026223e31a842382b606040a5420f841e108c5f5888f0dfe4f348038d7108f648dc240848325e2510403c94730ed21d5c2ba881d0f4a0984032934f11061aac827d04f0b494bc69e68bc1256a18bc03c8261073e1e94147882f0e322072803d00707b20f6c1ce80650a4e1ea26b8c423111e4f3410792f1031235c43b794729ae34bc40c48423111e4f34107946b0f46155c6b89472a5e3108c44786ff17fa18ac284946b205e51d291ad1630629223e5f5888f246a48dc5f592f1287a5104211820f289611cc4d789a528e61dd489f544ba08a18cc1d187a8a85b4e2c5b352f1a46e2fac211820f17fa2f0495a862f0c5609841cf9045116e1e944d78077285948d65f58423041e0fbc16a91810c5648d43d192f10aae003ca2587a9073a))) (q (q (ReplayFast.packedGroup 6 0x4c946ee807d065950263b78757281152be9c0848304ca1bfcac88379295d56662049597868a2efa6c5d54312ce362aac8d59104c93dce5688b591ee629f2aa3c9db156d4e06132876f0eae1da437f902f195a551c9c05593877240b29c0cf1100c21dbca358cad0ee2012c3ab87692b22564ca3c95190c5618cc4418871110a19f48e3812929064e1c9c09595918e4dca9c0d38126ee231c57c8b1f0b964e12ac9c76f28d61bfc1bc9519062556463b493eaab17546418a55858f7a351aaaccb4514e62b7c4f58a90aa97276c55a543594ee2b8c4ed8ab0a80f29c456e89db15554f869f08a94a6bb4d74a034f679ece2bb4a1a8b00a6cb4d9458454f3aab22c8aa23c9db15454d96aa58b5697d30c54187837f019909965f48265288e196c32a9364a88f09945f4939f28da19443b58caca4b72d5c5918afd1b062d7a89ecf2311013c6e92d94f284cb22c45f4872904ca3c6ca36876b0eaa1db4a23958b2b0a44f49cf5585ab1e4de4ac7948d2b1e561446294812a05563e5b58a7d15fe2adc5929031068e560aac5cbe928da1dacac5946b2ab64e7aac5cbe928da1daca2387550eda099439494bb26f21ca41328be928da1d543b694470ed652ecac5958d96ba29e45aa8f751565562e242852d248a51fc33e8eb8a9772d845ac8a7d156e07d436d86f8a88f21e45f4946d04ca511c24187550eda1dac37f872929765614a468b6aab0b5614ac4c8c52b0f2d5c5918afd27522d7aac2d3df14fa2bfc5928a9b06a6560e2eb8880aaff20e4225550faa1e425c2ed8aeca903181c8bb5447a73e2fa4a36876b090a14b4a3593d10eaa1db478d82651e221bfc10794472a52491475c867d28fe2b345ae8b55161e2c84a408a96aa532dac5898a7d15fe51bc54d835317fd511ea23832d0c5a1a7492283612a520b1442091551e32027c19955299a3e426c199544797d61874a94513da88e44f2aadc69b0c55546e26f84d509c61a6c36485c50342471c3174fc79f8e2b429b6cacf1586191c55e4f1b84ca3c6a0bfc18702fd437e9b68b6a82ff05fc3164fc99f922c4a78dc07d1bba4032132cbe904ca120ca3686ff041e55fc9cf8967248a437c3d295211e3618bca8d908504fe0b2c35e8448aa3709aca8d82c52886169286fc80f250a437a78dd55b1e36096c9a75581827e18baabfcbe904ca120ca368fad273d55f698e87a4a0632dac42d8b6c9f5b1a7c3178fad02ee20b4366426597d251b43b5946b20621e8c3d4880d201a0992abdc2c7089155e60329577818a4b324b3c50f12cd55d612d9573857a0a3a49ec50f127955c654d834f15d13ee67dc8ae2aa7354e4196552f8c5e1b340aa952eaadf0d8c1875547a8d6121481887a30f52550c03080112a8e01f440e556d8a1e1a74315556b8d3e3f72ab4cb1b1776294aab3cbbb14a9559659e88e715b54dfe9bf8e1caac72c1458b8a8d1866293aa55d4ab16422c3c2e78a58a95752ac58085db149109561cc8397052a0952ab0c4990e293aae0ac8eaaaabf2a846658aacaabb2c245808b0524a22baa4d4c1631351556e02f813f00ee09aa9e8d3d1285e2da2aaccb170c8e2c02aabc44508920e04724554faa9e2a8aaaac2e11565554e43582fe813f027c01a555190ba2c1aaa7c3f915a92fa6a658be8aa9b1a7ca99554b8c8e2ce2aa4c3750625551e0a582650aae18c25f4cbe928d95516199887aaa871e8c15487a8aa830cf41aa8a40a27f002c8d8800d227e4bbaa9fc25b2a7e01da900d2011531460e3699182aa7f07fc0dc553d96462c4454c8c3314b554ee19a844aaa7301ec40e8facaa6f096c3d25535828a01d2a99c6310d9205dc0a5553183b20c3aa97c6cd02ee0692a96c8c7156154ae4638ae287db0fb4992950d0b4954a61898315218210f43685437969e21745b54be997d250dca2d9198aa4f2d2c4358a96aa4b2ae42018a9ca86f50dc77a939ea86f4914a1b900d208a138c9cf9523833614faa8fc69f273d50de5f4943717d2547c4079285101a437e00690df25dd547e5f4951709c6547c23e93bd0f4a1694a8c850f2a42546c12d9472aa4309943d2551f87de1e8aa74c25f0f5150dea74877900c2018c293848929b618cca8c900d1e02004494287a704d6169403f82c3288650da7d6c13b028a3eb4032551da346450aa8dc06504d602fc03b55198c5654343195517a08a1e0c40587a29f5b3eb403a551596462d5c6658afca3a337bc8e8551388122a8aa86c18306592fa6a658be8845f21dc3c1836312ea08bc1994be98e522fa49cf950d09c6137c3af87790d363bd4a14845f29fe491436881a32a2641dc5b45513918a29ec591951194b60d7473c550d97d24e7c34d845f0e52121c296950d0ec2379ca7f9245059a21043f990772a09543e52585d7148d543634e869f0f0649149ee950b801a51ca9eec81327b9542659f8a590bc22c3aa83cacf08122ad25f4d4db273e3bd4a8048fd825a2fa447e8128aa0b2bf45ab8c2b1645540e5678b69156a2c8c52d82e108123c8c5df4cc1918a2d2c6608b5caa03138c26f86c6a9ff50a478254dba08a121c299862aa9af071c54c54cb9162516e32d8ca6a7bb0b14420534f8016052a77ac651194d0fb631593bd00fa37721d1c3f915b9083e39483f7041e14cc1f6934f2996116422b8ec527ba3bd437f847508f61da43ab877110e6) (ReplayFast.packedGroup 6 0x3c7655b8e6185b2383a72acb53118e2d62722d4d714f51e1e9358ab08e371a74ac54617aabe2a922dfc25d00c909be13483ac82ff032c107826f02fe14cc2d0927b045f458c730923482ff05fc441822e88ab1264184c7f318a108be0bf887102fe032c1378c69045e11548bb820f0b4a0c24a6d904526f6032478e848700c64034355807f0aae1ddc44293e51caa0b3a26ad43316910c2606080c906111156137817f0c0a41bc06080c9041e5204065822f18d20c24822848729b64034031852d0d3a11549b8877703c63b2c85d4455801a098c1d283cb21750c2623e87750c2d08be37f8483110a45920bfc0cb18d209bc107830909c6167c22a9045090e536c8c080630a5a05fc11784d50b7e01dc4d2826d074a0f2c79445bfa01a16fc30f87190d5601fc679871b039e16ca38dc71b0f0d33ce1e5806e89ab403472285bf0d5508be3c1822f039e55aa117c7832a9253920bfc26f0612138c065859f08aa536c243852d00c64114806918118d2083ca4085ef02fe08bc26a946d0ec233cc0f189f3062a0f2c1c84cf38d3a00349ee924499b72b743d98ae089ab09bc065830909c6167c22a90452302536c8068c690f063c6c0e795492489115637f848324690c260658c69273e09bc2d280c1019245dc0658c69041e135418484550ebe411424394db201a14b478d869d2b2e003416290ba88ab083c065826f18d20c242d284d501821154822878729b6403434e8cdb002e4d544d74cdb839e080c8d444558b4a135406080c908be11f48b18065074a098412e8cda8613169426a80c122ee33cc22a90450f060124a6d900d0d3a0c2478dc07728e50c260e7800d04c607fc16183a5061208fa22ac5a5019211f422a4cf389aa0304064877d08fa185e8b18065074a09749b844d58192120c22ad16300ca0e941d3826104b209740a3944884df032c107826f0c6e14cc22a8ca7195a458c37f84d50ede1dac1d38315061e52d40a48625019a044c6798f1b0b8a1954a52426f8196083c860826f09c616fca6588830c2d16fe2df862aa99709bc27184890dfe032c10790c12302532c44486131c21532e10780cb2182460413784e30912121403086ff19e631a4922535d862a047c187426f8196083c860918118d2532c245848927ce09bc03095390eea1d8cac893712b420f2c9ae55a1874a06d45f45591a30231a4aa6937122ce19d4a7a913f04c60e941e593eaaa73532cac89538ab2f003410682630e320ac2ac8c0cb09121d7c634946caa73032c6349539273d562e00691a91e320a7c420420b801a082c8d4556b9366269446d89b6aa73532c2458063019631a4244820f2a721de4ab581e3036a0e941e59244aad7032c10790c118d24604a65848b2a7212249f3956b00c2491429f83cb034654041d280cd0d3a0c5c22088410552207aac2cb1b14d62c748f28aa4aad7459ca1555398196083c860954d299631a413793e723021dfc9b89167039e19d4a7a9538aa9b051c34f862caa7346a40ff913ea997032c37f94cb0ed23b2c63493eaaa672a8c4328ab4aa372db44328b12a9971bfc0658c6929963e7ca3651a9a3520032a65c6ff0196083c860918118d2532c3b5848500c24914679c3cb215e33caa65c0cb18d2083c86091811e361e147169244a95f459c03c94318f46550c40e4f1b8dfe11fc8b19235074a0e9c0a08819019a09748578f1b1365430629383ef22c61bfc1d283a7246a052440c826104ba50c2065d3812996032a132cac514c6495c563417f82fe03e2065c26521824e04a5780ca9df301fc77c54af8eea4114a579484a96f0b84acb54af8a66220ca04d5190b494dc603b807900ea44fa065c0cb26f548063fc91a2a3d32214a5782890621032e132886f0195477e8e788c7169a3bf45af51cfa6e22a52065c2652182181483793811dea032c3ba91ce81970994860860520de4e0477a80cb239f4114a8c5183918e47a2065c2652182181483793811dea083c22f872909be1dec23e918327d6546c439956b2a021b4433e869d0342068c89f806501960af4008821525c64f3c8e7867523bd473e8e8825b05621fcc90091cf2a0e230a8e7c8c7239e29dc58f8ab114ae0ce49c4c409177d4b8e5a78b6d16ce29f4ac28a9aa3c34e2453e5183a18211f4132860520de083c064806523060de495c92e30889460e13290c10c0a41bc06493811dea45dc26f90baa1834e0413284890eea4dec8608265270212243b1877509c64f9c653845f0e525024a8d95010da21a740d18873230652dc8f088c7161a2c7c6948a56a3bf477ca5bd50728c15026132938109121dd49f550c184ca4e04244877526f609949c084890ec61dec3ba84e3091601841f793e7194e083c86092cb8ef60de4a8095190c664b2c0088f00a183329c1f7848b00c6018486082d72b16078c0da81b300221ea4aa695330cea1a74158913ea30740e45a78b6d16b2460c5b35381a7024c8c9c082650ede32b4458538184ca1da49c094b7281152be4428312a8134e0424182650ede1dc43ab8769295e5644a9c94092b361692acfc8c7270d54e6a9c860526f554e643989670aea169405395390c5e4dec368869b034656849f088c715fa29ec5918a99156a567c52d55a1ab422c92ad1ca5f17aa29faad0ca7d15fe2a6c55b8a5d2b3f00f419c80df2b3b1764085559baa32)) (q (ReplayFast.packedGroup 6 0x1ca48ef8f04ab77068c52e51dfa7d656d49f991deab732c3458f95b7956243b452b51dfa3be4faaadac3cb06f256ca8efd5af20724f5c22f872923bd502e4638b5f14f6502c5a65213a4263bf46a38a74ab670e9414e8444ab632bdc53a8a93161637d452a55af8dfe11e49f1d29927c601929f9c47727db51246bcc25900c9330616284488e3305fc22c871904161dd43b480131982082c441820b02fe11640f487190ed20fb2660c48d00c23c0431949679d563c0238cc8b10e312566a4e88e396da2d0c4718ae88e33082c3b487750e321234031817f08b240344ac8cc110e21ddc355807f12cd3306105875d0eea1da40bf845903d21c643bb8015091a018c0f1845f0e523b2c4388d7927e51c660bf84590c66050423b8065041640340f489590eba1da4107845f0e5221c49d9875d0eee1dd43b487290d5635e48b1871892b322c40bf820b12b2116434f87750ed23304753d3ed0c653306302940892b305fc22c869f0d3a003caa1869b041e082c3ae87770eea1da433e801508be1ca4319814119821af44ac848d00c6078c75393f72b5656b657e8b1116ae272c59155ab91962b5456b8adf13962b4a753c6bd058a3b2c42087f31d4d56a62f28a4aab4f172c2e78a46ab4b2bcc58385e514a151765838d15163125664ac845f08ee0194a2482bf034a2104a4087f3271e51744658add15c22b7c5328a832b431ecc67c559791962b7456a8ad715be50568ed8ad29d4f4e3c9d7945c9983116431981410d3e1a74007876919824f9c44186d099831d743bb80150c0a11dc43986d100ca085441c882d1d4d082e0bf8459041618aa5d0d3df110233045b4420b82fe1164009820b174218cc8069414a94b491439486ff08ea11ec23c87550eda51fca9493b7297551fea3f94a4974351b4105817f08b2004c1078633201a3c045d08155273e55ac9225591961e15e4590558b95d617a458255739776293a3cccaa30f3229221d1c3a3158955ae34e8449058a003a118c2310561082e458820aaa934bac5b594cf96c6235457252eba99e4baaa9cd51716d62b9446b8b3eaa2f535c46888cf15b5535e5a188e915d152965aa8afb161e272c59053dd91a22b4c56a8ad728fa2b7a949ca87038e29a211cc8b708ee4a4a105c17f08b207a43198141201a0054107946d273e4914a3982c504164f7429686bd25321122105d4a5273e1a6c00a947328da4914162867d0e5208e49f388410fe6082c238945d28fe5192105d46d28e64914162820b041e512694c83a48473529400a947328da4914162820f08e611dc3c180652532512411c8444a94b005437f847900ca5126922947325324f8aa1ec3c31aad4fe612c83a4a7cb0f349f1c2592ae54f0e559840315c944d60e38d26938f178c5784967801e0b3ca654959853a082a390c29d07491c66a65827b0749082e12c82a927c601920f4d00d12ce550c007417f8196082c458817f178218ac9f28527290a4dec0f49501226a3774822886f04ba01fc39041e9819609842939485041e4fac4ac83cd1cb505fe065820b11621c647cd8633028240348c0867d02fe083c22f8729138e21bc0f493eb26f619d434e869b001a098c1d29299278651349eb8de727f24e3ca1e8f04a7f30b04a2453c38ee21dbc24188730096220c44280d1268a04a49f093f9270d07a6065820b08be05fc45887191f3646044e3886f201a1ca43b48777290a018c29681e92786562c03f8e26a787098c006869d278547ae4648b3b24d233c459c49c78e5226ac4d289af118e232400b89b70ed21dd43ae869b129e256c4aa91eb138d4d565858f1b955e2c748768a549af34ebc9c749598a4e521428780771af21e9238cc95901961c6478d820f019605fc293862907de411494c84e30b4a496e0b190ce9e37083c065820b02fe1dbc38c946b0a4e18a41d6929904c2220c867816318692566065820f116e256474e92b49af320749af8757208925664ac820f0196396c6bc918126e1256610780cb1cb622dc105876901961dd48229181129e1ddc49f875d12aa117c0bf944d1ae62562105c20f0196082c78d88b10e32491429392989e37396c45c8f1b178250aa78dce5b1af246048068f1a9af318a41d347198c660e843d4420b9162032ca528f9b0c66050480693550e3235e4105817f041e1ca49cf92450d3a1a6c0068263058a0e941e680650a5a21043f994d70ef25174a3288c524b5535e22f8729271e41dca7f54a58416032ca6d862b2a020fbc9cf9047116d51260ff82b08e3729cc3fe8a74841722c438c86ff1af24d54065820f294a3e6c319900d0e3609741d28285289221ec10594cb8a92155c4205449aab61a94a24471b82820194296871b273d52969f2825d074a0f349225449a762562a9f2c62b0c5e149c958c14100c935e606591351f3646048068077116251ca38ccd7927ca1c643af87612a2d1c666bc80cb041e51b438c88b725621e8c1ed852700c94d863aa946c9af3032c0bf872927ca4d543af8761208a121c992918100c607a46bc9449116e0e849b05449a7ca032c9aa875f29b64114806872902fe1d848c08d79090e018c0f493a1041946a619c87989af3117c4ac894f135624fc36a8d78841b46a4106800ca86709740dc53e58eaa4d56458946ca4d72d3c53e9257153543065ac8aff164a2adc794cc7514b9) (q (ReplayFast.packedGroup 6 0x1db408987292ab64ecc3178141028e367c43c870901ee06ec2e285c7242e077c0eb80650a0a50aa90bd3d1242e509aa4bc8c52915473e75c856f2532473c958d2b10c5d509e5878a79152e2acc52c833905b22fea9d9c5fb20f941c614483f4a00f1db408986530cae01949229299239e1db408986532532195c03288790e1207540ef89df20e24ecc1d584150292189c80395c6a6c315a4a5651cf90f61c2420981df145d41c6329865700ca0b2c94c94c30d8217ec20994dca00f1174257817e89c70a241d4427196aa341c5ae420f86f227ca089c0cb10de044a0bfc00f028e18d2089c17f284e044ca4b817e8227044c0bf8533019612343af946c82274d84065c2710196473c0bf85332b8653e2065d1cf02260fbc0bf85330916032c13886350caa19845d88013041e138c0a58177200e1dfca9c8c172af5401e8e7811307de05fc299848b019609c431a80130cc2138c0a5807b00fa19545d895cb27ce207c842953889c705fca75827184e2473c0bf853302261234245801309c64f9c1f780cb237a18d432b900684e3473c0bf853302261234138877b2b86122c9f383ef20e2032c10791bd0c6a195c0a3806529de19d42ac800f27d656d4acf5007829605dc367427184e205fc29991cf0226032c8de848d09c64f9c31b845f248a488ca5594c1200d4e0657283c3152d09c60bf8533239e044c1f780cb237a123427193e720e221e42e286351afa488c922411382fe044c32a91cf04e214ccae194f6822705fc29980cb239e044c9c0845908ea09c4ae18013041e18d40ad814b00ca19ec03e817727d6499c4448447050a112aae7c88324cd57366158aeaab972e946ebc27f11652f3e1fc8dd684e3044c9c0801302fe2f3c3308459019618d40a5807b00fa19545d88475002a1bfc29995391936305c3c29431058e09c2ae4cf071f8d53165d6935ca987195c360949da10e019268bca6b16362c7455281f51c0d2f3ea368113270211640658635002605fc0ad814b02ee473c299806508ea115c1078729179e2e245d2882f04fe11249224bcf8c6a056c0a5817700f601f4299806527a218dc22f881f179e4914165844b066a530c43d836b295622025e7c53302b619ec03291c70b8a1afc8429244911f09ec222411382261bfc8e780cb02fe14cc44787710ede40bca35801308ae21cc31a815b028e0194a778d01179e345a9f1cfc92181345e0ad801301a219d4025867b0e3e21c49a2947927d64f8c00785590d7e1b0c09294fd270e231c72a8b6115363f2478e4d01a2c62fa2447c11302fe340432a888e9a03044ca36411f8d861122089c769239e032c0bf85330ed651ac242801308ae18d40ad806502262f3c68b41138dfe458c91a94c722ca033408f81131a01345e8e7817f0a661daca3580cb0c6a056c33d806529de1db431b820f08be1ca492282cb25324ecc43c89872956345ca4688c52989521653481f515454ece1659299089211140d1838ea76315a4a7a53a583b20c4a8e7c17f0ca253dc8e780cb02fe14cc3b48871290a004c3ba8777208a194432d927b0b421974107845f0e5218d4ae493a5029601f403d93b1103e4214a4e93b2a74b08bc9d255c9a39e1da43ba9045019618d40bf8533290a194432d927b041e2e245d29543101a20bc13f800f02ee11244ac55c7807200d42e255bfa532098472d81e529370b2c94c828e819705fc29980cb2b7e526c3ab8763091957166948a4ea93705fc29980cb2b7e570c10794f72b8a1234245877b29355716065817f0a6656fcae194f7041e1bfc3b8949b205d53dea7b937aa937005431186550cae1a7435b95bd27d60194a1886752935570e3b48775091956fe065817f0cb61944ae188712b7d570e3ae937aab7f05fc328865b24f6188c107895926f63be416594cb27621aac842817d103e5284224556b96b229f45b093e9156d4e0e53b8b53156207d49c1556596ca218c5a45551a5320ea2a53cdff168d52966f68a8710d22a3aa4dc2bd10e6112410a827f0561526655d8a6715ea2a844ed8ad2819705fc06594278caa3254a9c540b9da64fce4669426a5c7529c965d56511d2239457151df8c4a456a5d0c6550417326ca9c40cba73e51b434d817f0a66195c03286b70d6a032cade869f239e082c31b820f08be1ca415f88411026477c922956b08964ae419a887b06d652ac5d08d16a3bf032c105869b0cfa52928e7d49902fd082e065801502fe188c1078ba5127a550cade800f02fa082c926827f04f61124a9c4f01a82655445874d17a9362daa105c26117624e7a065c17f0c4a14cc107915b019505fe0bf84591162082c3154719959e2c8c55a8d1716210fb630286ca8417477c38c817f08b207a4105820f2b7e01fc03d83ed27e53a9e06689f287db0fb4adf845908be1ca478093e71d4e138c3bd93eb0da2068496591ce9d4f01ec75351cfa5c6502c8e74f01ab7e01fc22c801308ea11e42ba93eb1e0218caae0c379061d3c06780896702aa222436843eda6f611ec30283ecab7f4decadec69d0d3e003a8efc71923be4deaad7cb1114f62d3488c8a5aab3f56bc00a81e50f0211c49f153f390e21aaa8efc17f08b218cc0a0900d0e3219f40f4820b0026083c34e869b001e4fac9f991df0ef61d941c182c127ee112c0d18ef11f4a567cadc51dfa7d64fccad7903908be) (ReplayFast.packedGroup 6 0x1b4a678b6b263e32645b393312a71563e28492f8ab0303042d454cf80da3264a9c933125d6533aa94c69f0c5d4cc63ec95dea0631a6c2fb85c480db01b4a364bc98c162e02491c0ed00691b7636e870e860f2a1c19e8aa280db0c1caf8876d00da1f1c4918ad114fa2f2438481df03ae4934284851100ca26bc09f80bd014a40c4194831107be4912818c0d516d62d6455b82e103ea0d1c1904bc996da1db45b587c72be22f227fad22314b92f2653e8a9b15a20ee416d870906a63962491c06d0f8e1dac3b683072be2248c38481df03ae4934284851100ca258c5e48b0f16aa29e457d8acd136604fc05e80a501aa3fd443c80ed164252ac24c8ef69feb03545aa8ab310f60b840fa80ef14b23ef61a28320979357c4491806d0f8e1c240ef830703ae493428480650a222f2492288c506c24ae44d280bd06212f265e4887a9bfb10241a38dfc97934934288850912a201924b1c0c92b8525469cf88c529521a6cac089a492470c1c03687c70ed61db402595f10e524f7c4918b5516d229e457d8a97159a0ee49cf82db248a3ef443c8b21206225441a88a5903462f2419a849912c61c5406a821d1fea048a818c5c70b9655ec587452191fe252c2904fbd959a2a5c53c8b5515663b360fa8409067224925e4c7f31d9a1e924a8cbc917e9248e036876b0eda1ca49cf92452482231453d8afd06a61a645fb409d82e602720c8c191021d1a662f685d70bc6296c5918b110d3619449d9416d87720b6c1ca410d86a60d7451f406d8ed61db43949529273e49147de8b5916d640c45b08a7d15fe4cc418c8879164a175cac787ff100201b40868a5d2bea3f2493b8173199504362eb94dc813b05b4086406d95fe2c942eb8b59093227c451c86af0c4223fc036895112461a64a6e809c8a43132c26685210abd563e6c18b24a6632bfc53e903116d6563c55b9331068e2974afdc5ed11013ef63b5876d0e523ef45ab8b6916be2bf43fe95fb292d3ef63b5876d0e5223145aa8b5d15f61ff47de958cabfb1a5c46155fb90f257e66c18b22abeb1944a404e2987ee38a2af8c6fb019554a6394876d0ed657c45b58a7d15fe2a6c1a9952917ee175caf9c879164954a65b68aff16d61ca4922939f2a524f7cac7869b276629742f69476abe357c4afa8b6914f62bf454c835317ee175c8075529abe64e7c32895f910f254a2afcd5f516d229ec57e8a99162257de1a98bfeabeb23145aa8b5d15f61ff47decd831f7957ce9cf86512be22dac53e8aff28a22ffc58955f1a92e5632af6cb6b2bda2da2af7d29925f957b64658ae4860f0c1ca3655eb879a2e6aaf3c52b0a6e18aa9d0c62b09ef13dc3c84307860e1f1c3b6876b0fba1f6c3f488350282491494c95eb25fa579c5ca91cf1c6210549d0800cabcf4a640a095e703121054af6927b0c66436c0078514abdb19f4394939f0d3651fcac755eb828218bcaf4d4a9273d579e2228449033a0e3a9e1d3c316d5579679c8880abc7003413655e195fa12645914307860e044c38488b117620a247ec55df8caa22c2aeec41f083a0032aedc3ad0562051c00655d983c20a2451755d7a2c60e9aaeac51108ba1e8c2aa9430aba7459c13481b90a1e1e94156881c860f0c1ca3655c3a4f616a2acfc4a508b9551693d94a9138d547e317862b02821414032550b82922f0486483a70c6a49eca5481670a5219ea803d4a909c52e465c8807889cf0f34737943289c71b3427386ca860f044c3b6900725e2444418392ef2a3e4bc488892ef028e138c38481df03ae18bc31a85090a2201948ad95c3135d138e978911125de051ca85826f09c5542e20b924489c71c244ef84e303c10c1eacf900722221db4089950b0e12075c10995d30312061c3538e31060e5512ae9d11128e557461bb9316aa1744449788ecd0f5218a4a8581890759567e803911125e21db4089959f1ff2051cae8870903be075c3178635247649ec284851122b619ec4d995c3830a570aae8d2f122223fe4384814713be1ea4ae88509256a277cae8806502ce0eaaae8c28907553fe60058ff8ab3f401c089959f0e12077c0eb939f118a52a45e095cb97fa2692ae1c1650149567e803911125e21dac3b6939f248a23149208a7b15fa46c41a98147183e2c445ffc5e317fd562e2bc9276ab130034007800b25be175c4ad5111901e4442a54c653295152362fd9222a5e3143c40687a2a00f1dac3b681130e52401c33e92f116d64e7c922869d0d361a7c977958f083a0b14a468fc90ca2168c2d486070d76510c22482a9079652fe80583aca91b2d6457f918b16494c1e2099306a5e3401c3b581130e524bc4a5f948d0cfa4e7c922947f118a194434e869f0796168c8d886bb1983105466054bfa5e2401c3b5876d0e525234394867d28fe044cac488c5297d56262e38b7b2af719442d152f1a5e2401e803939ea9f3168c2d480c70c3d53060ef8708926b432493d42bb922624d415d542b851249ea803d0070eda044c3948651183e2f0431585a30b52171c30385ef201650aca608a7d206253de52e94dd86ba2202a60c76b0e525622a15c70903be075c40c85051365401e803939e9f7f2d5453c8b5d1eea3efaa13c50b001d472603191c8938f562c2ef89c6a42f29bc59d8f751551473e1d383ab054e09b2803c76b0eda044c8039245239e49148038bc10ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525a90fc729243d2e869228951273e1a74462869f23620b14588869b164615e42e6806d169a2d5c3698ba11e022344b119627101e47d4a818acf25621e0c42c82db24824ae461352b1918a1ca43bc853f14f61844a6e8a5a92a32544105895117423cbc45888332ca63152797c7e1116125465d0806d1e0223149cf924516ae2d3458886d32562523c4a88f2f0ef22bf4aa294912cea4d042b78eb90d9a4ecc0cd80492cf214acaad567986ea15bc3bc8afd059a1ca40898539108214048aa823f2cef06ec5f7567588d61ca403292b903422a6436693370ab640ec52d93b3164552463bc954515fa0b340368b4d16ae3c04394964b14b652440d080652b7e0b341ba84452ce614ac31556738ade044c29c884125e6140440f5491859a113419a8c0e92a3523c462806d248a4e7c5d0962317fa524403287830342594c3658833105a2544ae5c1590c5d254692282cd273e592c30e87a312a248ecb28548f918a01b45a68b57162249149cf8ba11e021ca4031948f1e5e1de457e869908d6572c95c8a99266e296c9d98b232c533ae42ad903aab972bf45af82cb2ce62d5aa47c06300da2d5c78087cd29221e0c57e8ec70d322a64a47827f2b96066cb1486ccab972ff43e69651134a4a143d2548f8596592ca47549189c6587c0cd880d101e46c2958c8c516ae49149cf8ba100da3c045e08f2f0ef20b3457e86992b964ac42b78eb90d9a556c0cd951f0a5614044d288412362098c15783a527660f2ca485655828218baae5d245118a4e7c797877915fa1a641668ba100da2d5c78083cd2c96296cb2a95bfa66e2a62a61c05f1d3e55d4ae54f2f918a01b45a69245273e2e84394878314f615c427186c70346171c52d835d181d2e865d08f2ea16b003c85a4f2fa986188c33e806d1e022314394939f248a2d5c588869b0cae1a7434f94a90d6e0b2c59191b10b9a272c57e87791e5e525c20c802508953cbe74f880f1e5d540e94c84150891530e5d0806d29861e0cadf8f01118a1ca49cf924516ae2d3457e8b110ca652a416686990da611aca818b5f287659d495c8a9918563a0c7c28b22aceb2bf4b39d64b0092296c99b8a991f6a59b2a81cafd0d320b34a54865716ae18dc74f950315324cdc52d964b04fe59c46928b22ace317ec9119629905a1e92a81c6571d3e0b34a5486532cba4ae461384252aea59344d254c397421de4adf806d118a1ca49cf9245169a2c4432994a90596530ca4b96290c221b0452d8d4d15324ae467654c38ca615c43bc88c50e52587c406880f2362066c64386cf14b617dca81841b2986353495c9240ab7f01b478088cf118a56fc3c19671176219541648c612a72271c59b8b39151a273c7418aa8ace301b43c18f01273e49145ab8afd0cae194ca5482cd0d324a64b25804914b64cdc54c965d06ea0764b368413082a0c5c10c966f80220332b36c37503b208faadfc8c5119e56fc39487792cda2ec432a953916720b2c4e79216acdb1de403688c5119e56fc394939f248a2d345888653253258a4a618413292d58a62b8877914f61ca49118a5b06ba179c60755bf80da56fc3c196290cbe2ec432a87c9252a0b24130963d2aea463c4db5629a73e4914b11865729520b3494c8e9f04c255d4b1e918f134956fe3bc96290cbe2ec432a87c9252a318413095392c7a56fc8c789b707560604b285629a73e49142b896230cae52a4b148261101a203c8d88147082e066c9a4818aaccf0fdc1fe840915ca599c559566b957e0b6c544566995860b6c5465667982e0da463f56658cb6168ab31c6512ab641143289602811302240418a1509321332b30c46910a6119ab2fd6232cbb0b341ba92b90889588e2b79622acb711ac65f4ce38b26164405a8ce2ac731f34b1c4fad8ca258642d4832d01923a7c7d6565984c2463caba89b2acaf0f4ca9856559782017c1e9894983b24d8a29ec903129200fc29e5653a9521b340aa862eaca34bc4b27d64f0019283e0dd8a0ea5cb0054972564f901e548292ac0630ca2307c5fe8fad065a4952abac1cd04be0a3a763c1d90592017c031837525725914b259575062e3b1c066564d83361b0c9428840ac970e04b24c1a30899591e28889e28b6702e42d956458336309ab21c15f0d9959062849166ac7f0594032520faa16483c005563d8a224bc4888817eac77050431a5233a4660192b0cc56f2c3158e61e982c904c207641475637975a22d2b1ad4a92569581667c8a9684e3123c1384c538ae21a6c2fb960518a61b3c407819b1ff158ce8b38e5b0a124a62b18c807093a1c3ab17c415082e3fe2629c80d0ace12a4629562d92c60192b0dd2992c3558ae8b1961a9ff7002c7fd56299d3e524ab13d3cf111a2b9c8d892992c4b203c162841523ea1122b0dc3a7074a0504b0d56238f96044cb0c562183e620248d5561f8ae258743e69084ac3b01940d09006ac37098403256198f9614243298538aaf7180cabd56178e52117c6b780ca942709f4509561588da1f0c37756138caa4a8ab08c5350195583e0d18c86ac1b0f4445c560b82ee58260aa81a4928315c42fb86c688df250423756078ca24512b02c5710bee1a6c84294a90d8d580e2f785a2ac03129401c5303a60629242f68aeaa593018c96455458b8e551436586c7034257fe2b78064ab870d641ad8a3ca99f2b1c3fe8ac880db) (ReplayFast.packedGroup 6 0x15c40d18ff529ed47d667c8a7c93df00940368271273e194ca5489ef0ca22c4c1659299169e1ca48fa92418ef22bfc23594fea3eb09c40368025286e2dac3c18a7d0ae23fd46d9833506ba56ec2264559978215645fe9299135e401e3e5964093df0f343e682612c7a27bc1d54ff58b8e179c7fa4271a48a401c138924493df189c0a494e9135d15665e08bfd135e09a472d83ab0302050474f96508197594497789af04ce463a012c02516aa032c2ac8c9b0cfa54e4572865513de2b3444c83fd2332516492345598196326c2ac80cb200f54e47dfc6552bbe3e9e419964318a927be32a914c8ab3032c64d827089b306247d342719a2654e2118c3fd1185063e15383a6819701b40128b4b16aa1ca4a14939f248a2da4065818f0cfa1a6c59082710f062bec4e58b0f28ca194434f869d1ff20b1434d8b212c46203c83b92b9152e27bc52c84d91d3e0564319879f0ab208c4225455987ee10648fa44d98ca2044ca2185a284e31a6c4468b550e521de453c827116ba1ecc2ac8acd1f7e13640d190072c0a4ae423e957aa00f29643d98b21111a28c44cf9007161d13665aa869d0d3e3fe42b8877914f209c416287290a7e1364ac68419256258127dfc3af12a318dc45642718ef229e42b8869f0d3a3fe41629623101e4ae44208a970f5a33e20c7c0cb004a2da4922939f00da50a45a58729031e2bec4a8827124822c3a6b2c3cd253252a47504951a48a00949cf80cb2c4625440d0819b1d3e0194b28827f174a26cc9428baa92a34e7c065962312a21b34317882d02b20194629c27f175525460128b5500da2d2ca14939f248a032c0c78afb12a22c3c8ed8b212c464ae454b86370cae52a474f827f2ce2359452c418f96d222345aa8a31133e1ca43bc960714f22c3c0c78b5d0f6615645668fbf1642314c0d18a59200f52ac2bc86d310b23bf42a18d6719e20ba42328f7e9f2f1404990853898a7581c58784e3200e321c31b83dd1f2e29622acc3cb2c09063eb038b0f2c464ae4b0f8a97104e20344078c531ff22c840cd84e3190e18dc6968a58819749149cf806d004a2d2c5aa87290196063c34d869d0d3e2c847fc82c50ab21e0c57d964b009249549d48b5ca4ab1a7c34e8ff9058a592c52c869b1642495483b8a97089a11241b483f723eb3fcc55945598d3e1a747fc82c50ca22da45aa87290ef215c43018a790da241dc5ae87b30ab141de162880f23e9063e9cf80cb004a2da4446924500da2d2c5aa96070f06063c5ae87b30ffa41da920d66328c941de3288b4b16aa1b4c9d0418fac0e0b34b2580490ca255b45fe92550c5e536c82040cb804a2da4922939f00da2d2c5aa8729031e2d743d980cb0cfa1a6c34e869f28fe3fe43bc82c514f21566ac68419088a0d84b0240cb804a063c0368b4b16d22c3c39480cb15f609c62359076819701b40128b4b16d2063c5ae87b316aa1de453c9605004a49149cf857100da2da40c787290ef2563406584e30342066c36384d90ab20d8413884448ab320bc16282cb1ff20194280855884e34e7c2b8806d004a49145b4818f0e521de4ac680cb0d8e1364271819b034210e420c8ff904e20194b398501264109c61b080630c561544420828b22bd032e3bc8a7916962d743d98b5529520b2c92086c10346066c0239605059615c43948361088a10647fc827109da032c1f79321904e1562920cced2c093e5e6968a96831f00945879245273e2d54b11818f0cfa1a6c34e869f16423fe44e582c5101e2bec8fa8779089a1124a818a79066a0fdc20c8699a8462b320c7d39f2c4600945878b69248a01b4a148b4b031e1e0c57d82cd2c9611ac0248a590bca1a6456692412ada18bc92a8a9701663e5c0d0819b1d3e01949a7825b101e1e927cbc2db07723e5c2265255859a588cb2f8c272c8a312c0d0966d00c9490616686992c96296431b94bd1f5b52a416686571d3e55d4b2f8c272cda1094b2680368d331a645fe92b50f9a596234cc65729523a7cb1e9658831f588cb0f8827105e20344078c531ff22c840cd844d0892321c19a83f72c5e106c52c8acd19fe2aca012c18f004a082e32d8cbd233222c462a8ddb02b24c82012c18f118a01b43949429273e49145ab820b0f062bf40128fad0d362c8c34c8b5f2876360a34cc69f0d3a46c457e86992c464ae454c933714b627be166880f23ea194430386d113de20cc3d14fad804a4914462939f031e01b4a14820b15fa2d5c394895116be50ec7d6507d8c0e41f24a8d623183e4a6495c815907e63a7c92a4025a48a23149cf818f00da50a45a6820b15fa1a643c182cd16ae1b4c39489510d361a7434f91b1004a113422282af2a0a47d4a1d4951918a49149cf806d031e50a4105878312a250ec5af8afd16ae1ca47d6d6632bf1254646282cd2c96296c1058afd0d322d5c3288bfd183e536c4a88fad2b7d25461668bc129864ad2105c6510e521de4b0385710c0629ec34d86d11646068ca88418f831e2544105521f838e0d4c5c94951831e326c4a84ba18d76068c94f495192a21a6c0c796130cfa01b478088d10e522b5456b85cd27ba1de4af2418f92a219f40368f01118a1ca49cf924516221a6c34e869f164646c42e68579058a2e84a3f85b50ef215c42478a7b2482487ca4b92b1031e2a62958c3612572112c35d81a3008e584427652418832)) (q (ReplayFast.packedGroup 6 0x195c06855a980960de495c88732d4256a4b4fca4714ce2bb455080df03ea4812ad4d69f2d4a56a458056a58b961764524569fad3e5a8e5358aa52202292ab50c1a30c2604ac8bc8185088d5a7e36984992d3e41e42bc969aad3f1b4c507969d94d25a6e7338aa2941f11ac5f78a0f0b2d59deb3b830ead3306cc01b536b804a1dd49b588c915e22c148ed8871162d5a5e55f8abd15765a24561569594de2c5c8638aa8a0f341e4535536b804a1da43ba8af3160e2cdc2ee969326d64ef2b49c87100495a464388b2515fe5a3e439968d89323392b45c8c915e144062049100ad131a144e55687960a5a164648b12ad072c44ad0cad511962c4a68bd67f1a2d4e9e23593a6aa332c2c5838a692b422a1a68bd67d1a2d0fb63288c1f0c0a0fb4a8c85a4aa27544c55e567f8b5a379ca5d967f18565a065338af71eea2a82b3fd6730ffa126453a8e67155d59f659287fd163959ee6f38c2aacf318dc6965675a45a2a6ab39caf70ffa2bfab38d397169d598e58587fd1625552e5678a7b2a962b9a9d1d3a31539331681c8de716a233145ab565f8f9e22c2b2cc28305121122b29c5cd16194ac69588c64a6431f8c99056519646236c58b564d8b9a2202662cb451612331457a56418ade4ae2b17c339152d497e315925f0c693ef606f8fbcac530b6c436961eac4f038c18f561f9a2a2c82b09c5510a295846a1a8b5292eb07744ba560780fa004c285814b0c6958160ac8064abf72a3c3698a90aadf0764ab755f98aaa154422e8078abcb52a431755bfa95218aaaddd4a9247618aaac6c1db1f4155d62878ed087e32eac13f83f0aaaf05ec0c2812aa93f0dd4a4f5545858e110aa9dcb11164634b454c534f82ee05549a7551982ee0cb2a88cb09290a1e62a82ce67156905b6449816ca9ff2ec43f0914ea9ef3a7c97854c39622173459154bd944a02245065497801a003c4a75491a77a2bca49ac62512694fce2d489f30626074c93d53bd968a2c1c6a08b18a5d32b1c55f8abb272a332a82ccb0916024384575505383421b32818c3810895258e9de89629f330ee47cc49638c5e0cb42d441e98a2207a23bfc05f12c51df606193d280db03bc01a40258e5201b4012877f0efa40c46f08b6b1da64bac32a905325d2297482c8a9b06aa2c942ed8bf69bc300940368de1169223345a54de1a06201b4012877d0efe4fcc5aa8b6311aa234c5728b3f0caa3d2482c8b210da619546328a9710d617cc5ae8895161e15e475e8de0a7e71ca446692eb27e6414c32a8a5718ca2a54a488f49982a3d22a48c355161a179c5fb548f8cb622d445883d7175a14d429595190b5151fe32a8e1ea8ef1b4ca3b547d972e19845d788b4a8ef2fb42a086eea8cb402c99254438bd6179c5825423a37e15dc2a587a2a7bb2a041aa8a42a76b09848c753b397620b1c22253a1854a06dc10c50538702011432a81a30c22322427190530d3a1a7c8bc932d21354c8632f88b0a627031483753058da6365a958c37507c254c45d852858a02141425e524ba496492292ac1d900c9490643c85cd1649487e4638b3ca2a74c34479931300dd25360ff93048c9f01544a6864ea0d70cf428f5031804a51b27fac15d02be0c42778c5f709c61b1c26b903122a618ba763c6530ad61b1a746ce8d1619028e58f88c7164500960518c9b004909c61e884152aae0e9a012c0a304160094051827100da50dc5b587292a724ce4b099571110135966ed88b08147028c9cf455986d2104c19940a3804a15643bc8aff04e219f4036943716d62d64394869b0d3a1a7c59292ef0bae51f4589924511020cd40518a9b28a23594add932c8147194434e869f25de1a6ca408a5d06922adc20c8fa52cbe3bc405193252b011566012827100da50dc5b5878314fa49149cf87290d361a7434f8571164a4bbc16285591d8e180c32886d103463eb673c8a5c9d8f4ce4440455986ba0d1c52e8ab703461064a9d427184e2326c2ac49ef917211340ce8c548ab315649cf48f38c1645da2acc8f3004a1564138806d286e2dac32896070f062bfc4f78a9b1aca41f452e4d658e520d54afd49efac0e19446b292b907be15bc366819b13de004ca6d95809acb591461381a10ca22d3c5ac86d32c2e56044f7c14b183d23ce9cf89ef004a2c4c5b6827100da2d3c5ac943716d61ca46b2877915fe178c23588f31d8e4eccb148b249d8f2c4c57f85e328ed23ce012806d169e09c44f78d6516d62d64369943716262d3c3bc8aff08d61ca44798f050f5a588c76392b900ca06846134d65a4aa2c4a4f7c025162615645688b6d04e201b45a78b59286e2dac31b89ef15360ee416d921f14fa1de457f85e308d64cdc52e8d65273e0b3439494a92c9609fc14696711e0935965898d25164927be9cf802516261564138806d169e1ca432994a925720b2c4f787792c962bfc024846b1f5a53fa4f7c27129520b2c32992b9004a2c4c036943716d61ca43c18a7d0ae23fd44f781a329ed27be589906b08991566012827100da50dc5b58b59273e27bc2ac862f2c0e18ac3c18aff2cc641141668b250bae490454d92851aca068c9da5285a4822a6c57f8b250bae2d64b2593b4a483051c1e58375088a16a4b2b8415103214049774559804a2c4c036827113de15649cf8b4f0e5249040128b1304e201b492ad43716d61ca43c18a7d09c6) (ReplayFast.packedGroup 6 0x2aea60fc8c71535258e30981a3070a499c03e917882ef2a545658b0d14ee564c52b40d387da47d4069937b0ca255ec26f86cd183e05dc4b151f587da034c012937b0ca25b044b19045201941363de88e127f63bc667c8a6481a70094069877b1de1108e46381e5a09a2d3a069c1e526d600941f693eb0f02183c763961d00be034c65383ef0226004c31a82870845470ea268acf134627b451a8b65169a2c4453d8b6d1646391407e86d3279e5884b188fe120a23d5c48488c30d2e244a826c7bd23e93bc61f8944d07da0094394887127261ca46618b1f16ce2c345a491db15f1330eb6386d3198507961f883ed0e521e049f596cb26f63bc427181a303ca2d3453d8ab501fa35a20f2c1e5118e41320f2ca7716922a5467c88a5253d034e1f680250e52034c9eb96cb03ca1dec438888f1e0a231c9c94f05961a470c5a4488f9e0a2d3a0f2c3f107da009439488711e225134a4194fb281a231cb5340d387da00940f293eb07060794b65936b07da0fc4012877b10e24fac32b960701a50516155821881fb2d943fc8b6c81a7195c012877b10e252a41f682c7028a143c31395cf0336068c89f80fd01a602949b881cd2a7d051632b8653295218d40a2888f08470a34211539396ca2d3457e8b6d16461fe4870535f8a6e1fc20f2c025110a079294fd44d1a164a7c4638bc8a53f2c3453b8b491562295c54a91e1838e02cc5f9504da3c22d3a685d53b14b52f265d58a9a8847108c826814a97572c4c59284259a5a297212fcd2d14ad07961f6878107e20094b65937b29524fac12f81e501020a2c14182890f4a53a42228551055e4d7a12fc657295200941f6887104be2eac21295d5050e0a342224bab804a194ca5483ed0f02183c9b881450a1e12f45e48bab050e0a342264bab97560af49e6844a9793068c361929e97571e049af8ee1227e1e940cd827f0899051631a8ed1028a223c143828d088a0abc214488fa8621ea4a43827f111d097e12f81b9042e0a7c15682ab175611121f8c0251a160fc4af896c126d50fc60128bc90ef6342c1f6872907e21f9c08996c110e2379c9c3939329f65a2c61580a2a7272d9c57f8b25284630aa1f8c02506fa1dec1f683f1208a536c089862b08ee1fc42d0926287e300943bd887106fa0fb43bf9607274a4dc40e793931106168c32c927b2572457ca9f94e929c20fc29d2d58101824e9493d560793ce581c25d56cfa80e2b125e4cd0b004a0fb45e487e702265b36b60937aa84753ec3fa8b6097930fb43c080251792044c23e87f1051622148af4bc987da5a4c01287810c125b045e485a30b4e011c32c927b01822214b66830f22be09fca1195d50f5213b428784bcad9b0a2c0e995d526e15b0632896bd8c0a168ab5dcb3b15e21b6cb4a5439801a50e2964d2b91fea111a685c0251a1657c41f6937b0ede221444192c9295218acb5cc6c70a8a14942ba56a796b61b6cb5353a3957e4e549d14d0b804a21c468553c9813e27ca8c1c46b15fd342e81c936b1a162c445918579169a0fb45b28acf004a1ca45b693cf0ff2438457e877b23062d7c43996b8a3070fb401287812d764faa685c3ed2d925b041f680250e52342c3bd91831e0b40e45898aff08d63c12685c3ed2d865b049b580250f025b2c68596bd2791342e30783791d8e587495c805f23d20c3c1418445089a521c0d1819b019a0cb40098d0aad9721cc01256c1ad820fb4b64cb492d8f231c5a756c187da5b0c01296c10ef640e439488730da65b1c661c7bd118e2c4c6618afead8f1b4c5b3937315620b84b4856c58a12194c31556c1804a4dac1f687812d765b04b61d06515a15b0643996bf9ee65af64639434ad77183c1bc8ec72c3a4ae418781d304fa0a2c1418ba50f4a1ea4222844d26e20abc287819b00155ae66b88ab4ad4f29dc5ea8ab0a92f002ca4b536b87da4dea66fc1bb19bd41964638aca87db00949b58b5916ae41941f6969ea0cb4dac5ab802520ca21c454880250ed22d143ba8af5161211ac3bb8b1b2d4634a452996a72ab3556456356a396b25a7e4648b38a0cb00943b4936b168a1dd457a8b0908d62d5c4318b590eee29cc563804b20ca21c44398b1b155a172c204968f06fe184c69286370c5e1b2c9a28199065a04a2b48c89910b15a3e56382e114a60d148725065a6d62d5c0128871161200943ba8af5167217743b48b4508d6218c8328b1aa6d700943ba87770ed21ca49b59690aa0b21c4b478b24a6d700943bb87690eea4dac57e8b4d14f61b4c4388b23093221cca8248fd818e0dfc30688fca6d700949b583ed0ed25a7c9e054b7881252dab4fc0250eea4dac43883ed0eee1ca44648af1162e12644399269186d4dae01287690eea4dac43888cb2d3e2b7456a9415a82a2b5ab4fc02510e21da4b4f8b07163215e443987750ed22bcc58c8499155655fc70e8a50ad3f00943ba88712d3e2afc55e91db15755a7e439969eab270b6cac95457a3b629a4543945714915a7e3bb87752afe5a7cb4ed6a30da612648ed969cad4f5a9cabf56b78af25ad643996b3a3a22162b58ca6b15ae2a241a582db1aad5abe5348a8713d62b52b56cdfb148a276c52056ab86f24ae450756a994d22a8ca428a8723522922abfc7750eee012c1c281a30c2604ac3679179030a55fab53c36d0eea1ddc02581a30c2604ac09686cb01da))) (q (q (ReplayFast.packedGroup 6 0x2a84b568a60aa9f2efc9068aa086e32c241b8836d06f20e0c1c291d12d52393a1b8c871157a2c1c1b88abd2a9e2c1c55e837f070e5aba1b8c36706e25aba1d1c20f01a6222c2fc83a3158e4e54445860f157617e455f8613148631d4a5bc8731539515e5298af514e637d61a88df499532bac58094571625306e44585f90c26183c02486af1b7e5a3cad488930da65b64b4e8ca9148e2a84a5b8a6687470e8c449887318353a4e1668247049206cc93a81e7089a0a2c7494c1b841e034c44585f90c26183c0248dbf18365a3e5398aad16b21024b474c1b81a6083c44586130c1e1abc60d95a9adae2c1a60dc0d3041e222c309860f009236fc2fc85c720721b4c64696d91a2e306cb689415236e4744b6295a8a82b2a948808a6a9b7f0b3412382490366086415682ab10861b142254c1b809229245518b012a260b8406f832503d6306ca4243a3841e034c81c887307462b7c655c8cb16b10e8e44586130d5e505456e8cab1556294406f82e1074636faa0ac8931116184c2fc860f0da6553cb6c88cb28295b667e48b8b156d5b5e6558aab14a2016c57950d987f24362b6ac33706762912b68ca47241a292aaa7cad51492553c5518b0121b30b8486c56cd9ce629dab08cad71a5a291290fcb41243e2d0a107c20f26f556be52e86471f114d3e4ed8a7ca4bf1cbc65f4cef85c233ba5e2c28900c9083e4ac820f2d8e2f1419a838306da0e14ac9925f16822cdc5618a8d1ce629ba92fc87124be40e49a786472c212f1610796c7207221c4ad78b41166e2c1459c8bc5162e59a48db520d8da611ac39790e120761bbc3f9920cab5f21c4ac980d3041e5b1c31088732b5e40e4b6696d4ab5f222c2e395af20725b44b6acb4d16da1b4cb69d3cf0e315b4681c925f11925a22b66c64724bd5b1e069837910e2222c317862b2da25b1c95c85090a561494b6656d18c325b2c18892b90a1214ac2b696cd8a0220ec42282a3103d5b2e050815701995b1e188811b065a060422356a78e62349ab49c8572d255a5616d8108ad272f2c188568b93962bf2107c20f12b15a265a78fc92d0b34ac57f51bd956e2a84b448aa4841f18dc43991bd041e0de41c183852b2658744389610ac3b2cdc5a18a6f16764794554420f81a6083c166945d9e225a2c33d4f118a6e5872107c0d310e246f46f38f1110e618dc81c8621041e4744ac995af1a2e323ca2e420f81a646f44bd867b0a6e14a4297863510762114151881f00fa0cb40a58011041d46f606991bd059a0e0cb42968b82ce058422656859d3e19ecb0ec52f108946f643891bca3930ee46ab51bd81a621cc8de95930c6e18848e495af070a581cb08d03924be50349a7d34f164556be439888b0c2a56bcb03cb052bcf3f6454655afa4be40e4651934f281b4efc4648baaa69f47445a68b6d0da64f3c68a525fad0a2c428e4d1bd01a621cc02591c9070a497c972d3bf1531497e8e895af085a5a8c4649514a39321cc8e4888b0c324b9433d94f7269a14a4407863524be4d3c73a8122a5cb06740b38165088e11340919487058a537a8dec0d310e647241bc8871111646f4a068615008e25ec74f867b29ee4b942b684bd09dd25ee1ef897aa81b171c4388379239218dc310804b0c324c5c03087cb0a5253dcaa1863524be4d3c09180a7281a564eb518b56a81b40e494f940d2a2955ee39e8a70aa2b2cdc57886d32d29503668c8ca2a5634e34a8a529fad0e2c42069c02501a63564271520795222a1c9038a8e9e0b3c145a94fd9962e34b45274ccf95ae2b5456d8ccf14893e9eb088aca9b73197c5d88bad051622ca271c0d309c636e432a8d131162572c6174db981a600942718c990ed223aa318cfd926422eb2271c0d3253e36e432a8d1311623e9c1468bd31c2a0fac3f5815902be18c4366850f09c615d25e9cd130caa2f4c60b4db9804a21c46dc4fbf889a521c0bd8c4a9b735b2c94f91d101a600943948db90ef61ddc704940d23a23824abd959311d538265658b6716a62c345a488990da621a47df4db9a53e034c0128db90eea3824abd92b11bca23aa704ce0916a536e694f80d30f0236e464d9558ab271b4c4108de52846564c59295d598562bfaac9c8d315e2438458b557b969e234c59b52b1a562234c54d8a7d20ce2d82958ca6f151a419c59d4fbf9a2a2c7a704d29f01a600946dc877515962d2454a8a7719f227ac3d68c9515c536e606987811b723efc6894db981a61e0464d929f0e5254ec6dc88b10f5a534c9588e092a7f299c67c8a849b73326ca9d86370cc2536c62a8db8aa772d3c56e88d7166d536e7b392b129a653a4a6d93951b822aeaa74caff1f923702a6dd4db29c32bc446b8ad2a9b711ac69296b0a9a72c4c58288d715a94ac64358869150d4a7e06993a5253e43e495888eaa81b2d649fdc8d316714e9632a8d131162579c5d6529f804a034c87c8781253e4e8c475860f1a263b1c5d653a3a1f24dae1bc92a8a53f492c06950f998c22ec495143ed815a43e2069c0d307da47d672a8b5687e33fcc51e417786720d4452040d3ad26009406995f107da5b3401280d30ee21dbc02583ed02ee2c4457e8b23093215e49bd93eb10e62ad44b18e1d14b505de1f8802501a61dc43b7804b07da4decb65817712c64faa60fc1f52ac105de8e88177183e47d41dc88c71626534c53e51f5a746) (ReplayFast.packedGroup 6 0x390e5808a1fa6b2390a4dec1d722c119ee069820f0296042c1bc96c712f61fa433d83b38a661c0a085c87328f2052c10780d30766108c0858acf16462a6455a8a5b0676037c7ad8b6c8217034c21191d1137a042c0698423140a287c5638a81153a290c19d80df00b62aec307888b0706298c619c1f513ed287e8ff80d3084628148e88a1f0772108c55b945714b9287e4638ab11ede295a502d5c51625042e069842323a21c6408589bd96022afc5528a8914960ee450f471988461f1c85892f10e06183c2b886e92d764b4a085c0d30846474438c8c33140a2b1c55e89bd272a2a0454e8a430b9e02cc19d80df0216036c14b89f70b72008c48981f509324b6a619c0d308461c648e88c3315222ab45298f6f881246ca619c0d308461c64ae285791de647446198a7f147e10242e780df063e16e419a84991116183c5424c3381a6108c1dc93bb1482173c05983031ede30ca9ddc0d3084610248d993bb025e5a8c307943cad47222c4b4833521ca28f2ae2ca871546544ca7ecff314911c6677994fd15a10ece9bd83b316462c445a085c928f2052c10780d316da4f3c38c87c721621c0cb4e845f2a791c665ab947916be1b6c38c43b387664dea904c615241153ce52a8e0f14a50ece0a5820f01a639341d996a2a81b23245ac4e4d8f8e1c0c22f90b12d3a3934a79940d162d39369df96af1c9a2324ae256bb92d20b3426e8844ad5f2c4c54d8d2914b95a7630a8f5e87670ecc561960991922b421d9c3b3162e232459243b381a6083c0a58ef328f25a1c2bc83b32c120e147af86152c2a0b3446496baac2b5174315862f28d6322c3818f770fd2210c75582af103d582646493bf1552293cad4c4091fe53176166838328ba18ac3178c8b1c923774226870302b21fa21d9cb4326ea2a6c32383b90b22117c62e88ac8297083c069895902962c44591857907664fac5918b57280a21cca4a920d95fa483455a43b390e625640a58a9928f22c445ab80d3076542c68588bce87672b9c56783b10766296caa5954f8c2650520a5c20f12b2052c9f580d3280a5254826c8732a9e2b7c8268ad4aa9f21cc46593e2a9fb2d645b086db2db15256309837f1115052e0a593eaa02f1b34b04862c829751e44ac820f10e6052a673c4990e7a341a5e7c7c70e061c14a3590168297034ca0291d129fa2f3c5638b0915be2a44556949520f60cdc6738a5301aa0bfc053814b287953f68e88b01157e2a9456b8a89292a0fe483d83371496184c8699415870e222a5e7d1d1282a50f473a934502962f3c55c8ad5148a2a7c541949528af0cec879414b8c26222c1c3804b024a067c0cc87e902961c0c009946b195a18aaa1ec62f0c6a52a4a3587dd0e0550563e390b12d8a1c0c382848513be2e921a0d6d5068228fa5e7d1d11de62f3c5688a81153a371c5214bcfa92a2f3ca0a8a7f20f62902a0ac57921b2383c52a4bcf950e2a8c5e78a48a80b183c2b8888b0d9e1b1c8d7819f295250065f287e905062112906cc7514b5335e66b8be2a3930df493651c38f8e1c0c382946b03be075c92650b18f8e1c0c382946b03b60744926504d95ae2914569805b153d335e0dd80709987075c5f143b5a8d60dc6aa1898d0f5106ae0b4817b0355083e4388371169a2c445ab820f2072034c5918cc3076a2bf439796ad27250ed65a68acf2072475c3078b6511161cac19a837907062a648e183b514f5330e1b88b11041e40e406993eb16462d345ab8c092d5a2bf2604c60f11165a748d743a3a1c62bf21b8c87106e25b241b896c307460dc472a44238c263d7a1d1c873041e0e8c1b8903901a6108c8e28c0911160e1466194fc98131b4c44986132099108e10783a306e2034c307888b066a0de41c191ff08465b321d1c3a315ba0dc44708b4887470dc4b618371181221cc1d18371041e40e406990b10c26335a858c6d311264136a7e88c72db13b9e16d889310b1335e445838706fe41347d343a386e20e8c604cb5311c22b7a1d9c2db20f50e8e43983710746500458f43a398121b4c1d1837120720ecc1be96be9813083c30780d31115101e1f784eb08b6153425e43b38af2224cb5943a386e250145864371841e40e406983a3066a0dc41d9836d23ae0de41c1838510e247442038ac5151e42c45284407a3a2500c2038a8114c6290c6fa8aba880f101c54491c914d5101e3698c8f0af2569cb68954f2c2a302477394bd0522150c906840714ce335c5425403a8ae2a421d9c87110e60eca880c2db20590ece10783a306e20cd41d98ac5272a2ae454e910106fe0e1c54091d1287a298a880cabf158e034c5218c751576183c8d743b387460cd41d98adf155a2c6c1fc82e1177e294c1bf83872ab10ece1d183b315ba2aac1fc82e122020e1c4ed8a70a2030cd4a0143b3a072083c1d18371282a56a456b83b322020dfc1c396b0a2032a941708ad70766292c592907b22022a241be8a6aab530dc406995a9070e5a74a4c96ad8b964832b4ec571190e1b1c0908f6509e6115c77a55a98da6224c19a80d3235e569cad496d0a35f15c436786c702c252a40d2807d00f646bcb47c84510861f3440f54158da6224c81c820f07460dc406985c70c1e184cb68968f15ae2a941d982e12db2505483d837d15115a3e81c85c70c1e224c30996d10da60cd4ad4d6d91e0e553c8e882e106fa)) (q (ReplayFast.packedGroup 6 0x2eec55b45418016003c2a04fa79d0221cc7d34117822e23aa735c615008a1dec79686ab030e05f473556b187ee2492b57c00b001e00344ad54db93962be28ffcad720f6292a2a0c00d1385045e08b8ab91586235c568411789c619f417582db29a621b44ac8e6520be15048ff811715d2484e44c8d14822f15e4732886d05b6484c3bb8873022e4b4ea088858a4270ec4175953b242618dca6d51ff9cca1dd4439811725a5150682f93590a81417e8ff8b248a83256443682db0af25abc56d89c11412291456e80b30b6e19246948d2d01b218dc2a0905f11695abe16d83b120f65ab652788d714b95a8e1d8907aaa7f0ec4b585213991e21b417588b123321eb4a9f846b24255a2eb458b229ccb1da473254838a6215daa3fc8cb15ad40163bb883c97a7224c16d88671a29138e31084e302162d54a41947f17a61b4c36d8b4b133251b436986db16ba2d2c3e38acd0c4226645b483b905b62c3c17590052c1e42c2802c86d14b202cc81682ff060629e419a81bb059a1c2c124884509c201225e9d47f2906042c5e98b4b1966401271dc2c703b6461a67ec86d016634a467e830297a751fca41810b159a138c5e982db16aa2da41dc93f1161e21b459085792c422becb07857114b252ac059902d1a5234b417f830314f211b431b864d066a06ec3758e3b059a1b3406c8249031a00ec083547fa90651fcb5156ab8c22066436556a382164912b49c47f00c94bc632685949c6718442b88e32925321b4484890d11e224a405682ff06060d2c0e551d589e6475427a500582162c3c4368acd16d2224c97843fb87f64012a41c10b167e520cb49882111a63b4ab49cb6319364e7a62cc56d18b1192643680b50c921652b36c86d1e7a572447b86452c6b02d42ca55c98f8207245f650a199362d8a00cc73100311b7e36f90a0a66f178c99b557d8f8e55f2741c85d1d0522be4578e86a47f1dac91f526187be49829f4c73727d1508e43095c8a6472084a114cb1a64632c265bcc611c2e4a8a659ccb3196e305a9a8c31f01ca038c9a850e18e824382899c8692d550066899801899c721b46714e2790de389a81dc5cb207551de4359476ac4321a4b56520f8292483ab0ec84d2d254cde436933684e30b04138561190da3462af2c05f2c69558e9ac9562aa7b51e4a9e50998c0a42625d0c6bd174155feabf8422a7673e1c9d942bb810e0aeaad9c4152b654b06007913e915f22bc96051e78f3e479a939c06324e5015e1348056a28f21ac8a3507b90da41eaadac4152b69572e39896209e7b21a479e549b80c6526a117c063045d566e2d0959aa66b1b6c99a55c98bda4cda7b6ccb11ed93f864368fe0a627181c98955c5858e59b2a11c70d284555ae3f09084a65b0da499655698e5a303a83fc5fb20fd4c7e466931ea4df14dc9374dd98ba2376293ec85d24f9474e2b891d2aa1f0e4cae4434188560d025bac2eb16e953f61b08c84a98b21f4a87450d80fe1432767c4591d9d3e1e1468f869c77150c51889e9133e06ec0e081c7039229e447b8909059a23c48c3849b14b21c4c38785b901ba38ea8c3c381230d520e0859538a8b720040fc8e06a78f117c69252f185b6587a8dfc7c725e1085e4748ad48217042ca3f8216876b0ed43824ba58076043a10bc10b042e37945d244078c2a18ac8df8406a77721b468a53a5aad22ab2667cccf16793f665928ad114ba2ba486c8ab69f7f14ac3f54e1f83be1c126e2cb131b8a2d9a10bc10b1c1221cc10b4e098caa4e9468988b1051a2f4cae583ea842f042c70f810b01a6197c3308217185e266a10bc10b0cbe085c0698fd91c120dfc6dc94c511153826a0891d1294a23ac4388fbf290645844698e089b8b2d3c5928b591686371457f4fd98216085c7ec93a311d54df65a7872b2ad54b6e9e38b129fb3085c08580d3174a3efc4388fd89f7f2ec464a82870516197c60b838327663efc1204fd9a94a5044a41916111a6333e5868b1f14ae2ac49be8dac974b23ac10bc10b01a6333c7328873022f1f244599199176209fc5d2865525b621c41428e4b097a20f4407828928b63f647408615042e222c2788117023a1ea40dc8627014a00ca7ecd19921f21954438863719363f62667c10b199e195468988b12b963152667c873199d3f66a6991b317563f6446b9610999f042c64d90f901a6333c70f92db1cca21c4969d1d128224b4a96dc65f0cc22ec462a88b3050a3c1a969d4a51bce3a0430a888b29a646cc216916111ae345456b5161ac3a2ce2667c871199d3c1e4228e4b0ae5333e08590f923a2326c0698f072b92399464d90f91c3e18dc3308bb118aa22cc1428289199e20f4725881f055a090419a9160a3ff2b5c46b8b169e0f2af45618abf272a2b445218a9d0d0a34da667d1b3199e3c1c5d551b3951a2a0c46b8a9a999f333c8e59161a94a45845518a9f14fe29041d8907aa2c352948b091ff23662b5c7f98a44a3ff2a245df8a3ea367379c8d983b120f6292a8d9d1b314aa227468a5161960253f45434e65a6421f644cd467b9cca2c02085c8710215083e107873d0e6a29da107caf90e6e299a0a5c9bd03ba092412282c10431042e10780d30296042c1bc867b0846222c30791612572194c315946b0a561c0a8b0c30f0622077cb6595e49edf2af45848b0116262924551948501be481233dc67b26f5) (q (ReplayFast.packedGroup 6 0x21944498579191a1ddc3ba9515171646f2646d06502fa042c35583790cfa3a2c44593a32d9a4984a8a94f72cfe32344648b4ea747171c2bc91b282fb41947b58379021606240be8873088e112c1ef92b907ba4eecb6390392746533eb698b6ca7771da43f4870308fe51ac299900ca7470b34085867d27461ca43ba882f269a59fa9d1c5791116171c8d996cd2a2a23245a7962115fd46ceb5f88c9216355cc5545065a53e3dae64c8de5274528165468a051ccb2a546f0c8d31535281664d92e49333559c557493d89c624f4475496794a22eec555493d92b243e48d944e38c42138c08b8b0f16aa2b3449e869f0d3a3fe45b58de112ce281436986db16962d744cc946d1cab0b143e3880f107928165b588992c51259e08b84e3127a2b345aa867d16d62b941fe88991186491446a87fd0caa2d8c8cc8b5c927b045c5aa84e3140a1b4c36d8b4b16ba259c5b58ef926f21f3c64d893d2862512cac74a05822e2b34587896705b62c8450293bb113a37945ae4a0585b621b45b488932c3d259ea9c811789c60bac08b8967140a2b1c56886d30db62b145648e55159e399483287198ed21c62732cac5159239545678ad111962ae272ac6552cbd281634e869f0cfa3994b488a0516ae395458d8b090cfa0bac6548a5321da3daa502d691109e0bac36986db140a533cb7190b12d16231ca6d96daadcf1dc443984232b714db636996e0a1630bac654936d10e61da48588f1aa6db4db458c56e385d65b74b70876f10e6108cb71950701fa230ab71c8c72b715b865a688c716915ade1c1877b1115533e1759691140a1b4c5928b4f299e4ba6307876f20093996974865511623994b5b8b5316b25b7e46a8adead6f1b4c36d95472d6e1f3c5ad88d515c15ade3698add11aa2d22732ce652332379aaa3cb4f0f9e2d82974d2e9286b2d6456f88cb16ad4ba617586d30db64ba4a1a93eaa99f272c57f5435a86a50543b490b1299d50d65a78b610ed242c2974c69d0d3e4fac36d86d305d64ba4a1a82350f8e533e5af88cb15c108d63078775111615c463c88450e0a0034141823503c150d63699415969a4f3e4658adca5d34bbc5a78b610f8e31e24b3c96725d13b9e3bb941492cf138c08b867d1dce2afc5689435279e195464c8de5192a326c6898ac5299e0a3460b90e31f7e14d4298896715754f3e55e886d157e0bac9e796b6a86b2b4455e82eb157247fc32a88b1116a0a341f5815f24262b44b6b941791aa2b2a909c9cb157547fe55c88cb159d3b9e27181170d3a19f416d8ee70caa22c445a828d23fe32646f28c9b182e37b4a088fbf0a6a14c490989671a2a2bb458f8b19215a2c724b3c69d0c1e1b44a0b843d11161dec5d08633097a004c4b35213a8222c4cb3188732a26230a8ffc655116222d414683af05b60bac70a83eb02be058c90996e1286a15d4368861323fe551c44c9452a3ff0b6c8ff554790da507aa1ac60f286a1eb444c94110f9e2d3c67c8a7d0ef64012a1ad6e12dc6551c439950f2dbe50d2b72c88b10e60e22aa3cae914fa21ccaa356e385b6482443994532a1e5b7cadc56e195aa2c4c586889907fa5b7e3fc88c2a427195445882db1cca1f246f69411242634545928ad72cfa08c2b6bc60f0a7d484e56a8b132cc608c2773c2db09c6045c34e869f0cfa0baca3c8ee7140a5b5c9098b22adbb32a43ba96c8adaf0bac34f869d0cfa3b9c502947905b6224cb6b8d152db72c944638b1eadaf0bac7738a0528f232a444983b905b63454525887328ae2a92b64c60f0ae225a4a8cc04722e932a621181a3070a184cb668777009645e4096812b01da426c06882c5083226a2502cb0116262c442a088c7161a281458988c7161a0b1437295192dae1b9458988c7161a0124b648ca8940b2c1c439876908462812b6bc42303460e1430987770896012c20c9178ad931ddc749c3831d2625a2a8cc2c50eea183c71c8969101e5462773c2eb28f25a0c773957d964a3bc656b88cb16453b9e9f58ef11dce2b9c5b68b4d11320ff44e588c315fa1fcca1d85712af93b9e2bc8ee6a00b10b44454ef1a7d65b247788ae7139627ac57e8e8114f53bc64e590052dae232c5698c791d021eb477856d795d22bfc4f58e8114f95b269f582db2d922b9cb518a5aad930b6c1dc89cb28a6232c5698a450c1e02cc17f833521ad514e574907b14b94016a2992ee98f31dd42b88c789c9b0b0c8024bd391962c4208bc4e3022e393459c96c92d222f4ab64ce4d2b2554eea068b569c9b54ecb4888532a761b4c36d937b0cfa326cb6496d72d9a3934b6356d7993619f417596d70ed242c45af96d996c2232459d56d79ece5242726cc9b05d64d64b6b88730ed23c6c7268a5b17762ad2745c383059a397435581891d155b5e5a696d1a7822d3aa9dc8eb0da62564732953aad2332646f28de6a6db272c5794e0b9086382c41e4117822e4ba65848b1b158e21b42bc82db2d222d625e9cadf11ae2d6208bc4e3022e4ba45e992d3964a2c5c4698b1e97a74ba45e98acb158639f64698ad097a739f42bc886d05b64b4c4368bd2a5a737949694e7da5d239f458652e9993619f4b688abf272a2af4561936d0b923e2452196cd25d15b461758c9b28f25b24b638bd385b62f4c90956cd870a185486b56c999364a7ab63cb25162e5b164648b22a427484c5b656bf94ba) (ReplayFast.packedGroup 6 0x43841c193b315e2113420b8e81034d101e8ea887d02fa305464a8bb1050e273c07080cb080e2c244b98b07161a2c2c58994850e5633c2203d1d510fa05f460a8c9517620a1c4e7863701c2032c2bc85c9080e2a6c6e284e5070a5322272cc15192a2ec414389cf07a20a048c7828b088a113420b841501fe268497786151d02222c9dc8e2709ca2e42203d4a51bce234c5ad8895152a470c4698ab081c3032c8ea8de5243e331407086470b92232454d942d1b8a101c21240e18196331490f94a516ae2a645a689a316da4e3451a89ed16ca03f48da8afd10e641348768a5b01c229ec203ce6b2382101a065d1d510fa05f464c8c5d1d960f2c1bc81d703be597c3b488732b6a032c8e7956702921f6c65c8703107611e403c881e8197077c0eb91bf299e1f1c76293bf019623244db920f2169032e4d7920f01954efe4d2920f2361464e287863298bb4754b2f8c9910fa05f48c98c5d253e21cc3b493bf16722a345a18a6f24d22aa419c89f7242e037c39e8a4f2d3a2bc29dfc87328f258cca06947910e658cc3b49683277e23245b08a7d0db60ce40fa89f701be2974b4e8aff0e7a1be262ed1d50ed2326416683831d163174b4e9614ad0721ccb3fc8c9156d58ce2bc871f16ae398654c8b5f1cc22ad28c9c769193246fca6787c708be4444382967f179e277cac784752532463cb41968b23261504b1989c2ad1742d4b1989b6ad0746c44d29633882e58cab3fc769059a5aec7bb8844acf72ce45a988d316b159b64638b12acbf475464c937aacb72a6c55b8a7d2c530b647ae554b828242e2762c4791d8a58aa9a5d54b16b1401e134963b2696203400681470756401c8b1520f829201f4b2d920f061a463c7189628a41f05240528f0d241d596e05c80eb014958ee4078267269558a60a492b52a1618d41ce85092c7e0c42ac7c7db1c5555f6030805f0fd955ce02f81df17c9559e8b180650282473a8b2d16322ca0c440ef96cb239d552e5b38b61156e4fa453e553b8db6343aa96c37f2a29512e3e885092a8650c46c5944b222a18d40a494aeaa2b458c8b2831103be030c0324e7f8ede39faa7fc37f1cfd53ae38481130e09536e19f81f510aa246a36ec49b0db9533e3b4901aa77705041d64ccf90e6333a990ca6906962a8ca42905185b2246a699d3212529038639585c90d0a15e42da849b093a5724828966d0c9234ccae581ef121a2e3407088f8a3ab4eec47544078ef6011430a91d5080d50d646a8ad4a82f53ac45853ff8c9a34629fec51102fd4eee43e817d12b24e8ea7f914ca72b22346b1537d8a1e58eca7b536d96022c24583966315d61cbcb3d51c385b23452832c60f0ede222a68bc10b0d3e1a7443983790ed2323444591c30d761ae468b82c508960abc4214d17903e10a48324c1b90e63dac60d8d1723e94b9622682a1088d345e7b58d17014641341708cc52072224c9b68d14a09b54b455a4d179ed640e44498fc925c933167468b1298373dac81c810b0d3e1a744398379191a345c6b68b57272a33143948c1a9a2f042c34f869d10e63dac826810b0d3a32347b5903906f21a7c9be8b2316324b7c576872f272a345c3bb8c1aa72b0b144079077089a4ae4b118e90a6fb042c34e8c8d0cfa272c7b5903906f2042c34e869f15fa5abc60d82c50e521ddcb3f90772c464ae4226534f93962a82972cb4f156e4b263698b8aa09b32341bc854110e62c1c575872f16222c0481c8c1b0eee59fc7b7804b20ee32ae30991788e3318c454d88991956326454c91fd0c623264a3c8a8715122a44439871923a24ff45494cab82162a6c44c8a890c621a7434f867d294a32ac54a88c71532379443993fe99572a1c5448a9119525b74ad38d41150918c63188a811572042c5688abd0d3a19f465590f9282d32ae5638abf159e5b0c9098c8d8eea3f62318cc8d195618c4a1a904d27d542863b890c2a09b042c34e8769292a21cc7ec904d2392552a7ecc60f0ae2222c8ac91749df30df43b8926c9957323477c8adf16b232ac5ab90f911aa2d4a77ccc8d021619f477c90f90caa4924a088fd929f621cca8788c29fb32d9c9fb887326fa3a047ec4ef99df255f2449c89311322db277cd3eb1df2042c33e8873214146ce5a78aff2cb62d82850d0a123662b9c55a90ed14b652544ed877714f546ce2bc88cb153e272c5698775292a34dc52250a195d22adc7ec94950eee4d3a77ccad516265a0c87c8ca391aa2c32646ca8302162a6c1fe88990cfa24f454c865511862a6cb3a91991fb524f64658a8282fb05f449e8b6b167e4e7c46990a0940b0dd493644e383ba26f40c9c249048a0a7c10c417d89c624f40be96912b2624f42718a0502fa5a4408586d30db632345a68b5f26f60de40c94c8d89c624f40be8c8d2d224dea646c87309c624f40be8a050db61b4c42986212da232346518b16991b0de43b4888b0b8e042c33e91b32d9a470cb6c41938f8e46fc3b487030d56470c23f81892572064a502c17d2d224b920bec17d16722a447b5953a82fb28147b5937b021605f4a5b8ad1157e2af456185c9272a19f4b4b96cd1776290a0bec8731ed65b1c7b5810b02fa1aac2a485571df210a48329039191a533a832c76906f220ec3ed92c90fd132360be810b0d56155c2a4906506f219f464687691116397441d82cb0fb657449d14c8da0ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8f469b945c847b108c1c281a30c2645e43c0823d0895069e0658233182a015c34f88730cfa069c78d95b519564e1a78dc69f0d3a56f4005800d25be5abc6b680171fd226aa776c423070a068c30991790ee2012a655d3f71956231cb734caba7ee012c5d988c727c12ece1c281a31955069e119944b2532069c76583791c5a56d40ef92cf06220194314c15d0899069e119805728964a64065869f0d3a069cb0d946b0c5210541d5800d04c22eca5fec3852d4108ce06582330caa4faa26ac26121721ea2119d3eb00ae19f4a0693f70cea21cc5fe80cb0d3a12ec45a88b107b60f5c94a852b23023bb406884d50c263cfc319839f074208cc96d8d331e0a172c2bc93851a825b7a119c387111604a411e82332bb600ca26ac4d526ee3c6cadc90ad15da2a848768a46a81b07349f54f6396b22c947e494671ec54596a018b449e0b2c7c46a8ad69a672be446a8ad297fb12349f5488f9fe62972246cd331169015e06592d300ae12349eb888f26fa231c78249638346184c365448d80ae032ca0692d310e6459432994a928fa012c4b18bfd28fa21cc246547d87061dc416381db08464a760248248a2cb18bc315814128d643bc44196b8a1df4ecc381852b00c93c761c281a30c26049a5fec37913f64592246cb91270e43bcaca871f28f212345ac8b611e3a2a6a246c48d17fa2c6c5848a7315222bd452995a702ee02cc06f92f497fb53ec5c8929717fa2c0494e95cc97fb0b647078b1d15ee016c52a448d954a2ab45588aa11fd22aba02bd40d01964b4c5fe848d0c5e051c02b448da6fa194ca549299091a105c20a92c129c655d43d687f31e0a231c9df448da9524ed472d848ca8af0b64a2b545d918e295a5fec0cb281a512ca0b8bfd090a517428785750d9a1b1c0d0888327660192a2ecbfd178252bcaa5862ca82f512c32b94a921720984a7194ef0c4e5542a06c0cb25a64faa02bcbc10c5655b495a848d001a015c8ae82892ba54ff60ef8d009da3231c3c3448da6e214445fe8653091a3b444f395f909754efe5ac8b2515fe438c5a74bb38f3e2eca9d9c70705161c0a447cb59111e47145a75393828e54a29becb57169a47149be504da09a2ada9bed39316ad4836591920d16ad4dbe9b281472a1609bc03a536580f601f49fe52d38caa344ca0b8c1507b64a542988bd10d9a1b1caa68613034943465ac8a7d21a22a6a958ca9b23fa2a628c6d663161128a60a4800b014a063c0b1918c932f26bc4ad893f135625547d989ba9217265c4f08a291215263e4c789d91442242a3f6c5370fd94a7e7ba89aaa43f0cec5fd52178586483e102824699f72d5c5a686d319f547565f491c38282063e0c783aaa3832d5c54c8ae714f6016455a51b58a5e4586422883b05460b3a88cd11915e544ce59c8a6f0e7a485a457cadf115e2a7a88ccaf52ce6299c8d18aa09f671ff436d873d17a93b1654f8a4514ca2b745418ebf85b24462745cb1114b62a645a68a7b1bea2bf2735cb11169a2bf4235938e9c4f1ecc5494de583ce064a6e2cb4d15fa33ee3978bee82130b640844cb98fd21c0a2bbc4f309e214b42bb4c5d8ee20df427142d39a3e0b4a5ecccf914c5032e43880ca9723083c5a98a730e9e2bd24e7c337067e297a28fc3370a3d26de5a98a771eea2d6a457ca651eea2b8228dc661176230bc75644e5851a0fd215dc53509190736a3e9416834f362caa586328197032c58b8b2523aa069c64d96c4834f032c96940e194260e92065c2bb23aa0de443e817d07960c4405380cb01c2326c81c81a716122ce49b285c91a31069e8ea80e119364a7c15d91d506f221f40be83cb06220384ada8ecb0196139459b8b430da6069c4578b3b07561ff4b6590e32d9a2bc20d3c0cb166e21f40be857923aa0aec76580e1200e07340d381e3191e3d9c57880632265139615d91d506f221f40be83cb0622029c07095b51d96032c64d90390b92146c45783ab2d965b3427248af9d7e284a28dc5c906f20f2c18880a7193640e40d384e599f62d342128afc834f0de41e583111d965b34b6583ab034e284a212c6d30e5e59da15dd1d501c2326cac982bb23aa038464d80cb10fa05f4439842512e62c1c5858a69162652143988cf0884b40e42bc8425151a262c50e8b3716862cec5a0916115521ff44b482d921c6171c57896cd17ba558c527851b0676037c5dd9457177e3a5c14b85b9078a42aa212c4e50c8e22bc4648a9b1e06274c57f96cd08490aee8ea80e119360aecac941a799360b343bb83831d1651749be92b50c5e018c02f87cd079a051c8888845089a347c2b9922b034d0aee07088730196475443e817d057625cc5438b0714d22a8c19c82d9136e5b34a8849b795461b4c8638aea8577038443980cb23aa326c410842b10fa05f44e78a8d13aa2cdc5a18b4115521b4c16c81cd14de49a40e387310672572c8018225063a58c420882ba839b326c166877707063a2ca2e8bc117fa26dc95a8269039a1f34a4d49cf8af2038443980cb23aa326c2e484e50c8e22bc4e78685153653a47c496cd14b9273e2e485791396232457f96cd2d7d22be2e48aab169e1a146d68a512d9a5242272c5c90af24e349b796cd256103868ea80e11ed64dea203c8af182903869bd80e10196475443e817d192a0f4460a8fb317620a1c4e7840716722cdc59e8bd922c2) (ReplayFast.packedGroup 6 0x4e525e0d07101961b3c42086130f5a07fc88c936d279e274ca0141958196015c8a88263038a033402d8729032a1fcc4aa88731cd641c45e0880d1ec744649b693a7279d0656065805722a2098c0e280cd00b61ca40ca8d411ec5433e23593aea0e32c4c5748b4f156e2a6c53e83c3139e0b646ab4f6381963d8c2ad8569292e4b7cb5785411ada11ac81d4f638196033442081ff1f9613945cd83a49dc354bc30986c69c233fec0078d6d253e450a5cdce9917b60054006822f89724ec20ffd5e51d3d065602b80cb22a20334439950b028e065406581470c260664365865322b5033633e869d0d3e3b8202dc1c504c6015c065915103fe21cc02d842700fa051c066881f26ca401c244923700ea5864a54916327690336973856f22c60eac8fd828120e1016e065805703fe525443981c504c64544a858d411736255402d85691c962034a978fcb295203341174b9b9d2220f48b1962b0fde3f2c1458be883ff071413180570196454470896e510e607fc213807d028e18bc31a94a90d7e4b9cb47881f0f420a141d541ffaa1635040ff87f312aa2f042b48e4b173654ba1d1cb2316ae0e8c5a64e4d92ae3feca4b96af0a8237d47ff4e11838a015c065915104c6184c4458e6b2b2e405a6d8cad315ba476c56a4cab954a2a8c55085cb195535067b182ce973752a47c38b9a97833feca4b951d1ad9255603e936f103d07fe9738e91107a15a44ad814702823fec007800d292e35b497791431d3e1cc494f41c580ae032c3bb954f0092071433e869d0d3e07fc161895506fa222c12386b9055a210a4aac0570196454443987772a9e071433e869d0d3e07fc161804904c625541fb89951086156c9bb8bc117a62b525e0cbc128be36c44658adf15a6588456e4bc1954a569c6554955a2a20b0c3bb89551c9a3a445e090cf075a099c7e541ffa5be5abc2a08d6d2b4e35020e2c0cb00ae1ddcaa7804910e645440e2807b058638441be824704924d1c0ff81d92a1601dc95ad4a92a3d384602b81c5058601ec06587772a9e0124439826322a238444ca93471c9a3a44121828b20e352a495a87ee9c23015c0e280cb0eee553c024915105861ddc4aa8e4d1d22256c5e0c14100ca13949fc495ba2b618ba4aac07b00fe0aa48aa83ad074a090c0a09070838b032c02b87772a9e21cc8a8826317820df444592db084e542c70881d9039e52a4a8f894f1386256c4aa81c508494b6e03e81470c5e52a435f82c92d1d2f0606580570eee553c43991511782109c79f85692a5e195ca5482c91c960a048eac4e507492f0602b80cb00fa2f0440f81470eee45449c9865729520b2441e828109ca0eaa655caa515462ab45508aab093211ac39784c49783032c02b8bc107ee051c03e87772a9e21cc8a8862f2b760b24b4786bf111632ac80bc42d153532ae63b945f25b636c4ad3857919563fcc4658a44911f2c9455b888f153536c656b8a890212292a655ca3f150a2a4406f8db098ef405c55a4bc1828e1ddcaa7887322a2542c0cac0fb0316065486742638196015c3b4887317821a7434f8cab23aa016c1318c77132a0a841538c57107a1f749194c77a70e0504b6587e9045e01942b78c7718ad4e1e1d383ad22c60a7462b42638d3e1da4b7286b904c626549a7c2a11085475665580cb17821a7c34e867d10e6015c3b49495179e3b8413189950542210c62b883d0d6a1fa40a0863328d6145400a8f7a84c74544131814117ca41c45174263a19e0eb432b82630c6651ac7bd4ee1a5be5abc2a085cb0e3132ae02b80cb22a221cc5e0867d0ed2553c0248c5d0d3e1a7479f8cab26ee3b84a3c91d510aa215c9a78aa3272a2a1a9a7d34f05b224f29a7caa5269e2ab29bbcb13164a2adc8768a5ca3ab1c7ca3c8ee123aa4b6e4658ad4a3ab405ca3f857921da53ca80bc8cb153d3b865738ab508065182655c7c722212f0643980570ed2032c6558bc100fe15a42138ee1202e54bc32b94a90fd2392c7b1c27b050a0e92770c5690ed2553ca97865729521fa41648e4a9783032c02b8cab1dc221cc7b1901725b6016c5e086530cae52a46cc93fc97832f040e291d503ae077c9bb537d9782098c12c9377aa3e01da0e2d16307aa15bc0e2405ba5be5abc2a08d6d2286016c4ab52dba02e1da48a88f3f2dca50f40a087e917ca1c0c83889df28d60e9431586bf25e5405e025876922a2184ca4a943d02824d1473a87e917ca0494381907113be51ac1d2862b132a109c15086c310853d8e06587692a9e012462e8f3f0586315c7b186572ca93d8e16187690fd2019472681db22aa090a79fc9bf25be4bbc8a189571e37371c7ff4ee1a99e1f1ca35963d195a12142b786c70c26405a655c7690196051ca1e47198a824b7cb578d411ad908ce5918b5715fa2d7c6738a7a80af032c43e8057022e18c40d388730466306c7b582bd95a22b2c4638ace8467032c43e81170c62069c1bc810b0d3e1a7433e8c991dda01244fd8c5d1ede08cc9c396db27ee15e4ad388c7270908ce11982bd0e320a849e6844d034242e238cc447088a0684151829d21721e9215ec429103a3b842224233a5720f7428487d12499069e38c8a8080af032c02b869d0d3e08cc0d386b70ca61954a5492c1047b0af4a8141a78196015c34e869f046621cc33e8c15034e4b04662904d082a4df47b180a30af2)) (q (ReplayFast.packedGroup 6 0x4134119945d1da23fcc8fe40e1a7d607fc03f887301c2032c02b860f0caa22d445881cd1d020f6494a87ad0cea3efc16b856b0a6a0e841588215002a12f4275872921a20e8c45788d5136d0e8e54f88d5156108ce573840328bd08be2b284a3284e53d20ffc1ff0196015c0e293ea83ff21cc070805701964fac96981cd1d021a7434f92ef1ada003400594971ff61cc470841c58c1e195445a83db252a15ac85d40fb8d3e4dba070c0cb27d61954246405b945e1c1a02bc0cb10fa015c02d8117021618c40d3867d1a2e306c066cabf158e484c55e405b8196015c02d80e11d960f2c1bc831101f6104c0e281ff00925b2c1d58a130eee03320ffc42317fa1ddc02541c586f203ec209841707963b2c77681d703be5b2ca5491cf0c6651aca6740fb87962e5422381a32d95038602d80570196454407083f7082e104c20a80fb032a012c73583a31c9a0714119822f101a07fc21284e4845f25545cd84b92cea28a458e8aaf1fe6295207dc0cb0ed23bb402480cd01f61a742728551045e392c3ee87e92952068488d40fb81f61502272c5690d3a210c165843929521b3207dc95725be5abc7ff91431ff6037c2e780b306764bd2070c0570196454402d80fb00fe01ec65480e1032a3a2c439823309ca1fcc4078bce92ab323c6808af289cb015c02d80fb01c2032c0ca807f00f632a48a8887304663a2c4aa872917821392514d3970ffa500a25cc4b91bce4e9c51444e589ca2e6e5ac8b252d1a2bfa514cb1918562d121d0c3a10c6525561628e9110864a64a8186bd0d864df41d240e1858a032c3b480e118ae0aa4a24423395462a1c16c8a2881f7015c065915101f6016c119819510e6012c1d181c512aa39344068e6b0fe6379c5cd8c8f20b22f3e9df84e59bce2e6c64784e509712e6e58c8af3168a2aac8638a7084c756c45a34233819621cc3b48423009203345e7881f0d3a15441178c571c964a6472887e8845f0b2cadf40fb80ae032c8a8805b01c20654025823310e6098c1d181c52a1603ec7238e4d084a3f2c5cd822f289128a658096a9161112e6b408af4845f018c329822e884b15a484281132952547c36684b903423e5c03243a3aafe1a7c5d94263ac46586a119c0cb01c206548a8842310e60714a85823301f6391c7268569108620ec16594a90fde08bea8f8501045d08ce0e2936f1c9a15a40ff883a838b1a7434f8e4c832b1ddc749954f0091038606588730ed2108c02480cd01c215bc94c8195145e3d820cac56f25321f743f48837295206840a089a902d10386421883b05961f6c3f494a9253206840a081690d9a1b442239529019e496434e8a28819b0e0c6df896880b7015c065915104c6071402d80cd10e6038440782a9055e0e948b183d50ade194c770867d032a1ca47374195a92a08cc9f140e18196015c13181c5019a21cc02d915101c20a8415381950e5258ec1d1856f1066458c91994cd037632ac2128de7279e44645f7936c9957379c5888dc516ad0e8e02b80cb22a2016c0668263038a21cc07082a705420654b1d872925e63f2c1d18cab0cfa3662212cb5916262bfc5a793e306fe1092655c2a71956463c0c78be9051652a436386cd0c26582a655d163073e3e1c295862c87472db4a1d83a2832b3a4441e91632466463c02f8ea681c3032c65591630ade065433e80e10e522f04737d5ad1b3356ac8d98b1281c3032c65591630ade52540704cab874e0e940a0814914262fa2070d3e30196210c41d829d057e03847e594a9046742ec2e3823322324db46558c8f1a0355ec5a24caba79e11ac65f9368819b016c0e28057019645441319039019a203c6f388731cd641c488c936d09ca323c8fd8aaa97b7099c4c040cd819a19f40e280570196454413188731cd656ac8384bc184ce03843d249e79f964752070d3bb1d3d033602d81c500ae032c8a88263019a1ca4070841d054e39ac8388bc110661e944f34bc1883a41c497981ff13cd0386066872900b601fc25d81c500ae032c8a882632a1606549f380e110e639ac83889e7a2324db4272d3a72755065677094a904b20afc4208f870749033602d81c50096015c065915104c640e44398e6b20e203342ad8195054220f465581ff22324db46f391fb191e433a0cac0cb019a15bc439807b22a2542c07f81950cae1b0c35f80d1024a5b920cad37d0c5e050403282bf107a0ac42728e6f0429038679589e700ed033642182bf29523b8202dc1c504c6015c0659151019a016c0ca8873178220b45ed84272a163b84329865722c603846804bdb904e044c416807d12aa12ec40f817b200e588c4f386cd22c601d49da94a89783032c02b8263038a06544399151019a016c5e0856f0ad251548b1814727260eac32b94a9142609846cc8be8978345445e08bdb084e542c6a08ee11082194c32b94a91d4f0a2c6804bdb80fa2f6c0bd86cd0d9e194c32b94a90c2622246cc8d0103a63a9a5edc1471a820e9c86483ad10820f54a548bdb2a992f06803962303fe458cb1588412c7a109c16793b500e906560658057019a016c0ca8bc1105a21cc213817b11061b3a5e0c1950196015c8a88263038a03344398e6b084e051c0bd8f630d9a2f04a54828504f60eaa7b1c1c504c6015c0659151019a016c4398e6b20e20654213872910664e4ca5492311ec547ee58c8a8f0af2) (ReplayFast.packedGroup 6 0xdfc30692790259430657f8ab714fa21bc4388b5921822c949d3c853218d4e1e167829d05420e929bec7031c96211426e8f76a6e33764592536f8af62cd29b6c8b311624da63348baca6cb0df480b534f9e622eea9a3c63f1a594b4e85c870903be075c926852900c940c682a88b102c630ba7a4c67d28da4b4c5ae8b6b15662d8c44a87f711a6235459f8ae50d361a7434f8cb30caa3d245908ff9169631945878579152e419c53c8d3711860b0452c83f7034640c2969d46d25d63264a05869b0caa3d2463292d316ce2d6c5588b4926e62a5444a92f58daa4b6e16c910ca5a751b49758c9928163d2432a8c65119a2d3c99c9451253f2a6c39f8bf6a50b07ac3934f498caa3d22680c75b1a0149c656b85cd15a9460e5899183169d46ce8d98b0ea4db0b847a64edf8f9a3b7c41e4e638aca398a92dc00f2871430e3ad90c2a4b3195ca54923783b62f92919c45f29a926ae007800b001a26aa918ca6506ba2912914c6110d8d484e1a391fd8e7622028fdc1972061477e58888e116192fa6a5a8be8a3ab1f7441f51c3a88629242ef8a4e836f06dc10851c1a30e46fe0d98218a1072ac419e8a9486c70d8c9364f6b84fa09b277bc031005a3bdc4e64eeb994a2d8c7b58b48994b3bac8418a78991b32345b18b490e8a2be2646cca5191a2bea8d9cafb08d62d2a8d7cac315520fe456d4ca58e7e32928c7cbe5225b076c03246878d0e44b244ec89d1e9933d60168cf4a3031114225929925720a340af83f2a2e736fc57a913f8e8a2d12898d53f151144665dd8a58995322d465488b0a2132ce4582941915e1433e165883ca1470afc41e507188920464222505993421122823c60b214541060228242a03f1fa499d500786de011490b4fa193fa41844fc4f97808a45d27b5c74714ed3d8e7c3927098a32d346288b5696ef2c8c52d8a99156a0d544ff438d871a09025bacb7516ee2a5a79fd541245228fa795c1db04813b261c08ec89ddb075c3844cab99562b1a3cbd25b074d1e563ca87969dc32d7c36a8b4c9da3129c22e4ec7808e13ba75ec33915653ac63f990e29d4f2bf45918c4f16993a4e0ef8fa09d1741043174e6f858e3ac2735d42314b5393616481d90491391e02482429c47012c0914dc583aa1c126dfc72d0e722bca6ccd2b900dd345e1648249051620fa3ccc79916a134061bd926c99572a441dc8b569953388c839484fa08e22d23cac84f0f2932963a58af2991b1d045a54c6396ca1cfc5a646fb8df6044a60dc197194930265ae8b4b0f662da25fec7450e8e299a046c1c701192f5e25384ea979f45e40d4815d02c216925e0c6d31ccd1e6658e879915ed2e8636990c6973702ec2d3496b9f0e0a2c4b54a2fa08a1eaa514c37d2cad279e8638aba936f2b7c56b8ad314ca431c54f495ba03e5992457c65b291e22d480f91090b511e668638a748d67431c24c88531c3918c65f18f7b03c2018c242454197a24602272d0ed149d12e635e9502891b2d9c5a7874115fd1096437805a87430484023439f9626519ca7442d78f322c0215ec2610f9a1e92158c723107d08be12e83aa842b2a3c16c8aaa834f2c4c57f81a7153507fe5468b3b14de419c59b41cd8ef60e1c8b941a7969e29f46fa8a5c822f4a64223410bace62bd207dc7772a9d038602283872771016e4388057819621f402b805b022e042c31881a70d3a0de47b58c8d20ca306c15e405b8196015c30780e101f6435cb6687750ae20de4b64869d23ae52b402d40fb8196038402b860f2d6e03ec76583cb06f256d49679065089a0c4450981a32d960eaa07dc0cb01c23af402b860f10e65adc07d8417082a0734960869d0aca1b1c3678637034607fc95841cd882a105c30796b7193241940e6869d2b7a44fa0e6c415082e52b48988565282e003c006800b1ff635b400b873728c503ee06580e100ae183cb5b8407039a03ec3f382150d3a1a7c960822f046a044c44295b32532194c29c86d1250a2e8211ac60f2d6e108ca8c422f8ad61af494c823d2386019210ac0e10196015c3078407039a03ec3f386752a163b1c94c895b074a051c0a0808100ca139c9f29371045e4b0207dc0e10196101c6628873209a03ec10a867d0d3a4b041338c6301fe0eb473a8f1d26ee028c8768233a8ba296a10ac0cb00ae03843078ec72c3507fe6628d0b285a517469696da839b032c07080570c1e5adc3b78423008e073402d869d0d3e45d42b586bd253211241d2829d04f6578a02dc60f0ede5adc763929912b6016c1d2814108ea277c03295eb205d0736a25961a81c3032c02b860f01c21dd42b8888b10e607fc0e68fd9292a1a748d741ff84661a7c35941cd839a032c02b860f01c21dd4439888b22a215c40ff8c090d3a1a7c8ba82150eea3a0411d8f3f1086211415489e683ff1dd4a02869d0d3e08d43ee87e929520504b6b815f074d0736065805701c21dd4439857103fe0734604869f046726549a78426839b1dd4a02869f039907fe06580570c1e03843ba8873111645442b880fb039a302434e917503fe0856b7281212dae194c8ef41ff8eea3a0411d8f3f101e210a0e6d1bf0f8e08d2070c0cb01c24fac32a83d7116907161be888a81c3032c07093eb0caa22d44589295073e2f5a084d1c116d9038643980e10196015c0e28cc5209a07345748b6d1536042452e41cd8146))) (q (q (ReplayFast.packedGroup 6 0x145c9d18b43166a177466945178a2e12fc8c18b13169e21ac215894901f629f41a581c7194242fc5f7494994ba514c05985e518d51586589886b0e1a1b4c397805b17de2cd40e3857b14fa03ec52e80b30bca165a28bc3c307622db48a88ad089b7376459a44d7956e30cc5ac44d383be019224fc7d92675125e3b1876f16b244945a744718926125c5c7445188a2127a0b7c16f16662d0431c8b108663136c025432b8d424b1a158c33d0e8a452a11bc8b311620f6470b41e790d2283a0e6c4d3090a12d42cf90d483272afc54e8a811cda290a0a5c4a708ea13ba08dc065185e38aa01bc0450702505c1669329230e347c0cb80370512113201bc045006a0b341c09329230e080c01b819700ca47ec226818502c6048a01bc06100c615b40f3847f0fd20ac427740358702011401a819302361d9ca0b9315029601940e682cd2652461c11b8d1f032e048c05c8037094e5a6211bc56d281a204429a883e839b03ac30a93e30326052c032811b070201143b393150a2e4fe405c892d094e11c4277414b82361d9c26b411b81d607340a58381190a046c1f0935d07c20e0411b844c829707341f0819301d617fc3058615006a0e04022814b058e0b0403293f901720cc4496832b26ba08b443d841b0665052e0e68381190a064c8c381d900ca073c1c08045048e07341f080eb0172046cb4c93f702960caa28bc3e10a5e14c445b432b88e2003c2519404839b03ac3088615273d052e116814b0431064e01a838101860674738414b8836306a076c381008a4704123403787020114726806507020114166856d245613bc238803681d700d41c080450252322428b8ec90172065c07580ed0656052c2b08193039a064c19580351d92065c02283810252031c3b38d01282e003c8cd41cd839a45d427885770a5a39340324193806a01140758c89039a00d47648045070204a405c832b032e052c01c84a7001e3e941608193048e0c3462590708ac3171425295c689af0764163918686573a040758035008a0e0409480b91912500c92e8381008a0b342b38247230e13cc0d984a3006d03b60758035008a32240768f2d039b1de43bd925c822b231c59740ed806a3b240cb8045070204a405c8c890d56052cb008045070200d4764819702963224355851701da04520a5c1cf129a003208ac0eb008a0e0401a81290172031c4d2887510f204543bc877b28f504560a5919a81db1aac00a800f1f4a21d443886a9004a064c98c925481d703ac01a8045070204a405c80c70a2e0cc44968ec9032e128c0078fa50582129425380ed1896073443d40ed806a3b240228381025202e40638517066224b40cb84a3001e0b041f0907081d701141c08035025202e40638517066224b41f08c8901d6252403240eb88e213c427687790ac2520c29788b6806b0e04022811527ca0cac3b9877b004a03ac8a980ef0a2e03b41f08331006a1294642830f0222076411b8065088611c450184d709d930e629b8672940703ac07980ef27ca0cac3bd8025022a145c0a680f50702011450182c1055608fcae281cf00ca00d423885072b3d280e84d842909520f2c1d5826104d2019401a84711d85145e1c080c3033a3aca26bd3e708ba14942a28516865f2d8c5aa909f16b905feae2806481db280c19540eb87020cac07580ed02fe135c0618111065e280e3bd877928d90cbe1f094c7046e0cbc22145c1894613b226bc0eb06561dec3bc811507023acca7e81a324b905fe08a817e81d70454075817f818e169c4798533293d03ae195877b0ef204541c0804501d645e40d181110b8103ae195877b0ee63c049a2877927ca04541c0804500fa01ec0758185032e061c75980a70186280c26b84bd08b64d8c9119419284e05fc61c8670a84f2dbc31b80d3234e1652a0ccb0f1cef39dc5865363830a061c364925d07c2110c11b936294070614a0c877b0ef2280c04f847109da15ac297853124ba483e1f088b694070614a0c81870ef61dcc3bc80150662280c92e51a78af615e458a4a038ad613b465386c88663073c1f0936286574f9408a8381008a0cac03e80f301e2065c0a58a03066200548d34331822a0e0419581971d664f940788045030a064c186844686570cc49f281150702011406380b9018604449da809f065613c425184a5213603fc160920ea76b00540e789bd18e600349da84a923350cae04f847125720194163832aa7cb04541c080450ece505ca13909b09564f9405c887710ea03faa13c7670702011498a811501d606140cb80751d66129c06184f309e214b4a0cd2b92a8a0192a0bc2070582091aa06c4ab280b158427754038ef249729fec3e1273d4fe61c08c84822b04543088615070232149cf432ba7ee091c221832b04314fde03f807b0582091c6258442a7cb0e040228eb309e613c40ce852d261f4ae49878064a77f028c59253b5806a03fc392c1cf04020912198c3810622011419893e5048d1706642925c86630e0418981cf06220f2ca4f8045045a4fdc09183310b82081c3929319277e4ed4214844aa7ef0e040d18c851d024e7a904c01301fd17061c080452412048c75985c1066221ea9f2cc85059a10fc7408eb327c7184492e53bf8702011401a96991ce210fc12353bb891e30da9dac0eb032e39c29d8c54b0aae1b3a9d7c76f2757182491e52798192) (ReplayFast.packedGroup 6 0x23349774edba65e168a4d9cff90b8e0034007800b1366270c2ef85cd234e42d24d9cff90b8e26cc43a9178936726cc7fc85c7001e0034005802520923b6c35495c6a093171c006800f001600e401991a523824124ac451c18ae213b28d2c5c7001a003c00591a512ae176c8d3d04925bd46966b691a50b8e0034007800b0066426c33285a1236204940d188dd137d469622f85c7001e003400591771ffe21848d295890ed61de44a78d731ff546962e3800d001e002c824d0492b8d26ce7fc85c7001a003c00589b32d5e56242f495c7216a41267a693329367171c006800f001600e401984f30ae24122070c5c7001a003c005803900661ca44d98d6d01c23fe439687390e664692070c9b31ada1ca42e3800d001e002c01c80332136469c00b872b0e6a1cdca4b96af127e13c4439848118ba270c07089570b9e46fe43892dea34f21c48d396af0b8e0034007800b007200cc39491bf136635b44a78731127e13cc2b890b525be3a042ea8956a37f469cb5785c7001a003c00580390e5200cc2798571216a13c44d9909b0902016c4e186a90b92171496f51a7936635b4007800d00161cf449f887125be17442ec90b501f6255a4d9c00d001e002c8d3886f1365469e005800d001e00e42e3872910ea4b7c019958922f21734278801713861cfc2409496a34b496ca4b96af09e213cc24085711386177c85a5179801a003c00580390066562476d85710ebe13ca85fc4232016427e1bc888aa0df42244d24c138c06304a7a6c8cf216a233492d800d001e002c46289a5196e23444df906f2962326c50d89c30af63ffc8a8893905b63cd42f989ab19663d344a7506f801e003400588cd118a496c61689a4a09342d497788cf1ff130fe61f8b409fd346fc1244fd98bee12b42e24fd782ce19e27e3c52d0a661b327ccc6071fc503be2ff804506f603cc07793b50071191e589864716d93cf605885949e4321c44398423034655fc5d9807d2b9d06968ba807d1e5a1b1c367816103493c0e438886f0c1e1dbc2b88fd920ca01fc1bc915925ce3b962aa84f29d872cd49b88b429ce313ec3ff87909cdb183cb5b44599f0e059c22c4e3d9f0e059c38484598a661164a5080649c570dd4b2b4db78c1a0e1443896cd10de222c4b48b2515fe2d643b48a7d09322f045a74da78b4622c445a8535182d366e37d96c09a03061c0954ce38c0a41ba669c2510735328658b8b230c762c52647c42d164531ae17089d6987f2b9c46b8b6c98372c644348b0097471a347b4494992be25225cdc46b2635283e1d583a503022652501c3f7074a257a4d7caa316022c4c33d910f16051bce37991a71601257e7e3950f2a4925367908ab492932494a59832291db3c0c5b647fb96522ccc3d98b2c8f833b9458a47bd8f7a230a3dfcafd08d62d323dec68d1de11d9636a874188d61d2499346f3a34e38f2358cae70c7e2b52324c7fb0e29158634e85650d8d1576332884e8a2f2aa43408aa6899f225444b8b2c891b54c4032442d81be17546cd40d385b20c641758b4f16da218c25f80d316d61d14a288bf7226e4e7c216838114fa071c7cc8c251a4e123456880a716c2202c15e92cc885b068c175831928a20b642168a7d0096071c09680a71849123653e8b4f16b233942608ffc885b068c16c82cd2c96112c1d783f705fe41ac05380d5024d034e16c8b4f16da218c25f842d01a621bc19b83c316b20bfc17e86d30e5e029c0dd81c714fa21c43bb8b250df208240f582410b4a0b2493d40d3863200fc3068b4f097e2ba40698b6710de25a45ac8c8f19ca21c424c8b2481a72db401f860d169e21ac3de80d30b46117c6d38f7085f318345cd40d396da2d3c3de82d9007e1834435886f16b2369c22f8b9b16da2d3c01f860d10de2d646db81bb0da61d0443584bf200a21c459286f91fd230ac0f58b610fe6082461f927b2c8e034ca1989ae84132cd49278de8807f2d3c43582eb097e28e44f889a71626460c1048b6b0e8a178c440945105f2165c01f82f7016a02b46068d4921fe1efc8d242f990f23f2201fc5e310d61d14440835306aa280c21589f1134e165c2c882f7015a30346a48fd7114a240c4af803f11da1ac42674209897e460c5898b4f10d625341048b4307da164431c82f887db2c4c2bd82f9884a2cd2104c209097e460c5a782eb0a2e15845748b59032a1d7421181a68413253425f918316262d3c4358a3913e2269c5b3848d04122d0c17c8b6d2cc21ef437786f310a61b6436b81c91746165a104cb1310d628e44f889a70aba1d942678b59041235245f787bf0f82214c32483ed0b2d082601d886b147227c44d381bb038e07040e48a7d04122adc4a486ef10a619242cb8f3d07d9252651c89f1134e1eb43de87bf16da338c31b8645116e240c1d79457007d1d96589886b147227c44d3870d0da6369cae4805b17de1efc59a81c10c72338a17ccb13169e42b45b0894d097e460c43585f315d20be44a488730c262adc802887100e22c940e38d2514fa18dc3b288b116b21eb46d3494d897e21c4a3742f9969e2c4c2158a0316d612fc8c183af07860ec45b68ad1084a253459a8b67091a15ec8568b6105f217745a182370faf22d43eb8e1685f30ebc43585970b220be431b90491a91280e17587450bc655c45fb494d87622b441e18b6d097e460c5898b4f10d6)) (q (ReplayFast.packedGroup 6 0x43b4b564f33949629ac5768b011bea2c6278dc5b52d4a569c575438da0820e3276cc27b05a1384600a80630a6a49326bfc367133935ee5518a07157935b63018fe68073184402280389a571dac91e4d1f83660842687c2891f3d335e93d88f281df12940774c4f805a00bc4fb89b898770e0461d4255923223d409a8254983b02cc7d843db846e30bc33583db11692fa6a4a9481018e47a49294bcf8f9e286e45887030a66266a4e1caf914ae3a0453b49bf916a19ac5dc49bb818a41ca4d5c68d1395269642c86d32d9d26764b38b18932f01fc213498388d6291a4b0ca5316b22c6c5848aad12c22ce24bfc5350b45253e2d185a50a6a206249cc3d7116a253c49c89578cb610924a7c3d7116622d429b87d7002224fc5dc8065218a0284939493f80be260a49cc3d7116622d429b87d7133a0a0470c806517d205940da897e925b0f5c1bf9015061e0c4421280c3017224b413e8065116614dc45a492d87ae4a6c8b647d787ae22cc45a8c03185e1f940ad94b503ae473a3b1caed148e2bac69b8aa087931d1c89a4279984a2e4c0a98279079115de3e7901881c3038411b41bf8af63e2201cc5710ef213ca006c00d25dd00ce16687791c71005e3b081be801b002c7a68ff88017003c006800b0066005c43892df10de35b497788d311aa231c3fc90b5137e26942f989ab0db600e47368d0f2d5d00e6006800f00163fec01c800d0016003c019801710de35b439b92ef118e269446990b511aa26fc2f9917881c32ebc3eb403990e626ea019c00d001e002c01c803301c25abc08c90b50aee26fc46b92ee81c315dc439800f001a002c01980e110e21d8c4ab860d125a24fc07d8387179d24b643892df10de35b424c8873228615dc4df92ef29b6399a3b1c86f1ada21c496f887322861d8c3598ffa8ec71ddc97780e10aee26fc439914311ae42d4302888b06fa3c6a354c67f17750386006800f0016270c496875d00b6286c354894f1ada21cc8a187771ff615dc4df8763134a038431b914d13b624e2070c57b10d2038469547638af61d8a496c00f001a002c354894f138621bc6b69621237d1d8e434846b01c21c6631f85908d5312fc439914310de1da46b686a91ffe47247fd8719299e26ac36d90c7237d1c66006800f0016270c437805b143615dc3548fff0ed2472438c91b10c7e21942bd80e11a851c663b487d90e061214296806322c11aa6006800f001621bc02d8a1b13861aa431b863f20dd1aa6006800f0016270c437805b143615ec3b480e10d5226943ec886d19ee1642354c00d001e002c4e1886d10e6450c3b48577137e0f0c66b45779a3e003c006800b006618c47fd8873228621bc2bb87750ed25abc4a791bf1ada1ca40fa8c4e8aef347c007800d001600cc31885771ffe0de44378d6d25de21cc445887125be1c64b5786a905961d8c02d927b0c0a3c9c35580650c5614244cb4763ad5e038475b8a1a8e33347c007800d001600cc31885771ffe21c496f837911164bbc4378873228600e408c96cd0c1242d44ab89c300b61bcc7998d368d53347c007800d001600cc318887125be21bc6b692ef1ff621cc8a1873d093207d461b8f750e2a525c4d587f30f8e20f2318c777183915de97780e10aee109450d86a90c624b7c346886f0e3118c635496af001a003c005857713863fec1758033213618c44a78df512ae0e1430093b88c63003400787690c611aa62bb842514360034007800b138600e401981192d9a42d435489570c7234b496f85fd2b8d15de7fd800d001e002c01c803310de21c46168d6d25be46c443385772d5e1dd430484f1275e117c6b9894e8aef21cc8a184990d66255c1c2860d11162f043b494968233183c6bf40e1936621cc08c80e125dd046649689570232496c005800d001e26cc43892df00665b345d996af0ba242d2070d14313660384496895706fe3ffc16c83871ff60cd44df840310de2ef46b641a98cca4662070c9bf228624b44ab811924b626cc3b180e10b8e003c006800b0066426c437812b025215dc0ae89a50352199407d91991c2124b608c925b0016003400785c7136621c496f8039006617642ea96af1afe42d22bbc7630b8e003c006800b0066426c09480c7014e3ffc169c867066e3b6208cc1192d5e26cc007800d001600cc439887125de4b7c2e885d9216a255c5d988d5137d046641082d30ec626cc2e3800d001e002c01c8033110a21c42bb92c112b6199482e90990d5a046436542d3904226cc3b1800f001a002c9d7894f23360b4c3bd89bf1ff64b044968f4b1ffe419c4d542d3801e003400589b30ec64ebc4a7886f1ada208421582d31ff621cc6bd9142a33726cc2e3888a85a7003c006800b00661dec1694d7ba4024bba3b1c9b30b8e0034007800b007200cc84d89c3234a4b7c2e485cb0b9e42d4b5789571afe005c3b1812b034626fc46a92ee8ec70034005800f006600e42e389b31386469496f85c9216a172cb578d7f002e173c4ab80e1066a0e141b9837f070e26fc8a18fff1ff60ae48cd876f0ec6253c6b681c71af5469e2c78300a33726cc006800f0016270c8d292df0b9e255c1bf8fff070a26fc01980390b8e172485a85cb2d5e35fc00b919b11aa4ba26bfc7751afd469643889b2a2f33dd44d55049818a067c0924eef8ad63bba4d9c00d0016003c4d980171ff2) (q (ReplayFast.packedGroup 6 0x1e743d683f70c762d6455b8699066a034c2108ad105c232ac6138bbd14f932ae5688421066a2d645a78a9b19f229f41c0838314ba4e7c82992531943433458940d38f921f1c407879d1016203400681811d3e1e6c16a83aa807f034c01f4699889a2f6231dc80b0f923a7c3e3879b101e203400682d507aa06043ce863b0d322f661d584208d3305ec0c4882b0f5a105c226869917b222343d68ca1151e0ee445688c90c6e446c59b4ca1911a20a43d688c519420e0c54b83b9115a4de431b905299431fcc3d68cab0e623282655c88d0f5a297c1dc88ad119218dc88d8a6e99431b4c67c95a297b32b1454088c5159a0e0c5ec4699905605ec2268335082e0fdc6138379118a1a6453c463b82f60624415842f082e113431d8379118a2d5231dc88d0f5a32ac45688c90c6e446c59c442f91962b7a1eac41b289d0b560bd8189104e1fcc3d68f8705aa446c1ea841b12b10f5692783af07ee4e7c98583d5289a2564217888b263221c43049593262a22b431d8ca1166e438c5785319a89a493c0b788aca62b2c9c4648b3487ab0f541ef8420a617493c5b68b3316821a0446153038f4a15443d452ef8312003269dc41d1a751d0e06281670b490ae615c874304494386306837f018e04a2814c77b21c22a6c8148b130c12401295fc42d166940a62c584250b1621c43bd90e1153640a45a18b350c723a045d550e18ef60df44388b2510de3a04439888b14ba2adc2e386090c1e3f2402d934ea053183c8024e65a4924da44df4e43a1c22ca248acaf9118e2bf2338ce651669185e1d583a50302109a0dfc4250ce224e431b891510e2390c0df95e71d0221bc88441bf9c86109431b86711272185c48a887110e640a40df84250ce224e495f92ef162a2a247c88a4aa5df1094338893925de28fc2168a8aa5df18dc46b8baaa57f2b5c54f8dad148940a62128617122a21c43798e8110de3d9c8148ad715a62b645748eb715bd40a646b8aff164a332c5ac4e43884a245443886f310e62a8c7218e8110de55720dfcaa714fe06fc52050198de62162732cf9114b9245621290288c2f1094338838307a23a1c29b867302c211341668617166a2c9c4698b2e8c2f1094338886f1d0e14dc1e892bf07ee0e0c3398161089a0b34b3d861716862cf448a87f92052230a30bc9730c2e109433889391d0e14dc1e883830ce6058422682cd1f2239927ddc8d31529185e21286711d0e14dc1e883830ce6058422682cd0c2e295c4698a5c8c2f25cc212867110de3a1c29b83d1257e104c1c1867302c21134166967b1d0221c47b38f310af624e421286171f76406454289cb151140662bd8e8705b221b442c889711364064aa34fbb8da61b6ca488c031f76376457b52e18cba016a96fc60524aa16947f180bf817e01d296ac5a30b4a11f480592d1a5320e9a963c05b161234b431b8c152685487e16c921e92cb39d43cb40ab90ca15ec2f28fb10b22119c05880ab12c94b0613483aa96f316b443e85c716f22dbc94dc06f018e4ae423e85a6a4e710cc970525b94ae176c58f4fdd8d463f725c3c487170e01d290ad4c5164229642ec8afaa12f485452c91c90b8e4c2c57d8875212d495692992d0a42b47242e3930b10ea5312900c7050e06077c2418064a3d303248e7c6670b49472643a94aaa387295c2f38b0ca37f14c43f551b7a38654228d2c28b03c5466e9818a59161e179457d5179969e2cdc3408b28a287105c1d249ef902a205c006477d882e0032048d14313de02443be8b9693df0f841ba82cd18aa309c0b089eea2db019433982c72c9502461ba809103ba4aa2048c3e10121450e1f083752286321418780bd03ba2e5c62a92a8a2870f841ba831100ee4b546325105910242d652e8349156d41ce1a48a5680ef01e429b8c6500ed1fde0cd9215088d1c7659884b3919a2cba258c7f716c501de03c85350a6e56041ba80770406073c246886f28d912363b082cd048101de03b80790a6a14ac1ba80751da241cc063830d009221bca368761220901de03c85350a560dd4188830f0182073c03a845d0e3a123203ac07500ed123643780790a6a0dd480a852b1da214dc2d1831101820c3c0e7845d09660124a0b84b1001a1234a36509b81be443a246c86f2c8a187a03cc3751e4e4ae4246407780f201dc006507386ea0c44a4f8f871fff14d42d4477d80c22eb43be4bdf8f9615bc41d42a790ea2c92040d073273e51b4922880b0ec20b34019916f1d22210c3e38e9f0f9a15a40d08fff002e21d425a801508b62f7c84d800d054e30ec63880490102090a84dc07b213209aa7ffd07328da49149cf880b00662dac3b0916f0f8e3a7c0d082cd108615a43e68e9110ee2db40f58207001a42645688dcd21363e1c0b18875145e1eac59285a924762c4c8c18fff29a9426e55b82cd2c8a1124a2896b0a1334a6420b8448a0e72dac839880b0ec21f2476f916f2a2e385c8cc505f8346417a839cb6b25d617cc769506fac9a2c9282fc6111d9141062f188809fd31ddc306887300923fa412350198dca2cd431c857b0b162bfc8c191f29fff3ffc4628b130c7e2cd27ffcb0f0c7e2cc27fdc813102200327fcc6cd0d9615c430e4f898d1a2cca7a6c40b2bfa2e326f7cc17088d37b66f68f350de637bc9ac8f31133a417ca69886f1e9a2aa446b8a9e9e9b3d348db8ade9e9b) (ReplayFast.packedGroup 6 0x4a5a37ec11b10da085c37e8f448fab2f643ea46fd842e046c4368a9b10de086c002811b10da2a4439b811b10da2a4418c8005104221247ed95a2842f085c37e837f1cfd1bf643886fd0236219452d86fd2a36046c4328b230b9e21bc439805b2a66426c599421790de046c43286fd10e22c8c64c8afd10922d5c02d88732a66085c02490c718ba29ea64cc11b10ca1bf43ab8b5715fa21c459185cb0932046c432805b16662e8ca8d46fd90e21bf209bc0c3026d323e00a8cc28dfb21cc37e8c8f06fe0f8418880c3185e2fe2647c847000a208447546fd908e001441088eb191e211c9ac86fd1096326479890b111a60012647c6fd000a211c4698b168dfb21bc002882110e61f5c37e4c1b83121aaa37ecef9269519ee00a8be2800b046c434886510da001454a8b4916ca19ec4238b3c8cf7046c002885f16c619ec2128b2f0d022d9a33dc0050236217c5b1867b0df930165588bbb163d1bf63578871199d19ee08d886d000a2a5442f8b6306fe1abc4348b49109621c473f8f6710de4e12002c11b10d2217c0028b4b2072529433d8b370dfa1dd44388c1b180a53fc5284c0590d2217c5a58873155643e42168b288c530f8462a88350c520c4237ec11b10d219ec59b8af30bba40e4a52885f169643e4437887122f24ef233dd039196e5292002c11b10ca217c0028b6928f221bc3b4867b0dfa21c483285710c1e52541bc915903491bf633d811b10ca217c5b4886f00b62ccc5a086fd2a66301443896cd191d35ee2168a5a991f323c52d4c058236219461f46fd8236219442f887316d119ee08d886515fa51e442f8b6910de2d5c02d8769109221cca9982170092317453d90c71c41085e438949516463cc44e54005800a046c436885f152e1da43ec88b11166085c1d98c16842f1f6445988b10ed2085c8a883d9252a06fc8da42178fb21da470a899a800b1f6410b8769000a1c0a10bcda3196e54e208dc67b023621f4780942f2962085c45988b5185e1bf4a5a421782363014582942f29620f8410b4c05823621f4780942f2962211e35483e707d230bc4d748278186211a33dc82715aa046c43e8f01285e30143ec867a980b046c43e8f010e06046ca178005296126be70b88b0908f0d941884827823652c4a178bf9023650bc43e8f011966046ca17887d1e021f6473b47d78fae1f3c9248c03000a059c96946a9916622d43f28e16817b02f403a467b91ce2c321b3c4d126ad0b5eb65831084772eec551411b961e21bc58782d7161a08ec5348b0902362c2c1b393e915450d9e4398b0e866f155c35542d7866e0b5ca3c8b1120721da444583792b410b5e19b887304760d9c16b837921ae209a16bc33710e60d9c11d8b09290a2a8c4388a69109a5294543876906723d7c16b436795aa0cdc11d8b0906ce52945438769264240121b3cad5047629a4551833f1612521442689391c0a2af219bc87100b62c0c2e38b0116120cdc575884b093236a4589433784762c2430a85fd10e629248508a688477016c584811b108e08ec81c94a5127221cc19b8b132cc621c4a898cb71e62230a19bc11b047640e4a528b1306fa2c3446a92a915a908ee43987711df251e41b383370fb208ec166838321ae38349be423b86ce3be4a3c83371d0221c43ec8aa30ee2016c581867b0c1e15c483288450476069233dca491602212c58293590d510cde1b38ef9150e51e44d78ad529462a8c19b877107b6553c33d49af80b60e0c70688711cfe4d644d7436795d60d9c5248aeb15462c244388eff16010d9e3b88387111621c4580805b16062c2424c8b130d1a212c2e385b482370d9ca3c811b180a4ae456a9163157a40e477c8a6910de21cca238b088cf72a8c438867b1af54686269830ea14352145518345214130161b3903928f230140ee811b03be01948178a4914d221bc5848873290a2a8c1a288712143213416b502f86fe4aea7e6c3451b1930161b39039180a3d863e38f60980b0d9ca3c830f06f23012655c447089a0a841684c05a3be2b521b3c11b0faa52945d6924b24922ee44df8366943f0df4188436782ca0d9a4cbc37912f50d9e4388b05160652944258b010cfe0c441b3837f143e2a8a3eac7cf180622c40b38065051238f4817411b962621bc02d8b0310e22c04346811b132e1f54031884b1162385caae4bd98faa22c42bbcbd10a6615da08dc9970faa018c030811b294a2fe49b694d2932f40e43e8899708fe1dbc3814997a07251e43e890a110de209e5758a6916122124438887316021264b4d479d8aa6061c006479b8c0a401234cc80d101e003231dd23b201917c6398890d1f9a4372210c87308464dda08dc76f02350f5603e899685ab1de41c640d38f8e1f3474f87c90f5a1fcc407879d101a202c413882b0f3600340c0817b05aa0f540698b4d16ae18ec2108bd915322d5c5a6817b089a33e453d85f107062da22f8c3f7169a2d5c55a8a99066a33e453d838114b60b648359461063a035c0f5872d13da28d40a8927d17da51dc22f81bb1622090c02485f11dc510863698ab50756108461391a114f518eea149039289a03240b49253180a30fa069c7c91d3e1f1c407880b0f36203400682d502f606043e680d310c64d6c9438b4f019205a492993c081a7202c3e48e9f0f9a1f1c3cd880f101a003416a83d502f606240c088291056))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45448a68dad0c6e40bc68e8aeb149229a43598b089a3b3b1446b95e6933b3ccc4ce95a71edd26764ce902f23a23ccc5dd8a3f1492290c51e8a452daa3472817ca7f14c22a8c5208df515413f6e7ed8aa6a033220c065489d8b0222727edcb2914da2a2c5268ebf1605287e5438ad5143e29a2799cf33151136b659b8b0716322aac6d68a509eb301f403d881e9e8b2a6c6f2cb4f15a22ba44f58a7c98fb2a1455d8a6713d62b4a50fc9eb1579258653182db14bd08ee5448a6b157e27ac56b40cb92c2032c62a823b116a376c1f292a3229a1f2470488732822257c50f820b0b4a1824302860d1bda430250fc87323a221bc6f3941110e2287a4b0c0cb047622d46ed92a3229a1f843e48e0910e6474443788712822379c4b08a1f800a015c80c496190de169430485a9110e18340249057002a3792052c0a500e91d8e7fd8c7d00190fae5408ac522522b1a11dc0cb18aa05943f08e19176238243e48caf1f0e21c411d8873037e0e2437980051c1221bc50f8de72d6508ee70480cb0f921f846578bb110e23cc470c86f3047620dc62a816502c2056c7c387ad10de21cc1f5831122b20de444382cf00fe45d43b143eb9e6218dc1f589609e030e2442c49619bce1bcc4b08b3516c23bfe44d826292c3379c37984cf04c50fae8e89387031e0e9c1d583f7086a105c136888b0022388407f83eb0c2a2f244b093549d9b123c9424671968619c45894e77955a46f45544e2399f229b26bfc1a7099e379c1314d318fe6230a270cad105b62a6a1c4d2af1592227c596429fa6de2c4a131c00510b108ee0658c5502ca1f8470c8bb11c121f246578f870fbe1eb4437887310e23cc4379823b04c624fc8178311143e1d8c00a8047110e122c7b242638476210c06587e11c322ec443886f31c121f24657887310de31540b0815b1f0e1f7c3d6829f04c6388c698807f0aaa0e9c1d583d504da113400a8887091613aa131c87110de21cc4aa8263103e0abc154818f0892280ca088ded29750a7e3798e091bce00141c4423b81961f8470c8bb110e21bcc70487c9195e3cc44378de710e6001462a816502c2056c7c387df0f5a08ec14f85730ec6098c1c4c1bf09c1098e438886f10e62554131844d07aa456ca0883892975098e4378871240e3cc4439901704c60e141ea915b28220e264af8dec84c7405c19a887110e621bc799838904c611241fb948712c24b1c5294961912a51623b1cf67127240bc1888a1f1ede35fc4b089d30ec50a7e06587e11c322ec443886f31c121f24657886f1bce21cc62a816502b63e1c3d68567053e388c49f902f062200540238887097a13c2711c8710de621cc4378d31074e063c1fb800d082e43442678dec9c4321bc54882d9204537b64388f3110de230c6f687fd15be381646b8b389bdb2b8446b8b3a9a63379c00284e1a8225aca26ec40928b10a7e00281bf2822287cb59423b90e21bcc6578f3110de21cc0b2816102b63e1c31b845f0576329c26e84e100260054445893f202e08ec14f81bf1dce4d646f68e0484770014b66935904750a7e0028389024a03fc0c2915b28222692065c871116222cc31b8e090196018c78886690cbe19b429786f310760a7c5fc916106fa222c2e38d31000a40a45a79685162534c64398bf91272257c3f988b110e2197c3348f311c410a7e41d87f310e21bcc79888730c6e382414f8e8708760b3444585c71c463cd46984e23969e2c4c9bb96cd29d134c64378d31204647bc5634d3190e634c45478a71158a3b345554d3190e647440028d5c87d7388c30c429f82ce45840df83ea819721c4439886f116222cc0b38e0900ca2eb460b929504fe0a241428845107a392c06586650caa1afc2b880050de6222c80b8f35053e34c44d24e4796361a345954e35a11e2ca24d2d1d1134a5562698c0fb1c8d0a7e14f8219103e005469840cb907a1fcc439895f10e23c1c06586731e62182444590171c433cd446140cb90de082c0654e098fb21da450d423b9c12164411d8b009c1300142c88a489c0b2a6c51f8a8b151243ac53f429f855a0a7c41e4de18ed6563a667c53705163a7c3f487ee99870a1c70b4997932e21a264cca750f6629c262ec5371f0e38d2390c72105a12f6664c8e16932f297c1aa8a3d1e72068c79b833514fa23144668a7b14ee260c4cb800d0ad22f642098a6305b6326470b8c5d0d9932661f1921a98bb30b45348cb314e215a434e855714da55ac70b8c390f92275c53a4c39917210c4a654bd9866a3cdc79c8a5f06aa28f453e88cd14ee068c4c188c514f6265c00685691bde19a4846885f0d9a17ec3038a670cfa29ac83c918b1eb1265e0d1841b1bde19a43ef88b093070b1499542f797de0bdc2cb486d85460032434ca6f119e29f2432c1a306ee0f8422692610596315470b920e90bf068c30886d0842f260c524411b8cca22e2002c2170236217c4328b3f000a234c5b548658236217c10b886d152e4f444238f00909322d461c88b28dfb0f847a089971771085e10b811b10d2529481c800510421bf456e8379169e234c59b85f325511bf610b811b10d2001446a8b4e842f21c408d886d042e2a2437e8a3f0b9e51e4425887314fe21241ed8a9b177619f43468e091515212608d886d042e00146f08a8c8dfb085ca3c80051042046c43686fd14be1dc4740886f179e) (ReplayFast.packedGroup 6 0x4b3c22645b181aa16c46978f1c9c0b1b4c066492d8d0624b25d7c33f05b243da496cb6515c612fc4378b53020224b454a8e81138621cc8e58ab103ea2d9c8288a94925b21bc4968fa687b337dc1ec8baf1c3222c26fbc8b50cde2ee23bdc0c50b550fa61f48310892f1dec5b392b1092e29f26f9c0c721d137b66f68b38970b2e143bb84250c0a222c212838706fa35926f6cfd5168536b63bb838312d20b343048fe900fe382a6c6c37d0c1a031c8bb93d328560c4a5c2c4250a821f9c5c24d7f969e218c5b64d6599c65b043289464970b4dec9f586052d820e0c089888a93433fec39341c38386290453f834d153d255e226844502f626822a0c541084922be1be8b848a8315046ac44cf899e1c7ca08854192ae10944ad88b50c1a4a542a088ae99a30ebc1d44c7da52238643f2914e899f133c5b0889b16692e6e54182d920e926de75f8a5492fb59b458647998eba297454d90cd15a11d764638a57152a43345654629a68210f47eb92fa868354ac57342338466297211dca471b4a2942105d2ff0d95070e1a096d51505069e0c285c4819721cc06540cd90d6377a065c1a70476032c3bb8e090eea012c0e1887111fa03343ae928f04161e647a2868d17350e26536868d14f908ee11d8388834f0e240d380cb0eea1ddc7048871185a2c1c5758a6915462e845804389834e032c3ae8b09185a032c3ae887116b2069c065875d1612070c10587750eee012c70488fd1c8e03320e1c1a701961d740e1838925422c221c4c1c3254208ee0d380cb0eea1ddc7048b0715d629a455186d3218e393a0e1c1a701961dd43ae87770e52070c11d928f15d629a45848a49150e4a4ca4283511b1908ee4be820b01961d7411d8a91155a21c41c48e4716b108ee8e881c3034e25f410586d3047600145818df7157908ee0e186d323a225f4105823b154e2a743148a7e8477032c0e186d323a225f41058777047629b452f8a630c5321ac6fb423b81961dd443891d103ea08ec5768a852352291a11dc87103861b4c11d8517a18e2a2211dc0cb0eba1dd443881c30da61ddc39481c7067208ec52189eb185a26da11dc1f51b19070e06587750eba1ddc7048a7115e62d145558a5110e21acc58c41a792fa082c065875d1c12162c00281c310e618a40d391510be647446f38f00834f18a4065875d10e6070c2c5800512fa082c3ba823b034e21c41c28f311ece145c45886371cee0e247ca41a7847618a443981c30b16032c3ba875d0eee38248b2902f034e474416c8e8723122a120d3ce0901961ddc3ae87750c52459411d86d3034d08ee3148873041638248bc823a834f3824065877512fa18a43bb858b034e21cc1058fdb112e098a4e7cde710b118a606586290385246e2e38594906b19a460b45178fbe20d460b8265988e11320e1c0cb0eea070c3bb8e0904ca454465b8c7c84cb032c3ba81c329c22bfa0e1c20b0386099459a8ad9196e235c59342658386145c10580cb0eba21c465b8f312836162c00282648a2f24e4065875d0eee38244398d6484cb18e46f941c390e6382406587770eba082c5cd858b000a25f41328adf16b2070c28b426581961ddc704826515ba2994541846b24ad099670480cb0eee1d741058b9b019a162c002897d04ca45e45a791510a2f225c4d2426581961d7410587771c1211ac48d8a6114fe2adc28b915113d6099248dc0cb0eee273c48d8a9b14be1a0420181f5151a24948a88a809237032c3bb86d308d6162c002897d1c120b6448d8a7d112e216248dc2d9139e07d448d926a973729b45538b2b166a2b6402c8a8a8c530de41f08629116525f6105897d10e21bca4c9cb290af62c1a4bec873185a4a3c10580cb0eea1d743bb868710e21e6656b8aa514d62c6c4ed8abe8d0f214c2c08aef14da2a9c8638b2a89232a942c08aa687d72c942c08b348713033461680cb0eba0b6411d80cd04161dd43bb87291c1225f41f585f31bce0e24a5d916b0f32137457a8a7319a22c221f5ce0901961d743ba820b05b203344be83eb0eee1ca424843eb8be24fd479a840907d517c6a898b1289230b642488a691eba2c22248cf6705b252f488485f11dee0ce45de90d3063a0c7c4c98af516b21a1c24a85b503e207b40718490943f10fc0cb899d8d3221024bec20b01961dd43ae87771c123a1c3e488351d520e146bf45f194ce29ac6658a728477033406587750eba38245798b4510e230b458c89cb160d070e065875d22a23812066c87101961dd43ae8777019a4a3ca4c80cd251e032c3ae87771c123594066928f01961ddc11d80cd251e032c3ae87771c125564066928f01961ddc0e18a9f14fe29844f58a9c8387032c3bb820b019a4a3c24c86d31cce29b45318a5f0b0246e2066c0cb0eba082c3ba86f3019a4544aae80cb0eea082c002899d02021d743bb8e09143e27144be8af3150a299c5068ad315422bd416c833924ae11b40e381c307820c0405685f0943f0334065877522a23d9c3ae8e09292203348a6863701961dd48a88f67041600145cd40cd81961d743ba87771c12033450f8c7d1aca55644e5913115ad35965629407168931f663e8af2943f287c583420b81961d74105805a933b032c3bb875d0eea382480c90c1133a4a3c4af8d1d251e3cd465e88c31bda1fcc87a91989a3b32f43328d6520b926763798f33133a)) (q (ReplayFast.packedGroup 6 0x1d2068c14900e9028605080748127024c03a4013802603420a6c01302990046008814c81ef004407b40f9802203e207fc01101fd1e66536863f14d11ac63588ad88417199c86a815d04151d7600288808e43031433384810b5519ee34780e51a69097e3e387cf2172335c6dc84210c5221c49bd87710fa221ccaa793eb070606842ae867b04be25f233dcb6d28c20fdc08b950684bf5b6c31f8bc9118e097c54a455d965e157459946298842152c7ca455d918e2cd22a5c771275505560af8155258115160758a56884321cc3e78cd71b721f1c73b84210a8a1dbc9bd9065084621c49d7901728c25b6c4638a9514ae2c349a38b2e8a8b108473b87cf19ae36e485c87d10f8e34047b791f50a8a2a6455a962914f51516b2d88c701d62a5452b8b0d165e2be405985e51f6110863e787c726f618a47db855d1f4e0fdc73b8db921721f3c3e381a10e4217c42108f870eba24ca210c7c70f9e335c6dc8fa71f6e39dc314887107ee157485c81a10e421f4c3e88f330b8e1e64210867d0d9a15d42a2854b0f56263433d826a884321c437993e11c16231c210479980fe01ec2ba8d108e431f4c3e887c72532396c2248f7b05a2447414e946b0f5518a67db855d1f4e0fdc73b8db919ae1f4c85c87d10f9e1f1c31492990e4211240aa83a68c530fdc2f8862926f60684655875d866a1d743cc8b6c8ebb1d74a8346299fae057c7ea844b11124dec31486d10a921b2a7eac2d100fe01ec2ba937b0da21b342fc86ac9f6f1f1c2ae804b07ee39dc85c87cf033a0e14223816322764dea2aece770f9e1f1c3b7855d08464dea2aec7cf0f8e1574307937a8abb1dbc7d383f71cee36e43e787c710e215742f8888b202e541c46396db117e56da2aed0b90fa24a6472d83a71ef604f42ae4fa7a75e3e563e387d1217239dc7b787cf26f53dbe33386051e6706848344e778f9e39da790cc7514993c7653d8f019646296c3598afc9de74e94aaf85b71996037c5234ec58cce4b7a602cc0514ad0d5e1ab8a4514ca0d1454f4ebf9552293c5dd8b169d03075c0dc4e778f8e4faa727d343161136e685c87d10f9e1f1c6dc915f1fea3be49f592b905f1382e55a91bb16450be622682f9088d36e63e787c71b130de49f546478c8e2d0a680c7cf0f8e4dea66bc7cf0f8e4dec3e787c7019e51b231dd4a90c7504fe09f8074981f26f45f9c0bd0621224e4498ef3159d033e3e994a9019e004496f8424819f42e4067886f00b603246714bd799c61092067d0b910de016c9898ce3217205743e994a92ada1f443e380cf2042181497d4b8784de4bb45f04ae388ea2f5a195c5f7065526ee57189bb15292b8e16d82d915962ac44e1c41307a2305449988b2937751b44dd8ab129fa0f8418783e118ca22cc0b28db9185e0a2c5cb8537195e49bc33949bb85c20b645658a9507a2321463288b325b20c3a499c537088e11140b0828700c923f63a38c0e8f0f0f8404888b28b67030ca7e455d88ea01d217cc2a1259d083e03b90c281d721bc107805b165e2c340758af916a63edc4d58b66841f21bc5a985b3152a083c2ae8b2f05f257c45a486d310d6585a17cc60d10e62ac44378b530b662a5417c8ae30f0e448444581f5070e29da2aec5b305f2083c47e8b3d0c1a4fac332855d0b4a41544dd88b091fb03ac4378b5315f237647db42f98c1a0e1417c888a8d07031432e85a485f321c458f82f9041e03ac57c886f16a61a0c59781132be22d243f38eb113851a0e4388b1f05f22d9c1078873156221bc5a9860d01d62be434186d316921dc40258cd7115f21c41c288ae8d071ca457c8b5310e22c7c24c8c2b0fe653ec2508e670ee229da17ccb67070a18340758af910de2d4c4388f4b11162c7c5ad94fb0e52360a107c60d01d62be44378b53041e2d94b328b2f10e22d9c58f85a3093216046d486650ba22cf2107c60d041e029c2d3420f8d0616cc54a886710e62ac453b833901d6012c17c82d90c1a083c47e83851265083e062820e926743ec57148af83462ecc6808f20841f21cc4378b530b662a5434188af10ce03ac1078ab114ee2a549c190b90e1206ec5f948fd9f5224ca457c873156221bc5a98a7701d62be45a4887117422c7a341c873156216cc54a860d01d62be44378b530b463b8c4578b490e5e1b4c4388b1f16ce23f45b2868326f6494c1638c2b2c961fcc62994fa91fb2c7c5b39665165e160444b9128915f1dc49d992d70e0516ce30680c70b4e03ac43981790b66031c1bf860d0cee405445781d900ea11dc3a180648b671834008801305f216cc8bb81dd0a662e1a0bcc0c706fe012c93c817910e223f42419015178a0c4a0bcd0e106fe18346c4817905f24c3407f4ceb818e2faa66bcdd91679128682284a09387044c6759056925b160489444a199d6415c3d140eb894224b40758b2f10de016c66b8a9505b24ebc5a48b67097e2d4c08089c303ea0ce43988e0a99af0e1466b80c707ba0c426c7c1f506721cc46c740eb90de2d4c49683851cfe2d24075861511161ca44398ab1020212fc4e1833903ea0b645b38e0b863a382645e91aa81d724b41c28a951cfe16c4ab280ea8b631bf495440eb90de2d4c49683851cfe2d2430a888b0e522d9c4388b1f10e62ac454a80eb14ee07d45b2937b03462fa4586863f1a5e2b2c90285b1186d34be1e58c292b6a) (ReplayFast.packedGroup 6 0x16c3fd857b13261ecc5a8836d1c4e21cc84f8871129a183c58e8c751e8d0db64c98fb51142229c77482eb28ae25341b689891e8e06546fa8c98a1632284858886f181142c645090b0a243066c418856f2131447631f8d18a2173fec62587269b7f36fc89f5103884a2e146d650d18d4e1a940064ee7907a392c40f499390de3ba44508ea721423b9c0028fb500b61fec4c9863f21a2389c0598fb10b32171cad2845f12d215c40238f64a1a33b9c02d899311423a9c8508b451dd221c41bc8b1d13123d1c24c8e1d21a143ee4388379163a26248638f469dcf22847538ee90c0a25a40238c9910e625348508b450f5a21c458e86b31e8e1dd42b88119046a155441d4ea790fa3ba475388731dce43ea753c5c70c261804306861500b63a9a87dc8a111da2d14450894d1812379c64c8ee9272e4f3cb66895517a943e61659252a1eb3fec88190f4a1ef1a8435190f59ff60034162883ca1d7073c24645738a5e15ca870cffb107d2de68708b36843b08745bc90e9a1623022870c7b3167542c646288ec9ecf184429f4b1d963a1ecc58c4b7996f2087487090b1066a4f5c26796cd10de21c40258de710e625340bc8fb500b61fec31f8f6721a7184c4574f6790de016c7b390d305c205f41e5961ca1a71bcc1314b79843a32645bc8e269f6b2c2c3d98b069e8f2bdc3d98af29d4f3d1ca48421d94f6087454c8b7986720d4c869421d94f6438485893d716f225341a38c092d9a05e44378955162221c410e4b79a7ae0cd485890e110e630245af88ed16f23a9c07891b11306068c9cf4ea79b524a0443b8b571f6a0cca6d4c419083600325bccda9216243844398c0925022de443c93d710e63a9c8744b79a7ae36a42b388ed216243844398c090f5a035407a8ea716464084842883b004a57443fd910f16f2530c331885ea1d32c8c9eb856711da1c7c19a887316be1eb4810883b16ae50ec01287fb0d1a33c40f58daf06653a9e2ab960f273d36a643b887916ae0cd48588b4d10e62bf46049281285229ec59185d7093208745888ceb018e06ec7fe845f27e61fec2c08da916d908765ab8afd1d4e087467d50e1a1d229ec8708ae6a1d3326487490e115b943a664c87b315c243861ac833f21a73024868c873129942c6858894d21a642848688c989c4f389c54750d3a162253453d8a5b21a30d744398c08a16342c453d834514b542c664c8345214329543d98a50a11f4ae42238445034241e61658064a0d30d1c47e50218ebe159c41d44d18d6a168c268943ea0330b249104f958eb60092781c80718153bce3b0916e9cfb068c61d4df786da222a563d2530b552a76382920103be075c762417d90de05f24f3c6d52ced05f60be8f9483271cdc5de885517a905f60c989e702fa2a747068acf118e2b4254ecac31cfa064e0be8acb03265b347ca4193948640840c9805b15822af40658acf0c7e279c0be876f0c1e21c44458abf1a5a2a041be8f0282fb05f47ca4a6390e218620bec9e7153a2b0c0be887314c52a764f3887314c6108c309877120d1298e54e8ac7157621c455f849903262af402d8ac10af63874521419390e6064a1c3c76f18b5064e563819314c60e1c5658737153a07d44f393af157621c45688abf0ff255821c3c3871502279c563819314c62a7443893af157e2aec0bc86b314850e1e4f38769158e064c5318a9d03ea0e1c4388abf11ae290c35993af1575235e3068f5e870f2a7455c895f2241064e80c887303260df4540838707062a745218ab91b8e2b420c9c9e7275e21cc3b8888b10e23be4302860d15a22b0c02488d703262ae40f58e7d0c622b2a666cdf7255a49224f3cccd158e2b4477980cb159e21c44398a9d119247fc561860512d2298c83a94d91502427c3ba89e6a0eb18144b496cd20d3012c45749e7958e2b144398a9d10e22afc36989e6a0a319947b7d05d0b4622d44588163051a4ada779d6c3159e33348288ac31f2a369e33286051b4d3336a5b8ac700b62b0456890691de60c645218ad1157a00145628f6f15723334b618acf0be62b2483a91d113ad41d62f9936a999b15ec0658acf0c7e41d45408ccd0b8e25a48e6921ea0eb21c41bc8abf131226ac55d4ccd999a2a02779cac311a623247795069958e2af402d8ad1000a41a47b78ab8a0d32b042bd8ad11e6a41a455d89ab203141a656286d3070a5b34b618acf0b625ad2779cef3159d05f656386af10fa41443b496cd1ebe21c455d860d157e05f479889cb1579414673e8aca89c71dcc271503983460dac22550318e72452a5ebc89328222b445eb95df1e692f5e2f98bd7159a1f2456588e715712f5e5cb89bf02c62b445eb8f34a05f058c5cb50219586032cb048acea03321c455f4ff586d211127edc2cd0ae21de401988450f921f643f08c55195e3f6682981a10aae136422482af00193f5662b87d9182e3e7c45c81db1c2d3ede35180f31fb13e9e36a910c9f2b2ae45688f6f885647fc92188d51de7032c5654931926207f273bc6070b4a3f8c05d4ba790ce2e9a738c86721f5382e43393948b63032c2d84de390d6378a36fc8550dbd34d62d68ef289bb225426e4d1190b6442a680c2d92c4d2f26065966692fb1cec7ba48898db639c23e8c80b1e2905263329030818321f4a054075818201d209ec13d00e9050e0a18074817702ec03a40b98172))) (q (q (ReplayFast.packedGroup 6 0x4ba4a1646a9819603848ef44f185d613c45b680cb23be4ba42f98f4489e31c347b98a7d09e24ba45a78cf9224a1eb45b38c790eea1e6c99991d68ceb108c1c281a30896111c9a0828500ca059c0b186d1227613a402544f1956e07d417584e11f790dce3d287a90aa2144a090cf43249e0f645eb41098c1e222c090856b021221bc4398871244208dc9b688e1133622c40be90170cca22643f641a59e322072084c11d034a183c4458373292a21bc43890170cea13c408488cb068113c643880eb11c21aa407084cf109e001427848e192b6016a354c17d113221c435489bf172e1d0c3f6c0050de62692354c871109e00143798f648ceb047407593af0842001402d84cf09e31bcc46a83a317362b7a0d2c1210ad6183c445811d034a5b94b1b8d88883b1f9c3f893bf00be0a2c140828d062a10741d28a0f0c2e0eac9ea89e300f602848f3814c883b08cc826817d22463dca1d0c3a5083e107400641a59f0e011c09085650c1e047443796e510e2069427884bd07424ecc21086a90fd90e8600a8f87127e469418a91690cca4faa0d2c86f1f0e15ac1d081a50cea36e44df848b12d64d7a1d0cf87002a11d4239893f234a45a418a41a590de06949058847194d06962b2856b034a4ebc210805b2afa19e20d2c7e726be3bd428989e28243183c0d2886f023a03ac307888b06e65254796812102120e8412f938b11c20d021d0cca90fcd0486307888b02421b1c36883a11e250486307888b292a21c41b98f2d1f0e385c32a86650cd62ee435482810de600147b2861700fe01ec6a086ad02421b3a7b2c4cf13493cb6307888b023a3cb47b286c70d9e0e8427a84f308ae4fac332899b194d3d96796860f11163d94023915902421b44959886f0c1e222c9108871046e195433290171e6a0014379899b1349488608e93eaa43f38c40064f658c1e3c4a796c60f1116047479684f5008e0484368866927d53cb6030860f111614cc99786c721760484789cf2d1a83183c437887122e904763ba85711eca0474031853522c104767b2811d2442183c3ba888b0ae23504b6b86c7024206640cf8f2d0232003422b8c790fd2122a6a0cf65023a183c3ba888b24420dcca4a8571019621bc438805b1fae19e402f819f22c21b3c6a087c724924b9c9d8881e9a83017c8b0924f09163f2c90f80151e2601fc72e83d51a81487e00286f30d5a38c44d24f7b80c614dc8b04f65a3a615c43078775111648847b281210d9e154c368811d000a0dcca4a80cb10de21c402d8f09249e1bcc356801500f606240c18f7b25ce207c4d2921f0f96456a08ed2210c1e1dd444585712476169c08e8f64a4771dd4438886f2442183c445857108e611f491d8119023a048467192cd0d9e490c924c07f00f61ab2921d2e72762144cb47881f105609ec3d4523b8dd201fc2aa92e6a44315c43ba860f034b011c43788710349487e2b88c791a82211290dc425249d32a68ef8ca911a603aa654d1df01d6231c3b78b4108464faa427c6651b4e5af44278ca8a4171994b5e905526da14d45d651ff88be3bf206ecbd510f22ada06cc0dd01b22e3a8efcb6116ce46a48ef8aff10e22c94437953b16b1477e437902910e64d2a8e6d0e316b1472e84f8a9aa37b0eac0be4fbd964a3ef455b51bba0ce29fa8dcc86b1ac546a643791a8a36b176488751a9a35253ec8d8d32316b146a6a7d8b6681fb03f45ab4baf90c62b7c5d78aaca317202c3d240a5817a02928bcc6e510fa3c7c396808116b12f0e5e1818f0c5e18cc2a7800c9787051c5e142f987c20be4187516b8ea253728b2c5d91d6d453e0dd8300986b0c4c0ef8c35062144fe24c85d91e4944c624c8ad2a253560c56b50e99c320f9c70c81df21d20c5287dc47b0e1143a670c81df0cde30bc2d08708a1cb2a0c46a8a94a163019492986c70a5a168a850c2af29bd3fde1fc870d05c2439228bca7f150a145c52f4fb5833600327a3c0cb14b51f5e544966b2d451f563eb87d49047438c4118da482ef05dc51f834514fd02ae31f80aa9dd319f44e54cdba68e291a476c8ed15562abc66d8ab71e8e18144b48a6110de2ab439880471fee21bc7748aac9e8f59fc5544ee98ffa341c6c1848f02322a82772c605111534265308731204523b643988ed2d9a336e54f88cb156d23b64398aaf15561b54550886f155a1cbc4388ab71a122a921b6c36d19b622844764df39dca207a639c7750ae2183c422888b24160692347c5810d1e03742db49b386f637ca077c4a5095201142e380ef025204ac05c8199039e31cc4d94725808a1c942b886111c6613d422b80b9124604a2753c555103d389e38982990e1d37ee030856f0a6642ea6fac1132d8123b646588ec9aab037c6194d4b8c12435a64cc87311ae1ddc0bc4b79859a2c725a8d25322892c762b8922093274214929436d91420db4874494da4a641f2451c5cd2ad10db645388a32162379c77488a106da37d44398605132625344b487b3193208745a887fb21f6389a3fdc2d91aa917765ea88bd17790db645288a321623ba44508fb500b61fec2bd836d2d9a3a9c7a387b308d62c745bc85dd294d2c7623596cd070a15ec07d804b1a9644ea1b6cfb521623ba4850836d0eea1ddc7a38c991bea264c43887b3163a37ec5a84df5914237d21b6c8a106da37d65bc88c911d90db67da88a12162) (ReplayFast.packedGroup 6 0x52e4212403f884a21bc01f8651019605e4304896911c500fe28d8b4f16b21b4c439817924f60b240658777156e2bfc438872f11be2ec454d86f90c1a00fa37cc049048e07ac37c4bb18eee36340248e4c91bf4d940bc48259fbe2c9228dcbb1104a146c5b686550cb61984617805b11be2daa412c025104a05e2602d6590e15261e2f38a5c8a37146c5d8898725ee016c8ef927b19ae076ca754987914205e4a36451b976230145b5851b153655cc4c3451b976230145b588a116b2146c63c939f2952194416587dd162621142b8903115fd30160bc8c0500b531e64508bb118f2016c89b4c958e7629f263cc65112b12ec65d8886f16d6535c5d8886f0caa4912602d27b0cba48da5d8cc050eaa21bc5b58c790ca249645898bb114f931e6602886f19364e6a602cb67263e21bc5b54bb18a3652a416587dd108a15c45cbcbff15fd261ea54933c904b1dc4012451b930e335c28d8b6b23be1fa443792e08a37261c4128a9b12d621f47ca851b172e52a44d24b97904a2a6c4b5887d1f2a146c5b687dd25ed269643e939e930f209454d896b29d6076c5d894a924f610949cf496b82f229f41a98b6a904b0cd45cb89a503be07745d894a902f23b4c412896b130e3e1c1d949a5934a0c5a5cbcb9716d63be40bc4b9782ca21f45cb81df00ca52a429b85331da620943814b97866a0c3c4d2cf8729d5261e4b591631f0e4ae493294ea92d70cd4188493f956e0d1c53e48df992a545a412c75500491f3e20a95430dfb1424b0d4649a01a1aac31545e18ca24e4a2d8cda9130d0e7e144816300c9096e40787a504b64d3214fc11527d507969df868d118e2cca08ac1e502f20de414f887110de21cc02d85b10de6278c90d8cc5277e05f41cf868d022a2cca1cfd04d02f210249df839f118e03f4461439f81d615142e78c04853f07949bd83790b6107960f2839f053e0de42f046478c1e427a2f0d06526f50a7e212829e87ff15145868b2f268e2c7a14fc29f099e079400281790aba21cc438886f0de647d473088c72db615142f08b0c853f10941cf83ff053d17869a38a9487ff1dbc1bc89bd10de1084382870303be11fc23a92b907fe019214fc86f0ede108414f439f83ca4faa1a5c56b08fe13d215cceaf16010a7e382870313be11fc23a837283cb0424212817903ca21cc43886f31e624d6460288d31d7d04263b78e0d021107963b7861503ca108c08441e59ebe1d3a0bcc93f03ca1dbc14f91df179e079449f876f053e477c15c87050e0611d423f93af02f2277c212837282f324fc0f2876f05721c0c23f8705275e077c212817910e621bca9695d11ee505e60bc893f03ca4ebc5898b4314ba17843b782b90e06191c22f8005073d0ae60bc81e5053e477c5b38b430f9e237c5b6429f83ca05e449f874f10de2d0c43996cd10e24ebc55b8a5d164a4dd402d80df267d079637e8a9b03ca2ba414f80cb16da21cc324429f94fa2d3c37e8a9b10de2d640f28ae916ce0d2c0e382b903ea3f120f2c93f053e182437e8a9b104a477c0f28f4b16d9079649f86fd15360a7c304882516ce21bc0f28b58904b1dd4802429f90de1bf454d893f02f22d0c589805b053e1d3c4128b6d12d64dea412c86f14fa2d3c37e8a9b019640f45b3887316b21b4c39881c7156e07d46f18225104a2f524b5d6cd2b5d1bf643786fd02f2256443986fd12723dca37ec871127e05e44b596cd0df925ae1bc8b5914fa24fc0bc8a5d10e62adc1a281f512d6182486b86fd96ce477c37e936716d925ae59280df168617547e4805b0b723cc4039493f90e629f449f8a5d10e22c9457f8ab70d663dc249fc17910e62adc4b5893e83ab07540324239972e08e24b5c96b23be0824475496b819636dc4ac493f90e22bfc0bc8b430fdb21bc26d474f8e9e256226dcb2516b2016c26d479b818e30d23a7c0cb11d5192621588a10fda2ada1ffc0bd29d90e7e14f859084133d2c9bd417994fa082457f839f10de2d64324887302f2297443883fe8dbf15bc4b5464984122bfc53e833f16ce0e7c4378b590e7a2a6c3cd87692a090e7e437864916260cfc5b380cb16da082402d8b350c7e1b7c54d8871073e2d3c3b490048dbf21c419f8b6710e6082457f8a7d16b21cf459283ff09322974a4a876919c919261048aff14fa17e43098a5d10de2d6443983ff956e2c949d383fe867f082419f88732181100652e8f7107ff2c9463a8ab6867f0824025861310e221cc43788af15fe2c945ac8499156e29f43a78a39134e27c45748e6710aa0cfc0fa86df177a10041ff8649122d205e37291df15fe21bc2508eb116b113c60cd9098892f1b9457f8267145e1fcc40b91cc841321bc5ac8a7d127e2d3c36984f10eea477c24b8a9b10e62adc0fa8e651afe26944388b2513c605f41708c7900b6082263ccbe91f7a29724f1c60f06f23b2cada83cb1a5e284ca7683ab2286068cb65912f001a19442b049a589e21dd424b8a9b23be39949f5496b8cc642ea4adc1810021125e4378b59127e13c43ba849712b6477c0708de492b729f45b38b4f224a2db224bc2eb09e21dd48ef85f3092e2db2278c86f16b2183c084909f084637dc2788a9a927f183c3b792e9239604223f6cae916da29f45a7808b838e022a278ca5d156e29f438684f10d522db443387ed0eea1e6c9748b1323c22d3a3f6cb6d05d6)) (q (ReplayFast.packedGroup 6 0x3e0c39d821b11a2233c5048a1d19663e82043c087146a032c51687371472019c034804f00d6013402886151f0604245068087146a032c51688d3143a17cc438890b19ce285239bcc791411042651c8109143a021c51a80cb11a628b2084c087146a086c0848a39010e28d430a806700d2013c035804d00a23e0c4c786d3019628b439b88d5141217cc485936b0f5e378c4fe4087810e2ec4516408981664252043cc91141202244fe806700d2013c035804d00a218547c1887314020ce40fa80872d9a21c44fa89ff1429021e0338069009e01ac02680510c2a3e0c4398a0103ea27f419c80870106283439e822881133244504821b10e6238c506804b0112171c3f68871115e28542ec89f48113324450488e3141a019c034804f00d6013402886151f061cf404448e38eea191c40bca1d119228e2044c8710111186623985a28c2b013c035805100d201340338615121618640dd88e3131e1b544378a31102e28b43d78b9c902f013c028806700d201ac02688e3131e21bc518874711ce205a2f5c5eb0bce28743328a1091cf239c51a804f00a2019c034806b009a238c4c7886f14621d1c30c81bb1f862ee45048c9b07c20cd41ae8c8513ea031c06188651091239e027805100ce01a4035804d11c6263c4378a310e8e18640dd86151a4e242a471ca2911c6239c50687510c3206ec7e14cc58cca1f6497c48e791ce21bc5188cc5147132c6b2c81e091cf28a451688d911ce23946588a34998b231491f8a348c3321bc51886a90c3227f44378a31198a28b41a9804f00d60144034804d00ce404c4c781c70e8e3f0a662c3530e9a418447388e5196328246598a1c9923232c51c4c7991aa28e2621c3e12b81186651486a91886029c30c8083010a31e45dc8a0907c20c3c1bb810f13e931e619a8359061e0f845044c4397722824621912714692ee646e8c911469186663c8619177131e663c8a35062a0f845048c9191d2239c50e8cb7145931e62e3887d11b2237446d8a2d14122874189831528d20ddc1ee843d211a494c8e446158c2a28d44378a311887231451c4c418f8e462a5dcc8751429185630a8a2d10de28c4531c8cd147128a64378a308b670d741a3835313ea28044fe85b307c22ee2471c34711c5185630a821b11bd238e43b8a0091bf202c3e487a50f4620f441d8edf053a14941678823982e3ad240bc9fd06a641823f6ca1d0ba2039a3abc27f1c2d1aa651c8629918a28d230cc5db0b9a18a230ac6150e5221bc43b8875146228e45008a150c3228343af8671919a28b2314ca11018e27d230cc347009e0144033806900d601344c7885d2b05185639487570eaa1d645188a0d10ee21d45008a15068e175c5168a31110223640028cb1146918065b6943b18a117f6a9a95288a97066c361899c89b70ddcb2444979686177c589440184c20eaa1f6c51103d253bca5443eb86ea30a211cc2c700c905e63018c42807f01949298c408017002c8148178801708e400581790ee20fb457f803f092e553c43985f9080108e60059183169e2c4c57f817910e221bc5928b590e5e1b4c11c877716ce208c81d423990de2d6400588711f922c944398ab7007e05e4aa78f2915fd04863818705090607440ed8ec500c9002e005803f09b6477c090860502f221cc438886f11be2adc1f58b5911161dc45a786d3047246e454d423990de2d645a786d309b621c4592800b07d621cc55b803f23be048411c860502f24db46bf8859102e0b842d18ad11452494a26dc03f0c0a33140bc449791be222a11cc00b007e048411c86e510e20fac43784971536136c6bf86652291136e005887107d6125c54d8b591f8a08e436986e5007e05e442c82e115a21aa4514935f0fe214d4b5e449784722d64369886b10e6358c55b4239969e05e43b88239007d002e01f817900162d3c3b8823991be3b92104c1d103b64b7a005c03f2d82194430281790dca2e14822956d28124034aad800b092e2c9201fc86f09b617f48ef8b67168605e45ac8871164a00fc5a787710c52152c3818aff08be1cd46e5403f90e22d6426d85fd23be08240bc86e50c0240a457f8ec3007e5994822862b0c66502477d814117c208e406846018bfa522226dc86f10e205e45a184db20522bfa2fec179041225a43a7420990de08221ecc3d91ab108262fe86090c1a01240bc86010706082416686311b5a0ab47f442098c0208242fe46018bfa18343008a9b10e61862300c5fd11c6032c66691de8bfb180430a85fd14ba2c945a1886f10e6016c95f8ab68c032bfc5a18a630c021fb230cc6710c321d3a338c1bb0e9e05e463c82088c332adc338858b0c12324457f861910ce2db40658f4b23bd19c602d86708c3316b452e833b02f20e0c16c84bf0c320bf41d78209059a36b475f8444841308248ef4ebf855e3fa2758c7e90fba55da757c5ed22d539865bc8f871c1b180c29f4df78c0e17ecac84de58246049c308804a9b73068cb248db78ad2392c4218e5d1f0e446a6c6c2eb06a6265c19e8aa9153e39f4aa04d89859a40e2697c6990f49134635c84d0971f27a44cf8b8e99af1db48b74cc58eee4d944454ca98c0a1da48e78be482ef0bac0bb8a61067628f263cc9690eee0e0c166860d0c124a725d8c8c714711be616281a32c92112c7c392f28a37018c02f8678884b0b645de403f807e) (q (ReplayFast.packedGroup 6 0x27142e38025005e00c461b923d13b10efe2e7833f805a00c44f8833f13d20efc4ea85d314450efe19f89e90f0a27b447089f1005e00c440b83bf13c9205e19f89e90f0a27b4470802f00624cc440b48e18e661cb44f2933113b11e1619f89e90edf23144f84685939217e62e68ef68adb1cb461b4561805e00c439983be867f27c4012870d005e00c402d833f0c0a19442b089e50ff215b438a45d580b61814470456d8e561cd44ec8fe71389158602d86511dca0cd443985612902313c4da456180b63b9419a8ce3014e16b4015802d135a0e5cace89c4872f016c3288ce30c0a15c4b6b856102ba08d485d433f93e22754342802d006216ec2e885d5138a26b43a796cd0a82279446389ec804b00bc0188729102e00944f487290ed21dbc4f2833f072e275219fc02513d21da44f287710e5200bc01883bf067d0e5e4e285d11e9d0096394802f0062205c2fc85db135a17344e485d7138a171c01289b50ed61dcc24083970ad90096386887d004a27442c0802d006216e4394802f00621e1440bcc3713b11e162e689c90bb626b42eb89c50b8e2e0a2fcc70d10fa00942e7c9d10b020a422b6c70d10fa00944e88581005a15b43b99277138915b643089e50e1a21f439489b10f0a0d4c24088810b8e174c2ed89d5135a1c843848031217236144f043978e5206ec1cb8b8113690e5e4d8802f00560d4c1134303a8e22bb42f18b0084ab09a413081430272141c03241ad80f601f41d0861681cf1f240658bf9152e095418181ad01ce22ca181c7c91166202c3e487a317a2305a12ac7c917f2032c5a588b118062f3c60b876d0aed06b606587c915f622cc0658f4b161e11ac5aa87c917f22a5c0028255035a0b346b98a7884ab032c4108c171936021c7a58b0f0af611ac002856f167e2ea48f941ad809a032c1e88acd1042305c64d8087113e3d2c58787c917f22a5c16d8519075e2d54397846b0da61e244cf89e910822dac3f98f030e1e1c449ed8493035a07247a9825508160e5a073cc170f92032c2b6923f1696039c53c87792281039e0658b6b038e039c0658f4b07a22b3416d83af000a173c59082fd1d7a305c2b680cb07a22b3416d83af1e962c3c00287c9205a0c0c52c80a70bfe287c7c545cf81962b3444c82db161e00142d6961e87ff1de48b740e7819632ec36986d516aa2d743af87c922de237a043cb2f01962cc2041c8c707fd01ae7c48b2280d3091c124820324e9019e5528a4115462a9c05985cf223901464fb8a8c809f218c3258f3a8037013400d8905008501360418a3101ce019c034804f00d6013402888e71f06020c51885f9146a032c5168c79141228e44698a1d010e27e47368a0d0a8228644d58da7142117e640b80831462021c4fc8c9114122ec451689690b8e0b343bb838300ce01a4027806b009a01444738f832a9e39b477285f9147227d45068049000a284402d8a15049228648ed863f144234640ee80b313f9239e0418a2891b741540bc8c168fdb305c45946a98ad2397436346779e562532314c66321190d6e166835a810b1db4502408380ce01a4027806b009a01440418a010c5228340428a091472233c46288cd143a28d45168cb3185a32dc4c78a11056227f2314ca39010e27e446788d1118a233450e8a09146a28b430acb791fb617ae3ef8c1686b70e049154359827a0192084c607259a031492a408381062824042c8d11471020e4738085010627f41ad8bf700ce01a4027806b009a014443b8f8302121aa2042c879142a021404389f90b8e19dc2ed85cd0bae28744fa8a11141a1c843b98e3b24a90426042808713f20d6439c8a2d141a1f645bc40858fda287404281090c52021c4fc8d891215042604287ed143a021c4fc8da9147223345168569118a28d408486a10aae285401985d7141904262e392230d8e17ac4fa4085809e0144033806900d601344ff898e8107021c4fc81090106185450e8085141200d450688e906b6021c4fc88810e96236c51685b3146923a6041808713f2001442e8ceb03ba2882042c0830c2a23a2041c9f50212021c4fc835b010602145128a21235a25d2512c10913ff0d6c035806900ce0144026804f10ee55a47c141098212242e4fa85db2049042604389f910f228542e985cd143a042450848e991d228721adc35b11cf28743f6c8cf147119de2e990248b670f846238c2686b7021c4fc835b14020cf41a4834313fa27d45048629059a16cc26d435b8cee27d41aa835b13fa2824314808713f21fb435448e38eda315a3f6c2cd0e6e0f840ec8ced1c2e068462a920e8cef0cd430a89fd069e28240d1808713f2298c51682cd1cfa59246d48a390ad2231451a8c170fbe2f6461c86cc8c2b2ee450481a30c2a18a65318a2c8c2b2ee4504808713f2309c2d9c3e10d510d66399887714490426063867703b24b32043c087146228e408488cf143904263148a15010e28c4084835d13ea0d6450483351472019c034804f00d6013402886151f06068c2d9890b19ce283430888cd118a28b451a867197b214fa2d9c087146204241ac8a09147223142d98a348c53021c5188109068e21e450041099472021c5188671021218a2338ca39010e19c45184109821227f43f68cb714391fb651c8087119e28c239bc3e1275904260438a3105d628e40338069009e01ac02680510c2a) (ReplayFast.packedGroup 6 0x2a9481191e917d229044f488ed1d3e1b7c3ba8df51542459455346df90e6019c558805b0c0a47a44f488ed1d3e2aac5f48871154a408c4378ee5213e0df463986df1a122a84032849906123b7a4f4c76913c31fa49004067918e002a02dc00b10e621c4437805b13c2019c55049e581f65b3408e4067800a22844638c771192019c5588aa914fe1dd432349e190e621c4552800b10de016c553868d1546272c8114067914231dc04196cd00cd277639e8c2a939b002c8e8895f13ba273463b49dd919629924e6cbbd085d27069d886ad0d9526e63b496e5115e21c44e093b10d5a26e24e0c6c302c23deca00806493731da4b7288af1116032c9d886cf001a20a415487030e0a26e428d8d05195926e60dd800b066a494c1448a0f140647440be893d927a26d653d8ab5177a2d5a49ec33517ea24f2457c613009622bc43880cb0fe601f47ac8199137226d444289c10d9e1b2c41489d9139a3d8438189df1d9e1ea24ecc65100ad2736065800b282a21c477889d50fe627324eacafd13a3232c56949cda1c627265488a73175e2d5a4e2ca831aea29924e0c87b0c26012c4578199001619f434f8189030e060c92781250f2e257c46149b58332184c09589b5111526e60cc861306fe525409589b5905a061c36749b18796450a4d6cbfd1f0229c24baca7912ea2d2a4c7c6111d8d25d65ae96a716a9242e55b8b4f20d229f2474cef10de623a44658b5715fa01ac8f18b10920b494c86a48e99b622b7a473c5d9213517feaaa8acc8adb1de427545619e461c8a0dcc1a30bfe158429f403190fa06e439980310bfe0ddc2b6856128d921260cb80f3024d1cce39989a4904b4aec032474b80da049a399c7330372454c1f0874a902f02e41884785853a3b623b7d653163d1c8e43e8881194a29dc47e8b48837306e439189a50e67326c0604723837221f43918733273e1d2e93088488e6721f49fe47238c164a6a0dcc03110fa06e4a364671904a2c4a0dcc3770e6600c43b7856b0f0a19c43a5885f0a5214dc30881a3265e1b3c0318817107613ac9d8879d0d5a049c0dc880b1e12005492641b9861a4aac7ac84a70e4606e405c481786ee00c43b7856b10be198c0d186110d9e18dc01a876b102e029c0938187241203fc9e4478586ee1d2c018876f0ad6068c30886cf10be14dc3318637006a0f2c2238417001a155c41d876b0f0a029c40bc8171fbe238658888c51625205e59288c516451dbe30892b900de1ccc0d1876f0a7e146cae8476f90fa51b2399c611034621f43b787332c1e4ae4689946c8f0b0c5c0938a13268a0eaa3b7c37710fa1a7434f800d0e963d242f9946c8e9718440d185710df214fa018c61100611cce2b586530d9119c630881a30a7e488c2238561290e173e0c486ac8adb068c1bb86cb0ada217c350856b001a4ae497245618ae2488c37c84e38d421a8c0064031834600d41bb867105f100be0d18f66805b15c40198ffb03363984015c4d90d9d009601589e9004a1dbc4f64025805a2704018802513ba00bc2718561207e173c4f290910eaa305c2fccf0711720b2c70c45cf89c6275401589e9004a277401780310ac240fc4e285e90e963d3a2b0c02f005a27043f18c1700621f9470c88b489c700bc0168cb3138100be018802f13aa199427185611161138e27189b1005a270401789d513b200ac4f4873f0e8a279430a89c48ac300bc4ea80310cca15844da802b13d2276442e85cf0bf2168c01845f9805a270401889d91e9627843d686d5005627a442e8dd08b9f00c401589e90b8e181c44083551359158627185611361138e01689c1005e275401886650b9e26b42718c651369138e01589e906ba138a2e7c02b13d2173c4da835309c5173e018802f13aa1994303802d1382068c3688f4b241e031c432837724c646fa2b0c02d138200943c389dc89c7276401589e90e8e418a017c02b13d200b44e08031185a23944f2402d805627a427189b9005e00b48ca840313e1138e012887713b9133616687611fa90efe25685f709e50cfe6f08291aae65742018c031139a009443a89dc8063272401585f913d100ae012886f13b9009601289cd10e227a44f88561052226e401589ad0692233c4ea803113621cec266403186920efc4ec802f0062133439c89c5067e1db43e38bcf16f244e2266c02f005a00c43898855064100ae01588cf13a900ae14889b90e1a00bc01684cd00561ce439d872d138a26c44ec804509c60c8c1fb84031cfa2702271c9b9066a0cf427189b4805700bc0158031188a30dc38a89e113b21fcc3e3884110760acc3b689b1068e08a2266c025139a17ec14889b9005e00ac018855b0ae2271439c85cf099a13246228c370bc6117c4f089d913921f1c98692530e1226d4ac681bb067a089c4d845cf8e7200ac01884cd0992178c22f85a3139115b635196aa8ac315844f243bf805e00c42b6433f988a2782148d027004b00b4018833f13a216042e783bf067e27442c0802d006227a439987390e5a27944e289d9004a1f7414885bd1b9e173433e89d516a22722012c3bf0e5a276439d89b10e72271419f89d1004a17e44e48feb0902076c2c080310522373c2e389d51dc649522fcc5ad0bf11a1612f94cf107615a476787a2877f0cfc4e88581005a00c41df89e90b9f16f4346800a877f16b434283bf0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x4fac033860500b6002c439888b213e0cd485e825f27c2069446391d12a0e2ef206cc86f10e2015c02889d90142033c1ec93eb0436019c8fa805b03ea4efc11980df068a044c32380d88227016c437887100ae01444ec80a1019e0f649f5821b00ce35b41198345277e037c0bc91f503ea5b046fa87f100be0e5c06cc9f72561019e30296c10846068c6cd878109be1b42028c87110de015c05083d900164dec3a7806701b20144306838511ae5b34341804b29ee3a7c12d8113001a168c0cb95571fe249ea06cca7b119229ba028c86f10e2015c05083d926f61d3c033805b001621cc06c88c9162e49a452780df068a055c578860921ae0de4028415780b621c458b886f0d662ce206cc87110de015c05083d900b62d5c591938d14b6037c1a280d9227e2bf206cc05b10de21c402b80a107b22d5c0fa937b0c1211544fb8a98814321c4437805700b6002c2a080a113b24dec3a780d912d2055c5ab943b16be29ec36d81f512aa4ebc5a687310e2125565ab8afd0e7a561a443c0df068a0c8a0abc00b119221bc43880a113b215049bd874f01b225a45378b3900ae21cc8f591330e622bc49d78b3681b315044378871014227649bd805724f61d3c16586591106221c30686091e0e3e1c4ab40a18a82133c438886f00ae016c00588730142055c4ac93eb19c65b043028b85014e566c22f9325023a051c822862b0cfa1a7400680d92bea37ec40c825922c6280c461943b1196511206cd44d271e232c4e293ce809b01345c74025804a013406c494f809a00947a641bd809a00940de4471804a013423840ab804a01340554929804a013486e4279809a09e248bc04d26a1244e0268cf4921b009402689288c9f01343274909809a0094a3b4521809a009429048ff804a01347a948fb804a43fa47cc025009a25da2c3c0250b0d00660268025003123de0268bf091eb013485548f1804a3f4a476c0251f1d19160268644901f01340128fe488170094026840a8f9f01340128f568f2f009447d4003804a000a3bfc02511e91c1e01288f88df7009447846e9804a01345c646df804a013448b4649809a009448945fd804a013447f4055809a01522f0c04d1219175602688f6883b013448443a3809a3dfa1c3c04d1799055e438886f00ae0e1c2d185a5264a055c089888b06f20e14805415790e221bc02b83870b461694acd932508be02842a0800b10e61f9c4a7896905163b2c805938f20ea5b340ab438790e221bc02b854101421814304937b10e60e1c4aa800b2b0e055e4aa91ea81431504438886f00ae21cc9d780a126f61d3c3b488d702ae221c1d185a9264a120c724841d0fd22f9403282831e0d10760ac814102763aac22682a108510e8e0ab88870a8202849bd876910e221bc02b874f11ae167c38193b30e0e1f6c3f483a3073e20640ae8e8b21b6306c22341578a8202849bd876910e221bc02b874f11ae168c2d2888b264a0de480540a18a8221c4437805719c65b043028d9b264a42fc05081570fd24faa050c1571fc649546e280a0872f21c4439886f0a6a0194146828b061e0cd41bc841c834b21bc43889d92ada015c2f0800d04ce033c67185d503d2362c9e6915d0f9e1e942848797073e069405040cf90e221bc02b86052d8227641cb80cf1b363f8c2418f6102422a744ef85fc872f21c443780570c0a192407d87771dca0e5c1be90bc8c9321c443780570c0a5b04324868313ca22bc821464990e221bc02b96c113b255b43748605008e046485e904523d24034248c6991e29115661f837921ad0e8e438886f00ae49ec1d184550c664c94295962c88ab21c4437805724f6253c4418887137a11543bf85a921de02843248f0f0c551156241870122bd0e8e438886f00ae53ac0eb83a30df64c9423d813f24010e8e8cf8702870f1ddc4b4910307060b3446b8fe9009231ea02dc87300b62ad42a0800b204621cc02d8ab501962ac44388aa5154e0e8c4698aa91b4e17cc6598aa3155e2aac4d58aa11cda4dac8dd8a6084d7225c90c405b90e6002c02d88c91551019e6d6896907060b3440786091fd1016e43980671562016c005888d10e2408c43786050dbe29fc433838704d61fa412f8eb10cce2abc6b285a50db612440b1815d0d961b4442c92490ad2487c8e8426b870e1b7c43980671562016c302887111da3a7c3e686671dc61694062816302ba1b2c36896d70ad220a482b90bd0d5a28bc00a92491c6209aa1c3c87300ce2ac402d887110de27b422a83870ae2279463988ed1076203411a445593da21cc36f80671562016c4388aa52046002c55084550e061c14090848308f6277c530873d0bfa4ea455749c18e06120c23d85fd0e0a1814438886f1eb218ec92992550b4a4d4c0ae89c08c7721cc43782890506283c1d284151dcd17f6438886f06e61e944ec86990bfa371431d445590e62a844f680671562016c47689f508aa2f7c76f806488ab408c4398aab0e5e21c422a8aa493eb1814438806100be199c77185a5090e41140b1815702ba00540f48b89249a0e9c4e081890d9527b643986df14fe019c558805b10e22a94811800b0eee1da43ba8df514c22aac4768aa1154e12444f69075153e27ac0be88af057a55dc4f848af90e621bc457869893e3410c15e92532d7927b6346915714811b7e43980671562016c302800b10e2) (ReplayFast.packedGroup 6 0x6ec309876911160cd4065804b001621c4439886f0fd21f740cf81e1024a03fc9a4817d23a2257c49e41498ed2315c4ef861311160cd4065805710e621bc381883d090a22bc00a81e1051218ec5018121a3a227344da405780a221cc437860500ae05249d78769032e055c09080fb1d62042438187051b8a11ec14180bb107a26e42d2412182ae065c02b81490ed23b9419a93af0c0a014402d887110e60124b7281210fd2199c2d2820902c6057436886cb0ad220dc35682431c6207ac4a4415782ae065c0a493af00ae1814028805b10e221cc437907512d206945448a3f150a1a1c63a41a590e2016c0a493af032e055c439805720ea18144b480cb1e3a069411287691dca0cd4212422594d60fc452f41a590e2002c02d805102924ebc0cb815710e6015c83a81a510ae0b645448a8b147e4a2c54241a58c0a015c4b4805b001610240be81a510e6055c0cb8149275e21c41128a930db6145a112c60500ae25a4439907502ae05243b48ee5066a4ebc02d887110ce08945768a471aaa299a112c60500ae25a402d800b081205f40d283f710e641d40ab81490ed23b9419a93af00a2032c927887110de070c5258a6b007a07d439e8227045206ec1598ca913522f920e1c6870932070c3598e670db629520e1ce0f14e906960cb805702921da4028886f0d0a10847b089df1381055e02b8149275e0144065805b001621c4439886f16ae2c6c5958af5085e41d40ab41978292015c30291e913d1052602b80cb001621bc0cb8b57085e21bc02b8149032e016c5f48a5310e22c6c06f805116561814005909f0eea070a0cbc0570292097c5f480510c0a016c0d2909f06f21ca43ba82e303ea065ca76830f0376284c1908a47068a08941598445089a0fdc0bd8925225e46f2190c0570292097c0d28379032e0c3c0dd805b05c607d4302909f0eea1ca45f4887106423f3452541978c0a47a402b805110e24ae41ee86292162065c0cd843f29961ab2190c05b03ea0144439886f0d0e126463a8c3714a10b8e02b81490c0a097c0d2909f0eea2fa4028887110e621bc5358389147a299c343915684bf1ddc1be8ee4834b015c065800b034a015c08e814917d2016c438825f16320b8c528425f80b621bc02b811d10e605245f480510196002c438825f0d0e2e844e8920c84bf21bc02b811d10e605245f483570c0a47a402d800b10e22b5c8d195850fe627c47fb817c8293015c065800b10e221cc437814901f641d44f294151de227544e4849900b6002c5e081a594ca232c53d4149834a494c02b80510c0a016c005887110de052458d8b2b1522294c6e380df15be25a4165804703ca070e8da8af48293069492980570c0a016c00588730386052421589690596097c023868d0b0207940bb82e5950a31d451f417782ee0b945238a51174228f2172c2d901be0c8489f81f514cd0b8e3598af283cb1dd42b881191c7215546a041498c0a015c0e1805b001621bc0a486d32bf62b746e38a508293015c065944d00a2493c02d800b03ca097c0a48a8283cb032c0f280df1196296a0f2c40303c9070e065944d001621c458c8b231512292ca3f805b067621c40658b2312d229ac3fd88a719f1069602b80cb289a181402d800b10e221bc2d185a508be029c0d281c316362c6456b8a8912d235cc53541c390de21cc438800b00b6015c06586050b46117c2d280a7034a51340e180fb20ea271456e41c390de21cc438800b00b6015c06586050b46117c2d280a7034a513480582e31506070c1cb8a4485c718142d2900b10de21cc438800b00b6015c06585a308be029c0d2825f0b0251344b483d9152225bc51f8a5f01be0d140fa832106460b8c17291d107ee104420792d511ee386c542439781be0e5a1ecc87302ee016c16c839701be28f469f8a50872f016c16c800b05fe0c7c7ad83af07ee0e9c0be425f80ae1814028805b10e221cc4378b2b15b22a2c83a896902ee1f046198a6c834b032c0d2825b96460b4c54441a58806032c0d281e59196147c54c41a58196037c4658a5b01f64e3a0a4c5811ac5015e02b814927d5065e929897f00c905260a4860520ba482c33288b1116a40bc42741498c0a065c0a4905c832f015c9f540fd81fa3c0202bc0570706369c1bc92b1066a016c43893bf070a08cc06f805b05b2002c43791f51b0e044a07ec1a50ab9015e302888b0e52369c028805b10e221bc02b855d23ea07d40cb93af034a03f4af08714834b002cb6d88c70b0215149bf8af8832f086c3948da7001621bc3c096e11b4e21bc005805b23ea07d410d81a523561fe42a28345032d069602d8da710de47d40fa8e090015065e43893bf00b62efc49282d902fa278c958415791ce294a06cc687019f1a349468aef0143387452640579b4e002c089860511161ca46d396b70ee2015a033d3bf0d1a07945974057801621bc48a8871277e47d424c8057118e1fe46284057801621bc48a8871277e47d4028855d0b021a348ab854480a3002c438886f00ae02841ec80510c0a033c9f5806702265adc1c180d91115044e53b88c714f50366438886f00ae02841ec8051019e4fac4ec956d0c0a5b046cd8df5110a128482285350fe22074a04828d2b65019e0508051019e21c44378057043603640338d9b0f01019e0508051019e21c4437805707b247d410d80d913b2)) (q (ReplayFast.packedGroup 6 0x21c02d808303ea086c0358051249e016443880570de60014005860f00ce04041c2842303465b3473f85450e524ac43fc82d91c1e028c274885f0d9e146c9248cab05a24d7c7eb844b268214a41ce91ab0f522d1a051c05900ce5b340d183850c1e020c10d806b00ae21c44398bb32276555c73a867508961e141d640678142016c041821b00b20144005887110de011c0518067277e43b411940a38c1e1dd42b889890232079411a855308821b3a050c083043601ac02c887100ae016c005887310de2c0454380e105b20ce4a8896cd1d19020e043806b00b221c402880570de6002c0508b0105722c445438a691cda2bac24c8f1b01f6020a050c08700d60164438805100ae1bcc02d800b01462c545998a6d1cda2bbc24c80ab0ee2108c05040ab9cda2a2c0ca8082814701ac02c805700a2002c43880a31cda297c5358a7b0f3234b451e96cd0105028e043806b10e2002c0518a8913562a12051c06b00b221c40518b2314d60e0c05587711116108c2e38c1d149502ae0ca93be8147002c0518afd14ce18fc6968a4701f62452051c00b0d1a272c043c06b00a2016402b887110de2c6c5848e4f152234b4529808714e603ec8fa408796122c6c7278d2d14a60e1404385cb15ea26248fa408796122c6c7278d2d14a6086c21183851c9e2d5c5848b2b0de600147d88591014e117c89d83310096474c8fa406b80b221c402880570de621cc437808701d603fc025811d00d6028cad38d348147028c02b8059010e03fc025811d01d60144438805b10de261458a8b1b15da292c5918a6b0c7e17941a2803d0e7a07d4055967d1c060362055c73d015501ae02b8059010e03fc025811d01d6014443886f300b6002c4378e4700d6033c5768a4b14d6179439e8871001601444378e470096047402c837900b62c545768a4b14d60d1401e81f51f62337c11340d990e2014402b86f31ec2370458c40ab80b607d401e8345044e08a472f82770155028e02b8059010e03fc025811d01d6014443886f300b6002c439886f1722044c0518e4700d607d406c8985162a2bb458f8a4b0ff217941a2803d1f62119c11481930e2a02c415b82b511e9028e438800b01fe015c02c80870096047407580a32b4e21bc438805101fe015c02c80870096047437988731a69047602c887321a503fe075805700b2021c4388051000a21bc77c80ff16362bd47278bb7168903fe075805700b2021c0288871001603fc4b493bf122a019c4e540ff80ae0164043805110e21bcc005887310de171c4418613009203fc9df80671a6903fe1bc82cd0c6209240d98145043259741568e9081d7015c02c808700a2493c43886f3000a016c4378b0901c23be44b98b07259205f2070c86f00ae2c2402c887100a21bcc02d88730096434c0a4408786f239b44c4829e80b3015c005805915aa2f4c005805700b22b540658ca280b30164005805115b221f407088d5010d0386005805115b2232c599405981d6016402b805100b6002c4388873112e03fc201895f15ae047420186f3000a24e40708b9a81ff002c44b887110de03fc56b868d02ba032c7dc88c282bb21c407f8ad700b2014402b811d8d6204745418d2d148a27949f5411d80b2002c08e834081ff016407f815d27d604763078775038a04720aec0ff00b2002c438887327d62794465946082af1bec20e40ff801621c402880570de6016c06580ff163e15143468d3681ff235400540eb80b2015c4378b0915be03fc52989e5001621bc58480ff14a6235407540ff90e20144437800b1c8e2c6c876805a80b321c4028805700b6002c437805901fe2c6c7238b0921da294a07fc05910e2015c02d800b01fe05740fa815715da2b4c5238403110d0576438805b00a21bcc0a4800b14d629b451e95a72135055e438805b00ae01443798059029200140058157162a292c56b88d5163e032c591863f02ba356c58c415d90e2014458a80cb0016016c56b8403112e21bc3b487bd0fe61a14b3e415798ea291446a854511963d1a0a4ca49160231d457540ff80b221c402880570de6016c00580ff0292292415c8f0b15d505260058051029229344d58a468293569c02b805b10e20144379800b213631d457741219692032c5a640ff80b221c4028805700b6002c5808a4b15ae2bb42f280ff16323be454480b304b60f6c3eb817c81ff2c5458086f3000a11ac78280cb0e322c8a02cc8710016016407d8f0500b203ec075800b00ae50d402c80fb001634cc02c80ff0b96126407d80eb00161fe402881211746390a090c7712a9d03fe02c80fb01d6002c43796de80b3184c02b805100b6002c438886f00b20dfc07f80cb11161da447440ff81d62e44b6f87f911aa2b5c5328c1f15a5016602d800b10e221cc43780ff01d62e4487280592dbe0b64005812111aa3d74532412192be0f6c9f5405980b25b7c36987f911aa2b5c6158ad280b32d1456e8a7100b22a3a07fc87100a2015c005886f019623a4065804b0c26015c439886f0ed2222c19a80ff17c62f947b087050292257c0904149833e032c309805700a221c44398149024a05944b286cb07aa173a0a4c01510e221cc904807b1d324d2207fc6130ed2222c19a80cb00ae21cc43789df02921f6c07f839f1cea280c1d5812082931da402b870302920a0c8b081e10ade005424240ff93be) (ReplayFast.packedGroup 6 0x2dbc5bd85c70b56120459b82770da61b5459c8b3b0ebe237c9cf4277818221f409b8ed504be174c5b78b7b0b8e16ac2408b37038e1d1c22f88610de9058665e94e48183097c2e985c710fa2dbc53780c10b4621f476b8b6f02c22dec23e8065018a097c2e985c704ee29ba0b0c25f0ba605845374277818216920b0c87d273e21f4060816107c622d20b0cf2f25c5030643e813704be174c76b8b6f16f6030419a838106de2aa413b806302c24b8c65e82c905124a5416a8ac3235e28da0b0c25f0ba6058456d427790fa097c2e98ed701820e0456d8b6f1c32058646e9440818321f476b8b7b008a2dbc2e3816101823864032847d0a5e500c27a40c1818209dc43e8ed716f601142e3877904fa0a7c01b427d84be174c13b8b7b10fa3b5c3bc8e3b166e011413e81bb06b607ac5b781371daa218459c86d30e5a394c59c8b372776411a13bcb7b10fa3b5c022825f0ba62b6c13b92cb04fa0a2c14488dd1166510213ec7790592092213bc87d16de3864a724161818a0584759413784be174c43e8ed716de2dec2e3827714de01141bd8035026e23ca13bc87d16de3b5c5bd821b04ee21f45b78ed716f623cc43e8ed716de031c2e385a704be174c43e8ed716f61ccc56d8b6f018e171c22f848108fa11cc59b885d0e8e2374a208bad2066386418a8f6304fa06ec37a86d506e62cea09bc13713650a7e255856709e5097e43e8b6f04be594461692dc84bf097c58b42778b8e45dc85b879b018e40545f589f30b4e059c0e9847d00c9097e4728b1e84b72cc456c88d1166908ee3bc8724846b10245de4233838e218c16c833905f908a642085690ade13c40064227a15a2bba112ced30182534210ac16507d107ee36f892f03f508260cc92030249078624f81e083e310240f2c345177907863ec90910eaa305c66285f8838b1f7c45c40a183e202820e1c9430dbd06fe03e807b096e005410c41a5831247b20cbc7f313b9065650987aa81fb001407e8c2f0cde325a0c9c0750b4905de2d48483257105be62a88b91c320b2c4ab415d80a250a2067c483019d05260288b68828b017c8ea828317c9048606383650bea30d208ec76d06c5046626993b6822b0324a6080648227233c54d40ff8ed63faa07ec005116222cc3368c1681f7120c29c40eb818a05a2070cc2d0009036659185ef1681020e8d48082819f1f6c38540ab839e0faa051d163031d021e5ae8a93067a2aba041c4b116b901ae068863280cf1eec3dc841c80b73cdc53c962f1565015e0eb90ae80a3015c033895910e2019c0288b230016015c4648b1680a3015c0338051010621bc0358afd00b6296cb66937a80b7015c0338b41085a016a035cb411bb22d5a028c06700ae016c005808701460144055937b119225a45278a6f2d9a235c5788769093201aa055c60d1192293a035cbc1166d014602d80df01061604438805100ae3cc42db800b1192015c033937b00d6016c19d80df10e621bc2e3896924d227da051c00b00ae21bcb4f408780a221c402b886f010e3cc4a0e800a810f015c028806702de01ac17588710016028cb6688c92c0d020e028806700ae002c59388c9166501ae438805100ae3cc402d886f01062a2c1bc808700d6352c5958b2715de32642e884991e4a2932035c051010621bc02b8b2710e23cc43798b030b9201ac02b805101062c0c43880871e62016cb6690ed1499021e03380510ab9020e041805700ce021c9bd40a380ae019c9bd408780ae019c043837921ae1824b66805b014635ec5a040a380ae01444388f3100b6002c46484e52d0d021e2c0805100ce21c402b8f31001621bc04388c916ae494457e408790e2014402b8f3100b621bc04340a18e0e1b7a043caf1167244fc8848c99149d020e02b806715322a34464800a80cf015c02d800b0196019c16c82e102fa24e47dd8a8c80cf032c028800b00ce133c44b8b2f01063d2c0434083819601440058067112e2cbc79a8939151621bc5958057099e021c60a8e87010606fc3d68e231651021e46a8ad880cf015c033874e80d72cac6658aee80cf032c438805100ae3cc4005806b0142019c04386f2814301ac065887100a2015c798800b000a021e7a591a91185019e42c805100ae032c035806723523d2c041800b10de021c06588a116a61b4c09040878ff24fea041cf6d0ee21f52035c05b00160fdc204840702f9019e438805100ae3cc4461800a80b34c243368e19182e1f94459405780a221c44378057000a1bcc02c80670be632cc26789cf00ce032c02b805900d639b408a85f3235232cc02d887305b2388410a8a5f152a1cac6b4406b90de01640338cb30be6379c267887100a2015c379800500b601ac70b83e311661eb41458c431ac6481a035c86f00b2019c65985f31bce032c8d484cf10e2014402b805b001622d44588c1518ca0ebc3d6817d0812230c33e8e47057238d494b8963238a515c11d406790e2014402b86f300b601ac043808304360284033804b023a3c7405582d9019e1cf4051863f1e422c52067caed19b62bba055c2e51511028e437887310e2016c028806b010e020c033821b009604740058057249e028478e80a301fa07d400280ab1496291c0bb849903861da438a87f30d0902ae43880510de600140598d2d1abe2bb2051c6f3000a033c58a8aed1512292c31f8d6080cf))) (q (q (ReplayFast.packedGroup 6 0xcf41a98355154e29b4526841b1b11133e1bc8ffb033607842038b3300a22cc45948745044e2a2c43084b325f236ac84644b380a22cc43a288610cca410458144039d424be20f0c051166207843a8873914da2cac266840283c301445988227151621842038b3303c22caca118a4d034630b458185e311020cd41a98bd914da4be4258c2cd11c512be15784e281af3d6c06d80d7070d07861138a8b00a22cc426681e114da57dc581446f8ae21dac41d437986f2108e2038b3286f30de46598b2886f30de42378b2f06b212bc25884230d7a20dc22444b1895e11bc597837900a22cc41a088b918aa068422384490da20cd416685c711fa29b2257c46f165e014459882271516305c334856f0fbe20ec4208729059a10fc53686d106a612ba1acc359182e19a42b787df0d9a10fc420435986b2108c62a88371ca1108e2b7921125f220e408f4359868222e48298c5484ab099c1308255001a140c28683588473305c6f78445034208e21bcc0511662089c5458379080e0cf41a9835516662a9c5368a4d1b522cd421184b2893f19943358e170cd20f8c8b64423859a15a442085eb06450de60288b31166a127c211822715160144598837908de2cbc42088430682315439481a10da212be2e38bf688df11bc59a4379966a11bc5978c2d1606089c5458051166221842b88aef06f2178c6909210894310543be4423966a01445988423096601445988839106e484424f443180a21c72211c43100a22cc42118b2f0942236459944a1916a330c4594423887210c40288b31059a29b459a84231652127c1a087d91171108e0288b31118a2ccc1a084230da1127e4628b328807100c599422780a22cc4201822688ab0b341ba844488831f0c2ea440bad964bf213ec37504f9089e59985f307c22cb46598b2908821cdc22a90551606089c581840b00a22cc439f8aa710ba00c473d8a4c88df01444668b3088ab2ccc65b8b2e88832ccc659842f8be62fe4632828b195d108e2e388fc840301e433182e308424234363819b084610cc216820110f203e4199442d9862064a212c30d0b49108e03c82cd088a36a44bf94ca8843068c30386291b31102e0288b310b9a178c2f38b1515de0fa4526440780a22cc4201c8c516690fc6166964887d321e401843d9887e110418b43d59f6e3fea1e1c75918b60f0c3ec923d0c124c449cf43c38eb248f43049311044907460e8875b23e1082e03085ef04150ece405883e872f02ec104438989ce01921c2c2cd088a309c8b7817b1ff5040e081852087071ce46c1437f8fd242121bed5c3246105fe2b4856f2cba4ae4613817b0342312c0bf43798bc61f644b88b2886e7068c1b283cb0826111a1b1cb791cfa1872198c2cb21310a5e16c829683b71dac24086030ae20c8427a81db008d0c8630192531fcd0b961c08e8485c70d842b785691b52423a065c2e301960b9445940cba9f6032c7f68c170cd20c82171c2e311720cc460b42e3a9f6032c7f68c5507ca0b8c616832310ca463438d922d06a60d8a198d4fb01963fb44678ded03460cc484642e385c653ea1b1d4fb01963fb43f981a306620d5c5ff810a86af15c429f8341aad6385a198d4fb0fe60cc470b86bf2ad50cc62e394fb01963fb43f983410fbe15bc908920f10821ca491682cd06610d06308810b0b8e53ec0658fed182e4be43ec8dbf10ca48b4191833199921c6a191c2cd2c950c864678dec85cb53ec62a866b05c737b406588cf1fd90b565808eb715d50b4654980b314a9025604a831e8573059436842b78f4a47e442042b5833203c409542a5801a15a4350948c84fb30446e4847f257109de44c87910f2613ec27c824f049a09dc2ea86411e7909de44c840b11861a4c374414382860e9a0dbc2a5036d097e840844683ff1f6c1d9416192321ba20abc0ad016a055a0a9c797126104de2578e3e825301b409440c1a842549a049cad311a22bfa001c5c710fa2dec5b78ed704be174c0498b370902000c2d380c5185e3f9c3368709073e22ca001c87d00064972049c25f0ba6000c59e809311b25102049c25f0ba6000c59e80c1043604dc372887d16de07fc7a592ca8007030443e81371daa097c2e98b7b16de054c99d8b37038e1d1c049844f10c2262c25f8b7102c2215400186f10a464f6a0b0cb7b04be174c43e81371daa030404985c716de054c99d8b3708e6169c05381c706a63092001c85505ba0b7c9ed800308dd054e43e8b6f01262dec23985c71dc6030443e81371daa097c2e987e91d3e315459b8b3b07925102049c87d16de09dc049939f0cde3152049c27710fa04dc12f85d316de024cb3489a50cda30b494a81608127030443e81371daa097c2e98b7b16de171c13e80931676169c430845f09022cdc3a380b7838e4f2a049c27710fa2dbc049866d1c32196c6eb8372812709dc060887d026e3b5412f85d31dae2dc45b78b7b0b8e510415a80931a562cda049c0931042040425f81c70e8e0d4c43083011726054c1e283c3016e24744958907008208aa15ac35326762cdc0e38b931ce60ebc56192c11cb6459c0ad862712b509f643e81371daa03041a9825f0ba63b5c5b78b7b014e031480f8b37038e309213bc87d026e3b54060835304be174c76b8b6f16f609dc05380c5203e2cdc0e38c252cd245349cf427790fa030410d825f0ba6) (ReplayFast.packedGroup 6 0x1a9635281e08a0314040f045118a220782284c50903c10dee610880e81df0dec07747fb90d61fea1c2c375070908061ba820089a3152426848f380c23cca474c899129d1d9e1468c06839b115c0e644eb96ee05221b2c85519c900fe301803e82af1db48c7401d803a055a11dc34f1b1906b68a181ac820b263c2754025820a00920dec3650475007e00f81bc806f1d9c01b4021804224a2473c6111cc50a7e3af829e91cb204481048e39f0e24ca390c60b0e41237e3ac8ae291b3149c70848899136222246bc375261d052e3ac814a915f180c77748938c0e412211ec0630479024e04985ea8fa71f4c70f488d897e36fa445d1790015221e8e185f8910b31546674883a4e2183a43ecc63029121ee9ee817c90e7530c0a44871a9e2147a183c3070b9121bea28800a90cb4fbc3044863aae2002a42ed2810291215678f800a86cf115c1b3485182f649ca427c9970c3520e623a90a4904f21dc3e0462d8c5a078240ec7ad1ba118d631a81e08fe31bcc3bc9007008a0ad42b88e33001a15542a9883b1ef2345c36387c9195d1f96543933b15091f5e54c8149069e2b9a3eacb65119a0522028c0511fd90d8e0288362810f014404347c180a22dd202dc05100b5030602880c08f7b014477547ab80a2437a2ffc0510bfd0136028804c8f4301446fb479980a255223cbc05112e91e16028901081df0144077478380a226ea3c0c0512bd91df60288ff8871b01441c6408180a202023bbc05119191dd602892148ee301448e4476980a2466a3a7c051212d1cce02891b6865f0144197472b80a246ca392c05118111c7e028961e8e3b01449e1471b80a24e0237ec05129f11bce02895388d7f014475c46b180a24fc2355c05127b1089602882248d0f0144a1b468580a2503a341c051282519d602894aa871701441c5466f80a24f7a336c0511c5d196e02893788c8f014489b463b80a24912318c051248d1896028904a8c3f01447aa461d80a232ea1c8c0510721186e0288a788c33014459f461380a2267a307c05115c91836028861a8c1301445ae438f80a20e3a302c051156517e60288b628bd7014457d45e580a2187a2e9c051164117460288b6e8b9f014430e45c980a22c3a2aec051152d15160288a588a83014443d452380a22d5228fc0511695146e02887828a1b01445b9450784860e04024449180a24e7a04dcd9d0b02026c42c44598ef23e5a213c779008a18448ba43ed80a22acc88c8b20866f01445908a97125a2d2a12ac051284907a62b584ee801f1c7c007924e80d71e9412a87a2801f224c007814700d6034413481e90f56260450591e70a1e1284aee842683d30144449800f028e07a2035c893001e051c0358051273e51b495a82278d320af20f4c69928d901ae0288893001e050431281e91d3e51b2007c22700d6003c446800b0a2218cc611867d112621441d683a7126a099c22c933921a211746008b24844f014403585110c66308c11396472bd101ae028889300d60eac13095e9178501ae0288893066e491402892990a124e7c5f0865300d50cde0288893066e143c3d083ad0942491219bc63500a2224c19b8b872bd201aa19bc26107560a343d4400f912614446118633066e0fb4007964687db01445b494a924f62d042ef8b10801f155c13094ef051a0ea488382af001d0cde449851109221434591851111262144611867d066e06241d3845917310cde611801511260cdcb2394a90a0e1aaa19bc337295256f41f68261051a0abc1d4450d8a220054449851b0a1a308c35390d104ce34ecaa187ab1f0e26541d4451b8a22224c248c141028e124428bc05128d91436449850d232618cc25086fc8a1b01444499245273e52a428384a12191141e028924f16da4e6403f807d0a1e51cc31a411d80a24f7c08e939c84bf097c22544f992ae22e2278c7ad1b4913a636a8d0c84a71b6c68641b5836a3daa0b0c16104a5139e29b897e89bf1e8c5c485071dc60192269c5290f45133e29385a889673a6c032417d82fa2b32005c00b16d5025e3e387a526761e8c800931c812b025c04a44af86ca2eb441391a0893f0b7c38341e387960c54188837503c507860f08b2700a22cc44678b3488630f8475a425b8c9243f429041cb9222072a0f0c1e100a2096a0c9c6190325108e3a2958286f315c43b5884283c32cd4218837903c2108c203c82910561f7c62a8c170cd63f62113c2af0312155c00641e18846089c54581e115de2de45368571080e22e442f83af07a229346168ac122022c0a203c0511662089c54581e115de2de453683530ae20de43328e1716060f8c16588450e522fdc2f385cd149a2c540d1960f095e11220f0c2271516014459881e116521d142038b33099e2cac369849f14da071c259866517de2c0a259c22715160784594849f14da071c02884071666134c598886111720ebc1e88c9f1581127e2678b2b00a22cc41138a8b093e39f4a118a4c893f101c59984cf1656127c45c83d106f20abc26f84b3080613960c48428893f089c54580511662199424f8b03266e2932259c1e1080e2ccc2698b29044e2a2c21984b31171137e0f084071666134c5948379044e2a2c6d48557096622e4219840289a7089c545805116620cf41a98355154e29b45268d890346127c6d48c390805133e1bc8227151601445988ffb099e)) (q (ReplayFast.packedGroup 6 0x13662a3861a8733181c2a285ef0ba616742cf85c70906181437f8399059601940d0816909b2002a362cc750a45136637f860501be136487a910f02750e6672588450d8a112422684a1066a002c104d12302f904c649e80c712721eb4098800b0412148c2f586050c1213642a3839890630fdc224844503460e3a2a3c3230eda0b3466b80491dce0ab412144d989061bfc26c82cd19ae055c77382af1ca1136629186050c120e667d9861a8413120c23d87551f3e43d40cd83990cce494c2d0815724020b2c6e2804b089a08241c74399a1ea066c03d86cb0da2136487b8831059a151c68f872682631824063893d090633140a487b90f76003c49c86050c261eb41d7929902fa17fc4a481310dc21b8c3c788ff0731252624192b9253205f43048651001616941cf8f9f0a46137433e86c720fa15a48058ddd0c5904c6098800a8cef160463a4131890633140a492b9253205f42ff83af0bd6181430987ad026219f434685d30cee03542e28875091e148c6268e670aaa335c30d46778aba18149028f5b03d60cd402d833b0eda0b3433b8544826310243dc87bb0262244a49ec0c70f5a24f24a3c5d32136151249cc0c70f5a24e449ec9910e4924e606380ff0e42304c0a440c7818e002a49acde12ae64c5a499cde90ba5094e2e4857b000a094c291493190ea174a0d8c8750ba1031e0d8851f018e1eb4112849110271d5450d4507a19a1512246c2cd0a0e12321b3c75b1026081c1618727107e0d9c381492d8eda3802494c76d1dce20f415782a90749246616491d48d4f24ac24840c78de6182429186db0d4e172400280c70f5a124448c892a923b181430d8335068a016c2a28de12a2922de43c871e8d4f1a9c32d484d9eea191214ac3c321221d5440b887725323e7c14a8417082a3fec68f89a10a8e20ea14ac7551f3e3a5440b95d9074e04f49004161852a058240bc47b0e051a9e3798c2d04491a2e75b85d28cc31d6c756465f90f2174a305c8770c0912be330868a82ef0c441878121ad961a22063c6f30362147c35380c7024212442ff817d05b615741b585c90c320f84a7e8737095e029c0eb881710f2174c2e881770a0a197c4884177909a18e468c41218f5a3a1c24840c78f5a048406388b70921031e0d8851f0d4e048406383d10921031e0be85ff05b60dac2ae9015018e05da090c6a710ae06c428f87ad123a05f42ff82db06d61574793879b21d204842e3860b029248042e987ab0bd61c843aa8ccb0a4524760d8851f18fa1242341c7290eaa1a0a48ad66f1a711a9e353860505b215743d6880317f20522478c8d30bf1200e45084908f1b0d8479381190906168c99d878c8d4f1a9c248478d90f21792353c1b10a3e1eb4743817d05b615741b083e1116e18dc87485c90e6658720d8c7ad0dca1c940d8817d1d0e1bca345c65f00c91a261d5818f03691a0e7ba85228c8b21e43024271859a09c477344fda3ca18121dbc3d11de64af445c88110ae506c6372878d0d06182400588950e4a1edc3da86d50c32184c3d6891503621a0434586891006157449686a70c8a1ba412788590daa15f41db8055128e13f21dbc3b70729191632285d512523f840e088f08d4f1b9434188950daa201442c8faf0afe184c374804d0baa07047f041b18f5a182437287250f621e3448a891d10ee06c2352c6a70d4a0032497cf910a8924b61fe860f125722cc458865f182d24a605a86e50d0616643768fe08363002c3db87b50f5a24a40d8855d0c0a10243728683112a1b5430986f311861fcc779861b038e3f8420e81ed91da21620d8c55d0c0a225436a82510382102446181b10de61fcc0f68ef30c3524a63d68802923b1b9439286090daa002c3c687ad0f6224540288523112a200c2ae80cd0c261b543db86e50d06246444a87b50f5a24a4476841d1256247430d492b838e3f82494c9290c361cc40f74929912a24764618bc90cbe22c248cc89517cd245616d855d10072fe4379478d8dca1ec439285c9185a1bca098c89510061e341cc839502621f3a489c89511852446315950d03c1241e43b852291ef17fc42c449b89363da247ac5d711f91ec630485f90f5e147a390c6090f6217e20edc6db0ffe302a07fc0ff0e42407a07fc1db06421f7407f47e58e72560a2f4ca8d0aba177c2f487e490d73cfc73e805a901f0e042268163024d1fee2e480050ba6186431c8e128fe3032c46147598f82402437987c11e722a0c1aa8a4525d60cd43ac8ad30c221fc431d419f833e195c36447598de62a0c1aa8a4525d61f044138adf1e7219e42eb8ae91d1e1bcc3e08a8306aa209c56f92eb1e72291433c863b0e72195431d8ae91a0e466457046ad8c0e3472000c7131c4e07ec00089128cf3123c43c803922622b5a19cc3390ff50e163b08384867f1d6419f406b941601aa26ac05f09a9188631086ac8ce7188433c46338c4219ca008c62100210536310814c8a271884289414f8c42053a0f0c63303c118ae31581e08c5f18bc0f040d181a2078209fc13f03c1188e31181e08a17142c0f046598cb2078232ec65d03c1198633081e08c4f189c0f0413b827607820a0c14103c1051e0a381e08a0b14140f0465f8cbe0782353c6a703c11a7e34f81e08d3b1a740f0469b8d36078232bc65703c1195632a81e08ca7194c0f046518ca20782287c50f03c1) (q (ReplayFast.packedGroup 6 0xe9409782cd011d04be209844506d2023e4ef887710f21c1429185d30ed616043468071a2ae17aa033c41306c20f2c614844503be075c162826d223d007e06387ad0c0a04bc033800b00e2023c65981490e42151c00f83cb0c2e0a8c1fcc6530cae41e41fc42a38c2e0f0487a86830ae211bc42282a3001a1a74359c5510c551a0e716861b0a4607d430485eb0e7a381a30bc00b0732182200fc071018e04bc033808f1966052439086050f5a157416c81ed003e194c32b929900ca0b2c1fc87550eda148c30d81f510620c721fcce4b108a128408f43dba8d643ba1e0c1470d3e18ba1cdc5690d3a1b3217fc00d05a7051c1d341b5871e111a00fc7ad018e04bc038808f00ce32cc0a4872103da18142ae8609003e172400288a7036907b62ae860500b60cec3b682cd0a8a392c2508e7c836b0b6465981490f721eec005889528ae0bfc2a281a3036a358c2bc87a10ba61a6c36541b58dc20fe2047c07100ce04bc06387ad0e4a1954b0640718c12019c0058895003e17240028605018e1eb430781b50aba1f0416c808f0e4a147c3c286550f6a1edc45c83af07820b64309841d00e207b2047c605036a1f04304800b025e007c2e48005018e1b9404783db0291023e2ae82d90c1e225430987bb0f721c6c04782d31f5e06bc05a890c836b019c09780c70f5a06d431d427b8eaa26820dac65518d1019e09780c700ce05240da83db0f6106d6097806702924544063416b8af6358a058c27b057e185a039ccc10019019e30280c70c121eb41b6872100160e6c30d86470d06019c0d0819b21ea148c0fa8cf1188a1cf424785eb0ae2211408282cb2d25019e06380b10c8e182430987210c0a007c09785c906da002c1cd861b00ce1a0c3d6854700e643d40b5889b036a17ac498857b0d1a172c4618495081e19220dac647018e1c843048605025e0db4005839b0c361a0c3d680730ae2211416590f5036a105c94c8e4100c901ce30486050016186c34185230f1e07d494c8cc119e2311439e85eb123a11bc40f85572762583c2e385f70a8a174c34680728163002c3238721018e0e6c30d801f0b9218fc304836d114215ec09786050f5a0544359878b00ca02c4341878f8ade1824291861b0016211441d82c51eb200342ab85551f8e04147d985ea816315bc2e4819b0346151402380b10f1e1dac23f846f108a07a4162855500191e2e0a885c90af6018c16586730f16068c2a280b10f1e211e2b88dba8f1f172400287690b291e2ea8190991dce08a4006882d29961b32359c1510e42031c323836d025e1eb43aa90f503361acc19880648d67191c063872106da1eb40da812e8b3b0f1c05a90f0836b1d5487a8417033601ec7cf8d45036a3f1c0c183ac8a8f1c84063836d0c12184c3d687f300a21d5487a883d107605ac165856f11f201940a8806687370e6c2e988750a8d160e3b682cd0336315c84c45478e420db43b6812f018e1eb432382cd16f2315c77392991982151c0d0912c87371c841b6800b003e1724304889b025e031c346839b0b061574716871d1185160e346863f119634b4461860f0a8a149e1fb8e7c8737002c00f85c906da15ec304889b000a18143d680510f16430c131cd630ab904be304858302921ee43dd85ff02fa504400f85c9000a1814309800b08120e6c0058583029217fc0be9411003e1814304812f04c61e3c20488a707290e663b6859c83e34ae42b7948c83cb079430d4131827618b2097c0c7003e17242bc85d30d3605f4302800b0812160c0a4872502620e642ff94110c12184c3d686b310ea148c423862b0c5e04bc0f8852702a2019c66988ec8a4f05f48e3885283e315bc293948d0e0615143b681f10c35214e204845b02ae171430d85fb109707942a248478812194c32b806502ae0b2c30d8bbd03ca0cd4b2485448d6717242bc85d302fa1024a0883af1f821a6c304862f0ca6059c95c83f30512055c5f2859d8d06186a2c2c33b0a89116e22d901c8b070e642ff9411003e172400287ad0b061e145f3892a87c70f8c4d74583873232cc063413187321ec409880c687f31b8c00e439b8af63ebc42c86e30f1e23fc1cd43998c76031c3d683990caa22c2038c1c100e10e6600f85c90af617fca08800510b205f430783990aba0ec430283f90bfe5044304878f07290e6606383990e4a32dc3d84399818e0e6465b863a8733031c39088470291007e3d680c7003e26443c0401f927a031c00f81318e4232cc0a4401f927a031c00f813100c2018c92a4131803e1eb449e81311272031c1cc870905120e7c5634399998a351430485230bd618141cc854508420c8c384855d0cde186c02d84d91466174a26cc2d903762f1c7d44399998a169c05381150aba19bc16c833b229e1c2200fc7ad127a04c46a289390bd6181406386090bde181c2e985450732046c0a487b90d8a167408d81491096215c2c085830b0a19442d480a7003e04542ae401f86763a5c18081bb003e3e7c26c43998c0e15142f785d30732002c2ce9299257205f4ad4855c8b3b214c2f785d32122148c863859c8733181c2a285ef0ba60e6484886c48b3b12c430d43998c0e15142f7859d0ba504c649e89390c0a031c3d68483026217bc30385d30a8a0e642ced299257205f42ae833b2246002a1ccc6050c0e15142f785d30bd60e647cf85230d66) (ReplayFast.packedGroup 6 0x31c0b385c9007a494c165801f00ce40e4332872501fe199c32887ad0ba61dd42c0800b0d1a0274359828917c9019e0b385c9018e00f4332872501fe17ac00f86670cc60464337855d0c12052492982cb0ca2226c30987ad07ee104c6d4800b02fa1edc725854705b6148c394876d0db6244c30d870f03de4cd442c86930b1211c201ec1670b9202a4063801f0f5a41f42a28067032e091c20c8da9086610e42b4811b10821c943f9855101f600f2123c0c702ce17243d68991048d0c862e385ef0d15091e00f88790c121eb40638725032e066c09785230db6059c2e485d3048e002a0cbc1670b9202a4063907d00ce007c30487ad0d9a1b2c20185690bde1c940a4800b0a8e0c8436685691b5215bc83e854508920b1401e41678152031c00f87ad02ce065c45c814906b21b3417185690aba36a4223833506d6151403390cd02f90d660b387ad018e065c45c87250152007c0d0819b03461514033817d025e0d6420c8da9087210dc773856910821db42a888510aba0c3c84e811886b306842c583590aba0b8c08c88791bc21afa1acc1a30a8a22e40a4858b07721e2c363835910f20d8a3c5c1a30a8a06840c685710ade17ac032808905963fd430d419782ce065c62380c7032e385c16586550af6007c31b81670b160014054844919da11346d4855d06d615a42a286cf0166246a359c8451c961b0c3594197803e21dc3928167018e007c3d6878b0bd621e40cb485182920ee41ac41978c12148c36d85d30b96214c428876d0c36065c842800b1d6e23b6329865700c9214e2b785690d8636a422482cb00ca195c75b800a90a3148c2e986090db6211441d82cd0fe6277430d478b8e4a162c05480c70f5a15c43b5846f2c1e2114162878b0ba619d440f87ad16f215c431b858b000a1554418d3c702091eee279855522e91e2e3b58571108a0b145bc960f008e11bc2fb8df28d7b0124737806482cf007c43c816687c72de402492171dcd0d66880861a82cf162c05480c70f5a1af42b481670f161afc36687252c1e214421f8c1718b20d64a8085510a71059e3d680c70152162c35e856907c6002c2e981670f6e148c02888310f7620d439248318ad2392c41d82cd0596155403286530a661a3408287cf939617aa3ddc76d0ed6186c3dcc9dd0bd51ede06385690f5a20441a0883b0eaa1c921f1c6090f0a1b6c3c583e30a451af600f860906430c8436d890687c7059c3aa8f9f03fe2f12190c5d3064215e41f143218ba602a4063801f0b92002c35e87b707c20b8c21092b907ba1c9419087750cc6424424185eb0d9a148c0cd85a91d6e0cb431747b78b921eb4063801f0ba6002c6d487b70cca494c3928d0f048d1ede2e486bd0f5a031c00f85d3001636a43db92f910ee091a3dbc99126811ed60cd8ffa8d7b02a40639299079a198c4a68066848f0144291801f018e182439280ff0bd6126461589dd188a1ca430d81eb06d20b3473e8049048d0f8e2c585d30152007c06387ad07c615741f082e325721c943c586bd0b8e488c33a478b8d9a1afc21f8dba8d7b002c32985330d1a351404e8c5710760b1440f43e38016174c054801f018e0f8c0be92990d7a1514b3c80668d7b15bc43b81a3190e148c36685eb1356194a1f1c2eb0ba60ebc00f8da90152031c3d6839305b60f8c39286bd0a8a068c1b5903913060b2c00683f301e23aac0c546bd99fa40b435bc76d0c350f8e2c583af182e15bc33486cd0d8e068c1b18545205a186a054c0c7003e18243d680a90e4a147c3c2800b112a30b465b85c90aba0f8c2e985790d6e0f44066817c8d6f22e470b86b70d6a0d0416585570d6736a422443e389c6106416283e3243a22e2169c0d51b3902a60638cb3003e0524054876b0eaa148c3b6861b10f2002c2a385eb0c121b6c4ee85d2815f171c75d87748153007c30488770a4602a43fe800a8153007c3d680c7029e36a4304814910ee148c3dc87bb001e19f430980a9001a0b1481c88450a8a15c417186b50d7a17ac2ae866f00ce4cb44c18449001605f430d8335075e1cf40ed88c30f9e02bc6de414f8ad2155c41d40a98a4619f403d869f0d463d64773800b0ba611bc16585eb1d6e272c3ba81090b9102763aa876b0a46332c2f5403da8221824309814f07ee36a4005856920a61b34363811900ca063421c85c70aba421472588110e521db43b585231c0e341c30d85eb118607bc0f98351007a324c04e80a908e1053e0be8609029e0b4a194c5690aa2414ca4942d391720524169800d0ad2414c363811900ca15741659085088a392c408833506d21dac29190cd0c3617ac36d89dd0b9217bc2e942d38336111c194818a829f05f4169814f0d66002a0a7c00d029e15a482946b3917205240cd84470d9a1b2c19a83610ae2171c2ae85eb219a17242f785d31d6e241a169c2d3033604eca4e42d3801a15a4829806514564214b09862a80cf031c00f87ad0826583439281490016151c03387b505a64bf41d281410f1601941658259045200342ab86b28f171e2c30447b58c124a643c5c4b10f16186a3c7c50100191e2e43b88791bc2148c2e985eb0db62772033c7ad2c1a007c005872500ce4a6443b88791bc2148c38dc5d30d0717ac30bc7751d6d0a8e16282ad108104be3aa90f4811f0b14154884080cf007c3d6960d0e4a019c00584130a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428427188490b8a203c00984b68ef7038c3e082c1058e039c248459b8a221e8a2b9c76d0b350b1e43a886f010e225407182c10f8200f411d855d03a2148c3bd817d058e228443383b90cb6068c2fd84dd0cfa254436542c78582038c04c81d100b61f040a4857303460b1c3f1c4031cf915ce071817d01c618643e08149010e148c437823b013215cc495478b8e5637aa2b9c68109b910ce2199487085222e42b992f28ef7038c16087c100b60b3419a877b1d5205223bdc86f00b61f0416082cd01320744450865b034639f42fd84a1082a1d2e9d882288e6b016c3e082c101320cf40e842c181c6002c07182c10292231c2fc47258bf21864469800a8583074402d82c10f82026424480e30c3217e4469886e89130b1c41a885f0ad6305a160c0e30132074402d87c10a2e0b0439a861903460b1c41a8c1707a21d2c29283070ef6122404393090e49122665a88d909111dee3e0805b03a20264163874b034620d460b8525060e17cc04c805b010e36d4392474b8f820264495473590de038c478462784c253bc25086272aa1158e28784a08583038c4378517047602640e8805b0f820cd43a58c1707a205f42048225106a0b02292c6071db50b060be88990bf2148c3fc85eb0e6a1dec29285630582174c24c8d8528621822160c1a302fa22642fd92670cfa138c160844b1aee1fc23bdc1a318321b323a5c0991166145a392c0e30476157416c89d710e111c672f87110e1e07e4238435986b218aca3587028e331a3449846b98a1e135446a46b1a256282c3d1850f0a221424250800d0d174a640a1459b902e380405d874a8b17205447c45858cfa18aa0a8c1a30c2205422a3c03700fa1a2a298c8c515350b1eb2588b9058e385a1f2c7a3057a14240324359902e38041ac433d81da0ffa071c23b067a2a6c48d805b04760cf454d81d10f820cd416680e32c920a2a071c23b067a2a6c071828b919e2a32071c23b067a2a6c0e887c110d6068c20192268133074411d805b0f82038c1728099067a034e9138a9a81331f0402d81d101c60b94248828b0f82016c0e880e305ca052419a8099059a21c406081a31cfa592447f8f8706760c1c1f285c70f42034c1f984a10b22114e31f839a81a7074419a87c100b6026443880e305160b3412482e51cfa592447f833b060e0f942fd85d30f42171c7c381490bd603047e5815901a6114c38c862e88a719f435c89cb10861d8429143e5859a59247c38e7d034609242f580c10f5a423436586d1253206242b488330852312c1209275002a1c9429186d31bd50cee0d186070c5255e2145c33500b6074404c80e30f820b34124845f0e560a2c0d196490c0e23fc3148f870ef60192145c05b03a2038c14587c085cb0b34172428b859a0b942484249808a1de48ce828b0491074611d8f3f0b0a1572072c72b0ddd038e04c833b0eee1e2c43880c10f5a016c3e08517044a23fc0d181d11c2e181c39586ef1e821e12026c0e501c6013219dc05b0f1602643e082250c2207f42f986b083fb068c0fe87e6864b250c22985bc83fb23fc3f585310b15074670b858b11e614c40324151808a3acc76481d1013e129c41c40998476026419e8a9b12362a6c3ec922681331eb411d805b0f82157419d854510de0f943ec87dd0fd2003c33781490cb60c8c1d78f8702b222b404c867d129a0c1c31f862e81331eb41f287d9029219bc43783350f82016c2a3855d04760b6419d87e90fb61f1c00782cd0a8a067422180870cb60c8c1d788ad187612840be81510c26086c46184dd1d620c1c0b68805049a0944712863f0c9610742cd890f013207f419243e587ca145a2bac13b0c5d0f9611d855d067615142a3805b0f820cd461787e307ca244c112866b2c960b0400687f7030a417c2ba49138f8208ec2ae833b0a8a30bc0ce83e5066a111a3b9c0450ee6289a47fc2c7051a592a2a3c8ff0a8e21bc47f89131237233484149138c321f0447f8cb30a2d2436287862a91ff08ec02d87c1066a0b343b687d911fe24342ae8619067636e42a2490d80b61f04166823b066a3cfc19e8db9151923fe43786af0cb5110e1fb840908864a640be48f98a1e1e8a46ac8ed10a7143c428c69d0c551ec61e683cf24a908ee302823b0f171ec4841423b956e181479f833504761f0402d82cd2c921c864678aa8855b1424315423b8c0a29fc79f87c1055a2ac43c58aa90476068c43784030e411ede46286048807305c1f283d118aa20d42b7948725e64bbc201478b8f1618123d8c8cd10dd1e2e4678ab68e4b01fc157872710ea12d2390c8c515690ab630288cd156d03b61ad8779059a0ab40768811006d1a2e3bc82cd00fe159c87080ec8b17385c3684589859a4504172c7df18aa305c1724551828207822a3c6af04490bae1758353109d10668d88b6687cf12841d3425780ea47a4740825724a9031e346811a803f007c00580c70bf21c840a487b11966235430743638caa18aa00fc7ad007a007c07d435981a218ba150d2190ba5091e4d585ea84630a84157883c81f722c431d401f803e21dc07d4197976a174a07dc0c701f6195433285c90af6001470b86090016225429186db22a205f40cb83e71bbe15720cbc7ad116603ea0b3d15102f9046e44a823081f700f431d40a99a5a151204ec06300be19ca033c5eb0ed2370201ec01f10f2) (ReplayFast.packedGroup 6 0x37542ddc0a72aa5056620180c10de61e648a894110b7615740be878505b6264462a81591a3a17bc49945bb880603043798799012616ec4138add0e8a058e0b18dd5225116ee3cc84030de6024c46888630cc216ea0acc66502b2415224fc73d10990fee16e849e8267227c09983fa8613123c18446b38a9a144a355c50903c2016e02d81470d311a9e5428a8915221a062c092888cd31994301866882c7199445a8ddb132105660b181590b5241140f0434f869e1d6233fca5f15222a4c4be8a7e8cd315c482790ba8cc317bc68e422f82c6056411785a88c3b18144a3800a8b7723445a7868708462c922d8cacb14ae2ac467f8b1e8b172bfc3a28b4e8b131cb45a7422f83c23e6c31741ad84ba08bc0d680108a1719fc3408b24829b0054862814d00f63a640d644ed8a162142243c42d00c911ce86c85d288071e6465b840288e332dc3cc444f8a0a01d2201d2a111d50ede02890e30a450e76462888115320d5452d43418346181c314431b8826068c81c8607211618a416588192bdd0c1e01790f920710bfe3d986d50016218437883c9110206ec53e85d70bb60b3457f8a5d0ef2461a0bac175232d0b461688596858317242bd8efe850718148f7817c84ef031c16384dd0cfa250211bc5c913a617aa0cbc01f0ec9031e3c4801f0cca172413b85230506147c06387610ebe186c3b285ea818f0a0c16086550cca17242bd80050c6e031c2b885eb0e5621e40cb40c7858208dc0be8e170fc21954422883b05961fcc3078879018e174a141c2c1046e05f413b85230cca385c3f0800520261d5433081bb03be0a0c144861b0aba1acc16d860f0c4a3602160c2770a46385c3f0866905821d544cd42c1846e17fc32a86650b9215ec00288950f121e1442c42a18e521d846f1861a846f385c3f0823684ef1b6c32a86650b9215ec002889510b2385c3f091511c2e05f416d8c5f0ab9038629187fd0f12007c36d86130582151415080e10caa199400285c90ed215ec8a8827702f9038665980e1058f17ac28f872f0ffa1e2400f86db18561bbc2e9845f2c061caa150c5230582151421588a10d5e20843c4801f0c2a15c430d82a1058e1f6462a84070a3e068482983571c1a19f42e385f70b92174c2bc85b5093a23bc4ae8d672b961922163c6150c36483c659855d19f2147a150c5230582185402385710ffa1e2400f86550cca385c41a8341000a0b2c3f08f59108a32cc394851f05421b04163881f05524c1414742c78a3e00143c4801f0aaa47fc27642a18ae2225422483f725e600349d885f705410b0644a86db058217ac17f802e85831b6c44a82c7182e0c8c30d8c2d0b92068c17f88b905821f6441b85690a3e16c427e42ff985a172400281a30caa2f642bd836b06ee098c30242c18d9a0b0436842c7985a172400281a30fbe19a4846920f2c1a17ec2ae817d283e174a160c67d0bf6272c2e942b9814e36f2136ca7d11fa2d3a12dc4731da108fe45888b5051a18ac3178bd12c0908ee00f86090bd6147c3b285c882ab15a478b8be104d205541e7854f21961b320f6c0151e2e2f84030851283a3005403f911504d903f603295d10622173c15c40ed8ca623b495c82cb0f9a152c22640e3847e09043bc804881334a9403a408786e2244418b406b80d62e5202ec3cb0b1644ac25082fe80b705042cd8f1701a1004e04c8013010e1a9c3e04013810e004c07185d3058202640e8805b0f820cd40d18b7907e239f42f584030cde03b431b88ed0ca20a2418385cb1a4a117c02e872a81db038c3e082c1066a016c0e883f10346021c73e840301da4a64a43809916f217ac357886f0026174c41081010476086c07e8ef322de335c291872910e2126461b86d321c6389c18d8f0300a2166c24381ed0b8e172c36585c90d3e16aca9080ba83db096c34b85ba81fb038c3e082c1066a016c0e883f10346021c73e840301da4a64a43800f07ee02645bc886f0fe60abc461800d0cfa0604365907d0d9a18b43d0882d28d603f430e87030a3d03f607187c105820cd402d81d107e2068c73e84030aba19bc0078d63047503b6329934107361282043c05b0f820b04071809903a20cd40f68149067a021c0d187e307e1021e07180130f82016c0e88099058207b40a480e7010e03b444d823b0aba0b641638523126603f419b42c781c6004c3d587c100b6026416081ed0292039c043889b04763bcc1db87f302fa47bc43740ed8292039c16687850db61db466b85231a8a162472580ed099a2dfa0f6c0e3058e05f422788030582038c04c81d100b61f0419a83f11cfa07b41ce84a126061e12227c0e30476157416c801310ce224449942c781c6004c2e987c100b6026411d82c1112221bc34685810812232446186190fe600cc779916f19ae17ac291872910e212643698713063616f2009c73500b61f0416082cd0476038c04c81d1066a21bc16380e7001e052443a85230ef6068c1f88e7d0bf60ebc00988710ae621042b78569253205b434d86cb11da195c629416d8bd61cbc369855d02fa0fdc2d682d9020204d42ae817d1e06184c355816d0266092c23887a71012144c36f844f12420e1c0749204826b04d463745738bf639f41f882cd0d32203485086a3082e21242e2948d26820e7c0df882d0481004e2fd8e7d034621d4166876d19ae15cc72a8db90d32)) (q (ReplayFast.packedGroup 6 0x17bc2d182c91826120c1058c2f25f10b2623883fd0182004c43a82c889ef004c060888087632ac483983b088e311c4256ccb3012511c61ca80930cca30547a583fd08e2004c466929f169d11c606091d116922d6c565889d163d0ff6633809287af23f453e43b196ce2ac456584090b610e560498665182a3d2c4958cb320aa0a347df8c1712223ffa14bc77f123e1ba4074829686c7070417e4343800a0b262868880856326b4440422b8e7e22020e5c7410bd505de1c88176838b148c36d893282c74a8c1eb8dc318aa52d40ad86888127024c379415f8376327a0accaa30bbe2aa2099cd431a8904a658585df1675046e3af84ad0e4d03d69518c61095d03be43b8012812705640028799012603bc00585c9023603d428f81290eca21e465b855d02fa0b6c33085230da61c7a094ccb70aba183c0af817d07fa0b6c0e5411b81de002c3048799018e007c0ac85c90c1e00143b2817d0266148c0288129023619f434685d3128217ac4e990890a3d046e08d86088253182429186db00a2225400f8cb70aba04a427b836282530b6c29186db112a1c7a077c09302b204a4589924101de04a43cc80f5169e222c65b886302b21d72094c09302b204a44688879110504a63cc80ef01ea32dc09988d1056103d63e481c481df024c0ac80f5162649040ac80f516261e6407787d922a22b445748093000a11c443184e115360ec40b18b5923fa36f453e80a717ee1db47008cd528a61ce40dd836f15fe1c2c2b8846f08ea184402281290f75058e07a879901de45445688ae908e2058a077c0f502b22c4c5748799169e04cc5ac822b0b9a2c948a88ad1196e218c0778a9a845703d45a7813316b21e6465b88632ad103d6049879902b208ac3ec887711a22b5416488830bc6179c5698a450ae21dac23780f5108a3d64195886c859323443cc822b22a21f640ac809310ee2b7c65b8a830eb200145fb91fd0e7229945698b1d05920b0c2b8846f1c2e207c45c85572c8637c2115c0930f3220840ac81330eca23444bc8ad515c22b7456f8ab90e5a32dc54187592296338440d8fab17ee341c2ea85e7120624dc52280410cf229940e3822a85ab15ec3209634858f0c0c16a8b08856f4a0c44042b195ba2b7c3ac9568826721dc049c7990126002c38e81330f920ac40e2c8b1038a1952158c605196e157416c81590b92001428f81cb0a461b4c8a8817d0cc20ac42bd80cc8563181465b855d05b208fc38f42778d3e34ba0e5ccb70aba1f24307880b02be1e940be866104960ec41ca41338126002c3cc8609018e422404986090c0a0564005860f0f320014099852300a21d940be81cb04ee174a0e5c17d112a031c3028cef05060b1c2a2867d0ae248a2099c0930f0a002c30481590b9200143b289310bfe225468a40938f32024c0998cb700260adc11f81c503962ba45ac8a9b169e454456880ef93d603bc53e4289a84629720e2ccb70f92454460188b1038a38541448e1683971e6404982b7026632dc00987c902b2234456a8add153e2b7c54182d905622b4c2b8915112be2ef4532877920324b1470b84e3128107168cc8757137d04ce04985ad0f320564002876512be504415b823f0b862ba45898ab716c22b445ac834305c2276c53e8925140e07dc07786e5196e2a6c1d88cd5026641ec6de8395206a09340e5891e81df05645898799000a2d3c13f956915fe171c2f385710ef2297401c8045094a03bc27a848b194e07122e1c5c301260adc11f87652822056400288d115aa2b8455c8adf0af635c22e1c8d1153d08fe32a869b047d0ade43a809284ff178c4b841c59c2a071207dd22f151d024e3cc80fb0f9232dc0499151180622c470a8e170caa09fc144c28926061ea471e851281271e6407d8cb7002605640498b13169e2c9454d888b0b85024e3cc80fb196e004c0ac88d115ba220c3b187990f920564002880b11021ca43a2883b0ae2024a0afc80b0f9244ac15e8e1711724a542b78bdf0ec20ada07dc79902b200140af87d922a2257c3bd878901f62ba45898b25156e2b445ac85cd05c2276c5df8a7d14ba1db44408739012615c423780450c221eea07dc77b0f32057c8a8941112be1f64468863115ae2b7c07d87fd11861a3432a4789996e004a3bdc79902be1f64409415f8f320564002815f1bce1d94a0887631f922adc5c58ad08ec705644688add11062b7c65b872d00262fdc5414735964a228c5ac415f8f321cd40ac80050eca50440af8b4f1f922adc5b0926d15a1057e3af857102b2234456e8883153e32dc8348a8314ca057c00288d10c62225c56a8add153e15ec36a8d6282bf195445a88b118aa057c1cd86cd0d3e1d8a3b2d1510f311cd60ac847100260c0c0498735169e009c54d47358026234456e802715051b066a68a5c880717242e985790cea100a0d6c879002505361eb8e170caa3d8c0d6814d017206a2356cd3b001919a634f800c8cc322645eb463d8af611b431e426984d2050a1b1c69b06c5100e6b38544835359bcb6590c482b305643cc81a90de505660ac87990de61ab433441598f321bcc332908902b1058e54d8f7d202505663798665080603040ac81630c12002c163852282c719840ac84030de61e643ac8093111a03040b1466181260564446840301821bcc3cc915111a22a6c4318b4f15a213841d89583164a) (ReplayFast.packedGroup 6 0x5d420480230012554c13a8160823f1cac69440fb8126070c166852501f61f643b68bcf2282047c266854910ea13da266c7d91c963dda08fc0930eda2f3c3ec8cd7099a047a292c5b3012512be616809285ab45cc44040fb8126070c61682d50126070c07d82e50a92149443a84ae8517233c145452590ea14f407d809303860b94292854990f20cf229ec1c310ea0b5429e809301ce12be4e388790a910a2e59b857b151a19ac59c40fb85aa21d439980fb00162a6c5a78a5d05f22d6207dc1c310ea0b54145853d09ee1f8404982cd0ef2316460b80fb095e22d227bc093059a1de462c8c1707fe3b9c45c8f59055e416207dc1c3051614f416a87330c7a3b0443a82d510f215ec44b8de7018213dc07d8661166e3e4452846618e5a358c556463d85aa198229ec093059a1de462c8822851721d4145853c8a9345cc27b45258182147c2f5872b007a1824291872f1df90a2e14582d510ea070c049852510f218f2292cde70a3e17ac2e4803d23ee148a145c09303861f2449588750386024c07387c905aa0b3431e836909f20f44760828b0af6225c8b985250a92233c335ce05158518f68b9873309ed0b5604981c30c7a30b416a463d8126068c17283810bf62f6484692f885ab070c049861510ea0b5429ec68500150be61aa956885ab21e43354217a2e6379c3b480c1110231b417c8217168a2944547942315e5085e410821b042e2a145488bef19e206ec0f580e2842f1da431e881b05aa0d542ea8a47042e14f217cc2f9152519ae43a81c3012618542b0866b01c1047e04982cd080e3b9c8a082af0ade305c08f92f881c3024c07086088d0b2a6c57f8a5d28462d6233cc19b0836112a335d1730ed213da330c55d0b9224bc30c4641919e2cda2efc5df0125189e2bd92da8bbf24ac3f08c55095e325a2b5c27f15fd11ae250844885a32bdc23582d08acb1d8449281eb0dee06ec246423f8126202c3e48ef2838708940498565196608fc1a1850d011a39943c2851f0a46002c2e188970106182400f85f90b5a00140a6817d046e12fc43c82830dde1e4c6c286910d26114412781c2847f024c1128cb3012608942f98879011a15ac2e482250016182444a87850182157430282d917ce08fa2b5c2250acb17bc8284549960e353452845259612353452944d58bbe2fda046c08d044906761bb819d018604b2244c47b027d11c643a85e48833189c28784d485f30d5452a40b78d4a02da12fc6370c5d02de486862f028e0032048c62b0c5e367ca73408d812632cc04985f3016e02442e3825f1626179c52e85e315fe07f453e85cd164a024c1f48a9b169e2d9c0468b6083fb024c24485f303f9097e04980b70cca3d2c04885c70b46117c34240b7812632cc04985f3016e097c43c8091119a1dba11cc09306d215942b5823884bf02dc04885c7012619941ca841905f2068c1b5887920fa1b442a48da90c4201ec12f42f990f20be2086c10d109d106605b88790122171c16482f8847336a411c42f9919a496a164c6650126068c0fe852525f102de2b082f9016e233416442f98832024446685c701262c3444385e303fa122457c40b7816e00141fe80c0816f15842388091016e0be446680130f7a2d245588b5b14ee2c3454a86d5038e0b64318d1a718190be6049877106ee068c17c40b788e202442e386650b46117c1fe88cd0f7a2d245ad8a77016e2a52238c5610122106443a85c701260c0c32086748833024433285c71edd0d0e3c380928123024c659809085932ac45ad8b5312fa29da105cb9714f905461c081508123158410588790121082e1648b4f16ce2d8439f8ab7041600141a18b130b8605346358ad0859323341648de70a1a2d245a98419002655a220ccab104162c3404983e10b8615ec8348a772ad20dd41a481e714ae00c457c42c990ea02420a6c093029a3052048c0930be60244286809305922c945a78b5908322d848718aff08e22a6cab4896b06aa198452e447184162d9c3d790e315fe00140498471260a1cda238c03122090b26048820b059218c446694fb1bce14340498b4926e62c7c54a8b5308e20bac1aa8a5718562be4330c6110c8307f424446318592024c217c42f0e6d0b26048850d04160014164834380262202164c0910416024c2e18343119a2ac416483490062295a2e1c0930caa3192238c005152a11c45ad409190ee0242238c09308e21e0c1b487228b63222c44045618be6024a115c57b1d4502462b080910026082c00288cd04562d3a2b0c0910416024c5b38b4915624dcc54a82d908e217cc5ad4471912a3e9a1d8d06d0c55024643b84710126082c0028031012205341d88561169e42d41154561919a0ec2048c471012600c41058005241e02442b04471812617cc1f0820b0eee11c439b8361037616c44668b1316c22d3c57f87af1a9116c63bb8b0d16922d6c4f38af888e3024c2f983e1041600142388637029a16c44669689162516c63bb8b0d16922d6c9b983b115f21b541bb81e6829b19ac04985f3029a370a238c093241e024448588cd16922ac48348a768417024c659820b10f2024c7a5866508560ff406084710a1a379c2d885c30c0623347a88b4f0f5e424a2e1cde70a1a23345928b59083257522d8c09308e20e5446d82c888e321dc10542c996ce2c7c57c8eb716a5082e332809308e2))) (q (q (ReplayFast.packedGroup 6 0x42e28f90670bf1032e049808d185a032a07dc67f1535032e04680cb0fb207ec037802701f617440ac85e9025221d424b81c314de25f459c40fb800a023406580930fb201bc00993091b42305c2998db30e05032e0468093185a032a07ac641169d032e065806f0026009c07a88cf0197032c001806f0026009c07d40cb819601bc0098027021603d642a80f48217233c06540f59536135458940cb81963e4a070c1c70e8e1b543188bf681972c14546806f15520b6459b802714de071c3a3898b0026024c21588a10da6378c0858393181a11b413c406f8126032c070836100de024c07a8c6517f2085429b863280df024c1f0806f1e4e05ba070c0cb012630b406580e10bbe044c43c87d902f6351422f87fa82f7044c06580e10bbe001443c855d0fb205ec0be82db03f61824a0881c48227032c0708879042e044c0658093185a032c07088790fb2204c10b80270385085e00187d9004e29bc546835310c247f44098b3883f7024c0138c03233215dc60b41c385d621844678a7d16b2125c8fe417b9d0e024a070c87901c1042e175810b169e29f424b88fc82170bac06088cf166e29bcb348b05038e042c43a8b39234e3ff2085c2eb0215038607080270386000c467817a8387000c59b8a6f151a0d4c47e417b969e2a6c4b583d68217233c07dcb3711fa29ba070c55d0a3e032c04980e7007a009c30d887719f2148a065c08d0e49020e8338608804f024c0138cb30126020c01387d90eda450416684cd18b21fb2013c083019632dc07080830126032c01380fb169e15848a88a9b185a3f2408540e18106032c01382650ac2379c34385df196e03ec0708b248197009c04180fb0a4a2c9406580c10106009c0bd81c30b022d3c55b8b6115360b6427441c3812603ec616843101021f245898a9b16862d6431c850b1756272c19e8afe82172d8436a8ab705b2002ca08910c8197009c07d8b25004e03ec0418093059a0da40058b4f04ca2d64396817b0d0e19b42c080cb1bce03841f08ced095e11545cf8b131b5231541458e4b0ef22bfa070c08304a250442c084e110b1032e04982cd01ce30b4218826316262a6c5a786991116106c8fd86c0804f020c08591510196020c08580930c2a07ec65b801301f61dd407081c316322a240138aec838705ec34685810386504404180930216185407d80cb03f61dd406091d110b2266436a896683f708e4049410b81c2233c0498083185a03ec0bd822b112e070c085417b8bbe020a085cb3716761b540658aa90106042c54682d9221a0382085c093059a0f841ba8c2708aa2e7c754817b18aa042c21941c381960384049808301f630b4218823f000a004c0e18b09163617340fd861505a907ee041823f04e1070e2b080830196024c21880e101f6000c00995690c81042e04982cd0ef2316419e8c1709f1032e070809301060b3407d836903860944127941104ca379c0fd86af0c2a45cc18185df04560b1c0858b4516362bd4346828b04ea032c10b428b8582024a085c1c301c2093c041826501f6024c0fd86150bbe0b1c115830322e6379c0028369051659c406587fd02160b04168428b83860384127808304ca03ec04981fb0c2a177c163822b060645cc6f3825128220da41458b19157e2bb47028a8905830f840f3428b83860384127808304ca03ec04981fb0c2a177c128941106d21a3465b8275858e1abc16682170a4e230a0fdc08304ca03840fd8271919e2ce2132c09306d20b343b0826483f7038407d80030106177c13881fb119e3adc58b42718106024c1b482cd04cb024c1328c170fbe3c44458426584ca024a127c08304a2024c3e4824f1255098e2b087c901260b3442083ff2002439a128c09306d20f442098c7e849f225c07080830ac221dc04984310386233c1458b0483f71de44678af081c3024c04180fb0ba6039c28f86090f0a22540e180050b9215e40fd860501c2148c1a182628473068c3f1832283fb43b42a240e181f6174c041809301ce182444a803d0e1a1ff487180e10bd61eac3bc828304e2058c17282c883f7147c483809306d203ec2e9808301ce182444a82cd0e1a1ff487180e10bd61eac3bc8c59182e36bc63f41c3895e020e046800b0106023425681c282eb15143ba8bba81070234005808d04ea07f4049817506d20c6428f80830a461b4c28680fb0ba6086c11c868d138605f43048895003e17e429187f91b0a1e4c461849d04a2093c20681fa847302342fc839509ed07f6112808d01f6174c28f85f90106148c3fc8275003e438c2f58609112a024c0ba836906321b4c286821b0472270c0be81fd0caa217c6c28793093a0944127840303f707ec19741fd81260b0416d842f0ab905d6046800b011a17e4041852304ea182407d85d303fa05d427bc8d30c3105d644a808d0bf21fd40ba809283fb089404680fb0ba609d428f85f90106148c30487f521c617ac36981fd0c12007c30280fb0ba6151433a80df0592443c2e142c98c0a1574009802284eb158411241c391e21862041c22510ee020c0e181fd8c2207f20e1c083011a0d0c06087770ac2007c3c280e50c0e0b22072c0e50a3d020e04686050686004c049800b0aba147c07d85d30ac2007c3048785010622540118175872a19943468c150505008e44a85d30a8a037c16c85c90cea02cc2bc8bbf0f26) (ReplayFast.packedGroup 6 0x147c0a4802301a601042f5872b10ee004c30282d9023e186c00b860f1ce2382c5d390b30dae07240a640178ec2157416c880b03460b341c0832317be110c42180690ab600ec18e84c703d6123c00b411f804e1cac2f585c90af2147c0a48749060a047c36c86d702660536027801c82671f146a3411f804e17ac28f87490b9215e40a4815d1b82355c45580e4820318dc2294041804e034c01b855d0a3e008c0ae88770202004c020861a820315c4308875f1016032a020c0270c0a174c00585c90292184c020808b0c1d01060e382d90ebe12fc4058101005e038471c86371f9e0acc08688fb120201041118ecd1d1d04360078d1481a7009c01b87850b92174c2bc800b0aba052443b8e0b0c09032e022803909ea129c1f78e37091501660138e88806f009c4708875004e032c0138059006e057406980ef118a16c201bc03710ea009c065c5cd10e62314592403781de0164069802700b20db4011815d006e032c3b088770c76231416683811cfa2d848c18ab71b720fdc25086d50aca2b42065c02702ba0ac201bc027004600dc462826c80b3008c0778027169a057402c80cb004e00de01c84ab006e18ea07dc027244d008e43a8022819709fc57e402390ee004c065851f0aba17242a2800b0ba618146e3860f0046202c07d861b0066047a085c3cf08d503ee16c8c9c80470b642e485d30af2151428f8675003e18243c28023177e23045dd40cb804e238401380cb01eb2d34069c8c5169d032e43b80cb002619d4069808107ad034e43b80cb1016231406940e190161d7c2b88e3917be3b7c162806511da0684829839b0cd1034e013867501c218ec01980d281c3009c33a87bf2a79034e013815d10ba0e72065c0c1001e032c4628b4f16c23f2497a8ab68197009c0078ab51dc251d496d40c1804e034a049c64d004102360a383c1219223b202cc027169a23f453d400f801e009e04980591966009a037c025221d009e02c806f07fa023402c806f1cca170c304889b0f0a00140a685c90af623dc02c806f011a030400280931cca009c3de8785003e147c6cb87368183016465b806e811b01640378cb70119020e3b880831616179c52a40838106179c52e8a4112fa294a041cb13154625f4584406f8126009c041806f0c36042c2ae406f812601bc041c09300b217cc060808d0a3e157401380830c35030604980590be60302063c54b08910306060851f0f0a182400f85c90aba009c30d80590126002c06380cb06a2151401781ca81971824013861b012601640638167038e0b6c7c68bfb0bd600bc2a240c18bbe009c06580e1018229f2070c0cb169d03060658a9b018203d45b082d9004e0bac0708b1281eb009c54d82eb16262d843a38a9b00b22fdc2f38a5d22a20432065c027112e03d40658a7114ea297c53486d50c4d032e07a8319002601640658a8f168e2c1c07d91511589046e250800d0336111a07dc059004e10244be8b4501f6046c4d6914b15e5046e308811a81f70164013804714a2353439489ad0ae23fcc1df8b18819701648a880590126030407a80cb03460c64009889701f62b2420488fd0b8e2194b0783570cfa34c207dc31923a2016404980cb0346004c01380fb038e038455e897d161223f42e3811b00963d6c69e83008237024c0d1802f0ae21d7c1ab8e17080e3fba07dc31900262a1c54080fb081241a449285e30b9a07ac5428a8907aa046a065c059026645440654133961626dc54940cb8632474401380470026016409980e10be229244be8bbf01962c2458085710ebe0efa099ca87147e179c83440f581820164013809301ea068c0998a7114c2213c534836b17b200bc13f8a668267016404980f50346009c0998a8f15562c1c175836b17b200bc5ff8af2826701648a88059012603d40d180c1004e04cc5858a93155e0bac1b58bd9005e09fc57b413380b2024c07a81a30182009c086833500260bac5ec802f0096416c43b86a6821b016404981a311fa171c086813315460dac4c18bd9005e1b2c2718302826703842f185cd23a20b6c55d966b02270dac0dc410d8126068c53f8a8706d6178c5ec802f150903d644b8059004e03d45388a7514be29a436a857b221a45444b040f5804e043406080f5168e2c2c6a88a5481eb01648a88027021a030407a8a49147e294452182db01c103d602c8027021a011c06080f5151e2c1c2bd85e701660adc6a689ad10ea2c64747848f1a3600a207ac027021a011c02c8747019623f42e386750bce21d4543929316121b5468393db091e117c8e040cb804e04343b488fc80b3032c30c800b11e212bc02c40e791363122065c059012601be616808c80b3089403780931b460162037c0f50126039c07a87850c12002c112889501ea1724037800500b2177c065857b11ed03d6049808d00b2368c049806f00b2044c013886901ea2d3c8348ab681eb1c841a388fd01e9044e3998031138d032e049843102c5016601380930196186c2ae811300b2042e616810b0c3d044e065809301ce089408980cb0aba01bc30282d90bbe06c40944083810617e2089c0cb0126039c06581130b9200142ae806f0c0a0b6430c82250fb2177c31c857b026604a612986088227032c049811301cf039c11241138196002c2e480050aba01bc30280270c121e1408985df112a05aa089c6090c36)) (q (ReplayFast.packedGroup 6 0x42e48009003a004c00b85eb0b96197a00bc027001e007400980010a3e005c29186d30b92057445b80270ae2007400485c70002147c00b85230da615740ae82ed0036183c312834d0c3615143bc804509ea117c37b800b00a6147c29186d327b6157200dc0010aba007400980090b92005c01b808b003500de01382db02fa104c17782ed10ae15c419a814902ba186c1a8854510be583c0d186f911c6111c01b929908be14a402091670f2d010610993070f3a1174491401d804e0024000851f002e057400e872b015a17242f585cb0ba6148c3b485c70aba01646b9861b1cfa0c8c1fb83af0b764b0c83f80d5063e181200ec027002e0024000851f0a461b4c2e4855d02ba007402d87310c3602b45bc80930f5a1bac02040ad804e18ea049c0270002005c291851f0e62186c2b880090b8e17242ae814902ba2de4166808b0cea15140598301037621e430280930af61a6c36386cf1f0e23b40cd82812aa60ee40be83a5295a128420a80e3065603dc10c4093804e17242ae80b30292515c454859880b7009c00e85710002002c00b80090b8e147c29185c90aba05240ae805b08be163c46583010c1e071c30d8033061215b202dc0270ae2005c00485c70002147c29186d30aba057402d8d730c361de4022803909ea123c1f7845704aa122c29a870f0fe61e8a045c05516f1016e013801d0002005c28f85230b9215740a4815d0a8a02cc69f861b00b639c4307405b804e1b4c0ae8d6f16f100760138001002e148c28f815d00120074398861b0e52157416c86050ae2171c0a4801b10f201143dd80330c8d014e01385230e62186c0a487ad16f2232c307401d8aba007400780270a46014c2e4858d02922fb417888ac80a7009c16e82df0b92163c0a487c50dda00841e382fa803b157429186d305b2181400e93db0a461b4c0dd81c70c361de4022803906de09142479184806f320c017401d85b2181400dc8790ce9002601380010a3e005c29186d30b9215740ae80090bd61cac397801b003a004c02982f6803b009c291872f0da6052430986af1042002c01b857f0afa00745f781c10e0e016c0e4811f0c96178202dc3c72aa5007601388210d5e184c0a4800b006e15e42e9857d0afe21e430289d3016602d43e287c30baa007448f81f713ee0c740b880e8806f1cbc3698dc10b3a1bbc2cb864b0f8a02b47818bef038200da00dc72f0da6006c17686f48037172442b85970e5e0bd417991468013009c00b80010a4617242ae851f02ba0024009801b0196014e2bc865e8087003c42c401b804e15c425f85230da617240a4861310ae0b6c16e82df05da0bbc00d87290e62186c02987c50dee119437d890112763ec422f804300b6183c1a685450c2221e4473845880b7009c13988ed0c3605f418c83350856104c5bc8033059a0f041af9181089614ac0c6810701aa15648aa85570c55014e01385230da6052402986e70b2d014e37b80930b29006e01382ed05be0b7436985c902921bd400d805b0041006e013885705de4bc40a44009804e000428f855d029205740298133004e014c00080170a46147c2e480090e62186c00584bf0aba0524357815d0c76232c5bc80550a8a006c045857b0d36250431b80b317f61bac2c9408b8166165c3758bfa8037009c2e485450166052430985d30af2167402785d50036249c201819080ab0b341c0824880a7009c00080170a46147c2e480090e62186c394855d05b60b640be86050c762de4166841306d209248c0844b0a8a018c0c680b3174a4672004c0270a46157428f814902ba014c045863b00aa0024099c3c503920bf202ac0270b3a0522004c027029201542bd869b2c1e25042a286370166002408fc57f0042164a065c00f1ab9022e013851f02ba1574029855d00b30b643224053804e148c0a485d30af218ec02980590b3a24243e2805580b2242402a88a706c501660568fcf1152554a02ac909004222942c84053804e052430982dd05be015423283fb00b2014c02dc7c51211016623684650bc200749ff40558af234a42a2802f0c6e37fa01bc055083a252c37d855f08c6124c2624001800201645894001804e000407a402382823a7c02d40018182005c0118001006e034c4628aff0bc606b4ab44037804e45cc57e85e3035a2fda000d173060600dc06986d3118a2c947e48aff230612644e594230996562c2a18c3717ee3a0c0b9821f000100de0138b6d28ea2bf45ab91d91645008e013800f02ba005c0608023006e022c4628b590da618ecb0781130d3605ac55b408b804e003c5ab86d30c76583c089869b02d62ad201bc0c10046032c00b808b006d034e4628b5881970d3c175960f00720d6c0d28e7c8117231439a4037804e008c0608037066a1f5c17583f1005e3e1c5bc4037804e005c5ab88732ad1008e0608017006e2314013802314b501a62fb857112821b4483b84e28047009c2f38022806f2d6452e872d1a99008e17c8b56802f21d401b800b0b92157428f80230ba615e400b85c70b9617ac3af857110ee004c30280691016032c01386050b92174c2e585eb0292186c069808b1105034e013861b101615c43af8149005e038471c8bdf10760b143398f8702b639cc0be92c1042249fc250915a80d3009c0a487851c1501068d386f6802f009c00780370b92174c2bc800b0aba) (q (ReplayFast.packedGroup 6 0x147c369855d0ba658c416d80170c26000416680dd0bd6126487187130fe622f445d81eb1082156c19e86051eb644fc48b80d50a8a118c3038c890076132219ec2cd06d236a481c80e30666111433c80f924e90cde20983a4865f19441e0885313de00342508bda80b7202c16687611de6210c02d8e9e863333e430d43098ca203d2063d25305960f340634305805a174c2c08017000205cc5bc80710a890c0630191450ae23834a91802f1e12068434c8047115e524a17fc87502f50bf6739861a85f744d430d428388d21bc437785e10382118c2c383fb0085003e0078282826b003c499409d801e04d2013c027013905b6007816c85f3009c2b942f7804e19ca17ac0270fa9026e007809a85e7003c6e942f1801e0cda08ec0270239036601380d8843b009c10e40cd801e0332177c0270f010bb6013947485cb009c8c042df804e3b8216ec02719f50b56013887c85a3009c68542c9804e21ca163c00f0e3d0b06013938c856f009ca1d415d804e0572159c0270a2d0a9e013948a851b009ca83428b804e5182143c0270cdd09fe013865a84f3009c42e4275804e3f2a138c00f1f5d09b601389a284cb009c5af4263801e230a12ac02715690526013814884a7009c54c4251804e296a127c027162109260138b64848b009c5ab423f804e2d0211cc02716d908960138afc8447009c5914219804e0fca10bc02707e9085601387ee8427009c5a641fb801e1e4a0fbc00f0f21072e00788ac838f009c53d4191804e2b3a0b8c7c50881041e5bc92a701b903d601180f50ac6078207ac09500464b42016c02701ea009c0168490812b19643e586aa8083008c1d3818f09421a942878634805b009c28b80270c76025454d802d020e010400095690b8e0644592814d15fe508c52e8879064639f40b98ab723a20ebc1fb8170812b231404a40d3908208a42b78267289100b604a802d01a507162f78e9f0cce06841e780e90d95041e0138001020e17bc0168095118a2d643968a9b1bce01040ae81c515fe508c52e8879064639f40b98ab7075e0fdc568906b01aa0ae496141c5800217bc0d881c388be4e420d8c5710066348c2b64107805a02544628b590e5a2d840838a9a8323176c2eb8a5d01162bfa0b9c32306824a620b1c0270002180c2b8803316f2022c2b685ab0aaa3f2c68184bc812b009c02085170c760254013800102c6053457e802d16ae2a6401385ef2846296c43c83231cfa2ad41d783f705b205c683580d50b764b0a0b1c027005a2d5c5919569004e176c2eb8a5b01162bf204ac02716be00b45b6943b0c76145c5ab872d15320104000815d0c02058c0bd8095004e516c7c2409582e6123c2f78095004e1cb40ed8afd0ae22de42b687ad08be49f204ac0270b5a1cb48d586d3134617f44a2817115fa508c2498a5b10f20c8c1a08e7d156a0ebc94c83f7070e2b3c04a8dbc82f717bc328869b20fa451443c809082e7003c0138693118610447c24171897e2de42288d6e82c7009c247802d16ae1b4c396800102ba5784301857116f220742b6414d80d24a9c5bc40dd8c0600cca9186988083009c0168001250601040a681630a2e18ec4628b5914fa1b4cab48171164a03740b3804b15fe508c52e905b156e0d942618d8e81bb1fcc06e41718bae176c57f8a5d0ae2583c01792530f9a42143f9869917aa06241838ab682df146c0b5c699107620f42b4803682c714c4020414d808214c44628b61079229f2020c027005a4a0c0008a9916ae29ec5b686d30a2e18ec020816b159e0534ab4815915fa058c55a938f0982399a0acc06924a6198c3e682cb02b2152c84c8698829b009c5ab86d314f62c8cab4814d156a0b642ee416b804e29ec6fe9569156a0534807416780d24a9c0ac4163804e012c57e905b1cd505662b8899300d1053601385d70bb62bf452d80cbac1e00bc18392531b521f3416594ca8083009c31d8517005a00040138b5f16da2d5c53d928312fa2ad443c8027001e2d7c5b68b5712fa2ad4a1d8b230c0255a4af085db0b5e296c46183f7060d00b601380f5004e1244013802d02ba145c31d880b008200cc04088c510ea2bf42118b228083009c28b863b000200ac02088c514fa2bfc47a82a6808300040138a7b0a2e18ec0158875004e2bf447a8b228057180c015402d804e000424885170c7601044628a9b01960b340a6874515fe180c016414d96c221d4083c2ff1649032e5b08a7d10aa44d2020c0270c76145c248800116da3b840208877156a032c3a2887f15fa21d4049801b1646194484d8a5a8197009c28b863b1532124400080cb17ee041c57e85ed14b623fc19d4107804e041a065c02716f20532020c027153218ec28b849100020574722885d02b21bc2015c75f0ae201040659253051a0a1c4218ffb033600aa0acc0270f5a032c0a6cafd17ee175c7ce41438d1a2df2088c1110d9504ce0138ab509d6149c18e40098f5a00241b6411f8ec21eb41b6880b22dd041e00d8a5b0bb63e7207bc143001903a6b1284e281971d7c02085711fde494a05ac69f0ae9024e70687b50065016e2b480558342042a029c36b0346181c4c1839b056a0032020c75f0c0600bca9180471ff60a7c71c8037858a003200ec5710ebe20ea000c0270002145a00dc87700aa151a00bc0270921000601380010921002640586b08003) (ReplayFast.packedGroup 6 0x1712048c65110f217bc34d8090816b3ac44968e7680a7005c328801b01fe05ec029814d02fa002c29185eb0ba6126405a861b0e7a341c30487c710a604d483e8e770d3e593a09ac7c70c3603fc2f586510a8a1dd46fc845f0b521c2480589df04ee18ba05ac651026a02d4302860909ba448c33e907d0a89053600d801702f603fc143814d048a08943f28222829b006c00b817b01fe0a1c462808f96b22bfc3f28b2480a7194407a810b01fe012c0bd8541029a19441e0800d058a015402984130fd205842b78483011e52fc2d44161a532019412c83a0829b19442b4869d20a618ac3f485010651042e16684b1253224a43f481a10736042a05ac76d0962194407b80b502ad04d6166876d0962194407f8369023e068c0d086bc823f0e6c6d4844a81ef1f1c0b540939882277c7d1408b804609bc3d287a307ca166c133850f079e03da02dc0230c6a143c1f3403b8cba0192016c5f51dc632e200dc03b005a002c00b855d0a3e0524000882101161c3405680d3043621dc00d860502fa0b6402d887502e6182404985d30a8a037c5df910f117a104420785d917ba1d4c27d864912a5006e01688770c0a006c49840d38c3600ac3a485ea811700ec394802d0016005c2ae851f0002057429186d30e5e1cc42f5861b015a00cc5bc808b0a8a034c30282d9023e05f408381631eb2053409a925305023e1caf584a1065635f41d5414d859a15c430181710d8e1aa4310411f8aba0b645bc87ad00661fcc0a483b90812098c5df867d0ba645140a686371b221822069c01716f21eb401982cd005a15740a4800102ba0da406b867902fa1a641dc860901a618dc6c840d3805a000400b80d702fa00cc1b482cd0cf21a64304860301a61aa408bd1550679035e5bc82cd06d2104c0bc82e4807700ec05640c7857a12ca04ec6510782008c42986ac807700b400580170aba147c00082b30076027443a85d3018e05f406b8605022e00ac025811f03460d04075929900be0b2c11e8449213212847fd85690452210c3d68e9f0f0a0a8208fc5d30b021a340ba40eba4a6068c1a0929900ca224c9a280ea822f0b640be851f0292057408f805b02e618243c28545177e1bc445e8411039207040fd816109f62f7206bc8770139033620981a306820dac08b40c7805a21d42e9855d0a3e052443b860505fa006e016855d2246151400b800100360c6204ec02d0aba147c0a480c70c120bec016800b018e0144304801f0a3e148c159803b002e1574000815d059a02742e9868d0b0203340be80d702e618142a2841306d2455c22285eb02f24a62066c02d0ba6160428f85230da603342ae409d805a002c06380510c12007c28f85230da60acc01d80170aba0524309800102ba17bc04e817d02e6151443c860505b2076c929866704e607e42f58e97050507e6166857116f21de444295eb07ee128418e86a103d652b412041db8002005c2f78c810942005c00085ef005a0b34304851f0292076c271823303f257ac4bf8214846715bc25c41f98bde05cc0ed84e30da2023c15180db059a10f407181bb1a4d076e64086cb0d8e06840cd856f27da00320b8c1730bde0b340198b790ef2250435484e309420aa406d84e72531036e1d4900b21a9035e36986f104c607ec0e481c1082222240b0409d8002005c2f7802d0a3e1b4c0ae809d23fe06c204ec02d0292157468382db0b5a147c309815d0bd6076c24988790c0a102406b8e5f09ba0274349829681a7250433e84dd0c89031e016851f0a46002c159803b0292005c2ae800101a6186c06d8e7302fa05c4302841303f205b462e80c683f3052430d8e7302fa012c18d871a82e31b4c11988a71bc505b630185711c1a548c01791450342011c31085531d3e3b7418040db8bde036c0be81c502b2146c0b5819b0d46105c06386ca81b7186c28f814907720ce432240d3805a148c00582b30076005c0a482cd01a6174c34680db060a3a7c0d083cf089a0da417887b681b700ec01685d30b02147c369855d019a05f2069c2b3059a005c00085ef01b6071406e84a101a61a6489080c71fb9037603f880d0451036e0168001002e0acc0a685eb059a148c005803b0aba147c0a4861302ba05f41dc88790c0a035c2a283410702592c73e80dd05f2521c7c3816c81af28ec0fc86d31e060b6c06d80d70dd2118c3778e9702e10376016817d029215743028f5b01aa0ee40008017029a17bc16685230a3e068c1a0838120fa39f440782f90d423a7c0b6403b805a157428f81490076182417f82fb012700b400b80dd0ba60004328855d059a1d8443b80930c0a0c640be83c11ff643d47488843042a15a414084a1222e003218cc2d90ec20b34204831d063e2efc0f580d50a8a123430383412c960e7c96142ff805a00ec00f855d0a3e148c18c803b005a014400b80dd0002194417f416381ba00043288e0d228a2de40b181a10d3a11f403284a12bd50bfe01685230ba61e1400f80170a3e05743778c2b08be058c2f540dd85fe000201dc001002e1944016855d0a3e052417f830910a6174c0be803b0a460bf4405802d002e00043b088771dbe1814891833a807700b42ae817d0ba6005c28f80010da60d0c67c861b01ba00ec2f587cd0932438c38988bb03d60cf4302913f06770cec2a24343805a147c0a4855d02fa1eb417e803b805a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4045c5f70ae214fc36381a109c61fa4029c2c5108d011600b801b00a6022c2ae800b016221d408580450ba6183c2a28dc70c1502c6045855d0036014c14380b10c6e0bbc0a4817d0772022401e81ca8163014c045817d00160634045801b002e014c2ae81450162002c056801b0eaa21d40cc81b30d3e05f443b86bf0c0a15bc51d81eb021e20a4317862b02760604a358c0500c9043e3aa83b10e4d02c60be88750786174c2e480b10c6e34b408740b18786172443a869f029202c42a296950c1e066c3be4145811605f400d80530eaa005c0a281470cae1fa487a82ee828f014c045800b028e06362a288750ba6448c3054147811617ac029800b00361d5400b88750366174c2e485790b9621dc3028a3b03d62684247906d0b0a16d20a2c17d001621d42e988770c0a448c087c5450163043c056408b8036014c00b808b021602b2022c10b0eaa06cc022869f028e02c41e086350cae0f6a058c199028e1a7c03e87550ae2184446f819f0d921fa432988ed2192107c05883b30a2a18d2022c1b30eaa3fec0228145001a063432b88ed0fd2428a0c6cffb0eaa003443b818d021621d40ea81410aa241b4393910b036e0eb20eac7550fd220f411882bf053a085c1d241458eaa15a434e81d5028a23b2058c28501610756317862b02820f6a0c6cffb10ea1d540c6800d040e0d9c4d087e920da195c2a8418d8eaa15a434e818d123223b20c6c75506b218bc0a087e8808b3fec0d9810b0eaa15c430888df008a37840a2809311da01940cf85510d3a1452022c6110ae21d5443b8039008a12ac27a800d040e0d9c16187010719042e085808d882e0232085c7551ff606340d0810a831b1d547fd807302171fa441d883d0ade41e2039c657079e0e6c039409d89624a64191408b815a02740c68b2504722a6c56883b909c2006c0298755002e0a1c044808b14ba176c0ea8aff1d5e29f443b8ab701be43cc6748b1303d6042c33e869f1e4a123c4d041d584720ee41e193008117027400d801700a608e454d8ad10eaa022c0878b1315fe2ffc53e88771cfa2adc1fb892503d6285c246409d81f6014c00b809d015906ce84886510c0e3ac42d28f9f1cee03140ea418d90ea014a04ec875118a088c0c688c5003621d41118191013a093c0d982250266057e5ff81c68267064416d801b0eaa0a1c43b8323075e04cc0f5815f091906ce087818d84a221dc12a828d1fe5043e2b8960f005e1a7c32b88ed1ff60dfa04ec22300360274128887722460952085c6512122055c0d0839b059a1d54117862f0c56112409d845b2215027632883c30eaa068c83e8eb11f3239dc1cd869f1f3e12d40d989a0811719443aa907d1d621a7c87a40898eaa31043e38e55131a3e7a029c0ad00a60274291800b0aba022400b801b01161824028810b0db6186c0fc85d30f72172430d81f90ba615e404586090db615c43b581790a8a19d402380b312da18140c684ef091e16d433e810f1a0d063623f8475253257bc19b81410b7e0342087c41302f219d43b587170442043c0c68de10efa4a6462e83f883f3022c304811103ef127c2f5409d8112014c00b801b050e02740568b1316b2022c0858a7d0e7641bc589811103b7053457f409d81f6027405641758ae2109a04ec09d118a091204ec01b002e0224045817503b6231404e41db80a6022400d80170116042c0ba828702f219d446281c9a3fa071a0bcd60f034600bc34e869f11da08f4006408b8f8e1ae4250808b0d320f04329841911d905d604480170036044408088c504a2058ea118224821712c43b6810b2532195c3f483f882031a6c0d1948d0bf61b2c2b7856911da4a6425090868113014c00b801b050e02245ac8a9b15a202b4589800b0472053457f876b0772044459285cd110236f439d80b314fa2fd452e82cd0376461a044c053002e006c14381630292184c2ae85230b9205f416d80ad02ea17ac0bc85d30af2172c24c84950b3a0224304803d00a21b6c62281fb0526093447484670ba902262e485d30af21574143801b02ea17ac2e58523093216e406a89cb0cfa125416d88bf117604042a285cf1a5a18dc365818d0336022435b80f6820317242f585cb0af2184c0808605177a245c30d84610eda39f42c880f70302097a080c1a30932172c0a4836b0382186c6f2873d014e1c54b0881eb020236a419941c18eda0b3433c80f682f305242ae817d07720b6c2e4852300360a1c0bc86090382072434d81a30bf621e4365860511da2ef451d83990596186c0f583811e5505e62e48287003615740be817502920ee416d81c102f20726663854482f3006c3e3852310f205e430241c1881219120bccbbd0c361db48b7838105f105d616d8523022205c430486db058d058e029816302ea0c0c14388c5048a45fc112417582c6014c00b80ad0d5e006c14388c504da094c122824f03220b240b882b704ca1b6c7d588810e76071c5bc87ad0fd207ec0fb8657049a00bc168851d0c9d05c63b585710f8e03dc423819b0d3e0b2c47686cc82c702b400d80170222014c14388c502c5044634d89410222195c3f44163848a093c0b0c225029b1ce482041358f8e0ed480d41118d36250442382cb11d9014e02980ac813b09141128223056e0e0c1324091812202742a040918ca203fc2f790d50d3602443158d9f0222) (ReplayFast.packedGroup 6 0x3dc3108609003e01440a786db0fd23e1c0ad826307ee02be1d4824b03f50166022808b005a174c00585230072005c00d80ff0bd6185c07f8173028e012c066402d802e022c291800b0aba052401c8045003601f401685c900b215143b48c1c80b301f42f5805910f20274302861b177a1cf47ba83f70c1205143e39111054900b600d8017008a00e403e808b001604940578609017e00b41cc8644817f17bc3d8812521aa32042d1800d0942120c162907100aa35e406d408b811602b2058c1b3047102be2f787c70d32089c505890524aa137c05f408b8072011400b801b050e022c5ac8a9b015e2c94058858314fa1cec075958315fd03ae07f80b5ac9a2c4a058cb2516b202c43f28afe816308e407f8b130c7e2eac11c80ff162618fc3b58571164a583c04e86210aa648cc08240af81162a6c5ac8039008a005c00d807d15fe1ce40578417024a05143608b12815f022c5ac801b002e011401c807d15fe0a1c057814d162502be5ac8aff153617bc05780b10f62494c16580b50511022e07d80450116043c0ea40cd833603341a0833101d5051e30380cd02e6068c1a0804b253203ac66087dd05961d2c006410f811600e40228017021e105c0928145118a09440b18244828b1a8c0cd85fb01e65234365818b0ade056c17b41258d46066c2f786290d9643e484c410f811600e400b801b050e23141228225031a091411285ad0d5e036405787b10162494c16580b5033102ee226844908260e3a05ac1a32c923304224800d09c64d82058c5ef0f6232042d2800d09420b14838844510f20e3a057c5ef0f621db40b9802d19021694250900b074d022e00b8039008a231400d807d01fe0b241228287039212c45bc809d059a4a643f481a1089a11241b483f7051501f6029876b011601f405780470372023c94c843b1e2102be04585f701fe1dac2b884f3069612a417b800d058a0152047d60f03463304271407d811617dc07f84b1059a00cc17b81a12762015201cc0ad011e05f42ae82db0a46002c01c8045002e006c0cd807d0bd602bc2e9868d0b0212644d58eb70b7a17242e3877501aa18a405a82cd101e055a057c19b05b6148c00586a3015e02cc2fd948d01e602ec365856f059a203c17b40af8d46066c291800b0bde21e431486cb0c0a199c11a81570c3501f60cd817d0292157416d852300fa006c07f80530b92174c31f8d2d0a8a00bcb078175004e061c0c4861b046a18141b58de5088e059410c408f815a00e403e8045002e006c143808f16b22a6c0578aff0e720534a118881162629742e385d7164a1a8c07988791d62171455b84b7189a136487d40af84722d6403e857101fe014c5898b250c7e1734696888114ba1cec308845914f9023e04780fa80a7066c2b88052811f00e400b804500360a1c087808f118a09141278161011e23140cd857100a60b24111824f048a02bc31b80b12c2234b43e380a704a22de4308960f038e061c909812706d60952057c19b0ae2014c111876b049e00bc0a382510f8e33dc694408f83361abc07f88c5048a0894340822301b21a8c31488790d96095433381571bfa071a029c6a30bee1b3a01cc03902fa02b400d8017008a157404785eb05b6148c00580af0b9226ac2e980b301761db402940bb8c36012c11a905b0c0902ce2e48507029102be00d8017008a157404785eb05b6148c00580b30ba61a342c084991d6e16f42e380af0eea035433381a30fd202d43b6892d2586205c05d40b58c36012c095836b046a1812059c017050e006c2ae8149077202cc31b80b50227007c0e540b58cce1fa49298699210a15a4a9b800c816705241dc819e811f0b6c3b580ff015a014e07b812880730114143803900a608e412282250d02088c0c6801b002e023c01c805304a602b41128245005a1db4025876d038e064411c819920b601b66fe8254805b17bc92982cb0cce1fa407b8845107a392c773802d0d864554157804910f2112cb2c8243071d014e2988039011e005c00d8287118a2d642708aff0e7223744409423029a2ba42e385d714ba2c4c0d18b2524a63ac4165802d0eda012c53e8d5309ae2adc06a8bbd024a0fdc2d096590e1100b6929802d1b8a205c4228e4b00da1ad462685c48073005c00d82870ed603fc01c805304a602c407b80ac8163064416d814480a714c401c8017003603fc3b5808f0c6e011414388c516b22c945898d2d0b9a02b452e88812c1e1cec310922514f900e600b801b011e18dc143803915362b440568239077203fc5898dbd016629740e5960f0f5a014c2714039802e006c0478637008a0a1c4628253015a03fc127857b048a1dac2b880f7007221fc39d85910b2a071c22f80b30ee6094201cc265048a35346838251091e044c01c82a6811f011414380b1016a023c0eac8c5036709141118681044902be3ba80af0ad2188483e40b58182005c0588287016a2d6411c8ad115fe0ee40a68b13033f0ae486a40b58162011400b801b050e23141228225016a06360a6824e816b091411285ef0b463f8c64084830a26063413280b50333508c12840b5848a21e405a825512fa071a0c6c00d0f8e550a058c0ad0162005c00d80ff0ed60a1c07b802f0182051e0a3823903032b446508a5c828f043c16d88c5028b0914111824f04ca1b6c086410f918a0642058c01b002e)) (q (ReplayFast.packedGroup 6 0x19f435f40b38002180c0c940af8c06080204ec50912220dc4189405982ba016443c80ad013a0914109824f01530004ab4814d0bce08940188250813b02b443c805902ba23145ac8b13169e0004ab4814d0bce2bfc0188a5c8127000434d81a306ee17ec07686ca8117000417183610cf202263d6899d06d9016602c8089048a064411c81c710f201b2044c00100b24a0c00b815d015a0acc462842114fa297443c8eaf15fe000455b8b59169e1b4c210804714fa17bc1b28bd5091e1fcc8e081670385016600080170bde47a402a8879015a0acc1ba8421059a0134a4380e30556312c2718053037e069a02ac00103b2073c9298486809b0004166842106ea17bcb2e845518e215bc33184e7084a066c640884122aa038a022c58916b100f6056817b056500e612e83a8805b0f3474e401b85922202000c0010565004e1e088530019000600d80ef0036004c19a8017007a157401c854506a20d3430d860f059a00040e084b10eda0f8c3f482e5034236a46db844c8003005c01e855d003600e42a2834d0c1e0d4430d802d0ba6148c005851f0da601142f58775076e147c2e984990e5e000400d80131d6e30dc32881eb10a60cf2022c0010aba006c2a2834d0c1e0d4430d82cd0ba6004c14381070066180c3bc80d70c1221ec16d80450d5219442c08d0c808b006c19a8013059a19e408b4039815a00b401e85d30a46002c00b86af0036004c19a88210072213c022804d0bd6012c02a85c90af2172c39e84991ed2125434b88bb0e2a07cc10f852080ab068c4c1860706820ad4096800d018a15a49d887e92925013600d8013066a005c022803d0aba0524143802f0c6e01340be83b902261dac308802f01fe068c07b817101e2009c0938de12c7d013600b804501fe00f401680a902f1011600b81a3007200b401e85d30016006c00983350002147c30380450bd6012c28d83b7056a04b40b580c51d3d0116183960f01960fdc33e805104c500f6060801700360d54175834f0072297400d835505d60d3c01c88c504a100e6166801b002639f419181a31b5236dc2b4876d0002181c9d886d11f0e2102016c1ad003702b4022805900aa00f411c8a9b162618fc5d5803d008a016402a8b1300162c9401c801b005a1d5400b8287013a29f4026867d2c1e2e5a026ca7d0472002c2e6863f1cd22ffc2478aff0ae220c201ec08b00aa0164022803d009a05242ae85450b924d1c2e9404d815e231445f8223049e09448768254807b00e4045804500b20154115802d0e1a005c00d8287013a024c044855d0b92174c302803d0c120b6434680b30b96443c24a902b00861b8c026829b081e098a059c14905b2174c346863f0bd6583c02186e10dc602cc131831f01ce201402640b38dc61b842e9868d02920fdc45e8411081e02cc29d84fb0c42060c3ca81cb04963342059c04d064a1b7a044c01b0eaa0a1c46282230592093c0e3808917fe0892044c571005e18dc06d8e8e8073022c02a8059007202240564039807202cc8e880a1918a02fa044c01b002e00b4044808b008a016402a8755050e02ec050823900162c945898a7d0b9a18fc5ff8aff0ae2583c33e8e6901b7123c41840a1a3a208ac14380a101b605242ae85eb0c3605f42e485d30c0a18241dc84090b9634042ce827108ce0dea06dc8c5044a057c12740a1850e00bc31b80a1029215740be803d1b2502868e88287118a09b4129819104460b2412781c7051a09541328fcf021a1b843718a3b0cf6039c05040bb8036005c016808b23a2011402c80550eaa05441918e7d075e0fdc05d800b15362adc568892503d6396424640bb803639f41fb8151043602248e8822b0e1a0a1c05d86130aba17ac0be85c90ba6181438c86090b9634046868a3b2056098c371829902a502ee00d8151118a04cc12940b38472060454d405580aa02b2045c87700590156016801b2122005c02a819b011621dc0598583082e4a640da40b38036005c022802d00b2015443b83c301161dd430e801b002e00b402c8055011621dc05983c301b502ce00d8017005a016402a887701160f0c05d855d0166002a05dc21b23a200b402c87750e1a0a1c05f88c5134e2a6c5928aff156e2974568888f01be10141dc90a719d242a40d7815281174244303808b06461d0c0ab408b8c0e0f0c3aa804b1d62042440b8dc5072d015600b801b005a0f0c8488059008a022c3ba805501d64a6414a87e90cce068466080bb001a20dc829867d0aa609ec43b81b7074a0fdc07d80af0a8a174c6ca860481f72c9455b8d9514b902be05788c504a60b6412a40eb80aa006c01683c300b2005c022808b0eea21dc30e80dba3a20a1c05f88c515fe29f4066ceaf14b902fe11c828d015d015600d802d0786016400b804501163fec848875510ee0b340ab88430cce06842b4800d0c42015410386cb23a226840e685a913520fdc44780af0aba02ce0be85d306321812057c8c5044609445df825481173fec3aa81091d62433a02cc875005900e62ae80b302f900b6056808b0a46002c01c8045002e006c01685d30d1a01642e487cf015305242e4863f0ba61574054876b0ae2148c005802f2c1e068c04e80bf082e060c0668609003e01447ac86db10763e1c05740cd882e1dac3e3826f19621c2c23f84750d1502feb07802f0ed6174c005868d0a46) (q (ReplayFast.packedGroup 6 0x5ac095417380024ae4b2e8c27290e0abc7da416b8002040c096801710b6006c19a8031084239f41f883df2572194c2b786bf0d3e10a49798e9f118a2d645688ab71f9233745b0410380020214166812d002e216c00d8335011605ac0b988c516b22c945a786d30e5a040c58989d315fe00cc3f981758e2207ac6cb80e2820700045ac8085169e0b8c19a82011e4e180c57f90e300022d6424c8a5d0bb602145a7872d0b020b3435788210fe6210474f8b610ffe2004347810324ed05ce0008085002e0b340458035084223145ac8b4f15fe274c589416b8002021400b82cd0116216c4628b59169e1b4c396816b162605cc6d28afe82e7000400d8335002e2de40b9876711d905ce0008017118a0b3400d833516f202145ac8b4f0e5a1b4c08f80bd0a6a14ac0d886bb0c5505ae000801b066a05ac16686790ca2080403c811f0d76006c19a872d24fa2fb422f81bb0b52038c19682050f1e18b205ec10f017905ae00082cd03460fc408f8653257104b600d812d10f205a6462893e82cf29f41ae8a5c825b005c00d833510f2032c095c8c52169013600080cb059a17bc8f48055009a038ca438c4b033618a403c40cb800217ec0d18e7d07e2032c0c48429257215bc37c908c819700040f883f0817b000495c956f00c9021e00087c701960f7c4bd8311010e02f204ec0011d3e0272050c76b1cad00a62b3880d107d006e00080290322006c15980ad0472005c096822302d208942eb816702c6071c3a8812b04aa0b8405084210eb9059e11182250bae059a0b4c001005204b4056801b044608e40c8887704aa0a3401882e1177e09420b3c15d12e2084a014c0ad00520aca0b0d5d10001054e000875b140904be00083770c0e1e6a014c01b0052054c0b1812f029b231453e875115fd04be00d815302c600a40b0814c81bf1d54381946b0eaa1c0c03f812f0d3e066c06f8fc700c9058e000875514090586000801b02a61d5403f802910b6083c848804b00ca22040afc0010b8e06743a740b58002424495c875500fe01940648d39016a197418885a506ee11c2036c64300d9054e0a982b282af000400187750ca252020a9c0ad0052216c0a988c5169e15ac589412380020ddc26d81a3058a0b2c1cd8447001a061434f81230d7e030caff41538052216c09681530562000400d8761059a01dc00b88452c820e120a9c001000610843ba41519626460c8ee8b24829f202c779414d918a082c589413b922a0002014c029056504c6000862f0c565b2c09d850911ad01feab9800080f701fc03d8620805300a405640df91da1a7c09840298002005c00d802b10b604ac018877110ea23145688b251f9229745898ab7029a2d3c13e8047028e18fc06f859108be3364014414780021d7cab98de100ca195c0a3414d80020b848348a7d177e0dd401982cd07ee444c7fd414780021d7cab98de100ca068443a802b027e0e6c7fd800d058a0de20a2c75f1ff643d471c8275058a0b2c032800d0a6a503209fc19b0d3e1df2099c00100661ed4613402b800200ac03b8b78825b21d400d412b90ee006a084ceaf0449020e00080f7006101b61de81ca803702b41598001010608e40c88245003602140e3806d0106042400d812b047221e408a81b2825708e4093c8cf047d04261598001010608e40c88245003602140e3806d0036020c0c88109002e093c0028245022a0582084c001048a02140e3823900b201b2041c08305650336000863f22e2029c7ef95f2810700044628b5910b6006c0428a7d0e7603345898109002e41bc53e8b1303b600041f480e7010647f2084c8c5019a2c4c5ac801b10b6005c08a81da819b0004462801b010a29f442d801701fe10840668afe81df00040d183770bf604aa02cc10900b203ba043c0010a22021a08bc00100c2017c0d083df01f9045600082e306c202143b580f7008e045403083df181e423c23a8da9094613ba08ac001010a03dc023876b05c61fa408c846f108e11fc16284ef20363a9a01bc00106c20b8c79387e90232120c3318eed0b5214e403a84ff0e1236a41868447088a066c01b40fb821e03ea05ac11702261fa408a8001090611ec37f80b4822b000432887090b52045403a856f0a0a427208bc0010ca206841ef80c902d216a469c848882272784000410f80020d8403081a10cae423c1cd8da881f7000404280f7008e03ec3b582e30fd20464423846f0ca611fc16281e90a72153440f410980020b8c1b08f270ca21fa408c84831dda14e422785a881970004065811881f700041b0876b137a1f4c80d8de100ca11d495c8bf281ef00041b0876b126903be00083611e4e1fa408c84830cb24cec37e40eb8002039c03281df1d2612148b4946881cf1dac02980f681b718bc288813e81af00040eb8d39296a5b2c31740cb80c642e4284924c818b000403185092a86493435280151dda32b431540c1861e000205fc0010bde47a492a806302320f740ef87e9059643ec14793a128d2095c08a84e30b4232047da86ca80b3000402c83611e4e1fa408c86590f1902d603a946880b300041bb85f50f35006e05680b504260914396805902ba006c00080b50426091439680590446057400b82b3084239e412840b5918a2d3c5ac872d00b22c940ae80b500020acc00b88c5169e2d643968059164a05742108fac8177) (ReplayFast.packedGroup 6 0x220206ec1c502b100b609681eb082e09a2001c01900621dd4001830902da494c16587cd005a03742504159824a05640b741f1825a0cdc50981f084575b2c0b44177815a00640bb8973025a057401888c50566087452e84130bce4412113c19f059a046c0d08e9f01b9073e20a8267041d05de0568177000f150400c80f303e604b4018841325fa35ac003822d088905de00c80ad002e03cc0f981b102ed06ae0ed81e282ef17bc02a41378032073c09680f3015601e40f1809908ee04dc250821c80c700640188063039e025401181b500f201941d380c90cba06aa08bc6590cba072408b8064800305dc00040fd81fa000202ec05d000103b6076800080d701ac000409981320002110c3d90001087e2168000843b1154000417f82fe00020c9c1930001078e0f1800084370e14000421985c6000210bc373000108061008000842b108400040ab8156000208cc1190001083e88f8000841745c400042079a720002102c8250001080e6078000810b021400041fb89b600020fcc33f000107ce1f5800083e34eb400041eb936200020f4c7d30001079e8478000837b06f4000407580ea000205cc0b90001077e8f4800083bb323c000407780ee00020edce2b0001076646b800083af1d9c00041d59c9a00020e9c97b000107460f38000839f58e400041cd99e600020e4d235000107061c58000837f4ae400041bb93f600020dad163000106ce8c8800083633c9c00041af9c5a00020d6cc290001069e61e8000833f309c000419d86c200020c8c3df0001032606480008187030c0004185972a00020c1c315000105d618b800082d30c44000415187a60002096c3cb0001047e1ee8000823b0c2c000411783be0002081c1d7000104060ee800081e70dd400040a386ee0002041d5d70001004e4768012806300c405640138002008c0094063800258e401188ed0027078400985090145015e34d862a80630acc00080f30472006401883772a2a0f2c1888057017211e43ed80831a8a018c00b81a3088e330420b82a5036503ce159800100620ddc00c951507960c4402b80b908f2029c67987db002e068c2b78cc1088e046c20b84ff054a14e446286370ce1018e000803100320f2c04183772a2a0c4402b80b908f21f6c6a280630a82040400b40638002015c1bb83cb0622545403180b908f2141422e8879066e074425d40318566000400c8031022e03cc08e810281e7000400c81170062005c1b981688063000400c811719e60014018804b135a2204000801919e60f2c4e38303034603bc66080f3054900c60008019006204761b98016822f000400c837707960fc400b404180020f2c020405f8002046402f95d081ef17bc92a401985660064056409f8002068c84780652142030c6f2401b8eaa006c2b787db1075006e00087550521006600c809f003624fc4628102803303dc04f801900360cd400b8035216a231407c403580020b343b08035084239f41f892b90ade3a447888ffb03121afa03cc07900010416000852f0a5a1bf2052c0a50001040e0e3834704a903e612a834904a103de43a8018819b000410190ea813f21dc00c409b838e0d741284019815a000400d83350032091404d825106ba0d240e38255010a084c39680cd044a17b404f801681c71a6474f8840813f000404282450472089404f824f059a19e4171821301ee099467881eb01c606ec16e40f78d324624420409f90f2088c75b800100f2198c1008879059a19e408f86bb013e3e9400685010c55027e07c8d6b2472027c267862c819b000400c82450036026c128835d038e0214109872d06920954166811d066a005c5bc80330f5a1fcc3698174816716dc8d58e2904c502be05780008137000400c8191048a006c19a809b04aa0d1c17081c7010a057410986d3002e108406582ed0085026e00c824500360cd404d82250472005c43c812b0d02088a04dc001047200c401a80f702ba005c21081a307d200bc095824f04460b241768637221e03545e58de48033006c08181690206006c00c8182802b00041718603002a494c33183dd211e4edc8b88da903a616842e08074802b00048a280b3002a3c2445792b9278a45c200cc001002e0b8c0c28103025a006c19a84210346006404d81170fd204644628b59164a2bfc58981050a661c24066830d1bca0354ac541059dd21b3204dc30310b623140a840198002061409680170842068c081885b00360cd46438083005e19f431b88c516b22b4453e8b25169e2c4c36985cd093604140ce8519033e0ef404d8018833f216c0e5419d8002068c17b80c305a63792082c00100360cd40cc85cd005e068c643867d0c22020c17187ad043a063499785291ed2123c082882f0f45066601781a3190e260c33c9649001a3e1ca65418d8002108495c908f05ee36a4061930314260c5a0c2c103003606140b4418b8002108416282cb020e23b409196410d7d0616081801700360cd40958183918a059a0c0c0010256043c16282cb020e23b4032877d027e10fc006850105ae18b20b5c0010ca2180c05985a30b4a11f49e2412b80020b8c0d18983020e1b3432988ed25720b2c26d41078d3a19a203dc2cd0ae200cc3bc8603020e05cc78886a90d8e01ec40f4103800204ac0818085025a216c4628b5915a22adc5928b4f05c20bca095c1030036)))) (q (q (ReplayFast.packedGroup 6 0x3dd430440238cb2027200cc0010c25000e0a480018032000c000802304920b543a681c7035e1e62011c0ad006e000c394803d005201fc0008019035e071c3a882251bc201941e18031047221dc02e88cf047e068443a812d00461df40b2815b040e4312011c02900061ca401e807f000200640d781c70ea208946f08065025a00c40238023047221dc467823f0ae2052c10181a1198221d4718862124fe397421a917a806f00a40018729007a01fc0008019035e071c3a882251bc201940968031008e08e4467823f0ae2052c1018f9f108e040c21a813d010500a60008019007a04b4001827904261d140648224804700f4000802310ee095405880368047006401e812d0002000c13c80390192008a000c2b30002016c0a68002800301d401480a51bc200640da80a9016e016c018800080eb000c39480a5007a01fc6f08065003206d405b80310e9e016c0238075002e15c40d0814b1982080c4628b130c7e02ac04d82068157000c39480a5007a01fc6f08065003206d4054805b027a08441d3927f094101d60018729014a00f403f8de100ca02dc018805b008e006443a80ab0282183403a8184805302a4052805b007a006402e8028816f00f4052800300b60f0c0a640a580b6000c462885480b70acc00c80b7015a000c06788c50b15008e07980c1006203cc00c803d00924ca40668877025a0104011814f00b606141d58e9f05761e7c78681a508ba0292067c019007a04b4064c133002d030600c812d006206b40908168815321dc01e4039807200f601e8003003202a4122873b038e02de0d780ac815302a4056402980061ca4018801903d21f1c6f080a122221c1416781b500ca040c014813d040600341d3841f072102a601e8003003206bc4628c9516b1029e04680730fd204ec05083f901a20492039c1a100e5026e0018729014e04747e88592808b0324089403d807a23140228002807b000c109872d048900de127803104a221d40558223058243b2001c03101360944001824f0bce00140548003007a02b2001c0ad000600dc15980b1803206bc09683c300621d54848807f00ca21d4064829503061c042d385a90cce179201bc0ad0136091411c803104a2000c13f82b3006e03fc05f8255044a088c33b803a8137000c018801910b6231405682b3002e06bc0b3809b01822202055c10b0031026e00c81af14fa00c452e885b01fe3abc57f405d82a631043aa87c7101606dc80d805d0f461c9c7528b890d65025632c85050c5501e62f781df01ed018e080876d034e033c3f480c9039101660118007012a025c041841f0d3100f600c812d0062102c105403b80b21502009c1170b51000e00180ac800f004c0a8806280070acc001809b00f200c41288007049e179c109803d0076000c003824f05be006409682130266086c2788224815303e4440409b85660064001803104a2001c12785e7042600f4040803a80f3001c054807900060914003824f04260574018809a8153000c17a8238813703e40544081839e04b4079822680f30064096810508260872031c0230802004a003c0070565015605580790cc6087a003c0ad000e000c018825102ba00e40e3803d0056042201ec00300c608e2003c0ad007a000c12280070472018c02a82a70062091411c8055008e21e40ce801501610156357801901e6076c0f981b1007e0154112868101b1018e0018126807b02b400182390032084c018825104fe00f411185db002200ee0e3809b11f900460968651024a02ac10e80d109da1282003c0310006094411c8011000e21dc43a803b04a9001e0568003002208e400c803104a2001c0f8825504fe037401dc1430445001e09b80068023006401d80b700c603d4096816f00b6197431187d08007000c0ae8031118a02b41598017169e004404081550ee22c4c2bd815714fa059c6884157962600c43b88b4f16c21b5400c812d01e604cc0e88afe82ab00c452e802b00722bfc7578a7c810300444628b4f002e0acc0568003006202043b8815502b229f20aac019025a00c43b0821b01e60b3413a81a92b66046c0ec88111d21020646280ad0062005c159800302ba00ac43a803902ae059c4404011803202b400b82b3118a000c0ae80311016020415e81670026055400887711101004615e801103c6032474f415582aa07b2092c18f020e18ba082c03100324bf419b819d2d96284c0ba4099825a03cc05580790356196410f80990b3e141429c845d04b618ac2688104816f006403180b680eb0a7c2504039803204b403b821a80230af40358a0b0942078c06480c680070acc00881c100060046018817702d9000e05685c70326000c0188177008e0064462801714ba176c2f68b2515fe070c0ef803f024a04b48e085a7094a12a403a84a1002200e20c9c17703260704018816d918a05b20e0c8c5018300c4060419382ee0574018819303820df444041c1832600640bb815d006207c489e4193815a171c00c8031002e05ec32881df0eea451401f8193020e097420a820e8007000c159416f83e215020b6ca7d169e05660b388fc8183261c5894003800605dc0ae8031118a2c4c52e81671a9d000e00180ac816f025401181b507560e9c50981c1064e030201dc095004606d40c783ab016e098401d4003803205dc0ae803103e23c8c00b80dd0006) (ReplayFast.packedGroup 6 0x7c34c8417033644840c284490d9a04e441781ff05ed007e0e7806b0452128421c84350ad2031c0e986cc803302b40018001002a0044009800b0a460734464861901fe02fc38d401580020bbc00180010032172400980110016148c01085d3002a04a446485ff0c32045412340158002004c00580210ba600642e48523048e000429180110026006401080150016174c34685c90af61dac08a8de103d218140b085450cea2eea00ac0010016007c00a40218002004c00c85c90af6001429180210c121b6c43c80428043000400880850c3605f40058523002e21e407386050bfe012c00081f50812212c07780d52409007e00080030b9218fc002876b1bc207a480d816108be1ccc81b4019815a000c00080130022002c29180370ba6232430c80ff025e1a0a00ac0010ba61a342c085eb24a21862009c0ad000200542e980130b9215e400c801100160214096827f007a181400f85eb00961b142a2818b03f5007e096876b02f2029a009c001003200542e980110a46018c30d801f0042182436d87b90ed6120402280128043004400c8015007601642a0401f8002004400c80150076002c3f980510122025a00cc0ad000200542e9800b0a46007c30486db003200142e4857904fe010c00080150ba617242bc80110a460674095810f01f608642a281190bd6194c05d9156803f000400880850c3605f400a800b0a46006400f869904fe05c4011869f026a18142ff882d08122ef435f833501d9007e00c80110f8e00543d185410a120674043805f03750066008803b002b000417780010022002c29180850c36005413f81110bd61cf400c8041007a008200cc0010a460044042861b001609fc08885eb0e7a005443c86050052044434d87c7012603140df80eb0cae035c06d8056802b05ec00b4011815a000428f800b0a46004400b8019003e186c3988015004a013430480390061013600085d30d1a17244e585eb007218140fe803f839e15c409680a310be583c08d80270aae153c78a8061040900e6096819d0826085c19b92fd088a111c50996cb044100960008011002a172428f80170032007c30d800b004a17ac01c81970c1100e600080030b9215ec31f851f00ba04b407481cf014652342b4811a804b0004291851f0c361cc4096808f008e00942fb80530ae204b40e780e900d20034367802709520684032853323810056000851f0022005c00c801f001600e42e985810d1a00542a040398002148c28f861b0e620374012c879004300c4304401f800204b400585230102067c191821d003e01440d083f70942008401c802504d6174a01cc001046d009635080f316f20cac4a088850365008600081db00aa00fc01c40198002005c00885230a3e1b4c0ae800b02fa01342e480190c36013c2e9868d139617ac010802500b617fc16340258002002c2e9868d0a46147c39885c90af6151433a849b00ce16d424e95cb221e07bc01240678002148c2e9800b0d1a147c0ae849b0da6201c40482c705ce01ba02dc19d0ae2217c0cc960f004e016a010c0010006148c28f87310b920574304801f02520ba41739003197e01b4010405b833a016c34c880d105603c420d809f066614a46e687a880b7067402d8e9f11c63e1c0618da902ea153c0ca405b833a134c0c6404f8002006430d817d002e148c00588790c0a10240fa8925066a0d14902854501aa06e402580ee8033000400c8003002201342e4857b0c7e05f400b85230a3e057400580f3059a019c2e9868d1396016c2f5808b0cf206f401986750d32126c09482e905ce1c1c02781cb00da0eec2f040678002172443c805a80bb000403385c880b700042bd815d0a3e1b4c021c5ff00850136000817d002e004400582150a8a00dc2e985810d1a013430d80150c0a17fcacc40158002148c10a80470ba615140ce801500e101360008011001600dc2e9868d0b02005c10a8523009a0fb403d8774809b000410080af00730c842f540378002005c10a854502fa148c00588790c0a17fc20481e510f203cc02640118002148c28f800b002e004401c80070c1200f4302803723ca186a01bc001000e0144304812d0a3e148c07982cd033e0c8c10e95b30342128408380370ba6438c2f5877916f2322c0d4862b0ca6076201bc0010006148c28f80370bd61cac92f403781e62de401b8940807b04b40ce92fd025608aa01cc0010022172400b85230a3e1b4c0ae800b02fa00e430285ff007a186c16380010a46147c398802900021024049884a807b000401c85ff00221724291851f0da605741638001007a007c01c8011002e148c28f86d302ba016c3c585ea80b71a6c01989410ca605ca01ec001007217fc00885c9002e148c28f86d302ba0b1c07980ed01961a6c31782ad02620cb40df816880730064000817d0022172400b85230a3e1b4c0ae800b033a04ac011860900a200e430d873110f2174c33a857901661a5c34a8cf10dba0e8c17482c6807300040ce812b0a3e21e42e990e30bd62de401c80bd0a5600f47d28d6b03c100f6083862a80732de40ce803783ae23b2011c19d0256086408780ed10f204fc0c080e28023000400b851f0016148c01180070022182430d81f109f900c67ba86048047000400b817b00161504000817b0ba6147c0b585eb076e0674087865110a636a401181e68053)) (q (ReplayFast.packedGroup 5 0x1fc47680070096037c3f481910342048c3be917d0a89001e00b8003002207e40a34005800200642e980030012172400887710b9607e42f54003815a000400580030002003c00485c9000e18fc002800d0002001c00c85d30d1a003c00980090b9215ec1f68001002a1e1400b85710022001c00c85d3002600242e48005014600bc01386f9021a32bc2ff88e5025a046a00ac001000e00642e9868d002e004c30280090b9207f4008880b003a1f343af8bdf02c1003e00080170032174c00980090b92001c00885c70ee2172c05181a30bd614fc3af960f004e19f40058015195e43d400e81890fe6111c096800e802b000400480110ee2028c00b80190ba617242e585eb0ae2171c0d1853f0df2583c3af8013000e202c01f8bdf09ca079a006c72b206d001e05680010016002400980170032174c0068545002a012400f861b0042001c11d4021800218141a28208803f0024008876101e60b340bf81d5108623b409f8ffa802b000400685450032174c00b80130c0a002c00880e1002a186c0238345028a02340be85ff2711005600b801101c2003400c8009026600cc5bc811f1ff632bc09f400d8006000400c80170a3e00240028011014600d430d800d0bd6012c3a4818b03f606440df856f0ca61afc34f808901c61e14072400d814615c4b07802f0df2041a004c0ad0002004400490910eaa01fc03280450786058c05a81bf0096082c0af86050016005c0978079128d00260568001002e002c00a8545002200ac00480190ba61dd4346858100262eec30240098006000400b8011003e147c0ae832f10ea194400480210f0a034c0068d97078201cc00881ad041a1a741cd862b086e14041c4400d8ca20f04039812d024a034427684a1001a0e94660825900ca025435d821e804301dc04c401f8002007c000801702fa00542a280210c1e004c302801908e500860088761059a21dc03b916f108a15bc0b9401f8c3605f400580150a8a004c30283450032448c2e94015802a02b200cc8750021005610a8016802721dc008c0ad000200642e480130016148c00a85d3048e000c0008013001600542e9868d1192186400880190b920454302801f0fb61f740b081fc803f000c000800b0026007c46486190022045430280150ba61a3400c85c908de211c7ac82c5001a155cb0781fc802b0004001800b0026007c46486190a46182400880850c36005403e81f6803f0054096801900221f1c0e78017003e008434c880d005a066c8908e310236028436780a30b9d00860e787c7025a1e8c15e806b045211bc2508439086a15a428180fc803f004400980150032005c3e3812d01d2) (q (ReplayFast.packedGroup 2 0x242e480190ba60044001875500160014346800703ba07f400b80110006058c3aa807f0146068c00d88111ff6027c3ed81ff0ade35143668479030e02e46f240078002002c00c85d3000a1a3400485c900261814001801103f207f2002c001000a004c30280090b9200642e98579002e004400181630eaa) (ReplayFast.packedGroup 0 0x56602b400080130c0a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  intro h64 h122 h123 h127 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2819,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3985,Z926,Z926⟩,Z1540,Z2259⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3076 u59 59) u188 188),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4049,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1733,Z2385⟩,⟨⟨Z527,Z3351,Z527,Z527⟩,⟨(R Z1293 u154 154),Z4113,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1880,Z2586⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u57 Z2076 57),Z2696⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z961,Z4001,Z961,Z961⟩,(R Z1582 u127 127),Z2276⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,Z2413⟩,⟨⟨Z570,Z3425,Z570,Z570⟩,⟨(R (R Z1346 u59 59) u155 155),Z4129,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨Z781,Z3934,Z781,Z781⟩,Z1462,Z2161,Z2742⟩⟩,⟨⟨⟨Z163,(R Z2909 u128 128),Z163,Z163⟩,⟨Z999,Z4017,Z999,Z999⟩,Z1630,Z2336⟩,⟨⟨Z457,Z3231,Z457,Z457⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,Z1801,Z2474⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,⟨Z1381,Z4145,Z1381,Z1381⟩,(R u7 Z1976 7),Z2659⟩,⟨⟨Z854,Z3953,Z854,Z854⟩,Z1493,(R u123 Z2206 123),Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2950 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4033,Z1039,Z1039⟩,Z1695,Z2365⟩,⟨⟨Z487,(R u64 Z3279 64),Z487,Z487⟩,⟨(R u57 Z1229 57),Z4097,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1838,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3897,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,(R Z4161 u127 127),Z1402,Z1402⟩,Z2038,Z2680⟩,⟨⟨Z892,Z3969,Z892,Z892⟩,Z1520,Z2236,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3989,Z933,Z933⟩,Z1547,Z2263⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,Z2390⟩,⟨⟨(R Z550 u140 140),Z3372,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3922,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1422,(R u57 Z2083 57),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2888,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u148 148),Z4005,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1586 u127 127),Z2317⟩,⟨⟨Z424,(R u64 Z3174 64),Z424,Z424⟩,⟨(R u71 Z1152 71),Z4069,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,(R Z2432 u127 127)⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨(R u123 Z1358 123),Z4133,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨Z789,(R Z3938 u127 127),Z789,Z789⟩,(R Z1478 u125 125),(R (R Z2168 u105 105) u122 122),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,(R u57 Z2916 57),Z189,Z189⟩,⟨Z1003,Z4021,Z1003,Z1003⟩,(R Z1637 u128 128),Z2342⟩,⟨⟨Z466,(R u64 Z3267 64),Z466,Z466⟩,⟨Z1202,Z4085,Z1202,Z1202⟩,(R Z1822 u164 164),Z2483⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,⟨Z1385,Z4149,Z1385,Z1385⟩,(R u71 Z1993 71),Z2663⟩,⟨⟨Z863,Z3957,Z863,Z863⟩,Z1505,Z2224,Z2781⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2954 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4037,Z1048,Z1048⟩,Z1705,Z2369⟩,⟨⟨Z496,(R u64 Z3283 64),Z496,Z496⟩,⟨(R u57 Z1235 57),(R Z4101 u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1844,Z2554⟩,⟨⟨Z682,Z3904,Z682,Z682⟩,⟨Z1406,Z4165,Z1406,Z1406⟩,Z2045,Z2684⟩,⟨⟨Z897,Z3973,Z897,Z897⟩,Z1526,Z2240,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2838,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z3993,Z945,Z945⟩,Z1553,Z2267⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3111 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2396⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R (R Z1318 u89 89) u122 122),Z4121,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1895,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z763,Z3926,Z763,Z763⟩,Z1426,(R Z2138 u170 170),(R Z2721 u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,Z4009,Z986,Z986⟩,Z1615,(R Z2326 u125 125)⟩,⟨⟨Z434,(R (R (R Z3205 u122 122) u125 125) u128 128),Z434,Z434⟩,⟨Z1158,Z4073,Z1158,Z1158⟩,Z1784,(R u64 Z2449 64)⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,⟨(R u123 Z1368 123),Z4137,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨(R Z814 u145 145),Z3945,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,Z2179,Z2755⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2924 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z4025,Z1022,Z1022⟩,(R u1 Z1644 1),Z2356⟩,⟨⟨Z472,(R u64 Z3271 64),Z472,Z472⟩,⟨Z1212,(R Z4089 u127 127),Z1212,Z1212⟩,Z1826,(R Z2487 u128 128)⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,⟨Z1389,Z4153,Z1389,Z1389⟩,(R u71 Z2000 71),Z2667⟩,⟨⟨Z875,Z3961,Z875,Z875⟩,Z1511,Z2228,Z2785⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 (R u121 Z3028 121) 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1056 u69 69),Z4041,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2376⟩,⟨⟨Z506,Z3317,Z506,Z506⟩,⟨Z1274,Z4105,Z1274,Z1274⟩,Z1849,(R Z2563 u178 178)⟩,⟨⟨(R u7 Z703 7),Z3908,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2054,Z2688⟩,⟨⟨Z903,(R Z3977 u127 127),Z903,Z903⟩,Z1531,Z2251,Z2805⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2853 u127 127),Z35,Z35⟩,⟨Z950,Z3997,Z950,Z950⟩,Z1565,Z2271⟩,⟨⟨(R u1 Z379 1),(R u57 Z3118 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,Z2406⟩,⟨⟨Z565,Z3386,Z565,Z565⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,Z1905,(R u123 Z2625 123)⟩,⟨⟨Z772,Z3930,Z772,Z772⟩,(R Z1453 u157 157),(R Z2142 u170 170),(R Z2726 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,(R Z4013 u127 127),Z992,Z992⟩,Z1621,Z2330⟩,⟨⟨Z450,(R (R Z3210 u122 122) u128 128),Z450,Z450⟩,⟨Z1181,Z4077,Z1181,Z1181⟩,Z1796,Z2466⟩,⟨⟨Z609,Z3548,Z609,Z609⟩,⟨Z1377,Z4141,Z1377,Z1377⟩,Z1952,Z2655⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3949,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1488,(R (R Z2194 u59 59) u171 171),Z2761⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z478,(R u64 Z3275 64),Z478,Z478⟩,⟨(R u57 Z1220 57),Z4093,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,(R Z4157 u127 127),Z1393,Z1393⟩,Z2005,Z2676⟩,⟨⟨Z882,Z3965,Z882,Z882⟩,Z1516,Z2232,Z2790⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u123 (R u121 Z3041 121) 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,Z2380⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,⟨Z1286,Z4109,Z1286,Z1286⟩,Z1860,(R Z2567 u178 178)⟩,⟨⟨(R u71 Z717 71),Z3913,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R u57 Z2067 57),Z2692⟩,⟨⟨Z916,Z3981,Z916,Z916⟩,Z1535,Z2255,Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3986,Z928,Z928⟩,Z1541,Z2260⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 Z3086 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4050,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2387⟩,⟨⟨Z535,Z3352,Z535,Z535⟩,⟨(R Z1294 u154 154),Z4114,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1881,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,(R u57 Z2078 57),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z972 u148 148),Z4002,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1583 u127 127),Z2304⟩,⟨⟨(R u65 Z405 65),(R u64 Z3169 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4066,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2415⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨(R (R Z1347 u59 59) u155 155),Z4130,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨Z784,Z3935,Z784,Z784⟩,Z1468,(R (R Z2164 u105 105) u122 122),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,(R Z2910 u128 128),Z164,Z164⟩,⟨Z1000,Z4018,Z1000,Z1000⟩,Z1634,Z2339⟩,⟨⟨Z459,(R (R Z3237 u59 59) u191 191),Z459,Z459⟩,⟨Z1196,Z4082,Z1196,Z1196⟩,Z1808,Z2476⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨Z1382,(R Z4146 u127 127),Z1382,Z1382⟩,(R u7 Z1978 7),Z2660⟩,⟨⟨Z856,Z3954,Z856,Z856⟩,Z1494,Z2214,Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2951 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1696,Z2366⟩,⟨⟨Z490,(R u64 Z3280 64),Z490,Z490⟩,⟨(R u57 Z1231 57),Z4098,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4162,Z1403,Z1403⟩,Z2039,Z2681⟩,⟨⟨Z894,Z3970,Z894,Z894⟩,Z1522,Z2237,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3990,Z935,Z935⟩,Z1549,Z2264⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3104 u122 122) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2392⟩,⟨⟨(R Z551 u140 140),Z3373,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1309,Z4118,Z1309,Z1309⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨Z735,Z3923,Z735,Z735⟩,Z1423,Z2117,Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2889,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u148 148),Z4006,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1587,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z425,Z3178,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4070,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R Z2433 u127 127)⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨Z1365,Z4134,Z1365,Z1365⟩,(R u70 Z1941 70),Z2648⟩,⟨⟨Z790,Z3942,Z790,Z790⟩,(R (R Z1479 u89 89) u125 125),(R Z2169 u122 122),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z190,(R u57 Z2917 57),Z190,Z190⟩,⟨Z1004,Z4022,Z1004,Z1004⟩,(R Z1638 u128 128),Z2346⟩,⟨⟨Z468,(R u64 Z3268 64),Z468,Z468⟩,⟨Z1204,Z4086,Z1204,Z1204⟩,(R Z1823 u164 164),(R Z2484 u128 128)⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4150,Z1386,Z1386⟩,(R u71 Z1994 71),Z2664⟩,⟨⟨Z868,Z3958,Z868,Z868⟩,Z1508,Z2225,Z2782⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2955 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4038,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2371⟩,⟨⟨Z501,(R u64 Z3284 64),Z501,Z501⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,Z1846,Z2557⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,⟨Z1407,(R Z4166 u127 127),Z1407,Z1407⟩,Z2048,Z2685⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,Z1528,Z2242,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3994,Z947,Z947⟩,Z1561,Z2268⟩,⟨⟨Z368,(R u57 Z3112 57),Z368,Z368⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,Z2398⟩,⟨⟨Z556,Z3382,Z556,Z556⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4122 u127 127),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z768,Z3927,Z768,Z768⟩,Z1428,(R Z2139 u170 170),(R Z2722 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z4010,Z987,Z987⟩,Z1616,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z437,(R (R (R Z3206 u122 122) u125 125) u128 128),Z437,Z437⟩,⟨Z1163,Z4074,Z1163,Z1163⟩,Z1786,Z2462⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,⟨(R Z1369 u89 89),Z4138,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1949 70),Z2652⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,Z2185,Z2758⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2357⟩,⟨⟨Z473,(R u64 Z3272 64),Z473,Z473⟩,⟨Z1213,Z4090,Z1213,Z1213⟩,Z1827,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3793,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4154,Z1390,Z1390⟩,(R u71 Z2002 71),Z2672⟩,⟨⟨Z876,Z3962,Z876,Z876⟩,Z1512,Z2229,Z2786⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u123 (R u121 Z3029 121) 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1721,Z2377⟩,⟨⟨Z507,Z3318,Z507,Z507⟩,⟨Z1275,Z4106,Z1275,Z1275⟩,Z1850,(R Z2564 u178 178)⟩,⟨⟨(R u7 Z704 7),Z3909,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2059,Z2689⟩,⟨⟨Z905,(R Z3978 u127 127),Z905,Z905⟩,Z1532,Z2252,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2854 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1566,Z2272⟩,⟨⟨(R u1 Z382 1),(R u57 Z3122 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),(R Z4062 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2409⟩,⟨⟨Z566,Z3390,Z566,Z566⟩,⟨Z1330,Z4126,Z1330,Z1330⟩,(R u6 Z1912 6),Z2627⟩,⟨⟨Z775,Z3931,Z775,Z775⟩,(R Z1454 u157 157),(R Z2143 u170 170),Z2729⟩⟩,⟨⟨⟨Z141,(R Z2906 u128 128),Z141,Z141⟩,⟨Z994,(R Z4014 u127 127),Z994,Z994⟩,Z1624,Z2332⟩,⟨⟨Z451,(R u64 Z3219 64),Z451,Z451⟩,⟨Z1187,Z4078,Z1187,Z1187⟩,Z1797,Z2468⟩,⟨⟨Z610,Z3581,Z610,Z610⟩,⟨Z1378,Z4142,Z1378,Z1378⟩,Z1958,Z2656⟩,⟨⟨Z845,Z3950,Z845,Z845⟩,Z1490,(R (R Z2195 u59 59) u171 171),Z2762⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2947 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4030,Z1034,Z1034⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z480,(R u64 Z3276 64),Z480,Z480⟩,⟨(R u57 Z1223 57),Z4094,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1835,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4158,Z1394,Z1394⟩,Z2011,Z2677⟩,⟨⟨Z884,Z3966,Z884,Z884⟩,Z1517,Z2233,Z2791⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u123 Z3050 123) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2381⟩,⟨⟨Z524,Z3325,Z524,Z524⟩,⟨(R Z1290 u154 154),Z4110,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1866,Z2579⟩,⟨⟨(R u71 Z720 71),Z3914,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u57 Z2070 57),Z2693⟩,⟨⟨Z919,Z3982,Z919,Z919⟩,Z1537,Z2256,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3987,Z929,Z929⟩,Z1545,Z2261⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u123 Z3087 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4051,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2388⟩,⟨⟨Z537,Z3353,Z537,Z537⟩,⟨(R Z1295 u154 154),Z4115,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u57 Z2080 57),Z2698⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u148 148),Z4003,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1584 u127 127),Z2306⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u64 Z3172 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2419⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4131 u127 127),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1935 70),(R u123 Z2640 123)⟩,⟨⟨Z786,Z3936,Z786,Z786⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z187,(R Z2911 u128 128),Z187,Z187⟩,⟨Z1001,Z4019,Z1001,Z1001⟩,(R Z1635 u128 128),Z2340⟩,⟨⟨Z460,(R u64 Z3265 64),Z460,Z460⟩,⟨Z1198,Z4083,Z1198,Z1198⟩,(R Z1820 u164 164),Z2479⟩,⟨⟨Z619,Z3651,Z619,Z619⟩,⟨Z1383,Z4147,Z1383,Z1383⟩,(R u71 Z1988 71),Z2661⟩,⟨⟨Z858,Z3955,Z858,Z858⟩,Z1499,(R Z2218 u105 105),Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2952 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4035,Z1043,Z1043⟩,Z1701,Z2367⟩,⟨⟨Z493,(R u64 Z3281 64),Z493,Z493⟩,⟨(R u57 Z1232 57),Z4099,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,Z2541⟩,⟨⟨(R u70 Z677 70),Z3901,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,Z4163,Z1404,Z1404⟩,Z2042,Z2682⟩,⟨⟨Z895,Z3971,Z895,Z895⟩,Z1523,Z2238,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3991,Z937,Z937⟩,Z1550,Z2265⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3106 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,Z2394⟩,⟨⟨(R Z552 u140 140),Z3375,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,Z1890,Z2594⟩,⟨⟨Z739,Z3924,Z739,Z739⟩,Z1424,Z2128,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2891,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4007,Z978,Z978⟩,Z1590,(R Z2324 u105 105)⟩,⟨⟨Z431,(R Z3183 u190 190),Z431,Z431⟩,⟨(R u71 Z1155 71),Z4071,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,(R Z2434 u127 127)⟩,⟨⟨Z579,Z3498,Z579,Z579⟩,⟨(R u123 Z1366 123),Z4135,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1944 70),Z2649⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z2753⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2918 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4023,Z1013,Z1013⟩,(R Z1639 u128 128),Z2348⟩,⟨⟨Z469,(R u64 Z3269 64),Z469,Z469⟩,⟨Z1207,Z4087,Z1207,Z1207⟩,(R Z1824 u164 164),(R Z2485 u128 128)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1387,Z4151,Z1387,Z1387⟩,(R u71 Z1997 71),Z2665⟩,⟨⟨Z872,Z3959,Z872,Z872⟩,Z1509,Z2226,Z2783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2956 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4039,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2372⟩,⟨⟨Z503,(R u64 Z3288 64),Z503,Z503⟩,⟨Z1271,Z4103,Z1271,Z1271⟩,Z1847,Z2560⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,(R Z4167 u127 127),Z1408,Z1408⟩,Z2049,Z2686⟩,⟨⟨Z900,Z3975,Z900,Z900⟩,Z1529,Z2243,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,Z3995,Z948,Z948⟩,Z1562,Z2269⟩,⟨⟨(R u1 Z370 1),(R u57 Z3116 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,Z2399⟩,⟨⟨Z557,Z3384,Z557,Z557⟩,⟨(R (R Z1320 u89 89) u122 122),Z4123,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z769,Z3928,Z769,Z769⟩,(R Z1450 u157 157),(R Z2140 u170 170),(R Z2723 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,Z4011,Z988,Z988⟩,Z1618,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z440,(R (R (R Z3207 u122 122) u125 125) u128 128),Z440,Z440⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,Z1794,Z2463⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨Z1375,(R Z4139 u127 127),Z1375,Z1375⟩,(R u70 Z1950 70),Z2653⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R (R Z2191 u59 59) u171 171),Z2759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2927 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4027,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1661 u161 161),Z2358⟩,⟨⟨Z474,(R u64 Z3273 64),Z474,Z474⟩,⟨Z1214,Z4091,Z1214,Z1214⟩,Z1828,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4155,Z1391,Z1391⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z878,Z3963,Z878,Z878⟩,Z1513,Z2230,Z2787⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u123 (R u121 Z3039 121) 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4043,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1722,Z2378⟩,⟨⟨Z510,Z3319,Z510,Z510⟩,⟨Z1277,Z4107,Z1277,Z1277⟩,Z1851,(R Z2565 u178 178)⟩,⟨⟨(R u7 Z706 7),Z3910,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,Z2060,Z2690⟩,⟨⟨Z907,Z3979,Z907,Z907⟩,Z1533,Z2253,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2857 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z953,Z3999,Z953,Z953⟩,Z1571,Z2273⟩,⟨⟨(R u1 Z383 1),(R u57 Z3123 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,Z2410⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨(R (R Z1344 u59 59) u155 155),Z4127,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1914 6),(R u123 Z2628 123)⟩,⟨⟨Z777,Z3932,Z777,Z777⟩,Z1456,Z2154,Z2730⟩⟩,⟨⟨⟨Z161,(R Z2907 u128 128),Z161,Z161⟩,⟨Z996,Z4015,Z996,Z996⟩,Z1625,Z2334⟩,⟨⟨Z453,(R u64 Z3220 64),Z453,Z453⟩,⟨Z1191,Z4079,Z1191,Z1191⟩,Z1798,Z2470⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,⟨Z1379,Z4143,Z1379,Z1379⟩,(R u7 Z1965 7),Z2657⟩,⟨⟨Z847,Z3951,Z847,Z847⟩,Z1491,(R (R Z2196 u59 59) u171 171),Z2764⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2948 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,(R Z4031 u127 127),Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2362⟩,⟨⟨Z481,(R u64 Z3277 64),Z481,Z481⟩,⟨(R u57 Z1225 57),Z4095,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1836,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3887,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4159,Z1395,Z1395⟩,Z2028,Z2678⟩,⟨⟨Z886,Z3967,Z886,Z886⟩,Z1518,Z2234,Z2792⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3052,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),(R Z4047 u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2382⟩,⟨⟨Z525,Z3327,Z525,Z525⟩,⟨(R Z1291 u154 154),Z4111,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R Z1874 u5 5),Z2580⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u57 Z2072 57),Z2694⟩,⟨⟨Z921,Z3983,Z921,Z921⟩,Z1538,Z2257,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3988,Z931,Z931⟩,Z1546,Z2262⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3088 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4052,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,Z2389⟩,⟨⟨(R Z549 u140 140),Z3355,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u57 Z2081 57),Z2699⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u148 148),Z4004,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1585 u127 127),Z2311⟩,⟨⟨Z421,(R u64 Z3173 64),Z421,Z421⟩,⟨(R u71 Z1150 71),Z4068,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2421⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨(R u123 Z1355 123),Z4132,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z787,(R Z3937 u127 127),Z787,Z787⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z188,(R u57 Z2915 57),Z188,Z188⟩,⟨Z1002,Z4020,Z1002,Z1002⟩,(R Z1636 u128 128),Z2341⟩,⟨⟨Z463,(R u64 Z3266 64),Z463,Z463⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,(R Z1821 u164 164),(R Z2482 u128 128)⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,⟨Z1384,Z4148,Z1384,Z1384⟩,(R u71 Z1991 71),Z2662⟩,⟨⟨Z860,Z3956,Z860,Z860⟩,Z1500,Z2223,Z2780⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2953 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4036,Z1045,Z1045⟩,Z1704,Z2368⟩,⟨⟨Z495,(R u64 Z3282 64),Z495,Z495⟩,⟨(R u57 Z1234 57),Z4100,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,Z2553⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,(R Z4164 u127 127),Z1405,Z1405⟩,Z2043,Z2683⟩,⟨⟨Z896,Z3972,Z896,Z896⟩,Z1525,Z2239,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2836,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3992,Z939,Z939⟩,Z1552,Z2266⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3110 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1746,Z2395⟩,⟨⟨(R Z553 u140 140),Z3376,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4120,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1892,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z758,Z3925,Z758,Z758⟩,Z1425,Z2132,Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4008,Z981,Z981⟩,Z1614,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z433,Z3204,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4072,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2435⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,⟨(R u123 Z1367 123),Z4136,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1946 70),Z2650⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2175,Z2754⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2923 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z4024,Z1019,Z1019⟩,Z1640,Z2353⟩,⟨⟨Z471,(R u64 Z3270 64),Z471,Z471⟩,⟨Z1210,Z4088,Z1210,Z1210⟩,(R Z1825 u164 164),(R Z2486 u128 128)⟩,⟨⟨(R Z630 u69 69),Z3756,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1388,(R Z4152 u127 127),Z1388,Z1388⟩,(R u71 Z1999 71),Z2666⟩,⟨⟨Z873,Z3960,Z873,Z873⟩,Z1510,Z2227,Z2784⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 (R u121 Z3027 121) 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4040,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1715,Z2374⟩,⟨⟨Z504,(R u64 Z3290 64),Z504,Z504⟩,⟨Z1272,Z4104,Z1272,Z1272⟩,Z1848,(R Z2562 u178 178)⟩,⟨⟨(R u7 Z697 7),Z3907,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2051,Z2687⟩,⟨⟨Z902,Z3976,Z902,Z902⟩,Z1530,Z2250,Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2845,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3996,Z949,Z949⟩,Z1563,Z2270⟩,⟨⟨(R u1 Z376 1),(R u57 Z3117 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,Z2401⟩,⟨⟨Z561,Z3385,Z561,Z561⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z771,Z3929,Z771,Z771⟩,(R Z1451 u157 157),(R Z2141 u170 170),(R Z2724 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4012,Z990,Z990⟩,Z1619,Z2329⟩,⟨⟨Z443,(R (R Z3209 u122 122) u125 125),Z443,Z443⟩,⟨Z1176,(R Z4076 u127 127),Z1176,Z1176⟩,Z1795,Z2465⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1376,Z4140,Z1376,Z1376⟩,(R u70 Z1951 70),Z2654⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R (R Z2193 u59 59) u171 171),Z2760⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2928 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z4028,Z1031,Z1031⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨Z477,(R u64 Z3274 64),Z477,Z477⟩,⟨Z1215,Z4092,Z1215,Z1215⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4156,Z1392,Z1392⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨Z880,Z3964,Z880,Z880⟩,Z1514,Z2231,Z2788⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u123 (R u121 Z3040 121) 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4044,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2379⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,⟨Z1283,Z4108,Z1283,Z1283⟩,Z1852,(R Z2566 u178 178)⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2061,Z2691⟩,⟨⟨Z913,Z3980,Z913,Z913⟩,Z1534,Z2254,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2858 u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z959,Z4000,Z959,Z959⟩,Z1572,Z2274⟩,⟨⟨(R u65 Z396 65),(R u57 Z3124 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4064,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,Z2412⟩,⟨⟨Z569,Z3424,Z569,Z569⟩,⟨(R (R Z1345 u59 59) u155 155),Z4128,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1915 6),(R u123 Z2629 123)⟩,⟨⟨Z778,Z3933,Z778,Z778⟩,Z1457,Z2158,Z2736⟩⟩,⟨⟨⟨Z162,Z2908,Z162,Z162⟩,⟨Z998,Z4016,Z998,Z998⟩,Z1627,Z2335⟩,⟨⟨Z454,(R u64 Z3221 64),Z454,Z454⟩,⟨Z1193,Z4080,Z1193,Z1193⟩,Z1799,Z2472⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨Z1380,Z4144,Z1380,Z1380⟩,(R u7 Z1974 7),Z2658⟩,⟨⟨Z849,Z3952,Z849,Z849⟩,Z1492,(R u123 Z2202 123),Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2949 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4032,Z1037,Z1037⟩,Z1693,Z2363⟩,⟨⟨Z484,(R u64 Z3278 64),Z484,Z484⟩,⟨(R u57 Z1226 57),Z4096,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3888,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1400,Z4160,Z1400,Z1400⟩,Z2035,Z2679⟩,⟨⟨Z889,Z3968,Z889,Z889⟩,Z1519,Z2235,Z2793⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u64 Z3069 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4048,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2383⟩,⟨⟨Z526,Z3328,Z526,Z526⟩,⟨(R Z1292 u154 154),(R Z4112 u127 127),(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1879,Z2583⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u57 Z2074 57),Z2695⟩,⟨⟨Z925,Z3984,Z925,Z925⟩,Z1539,Z2258,Z2818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
