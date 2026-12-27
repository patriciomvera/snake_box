import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s1544199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 66528037642341) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3391773) (lf 12013838499) (lf 12013838499)) (node (lf 106115288703145) (lf 15704662122) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361)) (node (node (lf 9961593105864873607174) (lf 132507057873069) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128457) (lf 3227973) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564735) (lf 119859250413626) (lf 1564735) (lf 1564735)) (lf 972895731106496662)) (node (node (lf 118208171532435) (lf 111225898279995991730552880) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 3441009) (lf 3288719399) (lf 3288719399)) (lf 106115557171377) (lf 1810637)) (node (node (lf 6241624093) (lf 140204511707358) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447573) (lf 16644087928) (lf 103916265447573) (lf 103916265447573)) (lf 99135754491495030974873608) (lf 1013430876934635680))) (node (node (node (lf 73733) (lf 132506789404841) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 3162407) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1531963) (lf 125354526933016) (lf 1531963) (lf 1531963)) (lf 132506252353737)) (node (node (lf 1187977) (lf 69826572574827) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3342667) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69823216672799) (lf 136352327729216) (lf 69823216672799) (lf 69823216672799)) (lf 16711885015)) (node (node (lf 48930482233353) (lf 1859763) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819226791) (lf 3539321) (lf 12819226791) (lf 12819226791)) (lf 14161600707) (lf 69825364418639)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 12483354682) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560226109437932765320) (lf 13134568226422339960868))) (node (node (node (lf 1630343) (lf 8855486620552901755048) (lf 1630343) (lf 1630343)) (node (lf 25841275035683) (lf 3178801) (lf 25841275035683) (lf 25841275035683)) (node (lf 9224227824150620029082) (lf 128654135607336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14564352149)) (node (node (lf 7748434236364146507923) (lf 132507192090855) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102815948431523) (lf 3318163) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200551866527) (lf 131955757547606) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930329)) (node (node (lf 119309428007061) (lf 16711876792) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783081) (lf 1187845) (lf 106114751783081) (lf 106114751783081)) (lf 8412634141899923931268) (lf 8265145767599913156766)) (node (node (lf 14966579351) (lf 3227913) (lf 14966579351) (lf 14966579351)) (node (lf 855784546461073558) (lf 15704580202) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436448837) (lf 1892455))) (node (node (node (lf 1286289) (lf 1071986469458690218) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3506491) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557187757) (lf 139650057355316) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755513507910)) (node (node (lf 17044108140563) (lf 9372026984762365821102) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094009381) (lf 3457383) (lf 4094009381) (lf 4094009381)) (node (lf 70922862567481) (lf 126459138850916) (lf 70922862567481) (lf 70922862567481)) (lf 1810525)) (node (node (lf 120409073885339) (lf 16846135485) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388627) (lf 13422862408) (lf 12282388627) (lf 12282388627)) (lf 127007486189767) (lf 106390194929471084095537184)) (node (node (lf 123708011454623) (lf 3227925) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119913) (lf 12483436602) (lf 66524279119913) (lf 66524279119913)) (lf 6376005711) (lf 1071984270166999238)))) (node (node (node (node (lf 9518817198302440767492) (lf 66527500738601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 3408159) (lf 15235080355) (lf 15235080355)) (node (lf 136901614280873) (lf 16644186232) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192781)) (node (node (lf 1302663) (lf 15906726093) (lf 1302663) (lf 1302663)) (node (lf 89464347826474012186542088) (lf 3227975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823350956091) (lf 128655343566906) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348809)) (node (node (lf 7895918115861830975622) (lf 132507192074449) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243499) (lf 3539313) (lf 4228243499) (lf 4228243499)) (lf 869299194305118384) (lf 53332690034767)) (node (node (lf 12684861595) (lf 1148555359906676926) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 1187847) (lf 846777897163571348) (lf 846777897163571348)) (lf 114912455614661) (lf 15369789603))) (node (node (node (lf 1122437) (lf 136905372803301) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3309863) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576050203) (lf 136349643374616) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906933904)) (node (node (lf 1204243) (lf 62129856897103) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3359063) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691405487) (lf 123158724870216) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509721)) (node (node (lf 84628054252196339615170568) (lf 991285) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416622121) (lf 3359103) (lf 35737416622121) (lf 35737416622121)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (node (lf 101717107957911) (lf 13422878792) (lf 101717107957911) (lf 101717107957911)) (lf 7181393997) (lf 130307497681093))) (node (node (node (lf 79791760605864921497911300) (lf 1925227) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 3424565) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (lf 14832836805)) (node (node (lf 10182836931262867980292) (lf 132507192058063) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 129204361715875) (lf 3440993) (lf 129204361715875) (lf 129204361715875)) (node (lf 9371810785588751548590) (lf 125358956118106) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 6376104027)) (node (node (lf 7969822190145161576584) (lf 2089211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607917) (lf 10201636888) (lf 132504104607917) (lf 132504104607917)) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 35736342749209) (lf 3260685) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813337) (lf 16644104312) (lf 31339772813337) (lf 31339772813337)) (lf 7315497029) (lf 1612349146718330950))) (node (node (node (lf 1417349) (lf 1941613) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 3309885) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665309) (lf 117659958689846) (lf 103916399665309) (lf 103916399665309)) (lf 12617996333166656798742)) (node (node (lf 47830836387863) (lf 62129856946257) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 3391851) (lf 11611234469) (lf 11611234469)) (node (lf 70922862469153) (lf 139653278580836) (lf 70922862469153) (lf 70922862469153)) (lf 15101305051)) (node (node (lf 837756402579759250) (lf 16779018428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 14630821978) (lf 1482805) (lf 1482805)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 123708011454617) (lf 3227927) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524816023577) (lf 13422960712) (lf 66524816023577) (lf 66524816023577)) (lf 909391) (lf 1071983720075411622)))) (node (node (node (node (lf 1204359) (lf 62129453998121) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3178785) (lf 1351717) (lf 1351717)) (node (lf 136902151184537) (lf 98966247473176) (lf 136902151184537) (lf 136902151184537)) (lf 101553901350691461298487312)) (node (node (lf 1695903) (lf 132507057823917) (lf 1695903) (lf 1695903)) (node (lf 101716168335525) (lf 3408201) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823350956079) (lf 109964048269376) (lf 69823350956079) (lf 69823350956079)) (lf 48934106505241)) (node (node (lf 13745439023113) (lf 8892402629997261095088) (lf 13745439023113) (lf 13745439023113)) (node (lf 91277957943850287122169894) (lf 3342709) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 869298094524989600) (lf 53332690001951)) (node (node (lf 14832378013) (lf 70927023743073) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 10201653272) (lf 1499191) (lf 1499191)) (lf 128107132035271) (lf 15772442819))) (node (node (node (lf 1105927) (lf 136904835899561) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 3457321) (lf 125905692598437) (lf 125905692598437)) (node (lf 1414164371814563866) (lf 102265856147496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1728659)) (node (node (lf 10134659219) (lf 69826438324327) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 3490135) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691372703) (lf 131954818023496) (lf 106115691372703) (lf 106115691372703)) (lf 15101272265)) (node (node (lf 84122774184073) (lf 8658034777) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 3473791) (lf 62125695672361) (lf 62125695672361)) (lf 13490495683) (lf 140202833862863)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841255) (lf 14630838362) (lf 105015642841255) (lf 105015642841255)) (lf 1486237360290627650) (lf 130307766132901))) (node (node (node (lf 7379454313395251101828) (lf 7449960491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540137507) (lf 3424567) (lf 56628540137507) (lf 56628540137507)) (node (lf 33539064504365) (lf 117659824472116) (lf 33539064504365) (lf 33539064504365)) (lf 120960776290500)) (node (node (lf 10537312403) (lf 140203773485287) (lf 10537312403) (lf 10537312403)) (node (lf 1053937981860438178) (lf 3539297) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9371806279240076607646) (lf 136354072559706) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 138003676373211)) (node (node (lf 50031738724379) (lf 17114816747) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 12080685108) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 56630687948871) (lf 70925010329633)) (node (node (lf 53328528777241) (lf 3211535) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524816023607) (lf 10201735192) (lf 66524816023607) (lf 66524816023607)) (lf 15906513101) (lf 1612349146650951718))) (node (node (node (lf 1679533) (lf 59930565189677) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3375425) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557138605) (lf 126456051843126) (lf 106115557138605) (lf 106115557138605)) (lf 119311441748119)) (node (node (lf 47832447049751) (lf 70926084202545) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 3178861) (lf 12685025453) (lf 12685025453)) (node (lf 96718788228421268288176160) (lf 139653412798566) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14832853149)) (node (node (lf 981886983952621714) (lf 1720445434923434078) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363464596172608667668) (lf 15301910628) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8486466157489772093574) (lf 123709890961617)) (node (node (lf 8265006124671624741008) (lf 3424537) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 101717107974297) (lf 14630920282) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 57731273498697)))) (node (node (node (node (lf 1597587) (lf 128108608659657) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3457315) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150449853405433594008) (lf 109961363914776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132506252353743)) (node (node (lf 139273) (lf 15906676909) (lf 139273) (lf 139273)) (node (lf 101716705222821) (lf 3539273) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823216705591) (lf 125357211287616) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769369)) (node (node (lf 31337759301641) (lf 2056419) (lf 31337759301641) (lf 31337759301641)) (node (lf 16040468655) (lf 3424633) (lf 16040468655) (lf 16040468655)) (lf 581699) (lf 69825364451415)) (node (node (lf 8117414157133615939732) (lf 70926621089857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 12080701492) (lf 34638307581975) (lf 34638307581975)) (lf 128107668906181) (lf 7315726437))) (node (node (node (lf 581639) (lf 132506789159081) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3195179) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399648923) (lf 119858042454056) (lf 103916399648923) (lf 103916399648923)) (lf 14698569923)) (node (node (lf 12013723795) (lf 69826438324271) (lf 12013723795) (lf 12013723795)) (node (lf 10994736874783114616866) (lf 3440987) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 105015911309487) (lf 123159664394326) (lf 105015911309487) (lf 105015911309487)) (lf 14564270233)) (node (node (lf 88520954912905) (lf 13872528070709319761976) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494582086001678942224) (lf 1105925) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13758963909) (lf 140202699612319)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552530086) (lf 15301927012) (lf 855785096552530086) (lf 855785096552530086)) (lf 663629) (lf 1062977070778040484))) (node (node (node (lf 237573) (lf 131407546245291) (lf 237573) (lf 237573)) (node (lf 88859811120682653817520134) (lf 3359035) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658630518499585654812) (lf 126455917625396) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 120960776175764)) (node (node (lf 12147957909) (lf 140203773485231) (lf 12147957909) (lf 12147957909)) (node (lf 3288703019) (lf 3506533) (lf 3288703019) (lf 3288703019)) (node (lf 35738356162593) (lf 128657893703776) (lf 35738356162593) (lf 35738356162593)) (lf 999920078253867162)) (node (node (lf 10404368998033204142098) (lf 16846250171) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 12483338298) (lf 12148170915) (lf 12148170915)) (lf 113812943986883) (lf 53332555735073)) (node (node (lf 87046200935750735069642768) (lf 3326223) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953542185) (lf 12080783412) (lf 35737953542185) (lf 35737953542185)) (lf 1062970472298815684) (lf 131407277777095))) (node (node (node (lf 647185) (lf 13429734148748914294828) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 3506497) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (lf 122609976631447)) (node (node (lf 118207768879251) (lf 111225898279995991999184976) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 3285391) (lf 15906349229) (lf 15906349229)) (node (lf 106115691421873) (lf 136355548954736) (lf 106115691421873) (lf 106115691421873)) (lf 1843421)) (node (node (lf 4093911069) (lf 14093889002892771967038) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995749) (lf 15704563818) (lf 103915996995749) (lf 103915996995749)) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 2886000675) (lf 3162395) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184567) (lf 15302008932) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 62129454243881))))) (node (node (node (node (node (lf 286725) (lf 62129454227529) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3490077) (lf 15235063971) (lf 15235063971)) (node (lf 106115288703129) (lf 16107044881) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783)) (node (node (lf 1302673) (lf 15906726117) (lf 1302673) (lf 1302673)) (node (lf 89462576903014139050622984) (lf 3342661) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356244535) (lf 123157785346106) (lf 35738356244535) (lf 35738356244535)) (lf 999917878962077846)) (node (node (lf 118209782145171) (lf 111225898279994892218925104) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 3457393) (lf 4228259887) (lf 4228259887)) (lf 106115557171361) (lf 1810589)) (node (node (lf 85837127663781805736280084) (lf 140204511707326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 17046683653) (lf 101716973625493) (lf 101716973625493)) (lf 99135754527523827993837576) (lf 15504023779))) (node (node (node (lf 172037) (lf 136904835915977) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3211559) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638710399019) (lf 126454038577176) (lf 34638710399019) (lf 34638710399019)) (lf 8265082710607389065360)) (node (node (lf 1319057) (lf 62129856929871) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3178833) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96111964126363120197550110) (lf 139650862661696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14564384921)) (node (node (lf 84626873552489231146975240) (lf 1728691) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040452263) (lf 3187075) (lf 16040452263) (lf 16040452263)) (lf 15235342531) (lf 69825364418591)) (node (node (lf 6375612447) (lf 3195139) (lf 6375612447) (lf 6375612447)) (node (lf 1396149973036613654) (lf 12885426183) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8560262138234951729288) (lf 130307766132963))) (node (node (node (lf 40134926082057) (lf 9150634525732254580904) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239321546787) (lf 3211569) (lf 30239321546787) (lf 30239321546787)) (node (lf 9224227824150619963546) (lf 131952670539816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14832787653)) (node (node (lf 1220629) (lf 140203907735787) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 3342687) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200551833775) (lf 136353804124246) (lf 140200551833775) (lf 140200551833775)) (lf 136903761928345)) (node (node (lf 6789122479188201341064) (lf 136904768684216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 1089553) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 9371954918371161194654)) (node (node (lf 14966841503) (lf 3178765) (lf 14966841503) (lf 14966841503)) (node (lf 1515577) (lf 16107044871) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 61029942616135))) (node (node (node (lf 1417361) (lf 1126030764565946538) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3522875) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187741) (lf 102266795671606) (lf 106115557187741) (lf 106115557187741)) (lf 12617996333166656798742)) (node (node (lf 30238247673875) (lf 9372026984762097385646) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315365933) (lf 3506535) (lf 7315365933) (lf 7315365933)) (node (lf 35738221944865) (lf 128658162139236) (lf 35738221944865) (lf 35738221944865)) (lf 53332555817037)) (node (node (lf 102815008776339) (lf 15906611389) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824099) (lf 14362001413) (lf 12550824099) (lf 12550824099)) (lf 127008023060679) (lf 106390194929471084095471648)) (node (node (lf 106113677893785) (lf 3277077) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279119897) (lf 12885426193) (lf 66524279119897) (lf 66524279119897)) (lf 7449747535) (lf 1071984270166999206)))) (node (node (node (node (lf 1204357) (lf 57731139051561) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3440927) (lf 12013887651) (lf 12013887651)) (node (lf 136901614280857) (lf 17046683665) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192777)) (node (node (lf 1433735) (lf 15906726061) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678582280) (lf 3260743) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356211759) (lf 131953878499386) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769431)) (node (node (lf 7896026205551489900678) (lf 132507057856721) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243495) (lf 3195253) (lf 4228243495) (lf 4228243495)) (lf 869299194305118368) (lf 69825498701915)) (node (node (lf 14832345243) (lf 70927023808625) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 1105937) (lf 828761849185206420) (lf 828761849185206420)) (lf 119310502125765) (lf 15772475619))) (node (node (node (lf 1220741) (lf 132506789388489) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3375401) (lf 125905692565667) (lf 125905692565667)) (node (lf 1414164371881812010) (lf 139648178307096) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1761491)) (node (node (lf 1543675923) (lf 62129856897071) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3408215) (lf 1400875) (lf 1400875)) (node (lf 106115691405471) (lf 125357748158536) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043081)) (node (node (lf 84628054252200188107210760) (lf 827445) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695688745) (lf 3383707) (lf 62125695688745) (lf 62125695688745)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 6375596055) (lf 3260675) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091751) (lf 14362001415) (lf 105015777091751) (lf 105015777091751)) (lf 6107553859) (lf 130307497681061))) (node (node (node (lf 110512261243017) (lf 7449976939) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 3473717) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738222026805) (lf 102266661453876) (lf 35738222026805) (lf 35738222026805)) (lf 14832836757)) (node (node (lf 10182836931263069331460) (lf 132507192058031) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 129205167055019) (lf 3473761) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751548574) (lf 126458467762266) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6241869851)) (node (node (lf 7969822190145161560200) (lf 2056427) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607913) (lf 11274616837) (lf 132504104607913) (lf 132504104607913)) (lf 56630151028807) (lf 1843297)) (node (node (lf 53328528793625) (lf 3293453) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279136309) (lf 17046683655) (lf 66524279136309) (lf 66524279136309)) (lf 7315628109) (lf 1612349146718330918))) (node (node (node (lf 1679493) (lf 62129722712165) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3277119) (lf 127005338427555) (lf 127005338427555)) (node (lf 12685107381) (lf 119858981978166) (lf 12685107381) (lf 12685107381)) (lf 1540282755446259734)) (node (node (lf 47832447000599) (lf 62129856946225) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 3441003) (lf 12684992683) (lf 12684992683)) (node (lf 96716463925156082222497824) (lf 128658296356966) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15101305051)) (node (node (lf 981871590655615122) (lf 137454792966332) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 15033171973) (lf 33538661720085) (lf 33538661720085)) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 7084274890716363292816) (lf 3277079) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524279021593) (lf 14362001425) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 1908841)))) (node (node (node (node (lf 1335431) (lf 66527500509225) (lf 1335431) (lf 1335431)) (node (lf 24741763391523) (lf 3211553) (lf 24741763391523) (lf 24741763391523)) (node (lf 136901614182553) (lf 100065759117336) (lf 136901614182553) (lf 136901614182553)) (lf 114912858317001)) (node (node (lf 1695919) (lf 16175177933) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 3424585) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956063) (lf 117660629778496) (lf 69823350956063) (lf 69823350956063)) (lf 66526426882073)) (node (node (lf 18143619768329) (lf 1085498367919390896) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 3252619) (lf 11879702699) (lf 11879702699)) (lf 1597507) (lf 69825498701903)) (node (node (lf 12684861589) (lf 70927023743041) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930791) (lf 11274616839) (lf 34638441930791) (lf 34638441930791)) (lf 128107668906183) (lf 15772442787))) (node (node (node (lf 73735) (lf 128108474212521) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3506473) (lf 125906229469349) (lf 125906229469349)) (node (lf 105016045559987) (lf 105564391079976) (lf 105016045559987) (lf 105016045559987)) (lf 14698602707)) (node (node (lf 10403094675) (lf 61030076833871) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 3539287) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117047) (lf 136352864600136) (lf 140200686117047) (lf 140200686117047)) (lf 16711950553)) (node (node (lf 101715094462613) (lf 8121032793) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446957) (lf 3506559) (lf 62126769446957) (lf 62126769446957)) (lf 13758931139) (lf 140202833862815)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841239) (lf 15033171975) (lf 105015642841239) (lf 105015642841239)) (lf 1486246156383649858) (lf 128108474179749))) (node (node (node (lf 237585) (lf 1630363545496281130) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 3473719) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064504349) (lf 119858847760436) (lf 33539064504349) (lf 33539064504349)) (lf 120960776290452)) (node (node (lf 12147925139) (lf 131407411994831) (lf 12147925139) (lf 12147925139)) (node (lf 1053944579064430763) (lf 3375461) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1581121) (lf 139652607492186) (lf 1581121) (lf 1581121)) (lf 122610379350171)) (node (node (lf 50031738740763) (lf 17114816731) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497287824) (lf 12214255621) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 98530627489893313900199942) (lf 53332555800657)) (node (node (lf 53330676293661) (lf 3244303) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339772715033) (lf 11274616849) (lf 31339772715033) (lf 31339772715033)) (lf 14832738501) (lf 131407277777123))) (node (node (node (lf 918828892453732484) (lf 62129722662989) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3408193) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557138589) (lf 128655075131446) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881991)) (node (node (lf 84022336846697872777953286) (lf 62129722695761) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 3244397) (lf 15906250925) (lf 15906250925)) (node (lf 96718788228421268019740704) (lf 131957099724906) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14832853197)) (node (node (lf 1286173) (lf 1720445434923434046) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 15435874309) (lf 103916265447603) (lf 103916265447603)) (lf 8486466157489704943750) (lf 123709890961569)) (node (node (lf 8265006124671490523280) (lf 3473689) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614297269) (lf 15033171985) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 57731273498665)))) (node (node (node (node (lf 1597603) (lf 128108608659625) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3522851) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150418326558640242840) (lf 117657945423896) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085556937)) (node (node (lf 270353) (lf 8855504637150434525356) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 3162443) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705583) (lf 126456722931776) (lf 69823216705583) (lf 69823216705583)) (lf 66526426767385)) (node (node (lf 48932092846103) (lf 2056403) (lf 48932092846103) (lf 48932092846103)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 1302559) (lf 70926620958785) (lf 1302559) (lf 1302559)) (node (lf 1396149973103861798) (lf 12214255623) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 128107668971721) (lf 7315693605))) (node (node (node (lf 1122439) (lf 136904835670185) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 3260715) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911276699) (lf 123156577386536) (lf 105015911276699) (lf 105015911276699)) (lf 14698569875)) (node (node (lf 14161207443) (lf 69826438291535) (lf 14161207443) (lf 14161207443)) (node (lf 96218878664867) (lf 3490139) (lf 96218878664867) (lf 96218878664867)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (lf 16711884953)) (node (node (lf 101715631349909) (lf 136904835801273) (lf 101715631349909) (lf 101715631349909)) (node (lf 91882494649641645491191824) (lf 1089543) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530070) (lf 15435874311) (lf 855785096552530070) (lf 855785096552530070)) (lf 630853) (lf 1044961022799544484))) (node (node (node (lf 368645) (lf 130307900334251) (lf 368645) (lf 368645)) (node (lf 88859811120685952352403462) (lf 3391803) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11658617006051033448476) (lf 128654940913716) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1761367)) (node (node (lf 12147990677) (lf 140203773452495) (lf 12147990677) (lf 12147990677)) (node (lf 3288703013) (lf 3359079) (lf 3288703013) (lf 3288703013)) (node (lf 70922862583841) (lf 131956428636256) (lf 70922862583841) (lf 70922862583841)) (lf 9224371956933029675162)) (node (node (lf 87421711769747) (lf 16846119099) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 12885426181) (lf 12148170899) (lf 12148170899)) (lf 118210990497987) (lf 70925010214945)) (node (node (lf 87046201075363972919820304) (lf 3424531) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953542169) (lf 12214255633) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 131407277777063))) (node (node (node (lf 253959) (lf 132507057873125) (lf 253959) (lf 253959)) (node (lf 26940786663433) (lf 3522881) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058221) (lf 105565599039546) (lf 12685058221) (lf 12685058221)) (lf 122609976533143)) (node (node (lf 100615985504407) (lf 111225898279995991999184944) (lf 100615985504407) (lf 100615985504407)) (node (lf 8707709976289488486564) (lf 3309935) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 106115691389105) (lf 139654083887216) (lf 106115691389105) (lf 106115691389105)) (lf 15101304989)) (node (node (lf 6241394717) (lf 1720444884026638398) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995733) (lf 16107044869) (lf 103915996995733) (lf 103915996995733)) (lf 44535120453641) (lf 1013431976714764448)) (node (node (lf 1306066984232058915) (lf 3195163) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 101717107875993) (lf 15435874321) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 66527500755017))))) (node (node (node (node (node (lf 548869) (lf 62129454227497) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 3522845) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184565) (lf 16107315312) (lf 136902151184565) (lf 136902151184565)) (lf 53331750395977)) (node (node (lf 1433745) (lf 130307900350669) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582308) (lf 3162439) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356244527) (lf 125356808634426) (lf 35738356244527) (lf 35738356244527)) (lf 999917328870719638)) (node (node (lf 118209782210711) (lf 132507192107241) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 3482023) (lf 7449485359) (lf 7449485359)) (lf 106115288670369) (lf 1826911)) (node (node (lf 10805813403) (lf 140204511576254) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 17046741118) (lf 103915996881045) (lf 103915996881045)) (lf 99135754527527676485877768) (lf 15772459235))) (node (node (node (lf 303109) (lf 136904835915945) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3227943) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638710399003) (lf 128653061865496) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072)) (node (node (lf 1450129) (lf 62129856929839) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3211601) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 96114251527134608588390430) (lf 117661166649416) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622509769)) (node (node (lf 84628054144109948558278664) (lf 137454121795762) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16040583343) (lf 3219847) (lf 16040583343) (lf 16040583343)) (lf 1017928977795809475) (lf 105784551419033653416149022)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091763) (lf 12886007872) (lf 105015777091763) (lf 105015777091763)) (lf 8560262142083443769480) (lf 128108474425541))) (node (node (node (lf 79790579942186610048679940) (lf 9150666052579047833768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 3375413) (lf 56627600613411) (lf 56627600613411)) (node (lf 9224218816401005428890) (lf 136350717116456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832787605)) (node (node (lf 29139004465171) (lf 132507192090799) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167038635) (lf 3375457) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551833759) (lf 139652339056726) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784)) (node (node (lf 7969714099905612644488) (lf 136904768684216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 1187973) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 9371954918371161129118)) (node (node (lf 8191210140627843104918) (lf 3195149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558581) (lf 16107233392) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 61029942616103))) (node (node (node (lf 1679505) (lf 1126029664987136170) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3178813) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559227) (lf 105565330604086) (lf 12953559227) (lf 12953559227)) (lf 1540282755513507862)) (node (node (lf 47830433718291) (lf 9372022478413690945710) (lf 47830433718291) (lf 47830433718291)) (node (lf 90673421238059478307651620) (lf 3539303) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 70922862567457) (lf 131956697071716) (lf 70922862567457) (lf 70922862567457)) (lf 53332555816989)) (node (node (lf 120409073901723) (lf 16779149532) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 14362386518) (lf 12550824083) (lf 12550824083)) (lf 118211393151171) (lf 106390194929471083827036192)) (node (node (lf 123705863938201) (lf 3162391) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953443865) (lf 12886089792) (lf 35737953443865) (lf 35737953443865)) (lf 647239) (lf 1044962122311188646)))) (node (node (node (node (lf 1335429) (lf 66528037642313) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 3490079) (lf 15235113123) (lf 15235113123)) (node (lf 106115288604825) (lf 17046839422) (lf 106115288604825) (lf 106115288604825)) (lf 101553310987325458780586000)) (node (node (lf 1695879) (lf 16175177957) (lf 1695879) (lf 1695879)) (node (lf 89464347826477860678565896) (lf 3342663) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356211743) (lf 136351925076026) (lf 35738356211743) (lf 35738356211743)) (lf 53332287348761)) (node (node (lf 7896026205551422750854) (lf 1085498367919587536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468967) (lf 3277173) (lf 7449468967) (lf 7449468967)) (lf 869299194305052832) (lf 53332690034719)) (node (node (lf 10805813397) (lf 70927023808609) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 1187975) (lf 846776247694688404) (lf 846776247694688404)) (lf 128106595147973) (lf 15504007363))) (node (node (node (lf 1351813) (lf 132506789388457) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3408169) (lf 125906229436579) (lf 125906229436579)) (node (lf 1414164371881811994) (lf 98967321215016) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1794259)) (node (node (lf 1812127763) (lf 69826572574799) (lf 1812127763) (lf 1812127763)) (node (lf 32438613270563) (lf 3424599) (lf 32438613270563) (lf 32438613270563)) (node (lf 140200686117051) (lf 126457259802696) (lf 140200686117051) (lf 140200686117051)) (lf 119311441666201)) (node (node (lf 84628054252200188107194376) (lf 204517216649268) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446959) (lf 3408255) (lf 62126769446959) (lf 62126769446959)) (lf 11953832472922519257092) (lf 140202833862871)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091735) (lf 14362402902) (lf 105015777091735) (lf 105015777091735)) (lf 7181393999) (lf 125909316706469))) (node (node (node (lf 6198790635083801870468) (lf 61030211084331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724199971) (lf 3359031) (lf 30239724199971) (lf 30239724199971)) (node (lf 35738222026797) (lf 105565196386356) (lf 35738222026797) (lf 35738222026797)) (lf 14564237461)) (node (node (lf 10268876947) (lf 140203907735759) (lf 10268876947) (lf 10268876947)) (node (lf 129205167022243) (lf 3490145) (lf 129205167022243) (lf 129205167022243)) (node (lf 9371810785588751483038) (lf 128657491050586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 6376087579)) (node (node (lf 1269787) (lf 2056411) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 11275378728) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 53330676293663) (lf 3326221) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953558569) (lf 17046757502) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 1612345848116068390))) (node (node (node (lf 1417373) (lf 62129722712141) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3309887) (lf 127005875298467) (lf 127005875298467)) (node (lf 12685107373) (lf 123157516910646) (lf 12685107373) (lf 12685107373)) (lf 122610110882003)) (node (node (lf 47830836371475) (lf 62129856913489) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218155) (lf 3457387) (lf 15906218155) (lf 15906218155)) (node (lf 96718788228421268288241712) (lf 131956831289446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 14832853197)) (node (node (lf 981886983952629915) (lf 15839494332) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074917) (lf 15033475168) (lf 4094074917) (lf 4094074917)) (lf 7896134315035445444742) (lf 123710025179345)) (node (node (lf 8264866511433774596240) (lf 3375385) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288719541) (lf 14362484822) (lf 106115288719541) (lf 106115288719541)) (lf 7449731143) (lf 62129454243941)))) (node (node (node (node (lf 1597575) (lf 132506789404901) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3277089) (lf 29139809902627) (lf 29139809902627)) (node (lf 7084382990303170461848) (lf 102264782405656) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573325)) (node (node (lf 927837191354318982) (lf 16175177901) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 3457353) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148527) (lf 119859653066816) (lf 34638576148527) (lf 34638576148527)) (lf 66526963769417)) (node (node (lf 31338296188951) (lf 1085498367650955440) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702695) (lf 3375481) (lf 11879702695) (lf 11879702695)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 14832345237) (lf 70927023611969) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930775) (lf 11275395112) (lf 34638441930775) (lf 34638441930775)) (lf 119311039013061) (lf 8634112179769926238370))) (node (node (node (lf 188423) (lf 136905372803273) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3522857) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 109962437656616) (lf 105016045559979) (lf 105016045559979)) (lf 14430134467)) (node (node (lf 12013707411) (lf 61030076833839) (lf 12013707411) (lf 12013707411)) (node (lf 58827831861283) (lf 3359067) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200686117039) (lf 139651399532616) (lf 140200686117039) (lf 140200686117039)) (lf 15101272217)) (node (node (lf 119307817394327) (lf 8121032761) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446953) (lf 3539327) (lf 62126769446953) (lf 62126769446953)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 105015642742935) (lf 15033491552) (lf 105015642742935) (lf 105015642742935)) (lf 1486246157188956226) (lf 130307497435301))) (node (node (node (lf 368657) (lf 131407546245347) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 3506487) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738221977645) (lf 123157382692916) (lf 35738221977645) (lf 35738221977645)) (lf 118761350267028)) (node (node (lf 99516339658901) (lf 131407411994799) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064422562) (lf 3391845) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738356260897) (lf 125359358771296) (lf 35738356260897) (lf 35738356260897)) (lf 122610245066907)) (node (node (lf 50031738707987) (lf 17114816699) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282405043) (lf 12214902838) (lf 12282405043) (lf 12282405043)) (lf 98531217785703672605851654) (lf 53332555800609)) (node (node (lf 53330676293657) (lf 3260687) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279136297) (lf 11275477032) (lf 66524279136297) (lf 66524279136297)) (lf 15906480325) (lf 128108608643271))) (node (node (node (lf 253969) (lf 62129722662957) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 3440961) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 131953610063926) (lf 12953559221) (lf 12953559221)) (lf 122610110881943)) (node (node (lf 84023517546408279781031942) (lf 62129722499121) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992677) (lf 3309933) (lf 12684992677) (lf 12684992677)) (node (lf 96718788228420168508112928) (lf 136355146301546) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 14832853149)) (node (node (lf 2214830107) (lf 1720445434923302974) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740197) (lf 15436128358) (lf 101716973740197) (lf 101716973740197)) (lf 1646665) (lf 123709890896033)) (node (node (lf 1335331) (lf 3490073) (lf 1335331) (lf 1335331)) (node (lf 106115288719529) (lf 15033573472) (lf 106115288719529) (lf 106115288719529)) (lf 16040730831) (lf 66528037642343)))) (node (node (node (node (lf 873787397950718084) (lf 136905372803303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3227941) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405433495704) (lf 119856968712216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178579145)) (node (node (lf 401425) (lf 1957999) (lf 401425) (lf 401425)) (node (lf 128105521160357) (lf 3195211) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823216705567) (lf 128655746220096) (lf 69823216705567) (lf 69823216705567)) (lf 15101272279)) (node (node (lf 48929945329673) (lf 2056371) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226795) (lf 3473785) (lf 12819226795) (lf 12819226795)) (lf 14161584323) (lf 69825364451407)) (node (node (lf 2214846491) (lf 70926084087873) (lf 2214846491) (lf 2214846491)) (node (lf 1396149973103861782) (lf 12214919222) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8560262142083443769540) (lf 59930162274341))) (node (node (node (lf 1237127) (lf 9150666052579048063176) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 3457325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7010609527555859234970) (lf 125355600674856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14832836819)) (node (node (lf 12013756563) (lf 69826438291503) (lf 12013756563) (lf 12013756563)) (node (lf 102816082665643) (lf 3539291) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866551) (lf 126458199326806) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930377)) (node (node (lf 101715094446217) (lf 16712007896) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783085) (lf 1106053) (lf 106114751783085) (lf 106114751783085)) (lf 15369576645) (lf 140202699579551)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (node (lf 828762948696850582) (lf 15436144742) (lf 828762948696850582) (lf 828762948696850582)) (lf 761933) (lf 1062975421309026468))) (node (node (node (lf 630789) (lf 1126030764565946594) (lf 630789) (lf 630789)) (node (lf 96218610196643) (lf 3440955) (lf 96218610196643) (lf 96218610196643)) (node (lf 11658630518499183001628) (lf 131953475846196) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 52232775721031)) (node (node (lf 6641530511650192507012) (lf 140203773452463) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094042157) (lf 3408231) (lf 4094042157) (lf 4094042157)) (node (lf 35738222010417) (lf 136354475212896) (lf 35738222010417) (lf 35738222010417)) (lf 1126020867820241050)) (node (node (lf 102814874558611) (lf 16846266589) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550856883) (lf 12885991488) (lf 12550856883) (lf 12550856883)) (lf 127007083520195) (lf 106390194929471084095537232)) (node (node (lf 106113677910169) (lf 3490067) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023605) (lf 12215001142) (lf 66524816023605) (lf 66524816023605)) (lf 663631) (lf 128108608413863))) (node (node (node (lf 385055) (lf 16175177963) (lf 385055) (lf 385055)) (node (lf 57727649128487) (lf 3547567) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058205) (lf 109963645616186) (lf 12685058205) (lf 12685058205)) (lf 999917878962176198)) (node (node (lf 118208171548823) (lf 111225344864161882050265136) (lf 118208171548823) (lf 118208171548823)) (node (lf 1433647) (lf 3375473) (lf 1433647) (lf 1433647)) (node (lf 106115691389089) (lf 139654620758136) (lf 106115691389089) (lf 106115691389089)) (lf 15101305037)) (node (node (lf 4093878293) (lf 140204578824415) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 16107217008) (lf 99517816152213) (lf 99517816152213)) (lf 99135754527527676485877828) (lf 1013431976714698912)) (node (node (lf 11208532131) (lf 3244315) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297257) (lf 15436226662) (lf 136901614297257) (lf 136901614297257)) (lf 1071978771065200838) (lf 66527500754985))))) (node (node (node (node (node (lf 286739) (lf 66527500738633) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3359007) (lf 12013854883) (lf 12013854883)) (node (lf 101716973658265) (lf 16643981329) (lf 101716973658265) (lf 101716973658265)) (lf 62127843418185)) (node (node (lf 1695889) (lf 130307900350637) (lf 1695889) (lf 1695889)) (node (lf 89464347790445215167578120) (lf 3211591) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356244511) (lf 126456320278586) (lf 35738356244511) (lf 35738356244511)) (lf 1777753)) (node (node (lf 6715326495144419672198) (lf 132507192107217) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 3506545) (lf 3154468903) (lf 3154468903)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 10537361557) (lf 140203706269886) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 139271) (lf 846777897163571364) (lf 846777897163571364)) (lf 99135754527527676485861384) (lf 15369789635))) (node (node (node (lf 565253) (lf 128108608430249) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3260711) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064422427) (lf 131951596797976) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906966672)) (node (node (lf 1712273) (lf 69826572574823) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3342673) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691405495) (lf 119860189937736) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930391)) (node (node (lf 84628054252200188107210772) (lf 991333) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1450033) (lf 3416479) (lf 1450033) (lf 1450033)) (lf 1613893) (lf 123710025195735)) (node (node (lf 4228112411) (lf 3227907) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957927) (lf 13422362631) (lf 101717107957927) (lf 101717107957927)) (lf 8560262142083443753096) (lf 128108474425509))) (node (node (node (lf 79791760533807327459983364) (lf 9150666052578913616040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 3391797) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227823600260169882) (lf 139649252048936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14161584277)) (node (node (lf 29139004497941) (lf 140203907735783) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082649251) (lf 3408225) (lf 102816082649251) (lf 102816082649251)) (node (lf 7084410014100092207262) (lf 123159932829786) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1794139)) (node (node (lf 7969822186296669536392) (lf 136904768684216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 10200743941) (lf 132503030833321) (lf 132503030833321)) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 1318945) (lf 3244301) (lf 1318945) (lf 1318945)) (node (lf 31339772813353) (lf 16643981319) (lf 31339772813353) (lf 31339772813353)) (lf 6241755205) (lf 61029808136231))) (node (node (node (lf 1286277) (lf 1126030764498763946) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3277117) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399665325) (lf 109963377180726) (lf 103916399665325) (lf 103916399665325)) (lf 1540279456911376406)) (node (node (lf 30238650343447) (lf 1974385) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390292645) (lf 3359083) (lf 97318390292645) (lf 97318390292645)) (node (lf 35737953509409) (lf 136354743648356) (lf 35737953509409) (lf 35737953509409)) (lf 1567303803656044572)) (node (node (lf 120409073868947) (lf 16779149500) (lf 120409073868947) (lf 120409073868947)) (node (lf 6863008549520194945170) (lf 14630469637) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127007486173379) (lf 106390194929469984315408416)) (node (node (lf 123708011454621) (lf 3211543) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524816023593) (lf 13422362641) (lf 66524816023593) (lf 66524816023593)) (lf 778319) (lf 1071984270166769830)))) (node (node (node (node (lf 1597573) (lf 66528037642281) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3522847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136902151184553) (lf 92369177608216) (lf 136902151184553) (lf 136902151184553)) (lf 101553901283135817486237712)) (node (node (lf 1433759) (lf 132507057823949) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 3375433) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956087) (lf 139650460008506) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882121)) (node (node (lf 1253401) (lf 1085498367919587504) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 3309941) (lf 7449600047) (lf 7449600047)) (lf 869299194036617376) (lf 69825498701911)) (node (node (lf 12684894365) (lf 70927023808577) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 10200743943) (lf 846777897163456660) (lf 846777897163456660)) (lf 119311039013063) (lf 15504007331))) (node (node (node (lf 1613957) (lf 136904835899593) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3424553) (lf 99517413531813) (lf 99517413531813)) (node (lf 1414163272302936090) (lf 100066832859176) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1728707)) (node (node (lf 1234000593027235859) (lf 69826572574767) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 58826892337187) (lf 3473751) (lf 58826892337187) (lf 58826892337187)) (node (lf 106115691372719) (lf 128656283091016) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043033)) (node (node (lf 88520954929301) (lf 2039929) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 3441023) (lf 35737416605737) (lf 35737416605737)) (lf 11953940561512599404548) (lf 123710025162911)) (node (node (lf 86441664369572614550798358) (lf 3326211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107859607) (lf 14630469639) (lf 101717107859607) (lf 101717107859607)) (lf 7181393987) (lf 130307766132933))) (node (node (node (lf 7379382255801213173892) (lf 7315742763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003266595) (lf 3408183) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738222026781) (lf 109963242962996) (lf 35738222026781) (lf 35738222026781)) (lf 14832672917)) (node (node (lf 99516339626131) (lf 140203907735727) (lf 99516339626131) (lf 99516339626131)) (node (lf 837765199746654370) (lf 3514795) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9371810785588483047582) (lf 131956025983066) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1558297154291458074)) (node (node (lf 50029859676187) (lf 2056379) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855234388183685070992) (lf 12080021509) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 35736342732825) (lf 3162383) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558553) (lf 10200743953) (lf 35737953558553) (lf 35737953558553)) (lf 14832771277) (lf 13208364209916567142438))) (node (node (node (lf 1679517) (lf 62129722712109) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3350935) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107357) (lf 125356540198966) (lf 12685107357) (lf 12685107357)) (lf 119311441748167)) (node (node (lf 47832446984211) (lf 62129856913457) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 3539307) (lf 11879686309) (lf 11879686309)) (node (lf 96718788228421268288241696) (lf 136354877866086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1810651)) (node (node (lf 981886983818403986) (lf 2089087) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3557072917) (lf 15301640197) (lf 3557072917) (lf 3557072917)) (lf 8486430125394151096454) (lf 123710025179297)) (node (node (lf 8265006124671624773776) (lf 3408153) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107974313) (lf 14630469649) (lf 101717107974313) (lf 101717107974313)) (lf 7449862223) (lf 66527500755045)))) (node (node (node (node (lf 1335443) (lf 136904835916005) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3391779) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150449853405433594024) (lf 105563317338136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321)) (node (node (lf 1187857) (lf 15906676941) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 3490121) (lf 128105521160359) (lf 128105521160359)) (node (lf 34638576148511) (lf 123158187999296) (lf 34638576148511) (lf 34638576148511)) (lf 53332287234073)) (node (node (lf 48930482233367) (lf 1085497268139327664) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819243183) (lf 3408249) (lf 12819243183) (lf 12819243183)) (lf 565315) (lf 52232909938767)) (node (node (lf 14832607389) (lf 70926621089889) (lf 14832607389) (lf 14832607389)) (node (lf 31339772698647) (lf 12080021511) (lf 31339772698647) (lf 31339772698647)) (lf 128107132035269) (lf 1876069))) (node (node (node (lf 319495) (lf 136905372803241) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3162411) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399648939) (lf 117659019165736) (lf 103916399648939) (lf 103916399648939)) (lf 14430134419)) (node (node (lf 10403111059) (lf 69826438324303) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 3391835) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200686117023) (lf 119861129461846) (lf 140200686117023) (lf 140200686117023)) (lf 16711885001)) (node (node (lf 119309428007063) (lf 8120901689) (lf 119309428007063) (lf 119309428007063)) (node (lf 91880723694654925561987088) (lf 57349) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15369543875) (lf 140202699612367)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (node (lf 7010591510958326464662) (lf 15301640199) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1679437) (lf 1062977070778040516))) (node (node (node (lf 630801) (lf 138004750246123) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 3522871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221977629) (lf 125356405981236) (lf 35738221977629) (lf 35738221977629)) (lf 120960373522580)) (node (node (lf 10537345173) (lf 140203773485263) (lf 10537345173) (lf 10537345173)) (node (lf 1417261) (lf 3424613) (lf 1417261) (lf 1417261)) (node (lf 35738356228129) (lf 126458870415456) (lf 35738356228129) (lf 35738356228129)) (lf 1126021967399051474)) (node (node (lf 10404224882845128286226) (lf 16846250203) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 12482723845) (lf 12550840499) (lf 12550840499)) (lf 98531217821735768159698950) (lf 70925010313297)) (node (node (lf 87045020344130017658339344) (lf 3293455) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279136281) (lf 12080021521) (lf 66524279136281) (lf 66524279136281)) (lf 15906611405) (lf 128108608643239))) (node (node (node (lf 385041) (lf 13429720636300764741676) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 3473729) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 136351656640566) (lf 12953559213) (lf 12953559213)) (lf 122609976631495)) (node (node (lf 100615582834835) (lf 62129454063665) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218149) (lf 3342701) (lf 15906218149) (lf 15906218149)) (node (lf 106115691421881) (lf 139653681234026) (lf 106115691421881) (lf 106115691421881)) (lf 15101305037)) (node (node (lf 6241361947) (lf 14093889002892771967038) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740181) (lf 15704342533) (lf 101716973740181) (lf 101716973740181)) (lf 44535120453701) (lf 1013431976714764496)) (node (node (lf 2617548835) (lf 3522841) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719513) (lf 15301640209) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 62129454243913)))) (node (node (node (node (lf 1089541) (lf 132506789404873) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3309861) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9150449853405299277976) (lf 123155503644696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353741)) (node (node (lf 663569) (lf 62129856929895) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3260747) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216672815) (lf 131954281152576) (lf 69823216672815) (lf 69823216672815)) (lf 14564384969)) (node (node (lf 31338296188937) (lf 1859795) (lf 31338296188937) (lf 31338296188937)) (node (lf 16040452267) (lf 3506553) (lf 16040452267) (lf 16040452267)) (lf 15235326147) (lf 69825364451359)) (node (node (lf 2214846487) (lf 3162371) (lf 2214846487) (lf 2214846487)) (node (lf 1396146674501730326) (lf 12482723847) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7969930299079227113608) (lf 6778560549))) (node (node (node (lf 1368199) (lf 9150666052579048063144) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 3522863) (lf 1368103) (lf 1368103)) (node (lf 9224227824150620029098) (lf 126455112319016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14564352197)) (node (node (lf 14161240211) (lf 110620845065368920025317422) (lf 14161240211) (lf 14161240211)) (node (lf 129204361732267) (lf 3178845) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866543) (lf 128657222615126) (lf 140200551866543) (lf 140200551866543)) (lf 123709622395033)) (node (node (lf 119307280490633) (lf 16712007864) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 139269) (lf 132503030849709) (lf 132503030849709)) (lf 15369609413) (lf 9371954918371161194702)) (node (node (lf 12819095703) (lf 3178761) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552431766) (lf 15704342535) (lf 855785096552431766) (lf 855785096552431766)) (lf 893005) (lf 1062977070777794724))) (node (node (node (lf 9887797121271134814212) (lf 9224444023324234498218) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3473723) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557187765) (lf 136351522422836) (lf 106115557187765) (lf 106115557187765)) (lf 52232641372183)) (node (node (lf 1237015) (lf 8855513644349823500462) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 3424615) (lf 7315267629) (lf 7315267629)) (node (lf 35738222010401) (lf 139653010145376) (lf 35738222010401) (lf 35738222010401)) (lf 1126021967331868826)) (node (node (lf 120407060603027) (lf 16846266557) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388643) (lf 13422362629) (lf 12282388643) (lf 12282388643)) (lf 118211393167559) (lf 106389051217826615441096736)) (node (node (lf 123705863954585) (lf 3178773) (lf 123705863954585) (lf 123705863954585)) (node (lf 31339638497305) (lf 12482723857) (lf 31339638497305) (lf 31339638497305)) (lf 5436465223) (lf 131407143297191))) (node (node (node (lf 647215) (lf 132507057873101) (lf 647215) (lf 647215)) (node (lf 57727112241161) (lf 3178821) (lf 57727112241161) (lf 57727112241161)) (node (lf 7084401006900703232156) (lf 117660227125306) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 999917878962176150)) (node (node (lf 118209782161559) (lf 111225898279995991998988336) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719403) (lf 3408241) (lf 3288719403) (lf 3288719403)) (lf 106115691323553) (lf 15101304989)) (node (node (lf 6241361941) (lf 140203773386943) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447589) (lf 16643981317) (lf 103916265447589) (lf 103916265447589)) (lf 99135164195684672269221896) (lf 1013431976446263456)) (node (node (lf 11476967587) (lf 3277083) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297241) (lf 15704342545) (lf 136901614297241) (lf 136901614297241)) (lf 1712209) (lf 57731273269289))))))
set_option maxRecDepth 524288 in
private def p1544199 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a5a3a8c247022e04540d280590002364454a89b7163a24a449c8b4f09d236644938b5b13422dbc23a89f902b216b45bb842791060ade4a5896684fb08fc183827d0ea2092c15b87eb0ffe1ff45af8b7f076f1adc49e42b796a6069415b8427022e045406f8059167e00940118021166e0a345158a2d146226f44d989b715522b6c5238b1d06e22d3c1aa8da516fe24e44938b6f1b9a373c04089cf134228446e98b5b03b60fb44c683b709662e0a6e9c1d5131e26645b58b8316f61be46e8c949111a25926e7c5510cc217bc3e44dcd834a016c02c8b3f0006000459b80f513ce37344f4475184fa069418382b7084e10a402d8059167e000c0008b370ea2096c5118a251b9b26944d489fb1472274c6cb81589b9725ec6dacaad16362cba3a8cb73047e045c08a81c701be2d0459c805d167e009c012802300422cdc0758b631b2a1fac6d98b7f1b262d7c405881116de2dec3c187e30fca227446388cb0a862e0c3a888c9012a2ca44de8a45151e0dc42bf8b4f1b6a02044e789a1154618440ea8b5b1b93101449f475192e625ec3a88dbf927a1a9c5b54db58bfe18045b586a70e5e1dfa6d9c7eb1012204c5b78b5f0f06158c3f24d9596c62dcc59f8027004a00840028b37051a28cc4dc8a971b5e2d7c6c885830102155c4e98a3b96262a2213ec1a5060e0adc213823f022e045406f8059004e00940118021000209f451d81591b2a2d4c6da8b631b6636ec4de8aa90e2e36fc5bf8da5169e0dc44958a4716de26cc5488dc51b8f2d7c2a685829b8b1adc6e1c82f127936fe59f8b370102273c4d08aa312522d3c1aa8d9912722c744db8a95124e2dbc6df83bc9b8322c44b94dbf80ba2cfc013802107da2d6c0ea833516d62dec30886f9111a161c4b6896516be0dfc48c8dbd8a7a1ef238bc7170aa219826ddc327038e00940118a45162a0dc45a78da516fe24e42748b5b1b730fb46cf4db3860e016c59f8003166e096c5118db3144936de4958b6e9b6b0c1c02d8b3f0006000459b865b01ea279c4f48db3934a26a451c89d31b2f0ae42d680809b2b01640d28001060e0adc2138a3b02b209f4214823f022e045406f8b3f004e00840028b3701d6092c5b18b731b2a2dfc6cb8081139e274c4d089a91b322a2449c8557163a26dc54a85831b632d7c6d7c5631b5b18ac34f86809b2f03ac5b1824b16e609f4183823f022e045406f805b000616b45bb82b90f1628dc4d08d9912722c5458e89bd136e2ca454a8d9116be158c6cb87e912ea23445c14dab918e24526cbc7050e121a0c3528b6a9b2b2d8c5b98327056e109c0e38b3f004e00940118021000a2cdc6c98b5f1b2e02044e989a91512155c6ca85829b471c146c24d97864e071c01280231b22365654889b3148e0dc45a78da91b45364601380211b2928ee13e8307047e045c08a80df00b62cfc0018b3713f227ec4ff89a1134a26b44e889e7144628ec04082b91b2e2d3c6c88b531b1e2b6c4de8b151b4a2dfc6cc89389b4b0d541f983bc9b2309f411f8117022a037c013802101d6092c5b18b731b222d7c6d28b7f1b3224e458e89b7152a36526d2cda51b53075419a8b6b16f61a9c6d3c81d1279369619381c71b472d6c6d0c4051b3f11d42884d91948228442b18d9316fe366449c8b15163226f44da8b291602367c19a8d9116f6227440f87e69b3f016c02c8b3f16b6076c19d8603114623e46958869170636764a48d9b88ea259a6ccca411422016c02c8b3f09d2076c4cb833a9b2f08fc08b811501be009c012802300420dc45228a47137a26cc56d8a911b1e03ac1258b6316e624a45bf8d9316be36562c185df0b0d364e2b188230d561f9448f86809b2307542748b6b1a561a945c1872d0d05363e0018001166e03d412d855111661f2215bc05b00b2000c0008157056e27fc57c8a3a9b1b2cac56d4d8b8ba601ca6c4c6c11281361e29f864d071a11cc23880729b0b18ac350867e9b070bfc15b4d818f761ee42ea889100e535ce2fc8d729aff23742fc80949afb0b344334d7b90d6214a6bcc261104a1f926bbc325119202526bac8c110cd2b9e5958ae69ae70c9404a4d718f1e00726b7c2ed00e535b644f8cd69ad70a146b4cadb1acf2cac5154d65857a110a6b1c4c1097e02526b0c7891249357e46689809abb03c40778d549ab70e6c3e58d5994a6355e5828ae09aab09441298d279a4e00226a9c0eb07393546125839a9a9f216c4924d4d8f1624926a5c7bd0f6e20c411b4d498de601ca6a3c46f1a6135161b183650039350e4e889c580be26944e24d41913e1f2a4cfc99f001134fe3c88793003934f6004805f133e2c8c4e14d3b873634e658a8d379656293269ac0810c1a273c5918aa29a672b6c3e44d31911622240394d2f86ae117c2204d2d92423462695c49912e534a62b1867c9a4f02044d18b2513a134964e880809a472cac58a4d218c6a18dc00e4d1f84c21f9268ec0ff0d01346e2b18d1984ce1f9268bc22d06b60df400e85370ca9345606c86549a271fd44008cd70f063352688cc590fea3172687c3dd18c934361f38c2e9a17036c06c807317a22f741e78be49a13342465c869519493426345868f1951341e6828c6507ba3122682c3cb07a23132681cd0319ce33bc3f68cf89a07340c67087f519c9340e3f7880119d9340665d868b19a933fe0b4800b00e5) (ReplayFast.packedGroup 6 0x20dc5c18b7b132225d2712c35507de0ef2150cb6304fa2d2c08b8115034a037c1cc82a116fe386c4188b6f1c4a38845b54e2583aa2d6c2078e238d422502710c6a712562d3c70fc409128138762a186809c37363c5ad8e19881e24fa709c2b9151d36fe20489429b1f07546df4a418d4e24f2150cb4b16c6043c15081d516d6363c11f8a41124e2dbc7098e17967218ac34e86f90cfe1a04395856f1c2b14dc3284e1396c6249c5b78e1183aa380c5b54e0f913e21da706c31f0129380e352862b1c0314f46fbc6f90ca129066d78b5f1482009c01087e50fc6150c2c18a95136e2c7449c898f13322e0c4638b7a9b1f009c0108e0116e6249c5b78833105a2d7c5bd899915e224e45c18b1d0e5a26dc54a85830a8618ac3424af19316229c49c8973066f2c5415ccb2b16510a865ad8b4b047e016400082a102ae27ec4d289d115122cfc59b82b91c0202041298b7285432d6c5a5823f05420cdc544cb411672007c493892911662dbc5a7804f046610047014a418f0637fa459c92712522dbc5a7823308020a9219bcb4b00b6016459f8b37057238045b982530102273c4d08a111482299457881db066e017402d8059124e24a45b7845d106620b4706842b16be2dec43b8a63132e182c48189bb16110ae67008b731b1e249c5af8b6f0a9636444168a8f16f626f44548d3285432d6c5b18b4b047e2d0459c805b00b22cfc00f800500062cdc1838929169e10046fb88b30102273c4e889d3134226944d48a111472289454481db0572095c4938b6f0466383415082a50696013c5bd8575132e227c2a989390f92363458a4e0d906620b45af8b7b132e182c44f89391202382e58c8e0996362c02459cb5b169624a45a78401116626f45478d9116be249c5b782331066380e29e84750f7624841c34d8f906637fa459cadb16b62d2c4948b4f08020c1c4598e091c06363c5bb4e0996b62d2c11f8b411672016459f801f00062cdc12b8b73144236bc4d0804f16be28441538d9103b60d2c54a8b7b136e265c703cb1d127122ce7008b73124e380c5b78b77106622cc5af8e058a961f22701c92716de220c15bc475056d380640d8dff924e2dba6feca951bf72c1458e4df796b62d2c20081c7064e367a6c7c8b315b61f242a1854b1b5a2d7a13ec0df04fa1fac6c780eb16a637dc6fd8b7e9adf25a422289670dfe175c6b74dfb9bb62d6c0ea8b6b1bf31acc49e4df796a61fac11f81c716822ce440787fd1012204c5bd8b7316de2d7c3c187e50fc615742b088cb012a37cc1e084b116b607545b586210df237d635887809be72ce400f836106be00726f8cb3f00062cdc040825b13a6378e5898a249b1f09f46c78b629bbf10ac2258b5b1bb70fe449f4db38ffe2d7c355893c9b1f08fc19d8b7f0b6b1fac272c6a112790cee3fe8db316e509f613e8277047e045c08a81c7034a037c02c8b3f004a008c0108001166e0cec0758b530b6a2dfc6d28b4f1b1e0a345158a2d137a26cc5948a471b762d5c0ab835d1b3227ec1de83c10bb626941fc8481097a27445ad8b8301020c341b884e512e536ee6d28b4f1682009401183710892112c4958b5b16de0fe454f83bd127e024c288891d1052259c44c834e9b1f08fc5a98de30602016459f8001166e377c04089d1134a27ec0ab8ddb1b1e36ea6f0c9bd14b1377e2ed8d991bc22d5a6ccc35d1bde0f0254fcb4116720fe41df84b1095e02522dac33b01d62d4c11f8117022a037c01280211bbe0cec0758117022a069402c8b3f0006000459b8301153e055c4fc89fb134226946cc89d1144624e4040825b162a26f42da4def96822ce425d84b901292a7e19d80eb04fa045c08a8a9e9bcb24a45a74a9f953e136427184e912722c546c7c9bd14b210aa54fcb53047e037c5ad8929169e0d543a8c3ed077916d618081a500ba0164002800115522b6c38b815913f627fc4d289ad13ce288c54f8d8f0b690cee13e823f022e04540d280df00b200940108001166e2d8c3a88b5301ea27944f389e913d626844d289a9135a27ec4e98a271516055c0ac833b16fe36945a78ded148e26cc5168de5051937b6012802306e2112c6f5cb5b1bd31a846f3c3f91281379611f8de19bb636ec4de8de11bc7120426c83bf07f22d6a6edc327038e376a6f0c327038e29642158ddb8892138c5ad83f90a210cee5a9823f167e00940108b371bb60924040833b1bbf0a3451889b7163a24a449c8b4f124e0d545b783bd1ba60fb45ad433b948228446cc8939162a2c644de89b514b22b2419d84d91bbd0cee02d8059167e076c19d87090c061b2c3ae4ddf89c610aa6eec53d0b4d376e5b18027004a00840028003166e2dcc12d8daf00fe0c045af8557051a37662c18d959b9a28ca3a8cb6304fa08fc08b8115034a037c1cc824b048e2dcc6ca875116fe364c5af832716c62dcc0e38059167e009c010800500022cdc6ed808113a2274c4d289a913f62a240ab85570b062a3c4de8a591bb210aa6edc327038e00940118d91151e2a444de89b314b2291c6ed842b06e22d5c5a78da916b6117c20285109bb70c9c0e38dd98892138c5ad8511080a2d3c4958b6f1baf1a846eac81712791d4606f81a5022a045c123824b1b2a2dcc5b18daf16be1d4459f80270042001459b8081139e274c4d089a91b322a2449c8557163e373e2c18dcd9372)) (q (ReplayFast.packedGroup 6 0x11e423b873b127a1a04039882f102e15bc38085330ca1390e2028e229c230014240814d01be249c4948b6f169e38445ad84751c822e0c6978b5709321d6c5a94d2f929e34ba720cb41003e252471ec96912ce38be38087031c3722640394e1196c6037c0ea88e916d6377c5c14da9904a3862173c40506ae117c6978507087a0e1c4ac82e7062607fc168459196c6071c06f8b41167207545b588e9170638f42c848e9834a01640008b370912123c0ab80f513f62c944f345b5918e260a13ec70112c900165b1807f022a069406f805900022cdc0028b7f04fa2dcc4748b4b0b6a0e6c5a980f513ce26944fd81571b522d6c1fc8e1b169e24ac7084e1b96822ce400f8da50eb609bc13684b11a4202542b586a10d0137ae3c188170fc136a621081c71682009401084d303aa36a45b582831c7a39045168b4f1366291c6f645b5949a26f451585b4953f243c4468b6e8b6b23a45a58025004216d414448e9904a386a13ec00516fe2d8c03f8117022a069406f805900022cdc4748b5301ea27944f389e9134226944d48a1113f6274c0ab815904fa2d2c54f8b6b03aa37aa54fc02500421a9c7238b4f1bda291c4d98a2d127a1fac144427d88422d8c3e0827d17062d0459c8059167e0ff47178b5b03b61c2c72185db11762a7c4bd8263165202544de84b1148a1d6c6f68b4e9c872cfc59b8081117a25ec59789b515be1f2c3f5893e9c5f0ff426981d516d61a9c72189431c432d3c6c7c8311b6d23a60128021073629344de8a2b11d22d2c4d6828891d30e6c52989b715c229344de8ad3151e009c01280211c5e1f2c6c78b5b081e24fc41d8831106e2d7c5b78b7b0b0e23a43d04d8f83aa363c5b588311c422dba722c6a1128509f613e8e449c930c141414e418d4e2ce400f83551b4a0fcc1dd826f04da3902723c3f31281359e6b38b289c8b071c59c859116d607545ad83f909660eec1df850f06be0c5413945918d4e1cb43bf867f0d0618d42f8893d0b2215ba721c6a707fa2ce400f83551b4a0eec131825f1c83133471fcd210e5e19fa13ec3fd038e2ce413e8b6b03aa2d6c25983bf0a1e0a5449f4e3d8d4e1cb43bf86830ef617c42b185cf127a20743124e1196de1a846d9c81712852a2e35089eb8c561a024d6c7eb1b6509f6353872d0efe19fc34185f10c6a24f441d856e800b2d8c03f8117022a069406f8059167e000459b827d16a603d44f289e713d626844d289ad142227ec5458159000a2dcc49389291c6e2dbc5a78b4b0f0618ac1aa8e11124a26f44a48b29170638a40ed8e3b931a38e638589749c5318ac0ea898f1c522daa70bc7050cfd1d6e1aa83ed077500165b18027004a00840028b370f8238dc5a58e110ffa26f4144892715b628c45198b6f0f961f344db89b90a8617b458e8a971b5a154c49c8e170b0e1d6c5b54e3796822ce400f892712522dbc5a7835507de3894119825f070e0e2c23d847d01a601cc00e853f112e1e1c3de4e35851238ac515427d84fa2d2c7088e2b937a29341cd4dfb9bf628c2708c025004228ac1448db18ffa204c6d88b728543263c5c1427d96822ce400f839b149a29444de89b5162a2cbc13e87eb054238445b982611a4238ac5ad892712522dbc5a787830466100423a87b9071e225c44c80db00e538ce1a585109c5707545b58ddf1706263c714c9750e0a289a708c27d0fd61fd43f787fb16f62dbc5af8929169e14f4119888d0f7d0a8613e87eb021e0a845b98e2903aa2dac6ef8b83131e249c5b7878312e637ce44e87e29bbf1cb43158a278d3a19fa150c27d0fd6384213ec1c71682007c4948939169e249c5b782331ba62d6c23a8401070e14441c7891d068a036c4b38259912e01ca03fc0df034a045408b827d00fe03ac15087eb16a62d2c12c8b7f144b0ff449f425984fa01fc0758b53169608fc06f82589447112c21542a196a62d2c11f81c7004a008c1508b7f07fa36941de83bf169e24741ae848116ae28941b88a4713662a445138a2316e5289e6f980270042209469685430aba160c5af4a259682007c224844b16b6259c4b485110bae0d1438180729447016459f80250046000c0008b3706e229144de8a59155210ac1838255144628944d289a913f6274c0ac871701010a865a98b4b047e09664948e25169d01fe13e8b4b047e04540d280df00b2000c0008b3716c60a843f5807f16a603d44f389eb1c4a26944d68b4f13f6289c0ab825504b20c2c1838e2b16fe37b452289bd14b2377a03fc2a116c609f45a58117034a037c1c8839900fe38bc5bf4e31881e0d2c1534e2f8fd6386a716c73d04af233c04a407f8fd62d2c11f810f1c5601fc71441c5911a245a03fcb73038e07545b5807f123e1e0c5b7880716be158c352868080ff2dac2698b730fd608fc0a68b411672017402c8b3f004e00840018001166e1f943f185430ac615ac44e8b5f101a2dec46588c7012a2e0c397898f038a25cc2648b29084226f40ab8a8f13f227ec2bf89a1134a2a8c511861100fe095a715c7eb047e384608787ef0ff62dbc5af8e111c532a245ad4e2788ee01ca150cb6304fa2d2c11f8115034a037c02c8b3f0006000459b82a116a603d44f289e713d626844d289ad142227ec513815704aa0c2c1838e25169e24a45bf83fd1bda0efc52289bd14b22ca4215844b16b6076c6ed84b31b46) (ReplayFast.packedGroup 6 0x3aa675a8b7f1d522dac11f8b411672007c75b804f0676262c5bd892712522dbc5a7888d0df222ce23a896c867724e43f5833b11662d2a754c98d1d513ade75c898d1d6d3aee393867e9d733aa475bceb316d53ad63508eae9cff1aac73f4eb19d6239ec5bf4eb3924e380c5b74eb18d0e3abe4a0893d080a103c5a78b4b04962dcc40b8db69d1b1a1c3158ddf0d022dac2b18e8c9b4700146d18e2b07860f5c7118b7e9cef2c9c56a4da381be1a1c08d8e3516fe368c73b8b829b471a1c71a8b7f1262368a756c89500e5368e3158da29c6b00940108941127a103c3f58e3516953aae69b8a2a9d53016459f8001166e25d44b987130e160c347104ea7825a3a9658f8e93959e27d2740c97516be373c5994e2b804600840968e2b13d9368e749867e80ff2d4c5b18005034a053406f8b411672016459f801f00022cdc03f8da31d021204474848b09062e0c5ab815712aa27ec4d289d10102176c4c189850e5a1cf45b580950d2e0c7c5af84471b5a156c6a24e8196a63a045b14ea3927a20d44118e9116f62dcc750c8a712e53a061e78e811706393e73b8b7f0d0e00940108ddf127a2dac3f5869716be20d441d8b7b1696267414483351462393c2794e8189a63a847408b7e9d431a1c1e78e9c9d3f20d449e4e9d96723614315893d0e0a1a042fb8e9112ea3a6e4c9899516f62dac41a881d0df215bc28d86509d3314f43dd4e978ac61a0a74ac8b10fa13a4e38289751d232cbc4da8a5107353a3e5268e8b965629c26d1cb6300fe2d4c06f83991d16368c5bf4d959b0a250449e87051cc636526ccc6871b3139fe73f893c9d1b1a5c5af4da38d0e368c5c18d99927a39fc5af86971b3139fe11f8d931cfd3a2e2698e809d1326d458c4e878c5619fa742cb191d072c6c53a4da38d0e0f3c2698e8116fe24f44a08d95137a2ca473e8b7b1326368a73ec81d106e39f45b94d9594563652740c687021e2d0434c869b16d62d7c31586f90ca2194c3158dad0cfe16243978781031a07aa73fcb73107639f61258b4a9b47368c4ba4e7b8d0e1a6434d8b6b16be18ac37c86510a7a37fa73cc83b1b7d39de34c8d999bbe2daa03fcb53079e00140118021025a27b44de8a4d00fe12041cd84811b3139d64ba85ef12e536664fa89b9163e27c44da8a7513da26f45948e7517060a3c6cc4e7593e226d453a8e731b332dfc3508d989ce725247178e71933639661738b6a9c5f2d0400f84ef0892249c4b389691c5e2dba03fc9f1136a2b244f689bd149a396403f4e6f92aa110203fc07f170639b6247839a9cb306941cc8e589cd7246c33f4e5993ea26e458f89f1136a2b2453a89ed137a2ca402c8b3f00022cdc03f8b83051e2dfc6cc86a716d62654279897512e60c042f7870b1c4302040ac89d1164a27ea6ccc9f3136e28c44a0893d1b2b23bc5a584091c412a7e6db8b4e91df1fac012802104960a345b98335103a2dea147c98f09e625cc49c8327113a1fac4778927153e2dea03fcb41167225244c189850e0a1cb439e873b0e6a2dac04a8b67119e2dec4ce86cb0ec1001606f8115022e01fc00280eb1b322d6c5a981c7051e2dac72c8481096612bc5c18e6716fe0fe40138025004224fc4a087eb1cd22d3c4958b6f0d6e20c44148b5f16962dec30582891b2a161a734c3f9127e2d0400f847506aa36941c3851103fa0a4c177834f105208e2733c70f1672007c4c68975165e26d45568927125219845b78b4f0a8611d41aa83ed07120e1c069822d003a39863c3862f0a6e149272ccb5b16a639845bf83f907760efc1af8e66852b0a5472c4e6796822ce4285850f127e11dc18a8295069e2074139428f96b62d4c0e38e691cce071c4948b4f16822ce425784b1012a007c23a835507da14441c383bd05de07f41478239069e09cc4468619102a35dc4864e6996b62d4c7308e6796fe39961fc8e549cc726f459489749cc32d6c5a98de51cbf11d41f6850a9cbb0d2c2874e5b96ae12f45c14e5985062d2a6f7c46b0881374e1ae83ba9b3307545b584d3000a03ac5a9807f022e04540e380df1b32374c5bf8b411cae2d3c4958b6f0d661be449e877b0f0220bc41485f30c4a37bc0378071112e11fc4b64e5787e6395635989409ba707545b58b41003e249c4948b6f169e374c37c8e5516f622344b2896d1232246c23d847d00e614fc32b83850f7939566fd8e539c6e2d2a728c2891695393e4db8a769c9b355c3e64d6f929e2d0400f8d6e9c97160c5a5854d04ce2dca6ccc1d516d600140758b5300fe045c08a81c701be2d046cc8b7f1c222d3c4958b6f0d661be449e877b0f0220bc41485f30c4a14fc44b8651123625926ccc1c703aa2dac6cc8b83131e24a45a783550df2249c5b78b41003e38dc1dd8b4b1bf62dec446896512da246c1c0847b08fa195c721c53f00e537ee0128021066a203c1418dfb127138f64a784409c230d541f983ba9b330b9c5bf894916822ce40128021130a260c3988733012a237419188cf16e60efc6cc8b7b07fa2d5c5a58dbb0ff2292c1448591936e28c2173cb41003e249c4948b6f169e1be44a4825992d2259423d847d04b100165b181c7029a037c00284811c222dfc2c88b5b1c862e0c1738b57093237a45a942e79682007c1738b4f12562dbc4a784651c79390e5a08b39003e390c5a7892b16de39046c286a10c56))) (q (q (ReplayFast.packedGroup 6 0x231c3c187e30fc208fc13785610506025419384c5122a261c2ff86210e0a2dac4cd876493f739c449c4059800a000c12b80eb16a6037c02c84811c222d3c19d8b5b07f226941df8b57084a24fc4f783df1a422d2c4de8adb1ba50cee240814d07b627bc224842516ae0d7471e4059800603ac5a9800504ae069406f805907860cec5c1877316b612cc6908e11077e26f45a78adb07be24fc6e98b4a8ee70f0c013802107b60f945a78b4b1b4a099c49f8b730fd620ec5af8dd30a9a373c571433b81be0694002800301d62d4c12b8059078627ec5ad8d21137a2b6c594833b169e0f7c5a5893f1b521fac41d883716e62d7c5bd854d0cbf229c3e4433b81be007c1aa8da51c22391c11f84af127e1fac6e98b4b1cae2dcc4118817103a09b45af8b7b067626445b58e6908ea1dcc1c3896d05ee08e219dc1a5004e009401089750676197c6ec82869caf2ce43e0827303fa392e23a83869bf71acc5b54dd38fd608fc133883b16e62d7c6e3c54d0f9934861e18a8f1b8e2d3c1ef8b4b1a4224fa6e3cad3151e28ac013802500423694723823f127e1fac6908b4b050e371c5b98823102e20745af8b6f16f6161c47a87a09b8f009c01086b71b8d34863f58027004236a441d8dc716e527ee1e1802700420f6c1f28b4f16963694133893f16e61fac41d883716be2dec2a68993114e160c709897293a3229c3f687ca852b15343304059804a008c010812d13e626dc5188a951c422d3c4f7844900b22e0c6fd8b5b07f212cc28483bf064e08fc14a893e80b30084011812d13e626dc5188a9513da26f45948e21169e34845ad83f900b224fc4a0892b16de1acc4148b6b13222dea4d2c4a71ba5016602c8b3f004a00840008b3712ea0cec4b987210e3222740ac89fb134a2744040830d117a22bc45c828316e62dec5bb8b4b103a1e2c716c2670fc538860138025004236941f9823f127e1fac75c82891c962d7a6fdc14d089235bc5ab844b169e25241aa83f31c8e25a432583889adf0d7425e8e6e9a430084011812d13da26f459489f1136a29d40a68d21132a2dac6b78b571cae2d3c22589ee9adf0d746b7844908d627bc5a74d21867613ca474c70f12e90cee02c8b3f00022cdc4ba89730e421c641828e2084af03ac5a986870d261a445bf815796be01fe723893d169e20bc6db4003800a069406f805900022cdc5b1807f072203d44f289e713d226844d289a9154627ec4e98159000638b419d84811d52000402c81a5166e0e4407a89e7134a27ec0ab842509022d8c00280df1bf627bc5a7875b16b6095c4748b82867739640878023004204b44f689f113e627d44de89b5136e26e45948a7514622a5458f8929169e39cc5ad875b09662e0c19d898d13163482739c28f1ce62e0a75fc73b1c93236c4c04d2196d62d0459c805d167e009c010801f06aa1d6c1f68475077a12bc2588387012a07f42ed872b1a42184434285430abe15fc5af433b967e00940108b3712e625d419d8e370e3a08fc5a58e4901013aa61e183e307760d545a74dfb800201640d28b37072203d44f389a513f6055c212848116c6001406f8023004204b44f789f5169e26e41aa875b163e0eec1e08b5b12720fbc11f88e90fd62d2c5c187fd1012204c6fd8b7316de2d7c5bd88c70f0639ee2b187e09cb30fac7294e2d800634be73d8b62800701640d28001166e01fc1c880f513ce26944fd815716c6001406f8b7f000612042128e11169e34bc54489ee9bdb25c46cbc2b9158927be0128023004204b41b88ea913dd34be06f807f16fe000c2408e11169e000402c81a5166e0e4407a89e7134a27ec0ab842513d226a44e98b6316822ce459f802500460084343811b06e2291c4d98a2d12820ff41fc8b4b16b6121447480811706176c7468b73135a0a24146823f066a0f045bd891d05ff260c716898480072dfc02c81a500022cdc03f839101ea279c4d289fb02ae2d8c002800305fe2a261e18e22948b0c8404a4a39936a2b2217fc023004204b44f789b3148e37b45a7805b8d42391a001cb7f00b206940008b3700fe0e4407a89e7134a27ec0ac815713d226a44e98a39000a1a1c08d8de70d0e2dfc5b1805b167e000c59b8b5b1c8e2d3c6f6844b148a291c4de89b314b229cc21584eb05fe365a22cc5430f910e5e11f8da4872b070c6c2407f96c600140d2814d16a601fc5ad8397072a0e6422c8b7f1a5e2a245c1425784ae3962697c48109322d5c4948d2f169d095e5a08b39132e2dec4a4898513061cf439d82569d7b2634389876514cb178c4b849f9803a034c060445996b6009c01280230042116409689f3136e28c454a84e50fd63ae41448b5f1696161c207883712822dec353860b16d511665ad802500461a1c75b8b4f1ca228b44d98a4706e2109402d80590002055c4fc89a114ca1162728c687004a008475e8b5f0d2e2dac52089410fd6103c7284ebd927a3ae601280210fd620ec7284eb7880a250254fc93d128220bc2028a9e9d532c9c5234da392b61b721cbc005034a043c06f80230042368c1cb8eb1025a27b44f989f5137a26dc4dc8b29152a2c7c7548b831d6e2dfc544c92712522dbc5a784751c810cee5a08b39003e24e419d87eb1512013275bc027004239fc5af84e50fd63adc2c18b6b0a861cb435386829d6f009c01087eb1cfa3ad62c3860b16f5) (ReplayFast.packedGroup 6 0x26d44db89b915522ca45648a31163e198447489711d7a24e42488e3d0f8637c2561c89508f6259a544c47d08f62a2252cc7f513f715343e447c58f0a2492150c07f16fe24a45b1807f16fe037c5a08b39003e2d3c3e28b5306aa0a845ad875b07da12bc25883bd012a249c71b8b6f0c5611d41c4838701b6034c11a822d003a01cc139878d0aca14d429242a1969e1f145a9835516c601fc5bf80010006037c012802300420fa471b8b4b1b620a8458a8b1d163e26f44db89b914b22ca451889f5051a0a2409684d909c608fc714842d1cb60f02150c93913f60a82532c5e114c91f165a78b6300fe2dfc00080df1682007c3e28b5b124e2dbc31584751586226444b80730e06036c4b486530cae24743da8d8695872d0400f896d12ce1c043818919123a01cc11a87bd153f193c1c64a91880238ca544c89300e51f161eb8b6316822ce401180210f8a2e0c4a482e716d6266c0ea812d13e226d453a8e2f0902120c4c1898516ae17ec39e835708d6383421f47c58c56249c5b780270042123c3e281c703aa38a45b58b291d661a7437c89bd16be1a043c08a8f15111f164c783d70046008409687c513ee24e44dd8b209513150c2ff857e948f0d5c22f838693630e6427947c58fd60084011812d13da26f4594848f1c5625cc11f87c5113a2dcc3c187e28ee72b0c12bc0811362276203fc07f0786095c5a783df1696363c49f425781be095c0758b5300fe0f0c000877316b625040878dfb1c2212c4257835516821d2c23a8e69071206340f649ef8c161d924d2cadb16562a3a03fc0210046000406f825701d62d4c00180e900fe27bc5ad83f9151204b454f8b4f1bf60fe449f87eb038e26945ab8027004224ac5b786b7105220c440b8b5f16f62dcc305854d0b0e2a3c54889bd13662b6c52387cd047e36ea54fc25701d62d4c06f8003000203a403f89ef16b60fe40108023151204b40e3875b095e39a2544c027004227cc4db8a31152a38845a7893f12561fac5b786b70d6620a45af8eb516d527be4f781d51bf527be0118021025a27b44f989bd136e2ad45188a951c422d3c4f7844908962d5c4a789690dc21acc3778b6b16ce1c1c367407f96a62a2454f81d516d6071c7238b4f004e00940108941127a01fc1fe87eb16be2d2c6c8828d146626e454b85870bfe1be43c04d91866a2dec4148db695132d4c5448a9f9bce2d6a544c021004604b44f989b7152a28c45a98027004a250449e807f07fa1fac5af8b4b1b22160c144828d065215346f84a4b82ce1b7a51ac6331d75095e5b18a8904ad13561e1894084af2d8c3508b630002037c12b8b5b1bce2d4c26a8399004e0094010862b153e1a044a0893d16be150c20787eb1696376414444d59bce2d4c7578e3484af2d8c00080df004a008c010862b1b0a1a0438289410bee36644db89f3149604b40ea8b6b1bbe2e0c51a84d5091e0dc412b4d99927a1fac31586810a86009c0108a31152a160c5af807f1d7239fc5a94a358a8624f459c8e9b146934be28d856e946b24f43f58027004228d4740425784ae2d4a51ac93d104620ec03f8b7316962d4c1258ea293d3253c49249ad917625c24d4c95712491f461f9894286771c144ba425787e62d3a000c25700010a3e0b3844682af223c039411b88ea25a208bc117164100060008d2f16fd045e1448059937628d2000cb6302361a1c06f8025004600045ad8eb7169e379c5a98059073239445158a2d137a26cc56d8a4709ca0dc4224892b16de18ac40b88291c821a045b98b7b1706150c07ac8a70fa10166343811b1d6238d2000cb630236045c34380df167e000459b828f16a6055c5b58d991706016424081a90922122407a8b5713d20d744d483c113a602042ed89ad16822ce400f826f04da0cea6ccce8d13590166343805913262dec49e881d13590166343894107fa2d2c4d68687127a009401087eb103a2dec19a84f300b20a326cacb1b145d26b60ab8b6b0d0e391c0878b39003e01fc3158d850d021cac2b780190a36195432886fb01b9055e343869702ad0cee71f8094851f2d8c34380df16822ce419d84810732120c2478b5717062554746898513062dcc396873d0e762dac04a8697119e2d7c5bd8dad0a8624f4147883b16950cee08d811701be0cec5c18d991c9d0cee08d868701be24f419d899316f639f474e433b82361a1c06f8d950d0e3a72147c025004226b419a82871ad21f3202cce83145d001638989788007001406f800301d62d4c12b805916fe0a3c19d8dcf87d60f8c1f48b4b169e2d6c1aa83c31b9d0cee240833b16b637963ad8de486770084011812d13e626dc518848106762d3c1aa8e37169638f411f83c09c7b009401082890fd61ff4409880f10122dcc5af8b7b16de1e0c4468d778a7a1eda147c28f16b638f46bb4dd3911e245a6bbc28f16b6008c010812d13e626dc5188dd3169637941f6835516822ce401280210eb60ef425784b3096208fc5c1809505120a0c73387eb0ffa203c1938b6b16e62dec30c8d771229374e6f283f51ba5394e4498eac9c7b0f0c1f583e31696374c5a74dff89661d6a6e9c3551b9f11d41c382331bfd0a3e011802107d204b44f689f113e627d44de89b5136e26e45948a75159228c458f828f170627ec7298d218fd62d0459c802500421ff4409880f10122dcc5af8b7b16de)) (q (ReplayFast.packedGroup 6 0x22742028971132a2f9279ac7eb103a3c7c5fe4f33971a2d1433086650a861534075852517fa2f7400e826d1b493cc613687e89e5f28c44a68f2d8c9625a2795c94d0dd625a2794c6b31e053c9e518879700ca018c44d864b12d93c960ea89ee9e47253c4a68be117e238e62448e389e4325244b34a3194623c0a685c94912c928c67758a310d662fd2518c10f0892196c061808501062e34032806300c22d144958bd9070a0e041bd80d308d611d4325816902122f845f281d51462252460684cd132a12241dd88e91a163b5659a84ef137726ec53d4a3183aa1adc5f4892b17b23b643438ed517aa28c438287071d822fc276ac79700ca018c76a889b12c928c6405804307ca04b44f689f3137a26dc5548a310cca0a24075823f1b4a2f7278fc54d1e3b22c43e44f1b8e1e25c278cc95513053c5e6a98bd09e2b0fcc1aa83869e272fd44ce8f118c1623e2787c99d0c16240a786c0a501420ff41544f0b89021264286846517c13c2645887ca9e0f0fac49c4f05913a1f2a76cced91e07249c6044ef99df2160a294c5290a8a160a780c0eb1dff120c1ce4efd814602840418b8d01b20e2c0a1835b06aa043277dc6e11df3149c32b4ef58dc22f441e18c0917aa2c5458c89bd136a2b6c53a8ac91dea0e34224847508d625845f28be103aa266c77bc4ef0ec212042448705130a303277acb8d168a24841ac835b06aa00745ee85250a8615a45fe8ef184961f3269ccd3907393ba61ac835b00393b6676c8bd5043a2f64108879f1dd23bac34386b70d661aec5f48bf517a2202c0218eef0186192c778838708ea2f941f281d5025a27cc4db8a950b06161c2a6860b17fa3014779c81d127d3bc648e837b12d13bbe1c7838b08ea11ac1aa8be517c22f741f281d5090603ac1ce812b1ddb293459589ec9dd33ba4775c6a117d93ba62058bd1080a2f941f98bdd12760f0c34380eb0d6e1acc5f48bf51016010c0ea812b13da27cc4de89b715522a5433286670b0e1c3c2a6860b181a3b9e5fe8dab1809082610482729dcb11ac2664e099c1227c276cc211014a028476c8bfd124e302441282a908123b8e4958bd89dc3253436b49a3964a268a76fc8a31a87350c0404ed998023b64602889f0fda084434380a50142249c495879f18122f6420486b70d421acc14f8be917da2fd411f854d0c161f2c76ec9a50af93b6e2a6860b11f22bf4699cb2b1a653b661088ed49b7722c46dd4ed7839a12342794ed5814a0284493892b18122f6441b840905513b4e22584ee9b57029c0528daa9387270c02f4ed18e0a1df24d0c7050e162682767c4ad0a193b36153826717b93b2e1f58bd493431b5c5f8499f9342267a764cafb17b93b1e2888be495f712cc28748bf810222fc4eb8ac115f53b1615882b50d9e05440aa85af0b5234f2761c993091225da54dcb2315353b0631686da9d7b3aec713889304f93aee4b489670e06394a6e9c61f1ba53ae605c81069d6b099c1534e2788f2389a759c5d10b9a1eda758cce711ce200c681856319653ab67568eaf8dfa225c4b24ead9c3625944b386ff1c4d3aa64c08985096e35ca6fdc56b1bf53a8e2eb8e9d8dfe01ca72dce5b1d3a30d44028caa9d3b20444018c3c9d37232c48a4e73996a202c6744e5b9cb63392737ce6f112e22647394e8d980a26446064e838fd600b40178b610ffe202c740cb7516e239fe3c187ba9cfb39bc44a88931ce735240398e7188f225a2737c96512ce11dc6a44e6987be010c0964e678d42331272dccb11016310a72cce57195a202c61f4e578fe21fcc61a4e519292253467e870b19a1393e0d981bf0a19352637a8d489c83264471fc94919f938f62598e379292261271ac475071138ce48f865493d71a8c4f54e2f8322175c7564e2b869614223bac7750cb138a61a282a89c43097c1de4e0d960a2a526fdc8c90fc137c611f87e89bcb09b41de4dd98a7a19626e7c2f500e536ee24789729b6f102c49f42a196fe0a841e18001168e36c635d89409b3308fc1de4d91937a2aa43304a6b8d76250a150cb7f00022d1c5358b4f12562dbc35d82a1128135a66b487ca854300045a386bb01be0ffc208841316a62d6c5a58d9916c624f43f5882f102e0a845af8b73145615346c84d998c5624f434087eb102e0a842a18b73145636461258d8f937a2b6c3e642a1804a00843f582a09b0f1c3c690c48f12e929ae0008b4713671aec29a48ef8e1e23a43e1cdb50cc1185658d8aac8a6b102c4a044e38d0e2502173cb2b15510a86477828880ff0cd4146400180fe2dfc15080eb16a6373c00042838102128c4ea8af914d5096611f87ce800708cc41687b880030a840758b5300fe2dfc00080df00062d6c12c8b830966379212ccb5b16822ce400f892712522dbc5a783550eb60fb423a8481095e12c41de8389070e025406d80d303fa08d4733801d00e62dac29a88970e0218542ec4003854203ac5a980e900fe2dfc000800301be008c0108927125238dc5b78b4f169609645c182e716d6266c0ea812d13e227cc4fa89b5136e26e45648a31163e348449c42599682007c3e18b6b0df209644c78025004600844a6894b129e2d9c5bb8b570e3212244ba8b29165a26f44d989ed14562c5452d812d127210c421687fd0566138c2d68df105051f0e4c7802300420754387812d13da27c44f989f5137a) (q (ReplayFast.packedGroup 6 0xe727f0c4bd1292020c5c686a30d42041c75c8c09002e02dc4928fd712920214031846b088a0b443c28fa69fbf2b3c5664fdd81062e3406c80d3020d3f6e3158d28887710ec36f4fd98b3e2fa27ebc92917b13f563db87d90a493f4e05180a108161aec7da4fd18d761acc5e88bf51f9f07547a68fc90ec13f361e184111e2d3f2e05280a309663d8e1fc850e9eab0f441f48f6317ba2f4407b80d91ea93f261738ac49f8f092c1cf47ab8f56021c04186ef1edf1be43a047ab8f563dba7e2c083171a04cc05881069f8723e47e0cb291f7f2cac57e4fbd86ae11027ddc0a301420f0c1e583d717b22f443518fb581b2052a7d0cfa112793ece05180a101fe3eb61ff81489edf021c04186ef0df21d127adc82517a92bee05280a315f53bd644f87c8937b265c30586950eb926de0a686ce936b112443489668f5726d4602872d12922fd431587050dc21eac60486a1128224f41e187eb136e2fe44958bd9081214d41f98eb717aa2f445ee8be503aa267419a89bd17fa3e3c5f48fad0c161a5c4b3876710d226e64dc8acc937b0cd41258f5b137a28ac5388afd050a13cc3cd89f989023bd447d49b78fd60f0c4a48817105e20c45fe8be917aa182c4fc8bd9136e2f941fc841117ba2f44125869700863d6c4de89ed14562a3c144858506de150c09480df0d0126de30583c31292267419a8f6f15fa2c0c4de89b715961d7434b8bd107fe2f741258f5a9edf240c4808869113a227c7a38c009eb7293456d839b0f963d462408ef5913a260a4fcc83117aa20bc5f483c30a6a0fcc75b8bd117ba2f940ea8697008626743b08f5b1b2a2b223d5c9b5180a1cb439a894917ea18ac05280a3171a2d144978927132e24a45fc8bd91f4a2f744fc84750a2210042018f511ede259c3d5837506ee2f441ad83590d32007449c85371de927e639a8fa5136a25243158087010a020c5c68b4513f2258c44187ab12420d5c1ad8359098e00744c1853711be15a429247ab971a2d144928d610f0e1eac00e8fa981a60e324fcc7351f4a252431580a5014202145c68b4513f219d47d489251ac21e0c3c38275003a034c07c86550f4a1eb4151841d071527e64a487350c56020c0308fa913f205b423589669f5318ac5c68b4512420d6c1ac801d0a6e1ef429286731a2d27e65c68b45124a35843c389f89f4b2524315808501062e340318061168a0d544928d610f0a1e1c168801d01a6040c060816d097a11ac21f4ef7814602841e183d107d22f745e880ff0d4605224dac72d12922fd437080a7014a3ed47d48f21122e244c22487eb113a231c7d28bfd17ca3ecc604892712522fe45ec882b105a11ac5f48bd517c21a541f38939162a2c644de89b515b629d456487cb0f923bdc125854303aa2f745e88fb981fe27aa7d9c62b0d4220a441a89411f662fe27d4c88d17f23ea47814fb7882e036420e4fa99e86252431586a1127a24147d28fa89f6b1cb47a1894917ea18ac7d28be5133630243508941127a20d44148bf91f5224147908fb39f5a3b8a7d8c5270ca93eb60328b4506e60e0449286550a3e15027d4c93d103a2ff44148bf9106e2f5441a87eb12820f0c0428083171a260c2408fa917ba131c1258fad0d0224ac5ec853506ae041c7d7cf6512493eb65fe85430f9a3eae57089b714a60e6a7d4c087171a0eb41d28681124a148c2b74fa5814e02940518fa51226258c446851117f23e9c60484051dc53e9e4938bf89f4b029c05280a312fe14344b18475122e2f647d1cf491f4320a44958bf89f3f1abc5e84f9d8d5e14d27cdcbe117ba0d742204f99814e029448a4f97814e029440e89149f2b2b7c4da8b2f12e13e4e042806300361e44433892506ba0b3a7c8c35f059d3e3e05380a10ac6208c35585a49f1b07543b04f8b8fd620ec7c4cbd51f0f092c3e54f858c161d727c1c993091e3a446904f81965e294658d8a509eff2cbc7becb1b15bd3dee4a5888310b93de643e88e49eef07145fc4f75914e22845fe8c011ee71e2c42e4f71814a028c04280831b7213442864f6f814a028c1e183d11b3f367c5f24f6d81fe05226dcc0a5014636e24dccf0f13722c1a7b5c063168a080411b4f6995623d9e5678a549ecb005c00c87949ae32e345a2878d1ae13d8e05180a107860fa47b0c14917a13d7e48a8917118e22345fe87ef17f13d463f580a7014a028c23a85110a1a10044bf8bd5122a3d42764c0a501460f0c1eb8ec89ebb258c2864a3994722c627adc7eb102e20a45fe8c0504963d6619a828a9eaf0fe45f24f55814602840418b8d021204341f8814a9ea70b9c58a4f51901e30127a7c08300c202fc0b54f4d81d619927a5c083171a02ec0844f49925230227a3c951010a018c4c1896710c610d4167820d10b93d164a084f7010a020c2358e47098d3d0e05380a5118621f44894f41881210145ea8be5133a3cfe19a88fa9e7b029405083fd1d693cee45089709b0f26546c34f398dde1b5a79bc8e512253cce1fc8bdc9e5f0ff41de4a3194622f4435d8f029e5b102449f4f2983961d92793c9fb17f93b3605280a107860f5c7664a3194623c9c4a48f2c9e4f28c40878c010d0e029c0528083171a30347938f2917ea3cbc5f8870b0c9625a448c891b0c9a249c4958c0917b21adc35080d317d22fb40848f33155a2abc4da89b7165e2b8479a8915127e) (ReplayFast.packedGroup 6 0x1a845f48bed0e0e29346068a9515f6207448b895d08512bee6068687014e02945fe854d0cc22abc5588b05159e2b845998afb1f32244c43e8f3518012bee60680a7014a028c0428087113a23944b8897b10fa2654240891717ca24ec28744298e0e1a1c05380a50dc23e5c40e889d118224fc48b8c0110d222344b18bf915f62f747a68aab15622c9c5678ab715d22ccc367885312f6053415584290902110c5f04afb87e63b8a54acc0d0e0e02140318b45171a3014746860b0eba2b245668b1b159e2ab45998f4d0cc225c479d8bdd0a9a22746008bfd12961e2c7c9892510ce35147c84a4d8d422fb435b8be90d0e25244c08985113a135c6028a4d152a2bec5fe8ee78a9a3b263308aaf1b572c1457087c895f724fc4a4868700c601944688817104a1f4c5fc889b17aa24944b3804312562f641bc8eee952b12043508bed0d0e2a545f28fcb17ba3d345588f671f992a561e186b717d2182c24086a117da1a1c0ea899d0ebe3f445668bdd159e12f41f98a7917c23b4c5ec4a4d8d422fb435b8be90d0e1fac3fb8811127e2ff45ea8da907fa2f945ee899d1fa1135e44e80a7014a231c5fe854d0cc22abc5828ae10f921fac3f88f76899f2fd42678c0d09ae266c4cb8be5180a24a44938bd917f211d44468f2093eb029c05287eb1ebd135e2678c0d17a2192431e8bf50d0e1eac05280a30dc22bec6028a4d13ea1a7c5f6870709ae24a458d8bd915921d840ea8be51d9211d449c8511101e10045ea4a4d92921a1c58e8b19162a36ac5828b1b16562fb454a8ac9149a1a7c5f486851fd63b1c30585430ece16144c281d5022612045f28e3d073a2f7257dc4cf181a25245e8863d17ea1a1c3d586e115f62c745828ae11b562fb434f8be90d0a26047638543113a231c3e48bfc9b572c545958aa916322c6c56487071e9a1d845ee81d51dcd2bee3d580a7014a27d44938bf9105607124fac92f0d0e2fa43628ec71fd624e2267cbd10c922fd434386e10e162634267869f17d227d458d8b1912522f646d58acd159e2ccc57d4dab814a028c4de8761180a07545f284750a222a441e18bd51ae3204c49c4afb931a1c2c4fa8b1b163225c444e8afb180a3cec4938c0117f234fe3c28f7a95f73e643f58939124e0fac5fc882d17a927d64c680a7014a028c3708ac9165e26f43b0897112ea30140ea889d09022bec5f244cf97ea2634385892f17a21a1c5f686c509ae2c6c5648b2f099d135e05380a1155a2c6433085430b421fac49c892707d62fe44198bd4899f1c2c4c6876103aa2f944748481014a028c4948bd908ea14321d9c0df07663034267870b0d0e2e2404b86e1021e1a8c35c86bb17da2fa4604898d0cca2aac5548ab1164e2cac5678ab7158a2c5459986cf137a1d843ae88e912e230140ba819d14ca22741878f9901021fac4ea893915f2135c50a81d6899f0ecc606870b01be1a1c05380a50146020c5c686e117a2133c5f6810b0cca2aa45588b2b159e2b1459989f5181234fc4ca8e8d17ca0fe428785110902258c4bd889d122534fe05280a311d21d8424081d51ec62f924fac0a5014626344748761125212040ea8bd917ca11d41f68506899f18f4343869f0d422fa46068c0917a2020c5c686e1099e24a45ec89f51d7224944a789611ee20e241c68fe908392bee7ae891293eb26346dc835517ca24940ea8f230e13365c3b044cf981a263405380a5010a2d145c68087099e040c6b88d3f17fa300447288b112e22ca45958ac5124e26f45fc8c050af7223448944cf981a263406f8083171a2f740838fbb002e02dc267857b17c212644ba8f81073915ee49089191fc5133e4908919010a020c03184cf09a21194222896710b60b421d9c63d0d0e1eac37089491fc22f8457d869f0d461a845f48c091fd636ac384870d130a0ecc492857b17fa1e0c7d343b381062e341d98eb88af73b1c5e8894901be26144c08481113a3fc471e8be503aa266c49c8b1d16322c7c5828b1b159e2b8456489f50f921d9c2bd812a9fe3037c5c4809701062e345a08bdd020e02a41ce8a53160a2b843e587c90a8e35526d5cec717a2252406f80a301062e347f78be51c7a2f7475c898513022494240889d1b560e745fe8a53149a2c145958ae1158a1f2c4de8929049630145ec8bd508ea2a426d5c7d31b553fbe0ea899b0ec23fb651c89389fd73eec77b8bdd1dcf38f45f24dab9d8e36ac6028997137a2b2458d8b1912723b361f58ecd17a93b1e3f587fb101a3b9a57dcbed0e0e3b1c71e8be517da252406f868701062e343328aa916562b1458a8afb130a0ecc4928fed17a2042400b80191fd53fb634386b90d7603dc5f48c091ae2266c49c87fb17f93fae0ea8761133626744c28981181230141d688c7118624fc414879495f72b1434383c315f62f947f58bd103aa0fa41f2876118122f544ce893f106e30127f5c3c30d76302449483e717b22f5477e8fe984663e9a763cbed0e0e037c3438b89014a028c04b8083171a2d045ee810b0d721aec09b866517d230245558aa915622c9c5958acf14b62adc5628a55137a30147a18c011d8a3f9c215839d08920f447634fe7814a028c24084831fcb143c5f24fe1929218f43d58fe113093f8e6f78fd69fc3037c3438083171a120425684bd17ca2f747f08bed02161c1c35d866518122ac41e88acf14aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1be45fa811d1f42301253dc0a50146120453d8f330a1d3e861d98afb1f422f627f2c0a7014a22744898f9710fa2ff4785c8b1180104765fc811d1a9f27645f24a7b814a028c78549d995f63b8a08ec99117e21c2c5fc89d9089204745ee848f1a422ca45958a71128228be1e184ef09da075419a8bd108262f5208ece47128224f45ec83c307fe0ff43f58bd117aa075419a821d09ea29d453d8b1b14fa28bc5248ad1051a0dc408e876093b3239c5f8870b17f2018c032896710d2226c7f28481091e12244ec8bdd17c23d3c1ae8d4f087d3f964c880a701423fa45fe87ed114e3f944ba854316622c1458188f911f6182c19a8be917aa20ec2d24fe99322250449e83c30fd6208c4128be917aa0cd47878afd16062cac5828b2914ee23a469084f317da2f740ea8fb317a13f963f6865f1efe25d27c2c6891f093dd644e8f749fc72f4477e8bd89fc33f4c5ec4fd1913a25ca7e6c78512b224927d2c8170fc53e6e34d8938963320bc6ee4acd914e30124ecc481091e12247cd44d79ea624e208fc4d71812047c1d98bf10f56029c05186e10efe2fd42bd8c05132e2c646ee8be9101a182c56689d91eae2f545fe8c0d0f061c2c4948fa50f7208cc5ec4fa590d2220c60088a11f863cea6eec0a7014237722bdc0a7014a15ea58cc7eb13b22ff440c881b17d22f54566c0a701461dfc5fa8695132e02947ab8c0d0e1626f45648acd16362b3c58c8b33127225d41e183e709023f924ecc0a701461dfc5fa8f57181a229c4ec4d3f8a8619824ecc997014e02843858971165e2ca458d8b2b15be2b144de8be90a7a11642cf44d7823e0ecc5f887ab014e028c7bb8c051a7e30044ec881717fa227c3bf8bf51282135c7abc9491301135e602882f17d2182c4188bd5102e2ff43f58c0d1d1a1c2c4b88b2f16622c6c5828adf1606135c4808bdd066a3d5a7c8cb311a8b240468bcb05160527661d9893c89af1fac4188f88886b1e1442e411f87661eac0428063168a2e3404389d9152a047c6048d1709ae252c21a88e3102e1edc3dc8f910a6e190c49288651a8a0b3a21ac94b00c601844b38941130a13dc7a2847f086a219226bc085010e135a68bc085010e220c26bcdd511bd047e4ec8a95180a22741d98bf10f56029c05180a1010a021c37084d710d2220c3bf88e111be2fd408f8d1717d220642d34d17932e3b1c34a860b11f22c045818b1b160a2c645658939137a3fac3838bec823f265c05180a10dc2149c29e864f17d23b1c34a860b11f22c045818b1b160a2a4c58c8acb0b0e24e43b3811f0786052c5e84a95810a021c3c2878311bd135e4ec8c05113a2fc468b8bfd09ae30344c586e10df22fd4385897116522cac56289bd17d220646bb44d79292135c5f2896708ea3f5a26bc3b31292028c05387ab0efe2fd454a89d9180a265c68b8bfd17e21b847d287b710321f645f48f6309ad3e961d989490146029c3d5877f17ea2a544ec8c05132e345c5fe8bf1168a2e34370853d0a6e190c5f4892509ae19f433f87d901721ee4100801c89af3b1c05180a70efe2fd45f6870709ae24e44948f5517b1345e04389d9010a1f04471894911be30141d98bf10f562e3437086f917ea2a5468b8be91f4a34bc321867d17da1c1c2a689bd1f9219827d2c92f0f6e1ef44228f9384663f5a68bc949014e02840318b45171a14f43db87bd0b3e20cc7c882371f26148468b89249f272d145c680870ae60074315835b12493e460ff8864952b2d145c6868b0d2a2fb45f4862b0a7a24943db87bd1a2e20cc7b549d9913a0ecc5f887ab014e028c370888d152a212446188c10f0a30345fe8f7718121dfc5fa89d90d2a2fa47bdc82b1aed3dde44680a7014a3dc6414891693b31c2c5c480a50142025c4c68971165e2cb45948b1b164e2cac56f8b19156e2b143ae87611ee224e41e187cb0f921b3c11f85df0a3216e40ce85b3154229bc4ec808104922f5441682a69ee31fac3fd87b70a7a2fa254ac88d014e029454a8815122d2a5644683b30f56029c05280a3010a021c5fe88e50efe245c5fa882918122a547eb4f638c5619f254ac88d014e029448b8829181220ac5f48695105a2f543f58f21113a11d45f2899b07ce24e458e8b0515c22a543e58bed04963e945ee4f5f8f0608cc40d87ba9ebb12244b94f3592962172793c8a70a9a3bbe3e189709b7303ac1e78f4d091e36867b4839c9a473d2c7084afb814a028c6d043b38df20eca56ac9f50fea3012556c39d1aba0e6a4e9c9d301012a5644e88c71e4d29362a68666899f20543db442987d20f5c1f18be517ba36e45ec43b38d0e2fc43d580a301421b845fa864b076610a40a186a30d721aec1e18bed17d2302438384cf181a3b1c26b89391252266c2bbcbd908062f9226bc94916322c6c56489bd180a135c4c044cf8d7630243518bed0e0e1ae45f486870dc226342678c05101a3fb44de44cf931a1b8434387070aee25c444e8f990fd624e458a8b2b155219842a684cf17f915de5978b2916362cac5568b19158a198449c85790eb9133e4c68687014e029426787eb102a24e45fc8b1716322c545938b1b16562b545648b2f15521d744b886610aee2274489886910fa3b643d044cf814e029448b8915111a22745fc8971100e2ca4691893888532fd41d9863d0d0e1eac05380a50dc22f442678c090d6e) (ReplayFast.packedGroup 6 0x1046974f3d904a3cf2720c9971c813ae601e8eb88c53029c3144573808215ca2b6c0410ad915c602085708adf01042b7405180760142311c0a70c45189e05386268c4b029c31240dd805603721a7c0a5069d0d36052834c86a702941a941eb814607aa0f8c0a303e1013601d804c83e7028c0f9404f8076013a6c1c2d91b0507b605181ec9ae701046b94107807a041a084c03d0211042e01e810a84e300fc138410d807a04321a8c0a506a108f6016823c83df028c0f74275807e09d2139c03f04e515060178540847700b411d4239805a08e211bc02d046d412e051904aa12720c44a150918d263d32847c35d207d42360ea83db09dd422e7e08972a113253c23288810a21421e2fd85f31229421648785f5122d41864a79060a10712044b950818f161fa283fc3c91aa541f64638f1895db2c14576507b8096052a83cc23f0a861f9283bc40f208938be58a82b91e75292658d8a4895d32c9c574488192ce38bc4b4487f90fe22040395075858a10fa4e7c9cf010141ce17682d0a0e31cb44c2506f8bfe1d92836c5850b0e1454297506b861e0c341cd49cb80be2b044e550698e321982581cb03160a2b2a833c0eb07920e7c7b48668a0cb150c33e49a393460022540cb131501418e1818301073541862328966a0a720ec829505f907624fa82ec2d1087d416e2a187e0a0b33f0447d50578dc21d8282acdb51e99414e361894284a309443e5494590761aac4a25051916225c2827c55b0cf941364f6812aa093150c824504b836206140f650498bfe167a823c837127d4116418893e9f7f23e456dcfbf15b52b7e59788a70fda2b7a821c83b12853ebe3108914912308cc523453b8a761eda0abc89102ad02fe05f8fae950b2c8c542504192ae217a81fc26707712b7e58d8adf0f9540f64028f3ea077126421650399a5625cc81bc48918c940d613683c09d1701bc036889a9b4318b479c44cb81d636848174395837e0e52264c4cb011e1322554c3cf03aa3d342778e8b155140ce3918974a0633f0c695502f81d61a443334dab9b5625ca816cb2f12e540a6381870100e53a7637e8e9ca02701bc038847e95c3070c26640fb896203ec1dd44f9805e1eea17fc5d10c4508264a4820909f20bfc01e803f0112022c59e8b991b4a2b8475d83b388ea0eca570d02905fe2ef401e803f09f22e646d28b9d1f562e54125901317521ffc4a48983113a1f2c5708b0514a613944828f2108ea11ac5d28ba120570f34811c48307353eae41b8f2c9ac7092c7d587c889f324ac17f8bb91052139217fd0230412252417f90230412358c35084f8a053408c1048949118e3e246d3881d13061cf433987e7148b00fc5225027919e409625f8982a047252439d8d5ea0430d0c467891489f313e44a482090c563aec80fc02b005e1952809c6ab1d3d2a2e0dd86de89f3252410484f9119a233c54580950e7a26140df8d84a01f20a43df467592ca245c0cb82f108fd13e627282091292260c4c0873b0e7a13e439688350cea403c2618095151700f40208a8aa01f131c18b891312c6404c7a2c62b0d42194a33ac90b0c4619b62e7896489f3252425a847708f213e404a8b3d1ca601cc4b285cf122508264a480a5014e3e847bb8d0b17f2407c807898113063e5c48a88371dc63e844b4808501062e3457d8f45098e24ec33a866d06aa0ef41048924a03f25247d089691eee2fe42358ee2a03b2f2404a501b837e1a1280cc1890db9405e2d685a90566350a4e7cb23139d405666886b7194d404e01581931ca52a265b88a8918ad4046015802f0cad403e48284e4a01b231c602500b897a0f02804cf790cc1401e41a8f40a00b0cd44814fd9814e02842a1854d1fb13ba65a28b8d1dd12c6635b8b18a00723444c0500192b63ffe1ae89249ecf0a443f24ad796362b5a4f8cb1b13e136ae6d58b30952f3d9c54b4ffd866a13ca549cb1b15253f6e34f8fda9ff7034c1c44a5794fa295a7fcc2330f793fde45388a117fa1e2c6004ff584660a7a7f9c08300c202f40b44ff18f063fae1aa89249fd32d145c68ee912493e86377811c9f331204279411f913e300208ec11f17f204747814f89918e3d5a7bccd57155d3d0605380a1171a021c2d285a70a6215ca517c0a7014a2274458891310fa30021d9c46b098d047637c8bf5023e2fe41d987ab0dc204746068949130a24f47ab8a2f120a3de2517cbf9180a28bc4ce8d4e945f3d5c4a48985128224f4517889d17f23d044348f7992ce3d147714f4197fa301449e87eb12822fe47bc8f8916362c047a08ee29f132b7c4958bd91c8e3e2c5ee4f79980a1fac5f488410c16103c20988f917ca2f4458181d50d2e2c145658766945f301444e87eb090225245fc806300ca208c4688be91802226c305886b12ce112427b8be5133a28bc47c8f339a2e29da08ec6f917ea047c5fc83b317e21b844b7870b023a253c4a5895d17c230047998c051d1a3de2594cb2b165225c27bcc8a110d62e2404b8b411e762cb45938ab715d23cde76288529e67029c0528085010e369c79b411d8df22fd45f8870b12de047c1d986e1023a30147f28da717fa3ccc5f2899512e22cbc5948b1b16562b7c5628f791f122f747d089409ef3029c0528085010e3e647bc89169f131fac41b8f889f430ffc49e8bd1106a07545f486970ec13cce1d986e1023e)) (q (ReplayFast.packedGroup 6 0x1e0c3db51238be2188a890c32b1201447e24e849b1a85447649083baa2372e04604910b19e9278e4d589e285cb086c226832f05620b9288cc6bb222f0ffc4a0511582aa34f2889c6bb143544463058584a21f208c49e510d813e026c3b2510b9296441438187011a6244267138966a20f335465d870719912fc65f880150022004c54e4f37866a2da250dc411128121c650d8ae71e6d0b9643882e4a20b252c4b2896908f234c2881c5250baa174c4b2510183ae43fe4d78a148aab00e42f285550013002454650fd98a61c1c62850fb9a4a296c2d950f9a1f20f9c1ee8c2ca1f330cc1f08c4ca1ef43dc1ea83e1189143de61683cb185d43d687a90f7198e1c6465c50f78e161c3c65b50f599be33143838cd29ca3394466e42bf857e218a879c6550a361a02878c5f30bee1692877d0d50a461a02876c6090c06350a875c0db08e60e22874c0eb0cd1439e0de816aa1cb0fac021828ca1c706dc0f650e18a7e1ef286fc31f0646083a86ec26b0fd1436e04990d990ce2e4416750d7811202343a050d5808200f434050d38382042a868c5f30c51433e0ea8762a18b40dc86250cd89121264632503792ea430c81b50cba18631d479d8c72a19306f40b450c794622fe2862cc7b1a42318a27cc02d09f1430e24c8974a183182c02185849de3311c6788ef118f142fe39f85fb0e8a023c0e088e30fb21a0285ec5fb11c6023c3a350bb805a00ac1c550b98f261d0e1ac89248e7f1d0c048873ea16f18bc3c88924a16b070408450b39ed20e7a857d0af216342c434a869b183d42c66548699183142be66e8c290d2e32ca856c5390b3d2f16298859e977b2f145de50ab83820432854c78d0fc135b66b68cd8a14f20144078ce6a14b0d644928203070d428e1c4838f06b208e2028c0a100a107ee1218217056a0e7c0fd8a52a143428461783cf181d42861f283cd1825427e005800d06cd3c8e66a8699184139f660e80eb18d52f165e28cb90d26307a6f7c655032a19425e6c35b0c622492378c7ab0dda1bc25e4c10307752f16345869918352f06587868b16352eb600b835b1759164e3f187e90b26211a5deccdd19861a346144bb9805a00ac1c74bb5808200fc3f44b8b83fe2e2a5d8cc6f07fe3082378c6f1172201ca5d6c0d317530e2c1c482f504712e9635b8ba19046250a5cec483079a13b25ccc6b7172b20bc4a14b9190ba0bb44334b8d83aa0f9427a4b8b85d208da5b4c483079a092c1cd8b3d9d1e13b259cc76316572c0c4814b27932a3c8a578c7f515e1292e4ad8a4a964b253473e465f8fda197a00ecb7d00392c6e5b28b1a96272d745894b1196aa2c42587cb6d161d2c365c08b0c96172e145854b0596f22c1257ccb6115f12b3e5a88ace95832d245604abb96ea2aea55bcb71156d2ad65a68ab495632d645584a9d96d22a72591c94f1bdd02565a2809494fb2d1453e4a6f968629ba01dc029007500c659d803094c7007c531405180520142026c0290099013e014804e808f0264023404581320112024c0990091011e0198046808b00cc02240498066012204acb3d0129005600a80948027004c04a40118022025200ecbc500392c6e5d6801c96272e9400e4b11973a0072587cbb500392c365e4801c96172f3400e4b059782007257ccba900392b3e5cc801c95832e4400e4abb977a007255bcbb900392ad65ca801c95632e8400e4a9d9762007253ecb8d003929be5c5801c8117022c00e408981120072020c041003900fe01f801c807700ec00e403180620072531cb3900390236046801c807b00f400e405f94de017a004ca6f00110206560808093932be44e449af95f226ba4d5caf91355269e58989a6943b2c4c50e49e1962627824e0cb13138128365928a0c94b72c9454e4a37964628da510cb231441279659189e4815f2c6c0574a07964e281a0c1cb27030528fe5938ab6947b2c9c52d4a019656280250dcb2b15690c4653e8310940b29f450241af94fa06ba4ebca7d13ad286653e8a6293ef29f44fb4a03959e280a4eacacf13a9273656789cc942f2b3c55d4a0f959e2ac2172cb0505c907ee58281fa925b2c344964a0d961624b2505cb1112592826587892c862328fc18842e5947a0b920fdca1903f5281e50b81fa940b286c0fd41af941e06ba501ca0d035d280650381ae93bb28240d749db941606ba0c1ca010305275e502818293ab280c0c140af93b602ba4e6c9dd015d02064eb808093932754040405f939a017a4e3c9c700bd26be4e4805e801326bc00449ab935600224d3c9a7001135f63c989591af93f563c68fd49abb00d46ae4d55806e355284ec949124922060518880817f02f405f4a4b8c76292a754c0411d513d5677b8f549513223454450078d6e401a6ddc98f1b75296644f8a58a137253c4b450538826414a81ac35f206903ee1fb80fa9bdf0d5c6f74d7f808235fa6bac78b1ae90ce604e833883af026c0eb41db8136076a0ecc09b03b1032601180c884430094110421f804a087a079c03501e5095601b825484b700dc12d45538072154a2abc0390aad155601c85548a5b009c296452f804e14ba306c09f0c1942664a48d5e9af31e3c6bc40478042011a022c0210089032e01180ca8c23027c308460f813e183a024c0210091425e4a88d4ca12b101452348918802224217fc0a705fd3ece3578fb29a5f) (ReplayFast.packedGroup 6 0x4a8e37c896512d20be495180730ba21ddc3c0850325a706dc0f552a3831e064c95152d187e60fc45de52cf92aa12f421f452d8b7614b2966cbf50026004458752cb8cb61f3411f83b9077a131408451818f164602964c3f307714b0e01c92c2a58f1a8433e52c3938a4b0a962c78d0f1e2c12961c5eb035a3492960c39d06160e7a95fc26707fa0a92721c6530caa065c72152bd8096168a86cc91d1242436295dc013002a00f295cc02b005e196295bc6810bee34ba95ac69b0d22330a959c5f91a5d242e4858780899f14fc26752b1813e02642c38be6a55f1c744b8457b810e0214472857aa55b1c6465d52ab8c3e1e02954c0b101b93bbe45685491ddd4a9e4008c3ca54b04ac4fb8ab2a5471be432c87810ef617cc2e6893d0b2e1892950c2f908fd4a7e7a286550dee4a762c6929b8a36150294cc62d0dd2194a94bd17b23251dce4fd8b608e4b1dcc39252958dfe25a2949c77b0f0217cc312529192e23cec4538cea9b871af46e15279a20a1bfc93c528f8e5e1cac8cc528d8bfe1dfa945c033006e2edc10e8288a513027c04e8900a50f028c0538fa10ef9126e24d9285915e25ca70dc8971c354a0e8d7821d17ed49fe3c28883005a00bc3de5277a4fe49da940c02b005e1be432c527f8146029c3d58780a4fb1be493dc62b0ca549e6882918b08ee3a7293bc0a324eb029c3bf518b9296462a737c94d1cdd49ce2ff8780a4e3389c4b451e98df214f48f48659112e226406b8072a3f71e0c8fd526f87c20f64650526d8896454a935c6b124d31ba431691ce9a531a946945267903a250a8b7c69722dd2a062978a81138d49961988902a4c70f940ea84f2a4c309143e5525fa406195a8f6c48923d9497640c91e89c671adc417853d1c661eea92dc9c1138d49664dd8ad0a47b48f42be45458a8a198292bc1d302fe1d8292ac53d24a1494e0618656a4a318ac34f8650a49f1e0c422524d923e1ef2925c62d0dde194a924c62d0dde473a923c94b23f1285650a81d8a48b1b0c5ca52438c5618b487a5241813e43b291fc669247b0b9c5474ba18d862e827d6c0ff0d5e3eb291dc6ab1a5148e62449133889644ca91bc89d11421f8c3c58c9ca46b12244ba52338eca456c918c1cb1a8548be35b91cea45b18b47a286d9a4061b62906d20d0dad48ae43d87b6a4531ef4913cb8b10c9489631d83611249485640a8783111a1ee287fc6e52429075e3b0875d033e075c30490fea4471224910c44b2119487e344921d8c163e140bd8764a437181c43688f8a4330d7c90bc793124948560a886cea427010c2c15211837a0302907d2030db948360de86dca417075c50ac9c91429170e3b285c30ec1482613787e8a40f149c8c9520581be04a2901c18701660372900c42d23ff28f4539516f808616148b78586a3fb00e40199111174d47ee40c8e7aa3f3220c4b551f791061ef28fac0450b0947ce4579120a3e3127424d8d248c0318042a48584a3df1fac40487fd1026315c62c91e9189d47b60ea84eea3d72f64008801500262b3a8f4c7831aed479e29e8e7ea3cb18ac32a51e380262ad28f0ce0d0af9477e0098b0ca3bb28f421651db815619928ecc8291bb5284e5098d2503ae475e3008764a3ab030c7a240238d421aec60d4001804600840008128a3a714f43df51d197ce473e29e8650a30f085469e40ad815a19924d6c7210f8626b2532c71314c93b864a686ef12ca25a431691871dc1473662e88a718b1472e62d88a118b94726370844912d1471e4a6896912ce22646a451c58f061ee28e1c81f1cf5470666d88a119b146fe3c287b8a37b08141674e17949e2cb41ce897501be385a8ddc1c70a2146e63618dc2a36f328c2418c78a36b1abc88b51b381fe1ab42b18680a36309b42b59198a35f026404e828c861b0c14186828494cb29943ae51ad97ba2f447d98beca3571aac88751a9914e326a8d3cce51142338a8d2cc9d1142327a8d1c94d0dea39c28bec41122f9468647d88f9065643b28cfc829127d467622581cd09dd466e0db850ca3330054008803ea32f16fc42951958f0a221c3de51938086161a8c8c783102a1ee28c7c5690d894636439860911f1461e23c8e270baa1b748c38656a31734c44b35189a2fe10b28c2c94d0dde25a44b2862d1b4246140c986dd230f02cc864518585f218b43779011129a195c2ea901900e5460e17a8236a30323043f0517f94322cd28bec6af128145ee70689f2a2f3205c73f51779932205c64d51758c161a5c3ae51738e0a037c6c2517196ba2f9464e894b12ce25a43818d30a2df14542ab516d866e430a8b5c60b114223e28b4cbfb1776350a8b3c813195545960ea812aa2c718ac351916181fe19fa8afc249048a349a8aec9c322b71b8c302875ca2b307043a251578f761edc17b8236a2ab3acc3115153866a13b28a8c1b70e89096e07f83ba83ef0a3414581f704b5453e19a8b8ca28f252c4419147205225928a6c24b1e1144ae8a5860b225631d28a5cc9107f2319a8a4ccf30c1632ba8a3c8990f0a252c4b3914585d62192898c817105244c43058ceca2873f7c3ae514194ba2ae489fcec5085544f629382111cfd44ee6da8970a27326ec59a513790521ee289ac4991aa144ce19a83d909d944c640b882f195944be24c839ca25b17e42b6512b87f2327a894c81518b1449e19a8f0ea24b))) (q (q (ReplayFast.packedGroup 6 0x2c99b801d04b22c3449087eb100213e2999cb490d462c6a808c923005e00ac8089332a67f100c5dc44e1801e00340058259161a0f741e884e0a67b248c99dc02f00564046343865488671b84808437386e610cc23f53398b422be299bc00f001a002c12c8b0d124200bc016892716e24cd644687bca6472474007800d001626044c18705038612041d29331096a2d54201809515821cec9918b64a667003c006800b04b22c344908939124e1fac27cc4f916e14cc625684b3213d4cbe31085a6a65b070c0de8442a6571cc484c53298e660252981d301260607ba993c923005e00ac007800d0016195c37786f9153a1c2c5b65325919e233404a5323801e00340058259161a03ac1eb839d14aa283c84853218d4e3ada98fc7e1263b1f944658270a63701a4014802d054a0aa418a8350a62b104c4a0530d866a0a1212cd30d04b14bfe4c1873d0e7612d404a4259a5fe0962989c33517394bfe49186b3203d43ee2a68ef484b3248c017802b04b2195221dc14b028e06cc0f742598d0e4bfc12c8b8516ca2db4005800d001e10ec98a86e10d6e1aec5b08ac121f62aec2a68295155e18546ab8ac9165e4c6c4c88b7d127e2474490800f001a002c3f58ec91e3a2274989531b923a2484007800d00163e144b88b7d113a22c4989cb0510fa217287dc43b16862cec007800d001624fc3f58817103a20945b8801d156a26443058f851dde010c5648ac51526185415c91930a52199447489711e7614ac074830f21f54bfe5b28259170a2db4005800d001e10ec4918921203e1aec343893b158213e497f8b71260b24ac56752ff86aa10145aa8db916b91386588835516a1096697f83c316ca09641ae8b55262a002c006800f09c22db421d891d1246248480f86b70d761a1c49d8b61158213e40758f4d16e22acc52b839f073a08fc2408983113a17ec2b687e5157615343f88ec8a5ff2d9412c835d16aa002c006800f06ae2b3c5b6843b123a24fc4a087eb0d0e4bfc55d86b70d762d84560854d052a0f240758ab314ae0e742408983113a3b2297fc00b001a003c49f825906ae2b3c545c817076324ac5b8425996ca4c54005800d001e138448e89230762260c2fd825911a2237446380950382407c35b86bb0ada2b0454592ff127e1f6c1df52ff92420e9c49d87e495172474490806900d64bfc9828967127613e444d425980160034007891d0762260c44e8b65262a13845b6843b12462aec54581c1203e1adc34386bb16c22b0414a8ab314ae09645aa909f260a03ac1e18409073e33fe1258ab484b31a1c5b08295155e355c2a68cff127e0efc3f5825899ff2d842a68687001e003400583fd156a3a0c7644a8b96ca4c54270891d0762260c2fd8cfe87632d9498a800b001a003c2708b6d087625fc0e1931307622aec5458cff8dde1d02545cb5d038625fc2408b590dc22474491892116862cec007800d003e002c049873721b6131c54e8b7906aa407c35b8acf0d0e2d8422582950c2a45021d8c1c312422a2c04985f7098e0ec43f44a8b9242003c04a83210fc61fa4411856c89c324744908069005e01ac0168f57130a0c9467f84e111a2236c4638095098a4bfc4b3889b102e1eea270ccff16b224744c2931316ba3d5c192848116da10ec370892316862cec007800d003e002c55d8a8b153a407c35b86870d762d84560854d052a075430a8ac925f21d845be88c3119a2de404a9141098a13842658b5499ff24744c2931316ba3d5c1928481113a2484034802f001e0034035800b005a0d5c1ae84c108662b3c5aa809512ce0f1446d88cd11ae2aec44d87bb105e20c43f58b61156a15346b1443b923a248c007800d00161c143878707170a2a744c2843b151724744c28923168a01a4033806b1516131467f86de951724744c293131eae0c944918a8b098d4c4e25684b3213e4bfc9895319923a4c5e2568984a62b248c8085313880a2ee286cc8d321b14bfe9878067001e0034005909f06e64bfc9828ac0a6232d441ab8ab0a61f0034005847508ca0d9a986c9230d42407a982d09f16b22d54007800d00162ee44a084750d0e2d7424183cf260a1c14984930b8d422c6a984c0eb073a29545078f4ca60f4964277530596aa427c5dc847516ba2d642418449127e25044918949001e00340058f57130a0c9435984c716da02440df876f16361aac34287d90add1dbe0ea8f57113a0f3c3f5800f001a002c075839d14a629446ab8a7509de26745be8f89106a1dcc55d41f383e607ac3b79303836a261297fc941129200ac014800b1b124bfc35790ab02864c060db81eea5ff3d5c4c28325098e06fc0da8142a5fb265438790c4a5f711ec4b4896d123a0bdc1c352f9933a3e12443c69d24f52216443888500e54bde20592f581b20e22979c66725e33de43e652ef8a9a1ffc02187cd25db26942c244d9849603ac2a687ff008640bc5578ab30b2227dc52b828b025613641d052eb8a4217c42b952e98a9e154469352e788f611f40394d8b92ce259423d847d1b15373e4b389650f72065c6e752e588da11bc81480730baa2592971d1850dde25a44b2846d08de175403952e18c42169296fc51b0ae54b7622082eb088d4b6e7de8445063a41ca96cc2330f714b5e19a880f12014b561ce92c1091a273a907c9570c5a4a64374920e9d87264c7618fc12079) (ReplayFast.packedGroup 6 0x3dbc005825925fe42ac5aa9339213e2e04006800f264e2b3c1e48b4909f240445a68da9078600a401684b504ea13fc14f533996aa09647b7800b001e003499c933fa67a2c3299cd2ff16ca25243828983090212d425b80950e622db4984911316914c263469308a5ff252497f4f6f84b23d5a740c4111b112a2e078866484b309649938b50876334dc1cf425996aa003c006800b04b225241d884e08ee71fac017802d10021fd474044339cfe2dd21d8c4b7001e003400589850e0a1ccc39e81c1036e2db45b284f915821a347a68aaf1566355c52b80eb113a00a4007800d001600b42198acf07920e7c11f83b1169a36a420782a515761fac41d877287630034005800f08662b3c017802d04962dd45458e7f076113e601580290822050a219c1d9005600b427c425996aa10cc049831f096a23744a48259001e002c00681d9168a00bc0159339123e261499f87a326624c9c56789291702139432b91851edd4cfe0ec8b45267a2e0499889650df2407c8c286a10e814cf6007800d00164cda99cc00f0016003455d889d03b200bc007800d001600b499389250f762b3c3f58929170241dc55a824b20221f2c5728a570c56444c1cf8b6501d62b0299bd327268d096621988d9119e0962219cb55012a23342fd85f90bea236c2198949001e0034005801d15764ce49939337159d4ce60178029001e003400587eb0fee4ce299bc00f0016003455d8985113a003c006800b0902356c5a6907709c1356e12590111ab54cc62568465087d4c9e0ec802b005a4c3e23a838ca33b1a1c34a9111a5022db284fc1d907860f2c5dc501183b20f0c1e38bb9a1762d4227cc405071510ce04a88d7119a0966034806b16e2226c4a4892b1b362d420ecc00f001a002c12c8b0d266e00740ec89972689007e5a18b3b003e074c0e690ec86e7121c8ce41d9801e00340058259161a4d249a1800f001a002c1b99011162a34dc5dc839d168a24740ec909f1626037c491930f16361a147548b85264e067c33f86870a8610cc1cd82b9163a383427c9337003a2db4002933102264cf44538b750ac644445b04005915a0012993d34303b2003c006800b06e6404458a8d3717720e7406f8923261e2c6c33f86870d0a2c7c7ef9337003a2db499e88a716ea158c5b0860b264e1d9299ec37320222c545dc82b912e54cc65a4800d001e002c5898b43167600ac01481c72416050c123840d16994c3e006800f0016427c5898391261e0964586837320222c5469b8bb9073a03ac5a4933f268d10ce998800f001a002c1b99011163e3f7c99b801d124600bc015901f0cae4d0c37786870dc22db454e84330ece1c1c3058b1b0d3e2be2998c00f001a002c1b99011163e3f7c99b801d124600bc015817b203e195c9a186ef16da2a740e88b490d721a8c5b08b6526471c1c7c2509fa13e4d12988c4f302f213b284fd32309a6003c006800b06e6404458a8d3717720e7406f839b03b24cdc00e89231676007c84f860b15f24cc4988924101e2039c58d8b4926671ab433f53119772003c006800b06e6404459089bb03a613bc227845726214cc611f8069005200b417e824704a60d445a68b75104e0a8a84fc37320222c7c7ef909ea6472ee4007800d00160dcc8088b2113764cdc00e833326a613b284fd33d124600bc015800f001a002c80f86570dde1b8454e87670eba0754383933297732ee45c281d9123a12044c24bb9801e0034005849915620d5c567800f001a002c12c84e192522c320ecc00f001a002c3829337003a0964586837320222c5415c81d9170a3cec58284e11106249c5b844e1801e00340058705266e00741b99011162a0ae40ec8b851e762c141c8891d1242259c9878b5d10ba123c44e897883b30dcc007800d00164cdc00e891d124201a4017802d03b221a43de8b7110d62c14270885d10ca236421bc437059d138648e896686e70e44007800d0016096458683c309c20f2c5898b51261e2ee20ecc00f001a002c1c884f9266e007448e8b431676007c8088b1d162a2c8468b8d3713764d54240897f073a4c8c5ae837326a223ec48184f309da178c0cf844902f24d4c4e7896924822844370933103b10dce1c8897f26462d74007800d0016404458a8d3709020e6c11f9337003a24740348067005200b41938335169a0a7c84f86e106e625a284fc029005a003c006800b04b22c348088b151a6e12041cd823f064e4cdc00e8335169a0a7c1999063073a070c58f8fdf0e0a0e449988b49080e427c25f80950e621cec5b68bc10ec21d740e9934ea6631c1427c800f001a002c12c8b0d267a03ac7f78b1b0e5a2db2991d331261e4c8c5dc5355801e00340059011163e3f7c58e8d170e0a0e4427c9337003a24744c1889d11f623e4193934316da4cf49ab935916264c3c9aa8969038e415a9acc00f001a002c8088b151a6e418c99b801d06664d3a9abc00f001a002c21981c703a62c4c9aad30f0a1910ce491933d08661d829a9c00f001a002c226845526214d3e99e800f001a002c8088b1f1fbe1c1499b801d1676007c92081cd269e1d829a8c32d20d623ea9a7c92308653bbe3908eeea69b1c1c97c5349a6922c429a5c263095e0efa9a4c355268f24a4567534596da4d0e491802f00561be432b5341924e2c3267fc00f001a002c40c883319fe2aea27cc00f001a)) (q (ReplayFast.packedGroup 6 0x46446858abb0ed2356a926c00f001a002c26c93409693177c308477380521a1c42c800f001a002c26c8b0d04b22d744cc877312722d245b68b5509c22d448558b151a6e0e740ec802b005a0e2c1c68449164226ec2768335169a101c56080eb0d3a2c6a5a4c00f001a002c26c8b0d04b22d744cc90ab00521a1c42c84e116a20764015802d0ee60e2c1c6893908922c844dd84ed09de0cd40ea8b4d080e2d22888c0df047e0e82855c00f001a002c12c8b5d16aa13848558b5089b313845a8825916ba2d54007800d00161364855c4831d073a0c55844d9801e0034005934904b22d74007800d001613845a881d9005600b41c58409156a136400e833508162b041c6844910b22d54075839d14a229d4275907d83aa230a26cc00f001600342708b5103b200ac016838b08162b041c6885916aa13645c2846b268a2d9497f88c3a0222db226cc1d904b22d745aa8069001e003400584d90902120c55889551e32409c4c2932511860b440de844689b3003c005800d2692003c005800d20fa2aec2708b5103b200ac016838b08162b042048ab500521a1c42c825916ba2d548558b6d0d7a13645b050ab801e002c006907d15762d542708b5103b200ac016838b08122ad4125885908162b0407583a114a229d452a8e93071a1124014868704b22d740ea84eb02560a0498487051ab73d5c44e8d5aa0fb00a483e86b316d941f65aa885903b200ac01684e116a20e2c9a28b65001e002c006840b158241f48558f88a0fb09645ae8b55001e00340058481090641f45584e8383b200ac0168cfe805313845a8825916ba2d540ec802b001e0034005802d0052120c5588cff88d60e323b7c731265100a6007800b001a0764015802d09c22d4442c8029071633fc5c0840b15820e34224825916ba2d547418b6d132a26745c28b7d041224f45b2876f21571c149844e8399fe40445c04cff90b200a412c8b5d1336444242cc4e116a207641e190ba805313845a8825916ba0764015800f001a002c016802914a629446ab8a7519fe2e041c5838d0812102c2248ab5158213bc276833503aa2df45b688591d06003c005800d1b4e2aec3e6800f001600346d38abb268a2d942a6893d106a2be267fc4e116a20764017802b005a0e344938b712572407c4b1924c80532d54007800d00160e741cd802914ea3a249818b0d09c22d445aa81d9005e00ac007800d001600b41c590ab1692101c55a824b16ea4ce449c8927233a2dc457c8cff1cfd4ce6404843316e142ae5aa800f001a002c855530396aa0e742708b5103b200ac007800d001600b41c5840b158242ae0759343163500a65aa839d01be13845a8825916ba07640158029001e0034005802d071a112427781c7028a2b040ea911090b313845a8825916ba2d540ec802b001e0034005802d07160e342048449156a13b4125833516ea369c5be44e184b22d745aa802b0052003c006800b078a21645a4933916da42ac5c28995091e13849b5839d01be05140e39373166a26ec9818ed3129e2ac29b9cb5526e62d9412c8b5d21562e1499c8d8716d94dae9b98b6526722db48558b8504b22d749bd8b5489c3003c006800b09c221649b5537b94a22cbc6c35379866a4dbe3058900a6072d5499c8859169209645ae83c500ce00ac014839d01be4c0c0a242db85b613b2981c1c703de06d40d8936ea15721645a4800f001a002c85586bb09c142ae9b9933910b22d2412c8067005600a4005901f12364c0c0a2810d215606fc4c2536f84b22d745aa83c503b2003c006800b09de3b4c224936ea6ef1a8c8f2537390b24dcc5a45375a4b601129b9c6a326854dc63ea8924a6df1104558536d859612fc2235361878a1234078839ca30f08648c347219d0a13ba2a4c7210a921982769c3c509063b4a9abc8a112e54ce642c933916914cfe3828980a64f06cc086530b904a250a42cc00f001a002c270800f001a002c42c9348a13f3a4c53c485984b22d748088b6d03aa2d541e281d900d2019c007800d0016196c34680eb26ae2a743838db90cca2e1455986151292295c564839d0902120c4c28983156217ec8738741088e023c16888c310b200744b2899d20ad42564a0893d1062105212cd36117024044993800b001a003c232894f26c22e044b486e1005a42545678259170a2d54017802b16da4c2c84f8ac10caa18ac5b2868d267d4c2e5b6800d0016003c985868708ca253c4b486e1001a002c007802d212a2b3c99f936b8d762d2299fc70f129e0764007800d00160f240759357153a19945558ab314ae0e7451f933ea6d304a4776839ea6cf092c2a69066a6cb34dc5625363906a251a9b0d32703b200ac016892916a2117c1c6535f84e21fa29aec8b7139d10ce017802d0fd61ff421944a189420e740d58974a6b71284073839c9ea73d4c3335359805e00b441687bea6af00bc01593558dde4d4e3168656a69f1c2c4ba933f8d9e12040a6844094cf26bc5335327801e00340059327267d4cbe007800d00164d1c5864e83805e00a43f5932f1d054ce635a9280a64f002c006800f04b22e145aa9327159e40445b6933907924bfc9a4cb1b268b1a849a1c62b203d4ce65a486bb213d4bfe5ac84990e1e4c2284fc02b0052002c208917d0296051c0ee810ca0231acc9404f6f847e42ca27cca57073d096612c89491306) (q (ReplayFast.packedGroup 6 0xa60a98487035d007e38d8664801f0cbc10d8284801b345c81e400b8016003c006801f16e24c14005800f001a00bc00f8b7100520fcc9a0476f864e13b236ac0df1b31138638c866483b31c644ba40958e0e1992017c01f16e20034005800f005e4c12034cd57259500be0ec90ba805b209495f402b862e0d4200fc00f001a002c0158b0d003e00bc016806916fa138444687bd2322025499b8b12812b01a45be80291336263c5b68b8526562d3426184c5012901a601481d9001e003400589991316265c5898b8516da252471e84b30ede1ccc396898306460ee41e083f7021100ae00f8029001e0034005802b003a01a41fc877280d3003c006800b00560074034927f003e1b543b9cb5d133a230a36ac00f001a002c00e802903b240445b68991170a252471e84b313060ee419185fb11bd019e139808f021100ae017802d00cd007e017802d003e2e040158b7d00cf2234807402b803e2e04033893f005a00bc03387bf10d249fc5bc800f0016003400f8b8100d22aec44f802907fa0fe455a8b5d0ff20cd401588fa80cf007c5c0806924fe2de4007800b001a2aec44f80290fd620c44178ab516c2019c1fc8b5d066a00ac480860b1185019e006801f170201a4033883100d620bc5b0800f00161fac93f8b79157600a40ec83bd01be250434386d50d5e2d942a68ef51ef2199a36ac1bf0da900ae006800b001e007c5c0802b159e0f640348067090249fc5bc8abb113e00a457e8b09057226ec9368ab1097a25cc5c2406b864209ca034c02f005a45e2033c06716ba239c93f8b79003e2e04014802f001e0034005802d1576227c03487bf0f7621a448c891f00d61dcc1fe931a8ee708fc007800b001a2aec44f8ab504e60cd43fc832311f62c047be8f0913062e12035c00d0016003c01481d907720f041e183ff07fa037c5608ab5066a1fe447d8b0113e2407c007800d00161a1c03580430d6e2be2035d07d025501a693f8b79001e002c0068abb00ce239c00f8b810052076403587eb106220bc55a8b6100d209cc1dc83c112760ffc56080430daa02440e08105036618943bf8b6516da1a342a6860b25da3bd236ac00b0da901a65ae800b16c21fac01481d9011e01a41dc83c107fe1b569a2810880d30034005800f00562b3c1ec8335005208fc191806907fe2b04021828b145636347848b85086725244c140698052076403483ba826b2b6c480406981be2504343934516ca153497940678052007c5c081d900ce003400583f907720eec8228941127e205c139808f062a143c09a81090d4e07b2015c02903b200ac01683f30715007e03484811ab6007c5ba802d005e39fc40c8b61001e00340058815003a1dcc55a8859086600a48ce8939164226ec36a8b850966454c5ae46d5801e00340058773156a2164219801f16ea00b40178e7f10322d848ce8939162a0ae493f8b7900d2120440a9357003901a636a802f005a007c5ba87830f7a21a473f881916c2003c006800b102a00740148773156a10cc0ec8069113a1f6c1dc83c101be2164014800f001a002c8ce8939163a2c7c68b8e9311f623e419a85ff0c162c4c5b683f71582010c09581c725021be434e90b50ef91b56017802d003e2dd43c187bd125e0764015892512be0e349974069803e2dd4016802f1cfe206448d806916b22d84007800d001620543b98ab510b210cc49781d9005649fc8ce8b7912722c5415c8983265e0e2c007800d001600740148b85265e22841f68b5080d31b54017802d003e2dd43c18e7f10321dcc49781d900d2003c0068447088249fc168846508d6024c18d87e9168a15b236ac02f005a007c5ba87830f7a39fc40a800f001a002c3b98ab510b210cc0ec8b43124a1b5459d8989170a3a0c58e8d1716aa49fc434800f001a002c00e8b791142119447d833516b92d5600580670c5a05ba5a8cf5d16b92d0e033800b129e25340b74b3b801a002c00781d9005600b45aa46d580ce002c36a90e6803f003c006800b0ee62ad442c8433125e0764017802b005a1f0499e8b5d16a2007419a8e83163a2c8468b8d57137642ac43487bd0f7e1e144228b790aea227c436886f12021f243e585df04922ee45a18b3b09ea13b400f81a11a6942ae007800d00161dcc55a843310b23a0c58e8d17267a2d745a8801d066a23ec44f927f16093a0e017802b001e003400589390d0e4a048f28bc09ab7003c006800b03b200ac0168bb988922d561c6934696a300bc0169335123e4cec3c28b79267a2d743e0800f001a002c3b98ab510b210cc01481d9005600b449c8b1516420ae44dd892916a20e2c1c683f115822d545c288b11eba3a0a5aac00f001a002c55a8859169a11245ae80290902130c26284ef012a07549958b6c969b246401481d9001a260c4c29325119e070413983c0968b00a40ec83b9078203fc20f485983b20f0c1f08bb88ee7003c006800b268e00a40ec802b005a0fbc1c544e1911a4d6226cc30b060213b212cc78523ed00a60ec8b45005600b42708b510ee62df49268b71071a00a45a68a8926b100a6007800b001a356c55d924d16e242ac5aa84d9161a00a434388590866096449c8b151a6e35426add24d16e21dcc5be802f005a205473f4259801e003400584d9161a49345b884330ee62df4855802904b22d745aa802d1336263c5b68b85111a) (ReplayFast.packedGroup 6 0x435c0c386dca0fb002c1d28a7d1c362d56006891d124643b432944fb80162be400683a5112e223400e8b5509f6220c58288691246248401f80410d0e41f458e8d171aae45b432b87af0fca2aec52c889f163623e4443860b161d45b6005800d074a29f48848e1aa27f002c00683a5112e223400e8b5509f6220c5828a7d1c36248c490803f007a01043428b1b22da2be4347907d163a355c52c8abb0fca1ebc89f516d924614f432b80db268d44fe32b800d22132474876c19312d142ee38c897096eb0be4491889b1d1614e432886570d7228e61bd80dc801b002c1d28a7d2052226455b934100161be458783a5123a29f44b18ebb003a1bbc01e804114722be46d690d721762a7458d87070e06462c582902911322adc434808b011a1adc49e910f10762aec46f8ab5113e3d5c4958b0b159e4a440c28b31001a2c4a51cc00b074a29f48148899156e24744b18ebb003a1be458786ef153a1b84434880314722c6c86b870716ea42ee4ce899116262c2c0c28e3d26320d9a5bac00b0d12182c490803f00821d745648acb0c2a345c14a90bb11f128e60058923007a010434290d513d61c143438b0d132e26f451c907c874b002c491803d00820e9400e90e70dc21be45879109161a265c27d8b7520fa2c7c7ef90ed16361a146d68705137a2be2876c00b22122c341d2801d09f6439c37c8b0f132e2dd483e8b1f1fbe2c5417382b9011a1c0431386ef153a29f481482d70dc200f4020803b006229bc531865b0e0e435c04a89bd0ec21d7457c81c7033e356c89f8ac103aa07447a68b1321da2c441ae8e3d1562126c585513f8d720512884d0e70df22c3c38083a5003a29f48848b1313d6267489f8b1a93d7002c49189eaa27f002c873870301121be453e8701221207bc5898b0f011a0e9431386ef153a1b8400e891d007a010401d8707227e2be46ad86b70b4a20ec55a8335028a2b040ea868d07ca1d8456889bb09ea11244b3510980162474884513f8016439c3778a9d0df22c3c38386e1074a0074490803f008229f4344860b1f0a2b2456586151a2e0a5455d87e50fd21fac40b8825113a240447c8ab7156a21ac19a8b0522162c4a873c91d12c910de1758436a1570bc41a844fb8016248401f80410fd61fd427d49eb8d4243521d2c91d074a259233ac18902d10e960058a7d123a3aec005808d0dde2a7453e90290dc242ac587891d1d7a2c4c4918921011200f4020803114de298c224846d05d62ac44328b05074a2c2c3a289950e1612243428b1b11d22cb451e8a3f227d0e96005891d011a1c043778a7d20524b9c2368367159e1b848558b0f1d7a2c4c491803d00820e94104868521aa27ac6d68b0d0e0a1a1c560862307ba3fbc3f58674874b002c86b8e37074a24a44958b0d233e2ada85dcabb113a1fa2855c91d21131be44b2507d927224a4567818506aa2c4c1e88b1096eb002c5ba4d5b8c9e192c2cf4d3d85d20b3a69ac00b1a6913ee3f28aba830b002c27d801d08ea022c0468a7d030a34f41e184050802100c1f68b0d069e2b04588806d05e6462c4b68967123225244a78b0b11c22ac424c8bb50df22aec587869915e134f6005818509f611d40458a7d1a7a356c48e896716fa0bcc2eb834f00e6226c0ca8233071d356e0058a7d070e0bbc8144d3d8016061427d8475011625a497d891d069e0e1c14d8e1904661d465bc8b0c830b002c23a8089007e00f404581851a7a25a448e87511ab534f6005803f007a34f483e8355077941f600584751a7a144453e907d2316061427d80890116356c4b38e1b0bae226c17b838f01b2422269ec00b08ea29f483e81850112022c20283ed161a356c69e8966a0fb002c0c284750112022c53e806d203e14441f68d5b2052046a6adc9491ab5407e23a84fd032206344b48b61923a0e220c2c4fb003a11d4284850d07861014200840307da2c3455a8ac11622203c80f81912346079c0c28b6112d22a745878b2312921a645588b0b12721c2c8b6501f801611d40448a7d03da34f4741c6f912d913ee00584750112022c74184fb08060fb483e806d112a25b480f850d21131be40f6507d80163a0c1f6840109f611d4044808b14fa41f44b689691ca6223448e8949129e08e4268838d031a143283ec00b14fa40a280fcf2112ce356e4a784d08a0b06440f644fb80163a0c2028b0d14fa2c9423a808909f60d242828d5b129e2c8c08d8ff5831605aa6adc00b011229f40b88ff51ca6356c808c0db03313fd60058a7d20213a0e0058a7d08ea022401f803d01163a0c1a583491fea4046814896c9feb002c729888d0472428c1c38195123a25a2741c00b08ea422428485111d062204729891d031a0e22741cf2112ce24741de84d09b3310047fa4d5b801629f43818d3d9c362de269ac89d114e2ed455d4bb987120e342048238970b036c1c64b819a2e3c3a5bec00b14fa34c44a5847d0e0625a25bcc927156d2dd63438bc1124643525b8c00b24f12db6387875c96cb186c2ec4b61931626645858b1316bb252408d4b598cce17ac332430d84920c343e5421b8436085c69e4b55801629f44c5899916162c4c4a4927096a303ac0934b4d906a1af449e4b458d7a443a5a1c837128d2cee4688982920f06e408448c38e323cea42cc9070ef91f6e40089388ee72084716402f8e0e198200fc0e9003d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c04382b906161d6c4f3c92923d51d6e6f18bdd01be2e245a08f6117a2039402189a71ffa07dc19a8be525be1d6a185d3471eaa2fa46cf8bfd1e823e9c40a8c051fc60ae43f58ecd01be206c5ea857712722c742c8849f17ba2e2404b89e7061624a45ec8f6117a203a402189d31ffb0cac120828a9ec3028c05083f10291279e06f8b890146028404b80e501da2f444e98149115e0fdc4bc849117c90c2e76680df1b3e2ff47a08fa710362f542bb8b891682268c4f3830a8aef028c0508f6086174d1c7aa8be91b3e2ff47a08fa7102a30147f182b9093e206c5ea87eb1d9a2e2404b8939163a2c842c889bb0aee03a402189d3115e0cac4bc830b051515de5ee80df014602845e880f3029206a40cf83f71ffa2f9224fcd9f17fa3d047d38815180a206c5ea87eb1d9a037c7aa8be9268e2e2405180a1012e2d0407580f101de0f545e8893902922c5415c8d3705ce15dc93a85451fc6127c693457787aa090c73689290aed127e24f88af12f13f8e17385489e833d545f493471b3e2ff476680df1e823f8c58a82b924d14dae29b936aa4d3367c5fe892712522fe45ec878324d21edc3dc8537045a4dae53e863101a6194c925811ca4d3249c5fc9347110622346008c051f4249a479d4fe39272249c494880d10262fe45ec8c0517aa1e0c44692d89e83028c0508f409eeb052c0a480b102193b367d08f7524d219947aa8be9268e029c0528615141e2cbc58f8ecd100e20345fc8c0512e2227444689109d9b367c5fe93470146028449c892907863b345ec8fb517a13dd66cf8bfd268e3e9c40a8c051fc63e8432892691236199430a8b2f12e23cec7ba888318013f8e7d387b31b3e2ff440d8bd50fd64d1c32d8fa124d219945078b1f127224a41e183eb1fc54d6677e8bd09eab3d547d34f6187860fac7b052df890225d2934c0a701461c14387877917e93d566cf8bfd1bbb20646ee4f41878605247668bd09b3f196c96f92751b3e2c547aa8fa71fb23d045f44fd985ce0a527a0c7c10cb63d04415853d180a3f644538d329eab25bc32d80a70146020c0438f549b3f25bc32d80a70146020c0438d9f1eab1a2c3478bf517d2249c5fc92690e9204743bc4d9f8cb64b7c9a380a5014624e449483c317b23d546cf52df8f82029c05080870fd61fec96f8be8a4eb1c3c5fa80a30e0a49d29a4c0d90ca54b7e2d292df0b4d4d1e4c6927717e94d161f68388944b20dc512534388d60d5c21f4b3b92a22cea9a0c98b12e14cf66318c8f229a322299dcb35137613b299cc3bd00d60eea99bc483173a47fe8ff842a859b25641668864a64b0e2c1c3819326494cd61ab8387265f119c2348072a6530d643c4838b070e1ee43dd81930baa4c9617c8072a6370d8c1b28b10a50b0c0c9425319904a36fa984c40908160132982ca1716654c0e3488ee6a5ff18ac3508650a5f7175c0cb8072a5db0d5c97a45fd91921cac2fe52eba5ca253c37f8e9d1b024b9e2368966a5cb253c4b4896508de3602971c94b147211f44b452cb92d225b448d891d0cae1ed41c652bf8c421ac43bb52bb90424ae613287e2a54712dc4c2528f9292237425a8982a5032f740098011002a2c4293fc34b122d009e01380250f4149e65a38bcf139537c624c8d2b073622746f850b58c5a1b7205dc0bb216949c65e88013002a0044560526d878a0e6a926c1bf021147de2d392eb0b4547a60c980dca3cb313c62e8c510fee153476491c7913e316a8d8cf1307360e7412580eb18452da66168c59189231746268c4b18aa0cd44ce8b689e27354465e425f847e20c45fc882517fa20ec5f48837180a24ec3f5825f1e26353a12fcfa1106e018c03288311136252c4b48293104a24ec042898304be46c413a8793040a219a8d8c06300c212cc25e847e84bf252c042808300c611ac1d9825f06aa0b3c1c588670f22034c53e4f1390d222743e58f7d1602395478951a3814a0284151893b053d467e1998d429b17021404180870c5a19843838bf08017002c6c5519d80164b8a8ccc00b25c9462e00592e6a2f3002c947516d80164aea70dc00b1c3522160058884a28f002c8c5510b8016442a89fc00b23d1373e0058dce9c87002c721510980164a8a882c00b238d43be00591b0a1ab002c8cc4ee180163b82814c00b22093af600591468117002c04546f180161bc2044c00b011100f6005803c811b002c046403f801600fa75dc00b21a901060058040976b002c5da4ead801643ba440c00b11013a8e005902882af002c0ab4e9d80163a72737c00b1cdd21fe005887e9ca7002c75d4e2780163a8a6c0c00b1ca5352e0058ebc9a93002c7564d478016389a592c00b164934c60058d4896eb002c6c04b558016352a039c00b00e528e60058d3089f7002c6a344398e961eac0418087123a248c2b487410dba3fcc21c8968874b065c0c58442801b2d5427d800d074a24744918b750d6e1aec86b89690cae064c51c50d78baa150283ec5410cad2dd658684fb16f12d5600584fb001a0e9448e892314fa19442ea854116aa394c6988b7512d113ee83e800b001a248c27d8b0d245e2be44f58b1b074a220c582888d003a29f470d8921007e010434386b3161e182c88486570a4e1ebc3f28abb0fee153476e8ef489f7002c1d28a7d1c36003448e8923007a010489f907d09f636b429e86b10cae) (ReplayFast.packedGroup 6 0x39e441d91eb0b4a250c1e2854308262f447fb8bed0c563d147e280dd1b0a02d43a2894d12493fde387868d1aa63da48744ff39a6e354a7d3c71905293b2e4078bd487430f441d04ec7865a467a6ccc4b31309364640b893e93eb15346c88a8e8e4703a439186648eb70fd481f407f9022010c1f2807e8db701a436d892506ae3fca2f7c36314f917862f085ef11f115de2478d52885349dc2bb8c090eb610a435a8bd08eb715dc6048fa70aee30243ad8c0d1fee029c0518ecb0efa1c1493b8687111a220c6028c0113163cec5978e891b311d6e765894912d215dc6048fa713ea3fdc224875b010602140438ecb0aee30244a48869014e028c3be870524ee1a1c4468c050d6a1ac45e88be908523b1c934806913323e6c58e8b151642345c17389bb1e9a19844fc8bdd0a860cd45ea8d19903634624fcc9f909d92b5619a84f493eb3fdc3ad8ecb0aee302405380a30efa1c1493b8bfd15aa468c5fc888d11063014600889f134227d28d1c5771e0541f63438069010a020c04388251e7a468c3f08bdd076608fc2a1906723d53fde83e8ff6a4d32f94917c47513cd41f67658d0a9fef3b2c05380a30efa49dc041808712ca253434e87489fcb1fa43f08297108d3e7e31686d69d971bac08e4d99927220344fac6b117d11eb6291856e8af7148c2b940698af630240348fa6838b08fc15140698af6302448f87870f1229f44948bd901a601a43d28fa10cad01a67658d990af630243c4878714fa24a45ec80d30f062ff43c28c0100d2247c05280a113ea0714602889f12722c7458a8e0d1aae0ae43e487cb0a8608fc7f28be914b22fb47d08f9f0cae194c5fa85270f5a1a8c30582a317a2464c5ea4ecb8af630244948bd90f12247c3438fa126d619426ccc57b18121e243c38a7d12522f64069878312420f0c6cc838b17a208cc7654fe5814e028429e85a08eb34b5c19a875909e93e7e943875b1f3d071605380a503893e7e3828fe5181927d63c18bfd0f0a15ec60480a7014a021404387f5180a27d44468ff69b33029405180a1010a0f0c0a180f717ba09d41ea83d107962f545f28d9917b13bae49083f507752a5606686c493431a3c773457b923e3e8483e8bf90af648bc5f4457b810e15ec7d0891f12320214041934717ea268438286d717e21c1c77549a1934230349348c05268e2fd4305907d17f21e0c5fe87851802227c3fb8a950af61a1c7d08069123225944c1896910d21e8c47c893f16022c1c27b8f7d1fbe2f9487d876517da07547cf49a1a4d230149a38bf50c1641f45fc878317fa1e14600889f0fee3e840348919134225c45988d1711f221a44b25347a0fa2fe43c18bfd0f0a30049348c05113e1fdc9a3857aa4d341f47bb8bf8a0fb15ec7d080850106021c032879724d2431c3c9879120f94d1e3438fa1014e028c353877d17da49d63828ee6a4d3247c35b8f610cad41f653e80d31d993fde47289108e1307543844fe59fee01a44b84f8b8fee3c424d0c91f1232268242ac1670db915ee7d0891f127a3e2c2bd8c0d128224f47d08069123202140418063010e01945fc8fe5180a3fdc4b2886911361e2c42a4fe5927a3e8448f80651fc915ee49e8fa1123e01942bd8c0510523f9641a8f610ca13e2e3d286509ec3147c2a04ecf814a028c76748559d9a2fe45fe88e7080a10241f98be517aa21045ee903d15b63e2a2bdc8e7128224f47d08919010a020c031806512d225943d1889b10aa260c2bd83f3076515ee7d0891912ca24f43d18ee317f101a648c857b18123e844b4896500d221f442a8c051ec2250493b8bf51d1a26744c184f717c93d86034878517f224642bd8c091f42259443e8c05010a020c04386b317ea2bee4ce8afa80d324642bd8c091f42259405380a300c601946008069180a226c3c187a317fa24f444f8f611d1a2fd435386bd0d821df45f68be917a21c147aa4f61980201a4602806300ca24642bd8c091f42259444d878317fa227c3d1893d127e2a544b4898113061c1427b8be5133a2fd435e86c10eb62fa45e88f558fee4c0a034c9190af630247d08965123e3ddc0348905127a431c35b8ddd0cad01a62bd8c091eee24647d08965123e029c0528915106a01a43288ddd8a3e435a034c57b18123774606820917da3d045fe80a5014e245441a8be90a9a1fac48c89810e0a260c7bb8f6517f23e844b48921010a020c343893b125619845ec8aaf1fa601a41d94f41918e3e5a6eec57b18123ddc7d080651bba1e346d390c7123e1adc83e4ddd8af630247f2896f1eee2fe448c8fa112d2247c05380a5010a020c030808717fa3d9447289150fd620d45f48ddd17da24ac5ec846b1fa605a45e886dd26061c645f84ddd810a020c0438ddd17ea265457dcbe515f63b3649591ea9bbb1a9c93b457b9bba30344c58c051f4e1e0c3c2857a9bbb3e9c6ee8c0513322f9448c80850106021c54a89810f56046c4f34ddd92323e9c4468d9f9f4225923adcbed0e5a4a1a2bbc6b324ed127e05180a101063dd2185cd9f17fa0c2c3478be91bba3e9a185cd9f17fa4d1c7aa8be91d9a037c7a087eb1f4e206c5ea857712722c7c507830b24ea1512185cf410fd64d1c76680df1b3e2ff47d3881b17aa15dc49c8b1524ea3d043f593471d9a037c6cf8bfd1f4e206c5ea857712722c742c8849f102a30147aa8be9010a)) (q (ReplayFast.packedGroup 6 0x20d47814671893e30347d0892718123b8c5ae8be504bf10a45fa899d03aa127c60689491f4225944b48f41089221a421c8bfd0fda239c042808308d62f8412f8bdd0766120c4c184ef113a29d453b8a511a2e354c81e88f917da2f543058409128a2fa212fc49f181a10e4087879700d20d541f98e47124a24fc3388da504be3d1e35b88409e8325240878069078624fc4a08f4117ca0f6c1f283cf17b22f545ee825f1b4a0d5449286718ce23d2a7a0c0850106021c7e5847517ba0f248f54f3d80d2217257dc6370c6a29f2517ca55073d10e678184391a9e2fa24ecc651218e195a21cc927181210e45178afb180a27645f28f3d17aa20943cb8fa1093e3034034806300ca25244b4893d127e259444d88d116763d5c3f187e10e0a19cc148907d17d93cf62148bf5133a07543058697012e2d041f28043066a1e741458a330b2236547498dcd14ee2c0409691930b0a2e349318903120205f429582e3061e4b0a4ecc92713b230226c5c95110b92bee24f8c0d1e823c0a517c49f181a201c4018c091e82301221cc49f181a01a411f8f8f17d210e43f58803201a1f8a21cc23f00d246b43f18439103a3c0a3edc42917ea18ac6c58bec88733c0c60287db160210a45fa8f8f235a3e840428083010e3cf45178afb087128be24f8c0d10d23d1a21cc49f181a254411f80690fc620945ea842917ea2fa430587e90f2e021c8028be5145e26042b68439216d3cf624f8c0d0f2e018c03290e88fb710a45fa8f8f17d2182c11f8069235a1fa42a187e31e7a2f747cb869715263a242c287db00863d6c60451ad893e30343cb8fa100c6019446388d121d3226c6854f3d88522fd47c78be90d2e1e5c7d0849f181a01944938c091f963cf45f28bd503aa202c1f2804321d2227446388d1180a182c4ce833512022c044f88d95025a0a340618ed91e1943a67c78be9124e302479e8bd5093e30347e58be508522fd434b823f00d21f8c40e8c05133a1e743828f569f6725244b447db8d32265c3ed4f97879e0f4c1eb8be517aa36a46044f8f924e30246a7c6b7221d127e781849f1a9d3c3632c86530c5e1502785c39f159b3aac1444a2f9f4201840328f450d424bfc8be8eb70a821b6e00c80dc893f3c0c24f8acd17da3ecc7d086db0f2e01a4030862b1e8a1a8478580dd06aa0fcc4928a2f17fa499c60288a112963002785cfa125fe18ac4b7842900d2020c043806500320d840818541124a36147c7874517fa255c7854acd959a3c0c36d849f1e7a43a2566cf03159a2fa42148bf51fc22f44387849f0db646b444e899517aa1e746028f9721d11e76405804307ca075419a860b0eca2b245658d951526345c14691930f3a3c3a566c65b1e061b6c24f8f0d15993f867f08f02a35b10a45fa91ad0cb61a243468be917a20ffc5d28acd97fa401c56651ad872210a45fa8bed235a1a5c5f48f8f21d328bc5fe45cb85be0b8c27a45c58b9617143b34f4f8206030268dc71323ad1b6e781849f0db6346c79e8bd510162fa4786c087010a020c7668d2387e62e9268dc49f0db6346c5fe87ed0fe230148038be89a371fac3cb80631a46346c6048f4f17fa1fcc5ea83fd1e1a43a411d4f4f9a36302479e8f8f17aa202c5f44d1b8fd601a440487ef100e2f545fe8d1b17d1348e3f580a50142348c60488090fde2f545fe83ef1d69348e3f583f312861aac5f487f110162ff479e8bd48db73c0c36d848917c2120424f8d230c5649da73cc70b12e1348e24f835d00d227a41ae8083123618b4318862f1e9e29f4223820507720f041ff81088db7127c2148bf5132a1e5c0418d2317fa249c60486db17da1c3c4bc8b2f1efa27ec3e58be9047e24ac7f08bd90d6e0fcc6d28e79175a042236dc9271812348c5fe849f0722196c8d686db165e2cd47be89bb0f9608fc315937324ef01a493b537388522fd44ca84d312de02140418be1099a488c5ec92c986aa4b2293bc94f1ffd348e24f8d2317aa3cf47814fd383fa08e2691c797093e09dc4938c0912de49dc26980850106348c4a5894f099a3b8c1f983b904da2ea486389409a47127c93b8fa100d202140418087124a348c5f0896908d63b32691c49f010602144b784d308421334771892718123f4c3158d22a4ef0214041808706aa3b3236dc42917ea26544b9449f97ba127c5ea86db268e2ff493b8f02a6d721d44e15347879a1fcc12587cb250f2b9452b8e6ca4ef1b6c5ee849f17aa0f34247842917ea26547f0897317a22cbc59a81d514a226ec6a984f317da0cd43508da718091b6e5ee849f17aa123c2148bf5132a227436d8b351376249c6048a2f17fa3e5c602833524c62f447f0c92b1fc128be4538a2f18091b6e2148bf517ba2c9c7d08ee301060214043842917ea3fdc5f889951b0e34845f687050db549a631986d6a3472944736508b9142422c81e46db8c661b6a8cfc63b0c7229f2874c0a501420aa40fe82a69fef26543858d20893f127c7814fc590fa259224fc49f180a021404180871f563b3224fcf030f2e2f742148bf51fee2fa43058fc517da1a248748bd10d76104c24f50e98e1e123c4ca81d51cc63f7656287649f8b3e8405280a1010a018c03292ff0c561a847a285410036146c3408fc51fba250c11d882504ea0a7a7fbcfa117ba123c4b7842917ea01a405380a1010a020c03080870d6e) (ReplayFast.packedGroup 6 0x30347468378861710a45fa806900ca2fe404b87b71f1e3014305874f180221a40518bfd0cb615d46048997101a0c2c606837991423f0c77e430b80d201945fc8fa118121eec0428083010e25240a18657124a0df44f3414380d2021c318862f0ada29f40fe87e481471f0404b806517f210a45fa8069010a021c3db88691f1e1d3c6028c0111be182c3fb889f21f63df458088f9132e26747468c0917ca25247d0893f130613dc4b44097814630243f5837917da01945fc8829180a20c45ea881717fa025c606854d08522fd43448069010a021c0a187bd0e9e300446f889f1eae09ce3828ec8828701945fc881717fa1fac4148c0510622f5404b8c0d0f6204667d08d0a812f15342148bf50c161a245c480971682264438788a71a662b1457e8a8f243a1d9448088f90b0a15f4195833506621724021827b138a1f3c5098d5703422cc44bc40a388520de45f687eb0aea01945fc80850106021c49781191036205460282730f62028c6008143181a0c2c3628fa113ce21b60328bf9045a036432b86310c5e29f20a1c06911a2362a051cbd5010a020c04389e708522fd44cb8bed0d1201945fc8069014602840428083010e08b4726886f10da367458e8b15163e345c15c8d371fbe3bf460689491f261c1c5f88fa3233e2f7449283d506ae0d6c1be837517c204340a18fe71e2d3e4e2148bf5132e182c3448b89012e2d044de921d0eca1b844e18b5d17ca073496b88a51146273a77ec70f1e7539362148bf5132e04745808e891b3b24e43d5c3c307ce0fac1ea8be517a22f7423a835525e909ce3f58379023201945fc881b17aa2054602842917ea265c5f6868900d21ef4434874f180224a45ec811d16023a2449c83c307d64d6208ec42917ea182c47c90051df222745f28c0d16ba25243d5898082330de45f6892f0fd615d40328bf900d22ff408e8c05108a09cc08c8d8d21f630043de874f80ca220c5fc411988522fd44cb860b17da153434480a501422c5454789390b0a0f0c494829f17b208fc77e92f302322f42139c11d125e15d442280651f262fe208ec37917da2ff42a6842917ea1a243f5806517f220b47c78bd5023a2f741ea874f181a3f5c1398939133636745f242738496393458e411d810a020c04389e70fd60de45f68bfd08522fd4344854d00ca2fe44168f8f04e61d3c60680690f7a08b47d1811d1a153e8e0348953233e3faa57dc68905291d3e2148bf50d12263438789391fb22c52139cbd517da01945fc8069010a0f0c1f083e717b22f941aa87bd045a09cc2148bf507720ef424084b301be30344c6870f0cd236d4474437980ca2fe40348379180a20a4416881518122f547c7874f07860f841f583d517b22f445ee835501fe3c143de81fd26711d3e1bc8c051f1e01945fc8829102a2ff44168bd50fd601a40428fa317b21ef411682730e9e01945fc80691f1e1ef41168afb1f423eee06c86569e0b0d5407f83f107791d3e0328bf900d23e3c3de822d15f608445e880431e0a092c3a78bdc9e0b3e3c05380a5051228ac6c68f0512251d3e5e88043181210a45fa86951f421d3c5f2899b03aa3d0458f8e9324a604b23a7c355008610a45fa869507da0ef41dc80df090212cc606898d12722c7458a8b1f0b22383415c8e93051225cc4ba812b0f8e1d3c2c24fa386f23e8c6024f97802e03727c7c065111a2fe21bccfa106f24bfc60443798fd60214041808706f23d2e74489e71c9710a45fa89970d2a3d045f2893907863e840328bf90c563eec3288bdd0d460d545e883eb17aa08cc7254f419dee24e21bccf411e962f947c788691f4201945fc806912d61ef43158069010a020c043892506f2279a7c7cf8f129230327c7cb2f08522c9c5fa4f4b9e822cbc4348f4a9eb71c4c45693409e9710a45fa89971f4201945fc80850106021c7a5894b245e47e27a5cfa11a1630342148bf5010a020c0438c011e761c2c3828bf1129a49a27a0cb0108522fd44cb860b1f421fac0428083010e23e4481889d1e823d0c60088a1181a2d744f34f4380ca2fe4034808500c6252c441885f23f21ef40ff8465059d3d060328bf9113a2f9419a8bd510362ff4453889f181a30044a488831e793c0e0fe87ba9d9f11947674ef9902245aa771c0d9080e0e2a68fc06517f2206c03480870c6218ac53e856d1a3d17be1b285ee9db301945fc80871f423b6432b853714fa15b46bc4ed980ca2fe40308ed90d7619347af80dc9db301945fc881b00c236cc6df841301b9395e7a280b11b0937ce247926c95b32c645f44ad3840e09c2533c23f1be528c627c8ae493b34bfc5f649459526481c97f47db83fe08e2338c46b12d5116e533845a893f1ae4329443988522fd4343868b1f422fb406c927a84bf101c35c80d920f501960328fe117a1019624f8c0d08522fd421c8bfd0ce22b4c56c82e71b9a249c4958c0917b23e844a4896916ba2f9412f8c051e8608248038fab17da2fa40328bd51cae1a342a6804314621f6c77c46718ce2301424f8c0d1f4225247a18969128a276476c80658f2e0194493892b18122f6478683811281276621c8bfd0ce230144a28be90fe2127c60689490f2e3e844b288691e8610a45fa80850106021c3d089270a4e30244ec82090c5a2fb45f887410e0e260444e9302928b251435b8f02928b251449e8f02928b))) (q (q (ReplayFast.packedGroup 6 0x2841198833055101a60328bf900c22fa458c811d17ca01a460487eb087210a45fa806517f201845f4882b180a265c49c8b1505720c2c604806517f201845f4881908522fd44158c05132e02140438c0d11c6047c2e48bed1dfa30047d08f4280d330240308be900ca2fe42f78c0d0a7a10a45fa85c917da1c3c4c6843900ca2fe403487b70a3a3e3c3a78939180a38bc60045ef823a0c2c5f245c99f4201845f4806524aa2fe2148c499073504760328bf900c22fa42738439023a2cbc744829100ca2fe40308be908522fd44cd89390a7a14760328bf900d21edc3dd8f8f04663b2c602429180c22fa40328bf908522fd43f5882f1812266c49c411f80c22fa4032853d17f1047608c843900ca2fe40308be900d2047429e811f1f421eec491837d0cad04762148bf5023230244cd829117ba10e40328bf900c22fa403487eb106620ac40c893917aa30145fe8b1d066a092c68b8591050a04741088dbc887301845f4806517f210e4273cb1918110a460308be900ca2fe41488687087230241f98b94887310a45fa869908722f42148c3550232047e0328bf900c22fa429e842917ea30244cd80691f42047c3db87bd0fd620cc415886d12722f546028bd116420cd40ea89bb09ea11244b6411f80ca2fe40308be90a7a3e849288bed08522fd44cd80691f1e1d3c6028c011dfa30344a48925179a18bc53e822d0f761fac419881912722f545fe8b1d066a345c08ec8690e9e047c47d411980ca2fe40308ad8814f27c46ca812b0daa0a2204bc0c31cd101860308f8f012e04646064097852210a45fa80a717ca01945fc80611eee30244cd8f8f010a020c043811d012e2c5415c84e71f4225ac2358be1091248d447487050e162fb49348bf089cf01945fc80611eee276208ec06517f201847bb8c091f1e01a40428083010e0472148c42917ea029c5f2806517f201847bb8c0913363e3c03480850106021c4a4894d129e30345f88be10e1648d45978e89012e04763f58813023a2f5204bc42917ea029c5f2899b0d2a01847c7806517f201a449c892907ce2f640018bd480c3029c5f280970aea10a45fa8083010e30141488c0d0a3a246c2738c0900c22ff469787f7114e25345938745165e3df44fd92c717d9139e28e8291181a10a45fa8c050c16029c5f28695101a10a45fa899d010a020c043894b129a2c9c6008bf1165e2cc459988a10e163a2468b8fdf12722404273876480c314740328bf9012e14dc14880610aea10a403480850106021c7d088170f72252c4a688e10e8a37ac3f1856d03fa395c53e451d80c2367a1bcc36312490a460308118823b4b644f34063901a0de2030c42917ea029c5f28c05133a182c04b852700ca2fe403488690e9e1ebc600806118121a54406806312920a447a08ef7163a0474706889d113e15f482d8bfc8523025c406842917ea1a54305852717da24a45ec829117fa0de652c854d1db90a460328bf9012e14dc406842917ea1a542ba80691c9a3fa468f8bd480c730140308c09101a1d3c600886908522fd430580a717ca30341bc88a117da3bdc08e40619f42018c0328bf9012e1ebc053806900c20a444a4893d12d214dc31f89251fd217bc23f42918e9e021404388e1180201945fc80970f5e21a42148bf5180a182c2ba85370b91029e04b857500ca2fe42148bf5010a021c148851d1682029c4348f8f0e9e1ebc6028c0111c2182c2e4c4e517da15b41bc8deb0fee2ff2053c29100ca2fe405380a51ee2025c28e8c0d05223e84293806517f210a45fa80850106021c6028e8d0c16172460088a114f625944a6907722262fc45ea8bd10e16204434b89771c26464a2e4c51d010e02142e488e312963cf22e4c575168201945fc829100d2205c3dc85c917123e848734b898c6201a44a589248b9301945fc88171f42018453e822d0b921a847a28943082203725a0c06517f214dc04b451d8522025c0348b410032006c28e909d1f963e845ae8ecf06cd2d06148806517f241dc5ea8fcb17ba3e8404b808522262f445a08d3315a63dac5c4842917ea1a5c2ba806517f201a404384e50f722fb42b68f8f0fca30145fe860b04964bba699c097052201a4699893d0c7e4272699c09700ca2fe47d08b898f5e342a5a0c06517f2101475b8ee9127e19343d9838a942718ac492429185223d245ec830b9f422d72148c06517f23d245ec8c09012e303414887b51f1e1d3c6028c01101a228423a811d0a6e0f0c774838685233d245ec84751f4225b208ec42917ea1a544348f8f180a182c4cb88f90147382c49c409781462fb404b806517f210a45fa80690f6e21a47c7874f180a30041488c09132e20341858bfd14263d7c7258bd5163a345c08e4a13852227667eb8c08861701a40328bf9012e1edc7c78c0505223024406842917ea265c305874f180221a40518bed010a020c043889f11f23d2c580429181463e844ec414380860f9414640a3812e15d40328bf908522fd4034865b01462ff43db88691f1e1d3c6028c010c160c2c1488f5f17aa20440a18378852315d404b865b01462ff4034806517f21eec18585c9010e455c148856d0032148476c429180ca2fe403487e5052241122e4c069010e006c0fe856d0fc9050e034806517f225247d089690f76050c32886570d76249405a837d23d10de6602842917ea) (ReplayFast.packedGroup 6 0x6c62eb895d062614342848191082201cc1768443087e412c0d883650dd605aa189c5d712ba0bcc039818b074a11041898363069e21f41685393881e14242858345032201ca9aec8b926b94e4625b8982a71f22c44d0538d81aa0e229c5c267077911c6239847100e54e267a292ff03264e1e2ea8072a70b36dc29a86c310814e0e385868d1b714e061ff83fd00994dfe3508f62a0eb25642369074a6fb1be47d9537b929241c29b9c83b0d6e0ff44a1536d87de0d549295359a6b2305c1e88c12a6b30fa41eb8c64a697330c6148cd119f232846468c7719ba120c383899d04354b4e3c092d30eed4d0e70d87af0326196297dce5325f64cd274fc6b71d3d4cd64b389650e02462a998c2eb05a54cbe261826f1b7a24741dc5325933a4c92994c2270f753e564588f951e114c9619a9262a61308941c352fd92d2259497dc893231544b63f1912d0fc90b261648012a5df1be468552eb924608a423d838ca5d323744c152e58c5618c43178b1b124e24a465d8c51045a4386972847b08fa4382972c92312360e345c286451c3625aa971c445037605aa5c2c92317094b5e0f5877888c7118c2308072a59f25ac963c46f258b11b403952c392d225942378e1aa57716a46a150e1923e01cc70d90e0a4fb488c7298fb788da3a8a45fc3871f6e0e32170c9731cea22fa16dc2e105b549ee1e682431cd949de0b58073037611b4160843e893f033424f406180c24bea934c0612611494e0309324a48b018499a522f80c24baa911c06125c9487603093289d5301847544b7180c22dc2005c06100154676030919ca33301848cc518b80c2462a8bcc06122f1386e0308e1a910b0184442514780c2451a885c061221544fe030913e9b9f01846e74e4380c2390a884c061221144160309104a30b01848c250ef80c243ba770c0611dc140a603090289d7b018475e401380c2004a008c06100210056030801482af01840ab4e6f80c239ba43fc06110fd2a260308a889ca701847294e2780c2389a6c0c0611b01352e0308d4a9a9301846a44d4780c2351a592c061164935fe0308d7e96eb01845ba404d80c20132027c061009d35ce0308d7280e701840394a3980c228e227dc06109f53fd6222843f03763fd2905c5610fcd481e03080850022005400980410fcd3db61fd8f6c9a63018469851f98e0e0a528f6c9230c5e18c41c582250079478e06c818f03224bd44918652a3bf0fa43498938949b1a3c52651d780c2462c4b391c785ee0e328dec061002a477a80ec0610e6e1ce480e51ad8e0a26128cfc98317ea0f02751c0611d4545b648f85d50bae195a8b5c06104664b643dd85d5264945a667d848f193d457e636824b19ad43ce247839c9b57229c3fb8daaa1d31dec3bf85cf0c49439e77a8d5907394396030932ea1bb0be417b838ea1b71e343c78ab4a1ab018400a91e297f301841de87e517f21f8a863c3e9127118660c586189d0f3a1c84dc0b1020d41f649087e5215241ee1918270a04f194c32b86b10a813a760308e9ca01b1bb436e500793263fbe24789789fd30184008801516f93f9e432885d063e0b3a7f0c0610026004400a8ab09fb321747ec8862955b120c1e88aac9fb31e4c18e82ce9faf018497189649f9731ec4c78c8c9f47018429e91cf0f6e1eec6f785d705ee01ca7d0cae3141e1a2438782949f27092c3ff87cc9687103c5a14f798a9a1a4452c8f790cd13e3e08183c09eef089c86f4f7186ca0d8c5674f6b811e024c2b68f4b803204226dec8dd131118660dc8dbc8bfb15ac30c85fc9e9306340f54f43902a1f8a7a0c8190fc53cf62af867c9e2f22c462d4efd9b2e23a2303c6070a5615f277bc7311abd3ba641c89169db312dc25a91ea9d9f070c3be4ecb8e561cbc8f54ead820202221d1c49907453a3631287769cd312246264e57839a4902726c2610549392e353867c9c5f17dc0434e1391624d1a705c3c51dfd37764958c849b7b02dc0b44d9f80c226145fc89809b3b0184008916c9b1731748e38c589a7b1f243f987ed188534ce13183b89a3f07bc0f8818d0096051a606c4c31801302639d8c0591ae2602600c8d913052ff619288de97f306fc6b94bf5864602125f6c1050cfd0216030808497d3134c97e4577879e15da5a0c69916812f964c88efc97930d845e44aa980c2061c03941d7a21a075a10dc68d15510096012821a97c300e49744bdd806e457a031c68f00c526863fd89a097b3227c7aa4bd5932a47b25e8c09b24152e5631790f297132dcc8b44b4187d23fba002c9910009133e44784ce964f266496b4b19932a488a300c6890c01155628c855495b317ec86d4a7d90264392378c6d10de129ee48f8eac94b31fdc87d4a4591964aea4ecc955266125de4ac936c920f1e3c86e486d92aa409a3d5c94f26850b363c982cc8e9f234484045ef87ea4d2a2e4c69d24f914b628b852c8a3b0d7496744e7863646f221cc7a91bb910de105843683ff07fc69e44298f164b12185c0610026004400a8aba823f01840098011002a2c4a08ec0b7120d04660308011002a004c5da40a5988a099c677408780c22912042c01321a901a611b87bc80cb0ffc922406180ca2fe40308be900d2139a041c465213501a60438085010601a44f340a18a7a195a034c0690232302405087ab17a9028603483c300c22fa40328bf9014a)) (q (ReplayFast.packedGroup 6 0x31a464984831e2554468868bf28837051420d53b794a2297210fd3b7043d543e64f848318e951cea398c3caa1b04644838bb4aa1751c4a7c5509816200f2a83c41d1751541642e831f10c9540ea8188a718ea430c6455503990e430c638425d84ba083a111c223041d238e04788e2a7db0d849f6550191ba09943f454ff845e0e1a393c7271ec50a761c4829d071953f61ac942ea9f753b492554f999ce53de4958c5ea9eb31ec2478c62a9e74d1c94054f18d0224940818793007953b636b94ed0db953be4a690b5249653b60de9464a9d73dfc4bd54e998361a3c60c532782962eb49938146a9cf16642cb8776a9cb32142448c98a9c715042e986d6a9c300440b454df924e3212a6ec4831931536ea6d88a7114233aaa6dcced116233caa6cc92506ca0d8c75d54b392421e4ca5954ab86ae52aaa6bc1bf1b3953561ab8924a9a73a3c99254ad8c72255ca5654cfa99e534466d8993192d53464c88995193d533e66f8cfb133a328aa66c98f1316327aa65c35906b63aeaa64c195032e0e32268c09109a1531e1f7948ea98b31fc0758c14a987517c62e54c18a9a03ac87354bf864a2602a5ec4fd0efd52ee66e8cf9133a32821d2c3e9074952e61f8948ea96f0b0ca5ac79310c952ce0608088a9271bbca4954b188e20e229e4c3252791134604984d0a95b0064a5686dea95f0d2448954ad831606ec0b454aba1ca0e32a54c325057e3f62a53cf7f1b8152964ad86d690ab256c31d88549f5311c41ad8fa8a67b321c99e8c30a397472c63054a3990e229c6454f1398d23c4c61b54a199b6335c66c8c6d1a1e30eaa4fc471071952762168c8c819f033c060400180022d1aa4dcc931922326c52c8c9ea933112c21654978126131aa4ac8b112f5524e4a68964a9234f14340548f86aa0e2aa44c69d29113c5e78b8c58a91b41fca45cf8112f5522633f8f631b3a040c2b280408b1b1634a43c51b0ad9521664289271919520e2038388a903254c7cf535f904a4d7aa3fc0110039343e1258d409a0b341463b83c5194134166828d0ea8fb263466d547b86aa38d2a3cccfb19be265c67e546581665192a3bccf919de32cc67a8c77198630a47bcc0eb1ef151d6339856ca8e70cd464c5469923251a2a38c9271252315aa37c4bf0982004aa36cc3d19c2338c6378dc128d73dfc8a65469923a083aa33c4c50986004aa2bc35f28ae036c1148072a8cb061c0b4546398b2314462a8c6118ba313c7d0945e9a1334246598cc30d1233726e3ccc519e2371c65a546192563392031c60b00c5517e62c8c5118b62964627545d8fd2516e1038924a8b3335c6438c9b18b24884611515fa2be30eaa2bc47128ab0fb41c354538a9a0f4c2654f1f99c632ec6708f1f1955514620192f4a89f338c4588ce0a89b43e449c544ba7a633f2a24c24b1f294c262049308a88f10241c3544599ae1c3c65e544399f633043878cdaa883330467d8ced19e650f4a1fc8b11d9150f6676854d196150ee6718f9519c150e6674943792563182a1accc30e1e3372a19ccf912523172a18c34505f550be3c78924a85b330c4938cbaa857249c62b4d359a6a229c45084291575218e6aa839a90c3218c48c8860a853255c31c86d6892b125424b8d24a52b08cc200838e9a934a546a45427923e1e0c340867f0bee1eb2a12c249116a1f2a9e1c0132785508e2e685d30f0133fe1ab8cfea8431bbc316910512ca406470d538d80e611c49c64e4d844a3932a0fc5d308e15076383868b0cc1506e35893f0a8132344a045419924a0d641ad8040a7af1e0c13093d6a82f18dc0808684a82b149c7af5405901a0f9c19a9404a8274b94a08c6a32691503e351940701b2194c2e98ea323165036117838ea81719f433f856b01fa36729bac1d303aa4dd2252c08114da1292a04c9511311501e06c93769caf395c279540593321a540518f0ea8071fa43f38783108d50063c1881b0fc544560a89114a2a726641f39152a7ff0c8413853f78e7a4fda9fecfdb1b5e1cf439d8d9ca7f71e3c3c68b10a7f3252497d53f78e7602129fac72d1f114fce1b0835f00194fc63c188191f454fbe4958ab6a7db0d7c04453eb90263e6a9f4c96927cf11e470d53e581fe0fdc1df53e39292233c4c14f3d8d3e3cf29f0ce891f354f7e26184c500294f7632a8def01b934b6413855d1a594f6e3988f56a417236c90553c58ad201029e0d3c127894f665fa87e49a331e0c68c53d790361f929eac78f0fd223244658012a7a7249c67453d19fbe1d929e7c7810e561892253c4a708814f363128780a797351c4b6539d82064e729e4c31712254f1e0c681eca78b070c2fd83252787004400a8b0aa78317ec0e1832500250b6e16d832f05194efe258808706aa0fb42578d9d07794ef60e3812aa777328c4cc8cfaa773245448682f306994ede50e89c6a76b055c48853b386aa0fbc81f53b18ad215ac0088040a75f063c0f553ad802a00440098b1aa7570d541f7938aa753266c08f53a7889e49029d2c9bf00910e9634c880f074a4c925a4c5831692161a9d1c2a7054a0bbc1a84d3386aa0fbc699539f9d3a4e7c9d0c0730a7e19429cfc06f031a18943bc539d8f1e1e3401e4ea587d6010c49c8ea502514e6e1f58043022e24e29ccc2ef069d4e5e2f8856ca72b25247f84e858d6a3a7432943a59d0a24e2189cded0ec5) (q (ReplayFast.packedGroup 6 0x1b5c30c86deacb303ac1e9839ea96f222ca5b4ae795ce2bf2b2bc89904561ef2b2acc8b18623cfc63d565399da594664f8c752056310ab27cceb193a31cc8158c40ac9b32fc6a98c24ac9733640ea8c24a1f7321c6458c7d191243ec63f56498466531ab23ce8b12d5525e048949682d3024400c81690dbd5796af295d6ac8b047c2419280ac8708bca8f5641993e112c62e563f8bf21494046563d8122023c46f563b83fe2192a58c401296158e63e68ae3141e0a52b19d63319dd58de2a695128313254c0c455cd846a5732b1ac1b5098d58ce8158c76ac632fecafe8be6ab6f1ca4adb55bb8026005455b46d38da656eab17d35317520e2c1148d30ac5b538436f562b8986260ab14c1e70ef9143e206850eac4f35f4045562581f200f2b11cd571a2e22ac3e5830111f558860418ee0ab8f571cb0ed61d19ce587eb0d9470ac3b249c4958c5f2c371bbc316894d12d22594235918b0baa574ab0ccb2f14a215da76aced51b811bd651c86f5129a13ec4b4561798aa1a64608561582ce0232b09c49124815846155960f95d235eab06c6270b3d58165c895f4a99718b4b0380d9283f581469846ad8d5a501ca0f85312995507ea039607283e5142b05c18d031e0e22827d04f299558264b6851103c63602b03c6b92691581686e9492a337070c8cd42bd857a10fa966c94d03131bbc72989651b02062485a4e1d912a11dc4b648c581fe387243fc01525990afe43f88c5057d12a623184a90a19580e200822f053d3d967b28365124936864a68da0ac03027c04d8766abff312c91a8c4cabfb027c04c8beb0a9a1612afac9572be957de8c589689e532a94afb4aa780be27145538f28abf722ec2a887c89e5334943078f28abf312ec25c91bcabef349430781cd0ec557d66988f9eabe7026c04e84f2a1ab004486a55f18bbe1f22af7c61d0bb157b68c5896a824f037c09348bd849222f43e555eb807200dc3e647db85d21f6aaf4c94d25f5579e4a686eb25f957969a986b92405571e4a695c6abc71a7432855e181be04aaaefcc8711623222aeec0db1c35576e6798cd9229223e2aeac62d2ba5571eaea95c6abb3322c6958c74abaf18b432855d5a926386c37a81612169571eae8862d0dde574aaaec88d2b8d03de07b803ca3eb0d543de838b0f0e1e24aae4d1581aa0e3a2f5c62d1a2917862f085eb16023df478e4fe7938247d2760cec11a62497a308c7bd046a08b47f341ab84ae2a9c30841a38356068c09546118b0616142e08610aba753b432b41cf839e350aae8c7af2925573ea6d897288c31184176843e894f0d74253558bab1633f2760cd311d81573669895bcab9729449364d5f8e6e357a820cb8b208157262368d30ab8f1bac4b255c588de11b4ae2528784964a1c8a655c58bb201caae1c6ef12d557063be859b0ef54e36201938ca37b00448de55bf8026005400893ad0d1e2be298dc35d263556f6328865701b21b12addd2dd1a6156e631695b78dd21b5aadacc3b19b2453463655b39f7a111418e82d082cb18e400a81650dbd56c686691b6ab5f30dc65e8f8718d156b60be89c2ab574fbc8f55585a9560d5c1749584ab5333644ce8c9cab4f33c46238cf7194631e46478d0f1ab240aaad2ccbb2b4724ac62851e5a3ca3162ad0cc7d186a32b4633902b1921567e18f831b0fd1567639b873925d20052a3ec98b28f9566e4cb8c9e9acb11b46b255999fbe3e12acbc405070d56562fd88e0a937526c64e5593923a0fbc1c454dda9ba3212ac8d3bb19fa33e44c98ca0a77753349dd558fab1a33f4650899519b95636ac6898f131a325aac6ccdf1336328a962c96b0a664b12ac2d0e5087d45a64ba95851e7645a2ac5cc77091e3282ac4cc991a4231baac3c3d107aa30caac2cc9d1a4231caac1cc552b0324ac66a557f925633a2abecfa113f555ee10689249b1f363c5475579869a244aabbd4db12e155d6639848f193955ce0b28446aae30d8ca17556f9e76228482c556d8bee17ec3f4556b88da25aaab4c92b18b52b3e9f78acea2d345a463a55679936123c638546d98de3264247946caacb0d5c22f9450aac732f461b8c93197e384c63455618dde2592aafc8a7268d5576a849338aab731bc24c946c9c17433481c8b2f166a29444dd955b0746382caac9176aab7555c63a55598496382c6195557985e44cc6325555991e33c467d8c4719463cdc63c5553985a3e1c6245551993a31cc6758f371881553e49d838eaa9b1e94492554b87fe4b4aaa4cddd1895551e670954592563162a7dc62d29f5550e1aa83f3291e24941018ba89ef331f46438c8b18fe30546318f7919113bf666e8d0919863bf45b6554199ba32cc67e8d09198650d44748db5052954fea65949eaa7b248ca655513a056544c529502b849640aa703ce0d1c0d54ee89c8f5caa734fcc49255379252312a8d4d235235225c2a9ac3b902660f02a74d4e9256a1a4c65255338d6a4d22a98c0851b3a0efaa97c5f70add54968659525191154b67a4877aaa5702dc01e55299b9a2c1a8dbd1b7191d549e2478c7aa86b50d467e55259e76322aa91c19900e546a68d48c9eaa43047c7f092352785547e1aa83ef070d54764a986dca47b48f457d551b99ae27ec6545519809e106414f5517997e3d34612551592020b7c47c4ad5986e330456a8c92aa27355c7c94f1398fe) (ReplayFast.packedGroup 6 0x3a4674889728de712b423280830de64e4e9c981b0ae07256cb81571599c233946748c3d0ff251b2b89d4db12f12dd6036823516e95c462a68f92ae1f0cd4ab750e5881643929b7c831081245aa872c35721ca49141c4823501aa01ca96ec7f726dd402e04280151b3a4a0498d900a9fcf38347f389d285a34b74168570d89160cb427957098c165c22b85c35d07713fbe3878feeae133b1c4805707996a019463c57058a9e1f22860c54d21814e969d2812aa45720a491557038e72584e2608984abc3124cb09555d91f63ccc27a5105a20a557496348f583aa5782181c30311ea34940d08764ae0303b44d341d183a21d82b7fc1cd0ec95bf680288f9113e3102b7dc32d11f5580e01c8035006e4bcaae4c95b12ca57244b34977ac060d940b38976ad0712fca3784c1002a5a0ab52c83b2d49580e4ad88d90596580c3c88866adf325c444e8d7c9eeb1b047ba56f7879a39b26dfc8311b7d5bd6119921d1ddb0aa4152831504e92d460ea83cf1e023bb45a8522b8f0a48aab79c0eb21655bc69928c10addf30cca598c64a0bf102482f56ed984231bcb75cf4d1ed23c02b74c7ed207a2b6c7c351e1955e149c8f05043881e410ab73cce9110633dab72c15f03315b8e41b96a4922b3da483f42ff922a0bfc4874c01896a3002b70cc2b1e9a31e2b66c011002a004c57c56bbad9a3312b5acc1f132a30aab43c8372d69415e7ef9056ace7006400d83668d7f174431341df8d7e077c3bd5375933a4dd293bc93b24ed05be00b816e8f3b1a5c3ce47a78f4a1e9aa77c6ef29dd0e964cb83a49d4b1a6c75249639026258a0d8c1b120c144fe40c913ea473264c91c565f8fe227eaa59c7f91a1d503e3c894b2a713101ca0751f591ce47d2886c061271130364a88c0c9faf252c7eb4f8f86c23e3a757c8d10f16254459d8ebf13021cf48864ac395863a7497e4d499a923abc6a3560d91a225444c0878b0e62260c0e1910d82320c744334863873a03c40778862954f4434553537580424dd28d0d2892341573631695cca2d325bc8b44ff19fe25a1a59ec3c5167923be34488eeaa9700ecb06527787f2552a0b7d27702dd588e4a789648f3b26743ce51098d6644224d6c5511359579637795e48f4f1e0c3d355b38fda588a962c94f25894a1e1ec9286a9130d5cad9545d8c5652229cdc78f28b93a964098ea492c71a6c9cd41b192c606c277cc9911df1475e03891d6a5b70d5c96d513f8d7244fa369c3252ce51b4636886d2917b1fcc45e416592b60592ac2c0712b0956764a9959ca967247ca59534392c64d0ab13c9590dad503e315940e8c0f200c303507d803641f27f4c0131fd146764a6919c97d310845f4504f9246413a15fc06d057d1ab631586acac072364b1352a38e664a8aa57c3452c0547d63e091f49abf254c6af4d65929e3592a56c895295d50a6a569428a6130d64984538985f24e2224fc631093d3f164a58fc49e631e3c7984f3d8c563cf27a0c7831e81504e32d94129eef1e247bb51f98d1247e2604c95118114036316900c9d5325247545199929e4662877c26f21dd56c621095b0acbb134cb5d56578f12595aaebc6ef2bad566eb2f959aaabb2534b2e54e9929a5572682c3691a0951ee1f6947aa8eb24bca7454218bee51d29e0c94d284119c64a78670899f1e0c2674f7192fe4f0233cc3571ee102ee33c80ba80c30be403056db938a270c69296db133d5b7e04d809d09e946fe44191beadbb1c440e68760adb722ac127c24f0f955b6645a825384a61f2ab16c4c52c595b5e6548c91189e2c6460c56d58f0a220cb69d63b0f715b462448f5d22fe5262ad3ccf12b4e1fe462355d999f633b4a6d95d8ad9f245c8428622ad9b324c4ca8cb8ad973154626899518c15b26b4b8c5cad8f35648a64ed583aa3b52b62d6c50ffe1fdc62156c599621fe461a56c398da40ac61d56c18466547ab5fc9570f0a3faa90ec22d2439514e64d8c9318ca305c648945318655af61198409243a0aa4152834304e9251e360840b128d5aeeb5583cf18215ae643488f8a6eb40149ba56b780b22c229bac33326e958eea82963aad6b104c49f56b3a92e2622b58cc170906304ab57c3f3127d3c061e78f00ad5b092c97956ab878a0f2460b56a985ea01cab53c48108595a962098942ad47311c8978c2e9c27335466f8c3b192e33647098c6cad43175c2e78916ad3f1ffc61e569d92563172b4dccd7133a326ab4cc92b19315a5e626899d18a95a5662b886b18b55a4e62b8c2d207a3132b48c94d220a59748c5568fa2722c62b46c6c3222d5a2e4958c54ad131764af6508b90d6422ab43c83107e61e9c7f55685878e0f7c6094b3d967a49b2b41c011156d5a061908274acff33944538ce891c7024447147438f121d0ab06c041011a58328fad4db113e33da3d3c7a70f4647d2b3ec62d0dd21acc328547f802651faaecccf3188631d4a3595d8acf73694708823f0902529c6a05679aa122ea2b3bc2ef05e20e32b3ac6bd1c8d59ce2628bf51b3a3692addc0112b7559c657283d309f303ac27c532781b2102c35d9326acdf24ac625566d8d82445a477c54d11dd59ae2a686891d9159a600c8106accf33144588cbeaccb3c5c6305663995e22c465a544fa89e33a2b30c2ef05ea1432b2fc9991336336aacdd59b192d597644b86f312c9596e1e38c5e8c33))))) (q (q (q (ReplayFast.packedGroup 6 0x59f437986bb12763b0446e897f1afe0044bb4892116261b44168840924bd3b06812920688cf0d5ca55846705d21112369c28f0c5a254c3698ec10f06205c6d98537124a192485a80bd2ef6081cbb694870fc93b068c2862d0da60a3c77989410c921aec72a94a50dda254c316828f2ae21bcc3248855162612fcace808a9c13236cb594ac18f1a15b2369d185051e36441478ac10e6e1ce4369886d2ce11b4e3698ac1051e1bb472a87390e6e0a3c4a98e092f360042704c9530c5a0a3cab886f32f362c4e39c87370e0a5f34add9271023e21fc86a97dd2d992b0614789531582231c4c04ac182d21b4caeb8ec10d0e254c316828f2ae239543798e5b1dc253545d683570f1a10a486d93fb2c5e2c3c00e8af916362b045898ab7066a0f34061899d0c16010c075886b120638240944ee1851e254c6de8ee12e065d6a760c28f0ddb209449f46d38d76575a0b4c9530c5a0a3cbed86d307fe0ff41f981690f06205c91297b12ef505a6369828f0c5a254c76086ed02d21cdc39c9487201601bc806932f29c1402e2a08f612f9a2374904416992a6538c0b493df13091bb64a9862d051e5f6c1c88fff0f1a3d84a7186ed0e6e1ce442a808b20153b061f983fd07fe254c316828f2fb61bccb3e97df1dc24cbc76087050e725f340089271023e21fc86a96cd2b7659c4bee4ec192a60a3c9978ee10c5a3b044c2806d2c595f7e1c8828f12a63b84b81932f20151b4e1478d9112a618b414791191caa5f6c37986d3127e1ce439b870512a6209440e932f2f9a49c408f887f21aa5b34add80112fbb1e7400e532f89864ba2369c28f265e1b4abedc35f285d5f6672d97d791f65a4c4959472afab099c9d146d3851e254c770898513024f7ca3384c50da6004456757d389862622be8c3d9181d3b063168ec0af9f0d7c6b057cd8e6e1ce400a56158d765d32b02c62d12a61cdc46b96050dbe1e44b0a57cb83de06340c88652af93313c4958caaaf8f30444958c20ac8b59147f057c58032006c1b390b6ab935ccc5fa95c8af87033432a541f8d7618b49a480d90816507a147c28f2f831bd48c257bfa57249c2bdec43910cd0a3e14787371b415ed635d931495b72b6c9bc428f92a60a3c96688df13021ce4bda801112a65ebabddc92b2b755ee664d8c171926324461992b918c95ede21c9492851f254c1478983097e4612147c28f2f6b1aecbd9d19d2bad0a3e18f832512a60a3cbd757b18a6e455c49d93dcaf5f18b4377961b12d246748f48656851f0a3c8c257ad8d6e5eae41d893caa3b18b4a8e4ee192a61cdc72446f38de63b827dfcfbf13f55e8eadd8eb71d99430634687f921814ae62a692b8ace32074bd152b99f26092cb3848d591aa4ae2bd4c56d2ed15e9e63e8c8b102230c2bd2c041007e022cbbd87e70f1623820b4c6df0dae062c0b457a3918e481abd0d72d19395e7e00d80130ada2374483579d88162e824adc78f06c6004ca3788dd12b55e6e25f92e8af33582c0f74dbd897e36f2bcbc5cf0c4d5e5646d85670fc15e4e5289722af23023c044836505a15e3e2fb85fb0fc10b461688446af1b0c6418a87e28edb1db449e431b86360c7c3f1578b98ae5e2665d8c6f20fe3082bc3ccb1114232babc2d1a719d15e0e2088ba0af030b04222577faed2021c6b987e2aefb0c94470577b807e01043f257798ace1492bbbcda903615dd66528ca919622f946575773a78a1492bb8c01500265d22b87cc6918da1c3cb87576f8fca1f8419188e0a7b34f64a8655738aba41f28e0d1c119bd256e4ad87e304d60814ab992069fdf1c3c7f7508f87fa423a7f7c7c31fdd5da63f28bf50fc135e6412856d1af25da2bb6c7e30bf21f92bb5c883244e46fabb4c56d007e1f92bb3c40b1b11598eb318cac851f256c1475765836a1dfabb1c46b12d15d863fc8f3eaebf31944c98c74ad3f186c969428f86ca0a3a72cce592d3e32aabaed56919c55a7eb4f8ce0aeb73b34add575985ee08ea254c01b22ad0cf619e84a89eeb10440f48f74aeaf1b0498a9755908224f2ba9ccc11326324aba8ccb113263242ba7c7bb05ee1edaba6c4132125556eaad8c8496ef2ddc5df8bff1a855d2e5b78bb717ee350aba4c041007a1a12823c40f208d06c60d88082ae3303fc1ff971904b554c6266953086870d0c13182a6ad87320cb618c96ae8f24841e043798f120de2ba2c917121a0c641a65743820a367290bc363242d534ea69902aae831d9447b84f2ae7f16942d185cd0c4d594eb298c8aae7b3264637902b1879549e63d8c31190a4d1c6315503873a44bca935037aa0640dab9dcbd5182140de81b94f512f15bd641884092de95c4eb898c9cae73124c9205735ae6a3692b9bcc7d26f230c2b9ac0871c215cce04293a2ad8b5b146768c3f102232b2b98c48f1d215cbe1fe9044ae273364b2591490ec934f6a6d9713165e2cc47be8d171a7a326cb958ceaae5b33646798caf184a1e7462054a7a94e3c72b95cced187e21ac81e5729878a0f34616572792563122816ca5120595716ae2896aae4b5a5462e5723878a0e72b90cc6f18e621ac63a571f84621efab8ec7651b2e4142b89d7132ace5c4c8289574a893326c619944919395c3e6398c6518ea5c3c617571b84621ee211ec2f50479572618c82a69c4303fc71046f58dea5722b8cc08707795c5e01e803f0779) (ReplayFast.packedGroup 6 0x5400880131609285619a8247142a13ca9cdd4bf20e14d5646e89808a1f07742875353919e58aa999d5bb002200540099329830a3b3295ed1bd275221fa953c8251e594a867999324a50728f4a4c4adb95b63e1a92fc783102a1f82912cc9b195a4de461f521b83aa0c9c279520b81fa4cca903d6c319ad47fe0089770a3cb092c14551c783fa09d25acc9c71386269c5ac80ef258146763c78ba89caf4c4472b5121866621bc47d51058896121415991ff22652b9e43588a505663cfc5738d7aa1b7229489050c984ce500285cc86f066223ea5acc9cf133e03bc5ac5097a9ba31ba812d0a7254e3112567cac119f233944038cb095832b3c5608cb29e871e0c7a1501d990631b42418c96959f20045674a8b99ae1fd466d47118e222a2a686c3d11a1940666ac94b2a017486cb844f9fabe63b1c4e2844d09d93d9622689c49dc3205c3c197689b4347ac71290d491ab1e2c41288d492a7303cb758c2e8e73112c59e4729ae4e31ba37ad699189906264ad8c82828325a40a0896480c70624031449f84ce482a134c6b9257907c6261826906be0f0208ccbd725062f4a031c62d12a656dc6d0811900c61bd429c87290e723b84069806312a61bbc88595ed2316127c0f896e514713b8608c80630dea14e429887290c5a254c37795ed21722df276ed73d19c138266728cd5184230f4a398b8d19311d0e3a18c568233046403186f50a7a542a687c061238d2ed649491bc963734146838c5e961f20cc99446f58e5218b44a986ef26aa1bd4a76472980c6254c9e0872895f320643c1974e857b12fc15e4abb9846304c6878c0e92ef072c92047298dde586c4b289690e520be444d45c78b8e17043ae49118aba14923a1cc6f29ba5e2239bc83f009a168239ac55d0f1a1492394c62d0a72579436e4675896a23644c3458d98fa3214b2f8c7e8ae31bbc445956a8a3f4554488406380c618b44a986ef12ca25a480c8a38851f0a3c67540638dde018a147ccbf195e597c671406380c65202115c78904561ee209fce1b00e625ac17a87b880c7062403140bf86c6004c163946f087d018e377813f02321cd43948d09051e254caea852700c632cc6618cf519ba33e4677854d0fee182c76e8a5880c7254c39a8729017e04fcaea90b50a7e14dc293828f0c5a147c3a195ed00c6057c70d451f82321cd43948d090e0a0a3c49491e480c72c1400e8b0f00c62c6a09fc0bf0e52434439a828f023218b44a98379027e149c29b8855160a00745878b1b161a018e57c8063157504fe316858c817f1bbc09f8739051e254c05f90b482833a2c95040bf817e19d4b2390c8827f1bbc08c828f176a254c2b889211c1204fc28f8795058e466421f413f851e04645da87290e6a1ce439b862d12a64d4c32886c5028204fcade883d1a12260c0418965113a572443489771d83566ca5d4e098e721cdcbe680130f2915c64a985711a6346644b44bb58e6e12fcb418927203915c614787350e6e15c43168953213a3d9429286f0851f1bbc147862d12a61cd436b4acf901a32aa560c80319cd25de72d943312ee5134a7c4977963a345cbec428f8dde52040c486ef051d0d9e56087e6851f25dc39b828f0f1a15b41b3873912a623743f3808713052a5679993129497324463393131869256e6369023192d0a3e1b387390e6e0a3c31689532016256cbb443678dde0d9c4bbc119203a1cdc39c8927278256ea1b3c7370e725e7c394828f0232254c1b3878d2f6e53ec0458a9526a50d9e46e87370e725e7c394828f023218b44a994ef213a25dca809209108e0d9c00680bd2a390d9e00c85372b7a0d9a4bbc62d2842256e28d95d2901356ec379c92723790a3e37792230dde254c1478f9e8de30d8c006428f8c5a254c39b87392f3e0a3c3c1892506ca1bc4be6800c8de3254c14787830c5a24941b281190e521ce439b979f21a2022c37785370b1b4d4c32886c501ae386cae2428f8e6e0a3c08c88470de21634a4997b721ae5404be646f182321ca431686ef2b7a542a369cc5518ba3c3c627428f8c5a254c14786190da61bc230cc7830a6e0de430c89248de3254c77046d3851e254c39b8739290e5da421c95608c330d94bbd428f9b421cdc39c895b0c320a3a368c807101230d230cc7290e721cdc08c87832e9e1eec80597692b9a08dcbe68d7f06430994a00428fabae046439486c50c5a1bbcade86ef0e6e1ce44ad862d12a6195c0668ec112fe2b3a0b4c927193105966558cd5280a30f208cc1190d6e443c14741198c5a254c08c87351b0a1864147873526fe15a4350862d12a655c45258eba82330a3c379862d12a605a4368878b11a2059419087370e721b4c08c94872b3e5ef442f432191a21e2c4a994091c1250a42b6874f0fc24e6c190935e8da71b440b2828f0c5a23443c589530de2574a0b2c28f0c5a425c468878b12a6485c4bb83652c0a2ed4be681648da305a414786f30c5a254c36986d10f06205c49291051a6214dc8058e090dbe521cbd480bd0fca023c6bc8ad2a0171cdc39c97a89a6318b4ba787bb1a620dd41008657016a0d9a770cdbd29c61e34bca81648da346743684d5f84ca1f9a368c6d123092c4e94093ad023e21fc9388b511fc11b4614789530da2357c40e88c72e063b02368cda10da61b44aeb4acfab3a2b3a368c7390e6e254c316828f2ae2)) (q (ReplayFast.packedGroup 6 0xe04589829f26711c5e0468089011614f4c0793ad003a21fc006803d30221c5c0378071112e14ec92e87bd0fd620cc417830b2b8e435411b91bd17e20614338899717821c1c08f8ab107ce603449c8b2f162a548469b8949205625ac588837f26711c5ec08808d0112022c29e980f275a007443f804114de00ec53186272a96168434386b70d721fac40c8833237a49c418595c721aa265c1f58bf112722c7458a8d5705ce507404a87170a9e03940748bdd1a822c14441894b0f7a5714b1d5811811a0224045853d1d465d3c44c882f0f7a46f411a89e6b01f494434f87012a9538063588e00b01b3a2430a8089011a022c34591f912725b343fa86f127f5602e9178ab0b0130054009801112ea23a471d87052e934eb454e86332e91601e54986150c021514693580588123bca7d0c54d1f42197ac01c6553003174c7a251c78902354a74bd1c70551110e3528e96887b110c48e843cafff360406d85c8affb29c415c897528955fee1aa916aafb30bfcbec93b8aff319ec0e09768afef5e3cbb481c10d0149964379264af630d541ac8eb9278a5ec283dd07b0fc95d0e02685a69f1f34642b4826710361e0cbb690c91f1e5dec1af90351eee5d0abfac19103d55fce9728652afe31be42e491e912d95fbe1fe9092afdb1af482157eb80c2065c3c885d3228a01cabf4c94b10c95f9e31785370cae01843de57e597de018c6054a4781063a741178a46afc71c3c3838c7900c631aa98bc955262d5f8668686951271450e8a18b329cf326444538e78afbf579486057dd866a1fdc305804303aa1d9c5648acb1b2a2a4c68b8f590b0a1f1c96e4f278e323c9aae8d5d12cf94a663599298afb3188c038834c9ee725447b957cdac3a3082b25c2b308553d962278f64ac33592c64e553d992e31b460f8f01190553d663f9417ac32361a9d8c6e127614ed64fb812a8013010c0ea89f114a22a4c095927b0b0a464c8b780e30a2a0022731ccd318d6307464a851f079e398a9d8c0cf103a37247798da70d6e4bf448d936f08f60e044af918b2e8a173432b536fa5fa247448d896d112a360444980db0cae2ee4826c01b0a81398e343901519a632dc60e8c95187239f402189951cc60754826531d992e31b4b758c82a4cf20746fc51b7a36e56c4a7a51559cfa32da28fcc6b091e3252067c0cf045a4852067c0cf0f062074b578f2d0a3e146c44687b69d37306c65c8f8d19251f7ead8839a819f1e0c40e977b06b64dbc06796af127a147c35b93970ada1f7c138976c8fbf5e3474d451f8f064c7492f415ba4be232477040cf903a1e0cbbd8dfb02b6033c0088bf52f1a223448740cf8c6e20743c18dfb06b64dbc5ba8dc9011e04041a687df24ce033c8fd91552769056e40e87832ef618dc3f187e511964ec40809267019e055c28f40cf86b6056c06752678e5e1a9c33f451f903a1a8428f92668fbf04043ef8271282e070c708451faa7a1e0c8c88dfb045a0e0cbbd92112ed200442b188cb2f1a147a908c6370202484433f57c3a56e34bc048909a8bdb29fc54189cf00be17b4a8a4d31929e1be469857939a42123cbc98b2eaf7b31b43858c6aaf6f041cbd8c1c10cf945ce53882b914ea294486291732a055e068b48b2f166a29444dd97811cda0e6c24c8c7aac4318ac340867d03825882bcfd62f21355e566458c850cbe321abc0d78118d940e681c94f512e55e26bb895032f0331246098c651632318ab23c6a10162591c95b577198aa325c636848f2e455d6e1b197808a47148c4925703a9fe01cab72c92b18995ace89c9220a56f1a8431592b6ad071a8431597ad09ca2504bda8831104a10241fe80b12c8e4ade95b8d84ac8f1a8431596212c5f02440e0962d9a5e4dfab10d09b020e194c00c87010a8154be41b84e4816318ac32a93dd016200646c2952f0d015876075868d0129581635d86312f854dae439936a9f8f31e47e38cf0abcb2a3c17391f8abab5bac63c55d39232006c0fe912c8de322347bd454b86ca1bc22a3c5470a96349a0e8c6e503a1573638880ef134e274c24582470652003c98889c6ab6f4b94328559f929e259c4b2846d1d3956760309334ab3714e432c556b9e7e3f0481c55618b1615b43268886839f13b42778329039d54760e08740aa171e0c7168d19096235ca29dc0731c3614ea1a0c6b90681540649089230a490d061a0840d00961d1e06c81468e831d040318746a85350a467c8e4119b90d063568340a9db33e46778d4119e90d061a083550d72103406c91ed0caa52c42e9960686831ae4206825f01b247b40ee86552c0e04342e994ec84cb09941a082a6a9df333c66d8095198153b61ad94b0a9c711c4a068072a07f247448c903f04ce2fe2a70c329090a498aa6ac9650ba21e02a5dc5f50bf61dfa585c62f0c622c2a8f1c0db00da01bc8c58ea32595052e06d840b0d76478c0a554a5a10a1edc0498319294a2432842c7b7210a245ca52c59522a935ae1e6824b1ad63e1aa40c94b086951fe4b389650dfb1bf48c5547d80c63202308c785110a1842a3cc7190e1631fc34e8c82a8df4df468581931c3550ce3c18924a85351f4a3c41a18342067c1ce4a81a7e2313a2e3c5c7150150863759620942b4f04b0e45dfa62224042ef8a14a81308d43dc53fb802a51fa6d0cd9d010a36829efc81b25b14ea625e8984960b) (ReplayFast.packedGroup 6 0x58748f58dff16210c0e2f580430026004400a815b003a01047708ab71006182c97093ad029229bc53180310e1e34d430d8303232614ac78d8b311666345c7ef95151202487c3b2832b24610c0e38788030c162a3c7068a9305722b2c5808979243e54548c6890111f22714181461b9fc62a3c30045eba4e2004c00a801100823b8413b85eb2b55168600a8013002201042d045eba5c20054009801100763674b9a93268b4b0fe41dfc4b3077d056e9b38015002600442d295bb299a49c40ad96151569056ea6692710d76004400980150c364eb402085a52b76056c185854d0eea4a0482b811f279a4f0c24781490496544c7c98ab115c62b945078a571f4e49b454e91eb0bd614fc87254cd80260054008861b299a4eb22d2c0110026005430d93ad0b4a49c4a66d3cd2786415c08f87752502052400a8013002203ac9668bf10e321384b75861515622cbc9178ff710fd16960088013002a1aec2d287970eea00ecb7193271d994f362ba90570eea0054009801112924bec8f593ef12924bec414888d127a24fc4b286b30d763a8c3808415068e5b3a98fc6c110fd415e98f905709ca4eb282bd05726cf3a7cb665057a0ae4c7c3ba92812ce20c2c04280150026004401d8e3121aa4ae49389329882224fa98fc085002a004c008803b1c6243543ba928120ae59c4185824b00c62fc40a487eb106a5b3497093ad0a9a1f349798ae301d6283c93891f91eea21fa970c0150026004430d5057810a00540098011007638c482b91e9830a47aa718c8371c61460640e9180a0af4f0c86a87752502005400980110c36444c9d692711d3e5b3482b887f0d66369c95c830aa0af3a7cb66911324e2004400980150c364eb486a877525020524020870f26ce0c2c40e931f1232352a3bacd9d002a004c04280111b4a47ac3ba91d927dd1dd66ce80851b4a47ac009801500221dd4359893d10524fba3bac0110026005430d93ad223249c443f87410eea018cb388e9f17e20c2c51296cd0e0e43543ff9303113a3d5a3bad11924e2047c43f81d50022004c00a861b275a3674042814927862654387800d0782120426688e92446415c599461b8d4216920a4c61b24e205249fd8011002600543438775127a14d441495aa97831be47e2461b82924fec0088013002a1a1c3ba85a5275a010401d86910d1a5b345e0887e89c7005400980112e2e0d74a9841498292138c3ba414982925b3447387750d0e00540098011007636742d293ad0d121a4443f9271161a102c8f586f90c36246c4b290ad9c364fba30dc6f90e2e194409d94232799168677093ee8293052447387750d0e004c00a8011008200ec6ce90ad1292168430d937d16264424963918b1a8e2c3423f45a1a15a1a1c3ba910f0616005400980110292371455b97ad21aa36740208dad275a168443f87410d1a3d5c938889d22265a34205811f250247ac19a821d1ad542b634387752f66443c18588e702925eb486a8015002600446e28ab7127a36740208dad275a4f0c3a488a7215a21fc346927122265a34a79811ea15b1be4ae094e70ca2196448d813b221105263ba8015002600445cc8ab702924ca408f41ef962236947664149829249c43ba8013002a00440208d9d1caa36b443f868d2759052626987750d0e00540098011007636740a48147031a39540f74f9194a229d42794ebb8e323e0a5e0c83525c129ee240926c8eeb29ec3158774961b035c0f281448eeb1a1c8de8013002200545e093ad0d2649c401d80412b7e3674586859f1d761dd40a24ebb81b2279a589d37d0df20be46854b0d8026004400a853d16f1186e30d90ac94f7004c00880150d0e3aec8de8013002200549d695bf17821a4c93889e70df2581a38bc6f90ca516963158eba8b431a1c00980150022010401d87eb0b420c2c2d291bd0fde1fec58945a58b420c2c3f586870026005400880410076169400e87ed0fee2c4a2d2c013002a00440208d9d14f65b346d68a7b2d9a1a1c00980150022010401d87eb0e2e16841858ab70fe62ad42d2862110fe4eb4829868d24e11c5e53d96cd0d0e004c00a801100821fac01d871694f7168418587eb0d0e0054009801100761ffc3f88ab52b765fbcb5e86872fde2d0cba690948b431fac3438013002a00442d0893d1619168600880850026367400a80410d0e1fac53d803b2b7e16842d1801d100214f4add4a7b94f61f92589d5bb2d9a1c5e29e85a28b43004c00a8011008200ecadf8bc10c42207c2d240dd8d0e1a3cadb403f81120234045898f1ba24f0a01ec53d00820224046808b007600f493586b10df2380c7008bf10b46167c32c93ad12361fac40c882b106620bc2ff946f1a920c2c00e90d5237a4f0c08f94cd066a1c644538f91268100f629e804101120234045803b10fe00f441586f1111a168c2d087bf1232247c3c186b70d3e1ae430e8d4b061646f49d69271023e037401f865681bb1b843778ea317e208c438390d50ffa2d0201ec08d0116022443f853d008200ecc0793ad0e2e246401e86e10dde3a8c3808bf11132189caa587070b421adc35c87eb237a49c45a0811f08ee259a01ec7170f06247c48c853d301e0034020808d0076473c32b86870d7200f431385a10f4600fe4b595ed23d100f6061803d01120234045803b007e01bc44b80dd12d6061433890ab070a))) (q (q (ReplayFast.packedGroup 6 0x56c4a48d490e823af446f8f56885300c40098011002a056c00e811f082a267498f42c5806209cc49e8015002600440ad801d20ee047c4ce842884e7004c0088015060647ac13996cd105e4fba139c1ef06164b849d6854d0fd6004c008801502b600740a48949058a2c1446f889f04e62602162d10b002a004c008830323d607bc018815b003a047c4ce887f12920b14b3692710a565b342d08ebd10821acc4ee45a1a5c24eb40f7830b0026004400a815b003a2c1446f933f17b114ae00a8011002600c40ad801d023e267443f830323d6370c9f742c580260054008803102b6007408f8949133a21fc18191eb00c614ac00682c48a57047c94083c500260054008803102b600744a481ef133a21fc97093ad0616052455884c7130a1c14b7592710d824c5486a8335145e40aa162c01300220054acf82c508de42b2162c9691fea3a7416290728607018c0f780310026004400a815b003a36741b497350606047c4ce887f129251fc7f4907311be260c26383b30cf23fd44b443038026004400a818483df0054009801103de047c2d091e883df0c0c0f793c300260054008803102b600744a4899d10fe16848f5976722110c0e0098015002200c40ad801d133a395443f41ef8026005400880411dc200c40ad801d13264ccc08f40318026004400a815b003a3674181887f0eea047c0f793c3006247acb9a9281091e177c55b852b254e43548458b0512962df4a3f452b802a004c00885df156e367401891eb2e6a4a040f793c30eea047c0ad801d061614ac45393471c3e2ad22efc30310fe004c00a801103de4f0c3ba811f1b3a00c48f597352502123c97093ad00765a445f881d9165e29442bb92710d82138e2058746806307bc9e18775023e0c0c43f8013002200540ad801d1b3a021451890d500622c442718d350bbe3d74558931b21060f022efcb1107fe007459a89bb24722ac44a7910880631dd408f8a3121aa0f640098011002a056c00e833525c24eb40f793c3060621fc0a48a6f0062123c69a8be124e21b0449e87eb1af22fc438c81d91d7619b45978b31166a03c430a8d171376177c3304d798022004c00a815b060621fc0f793c3003a34d45f092710d8224f4ae893ee94c7092c7484a3194c64a040f793c30026004400a815b003a34d45188be183de4f0c3ba811f091e4b849d6902d20fd298e0f7877507fa138a0f7c30310fe1acc3ba8015002600440f78ab513ba387c8f549dd93ba28c6bda927093bb00540098011023e4b849d6815b003a0f6c4a0893d13ba0ff43f5883b104a25544a892812d9a0c2cb2294c11609277697093ad0292250449e83fd0fd620ec41292812d9a0c2c075854d0cce2abc5598d5714ae27ec7a8972283df0c0c43f8013002200540ad81ef16222504b3689ad9292442238dc1530392121c38d80e9250627720f7c013002200540ad801d03de0c2c3fc92e1275a1dd408f8335060621fc0a48a6f14c60f3412589ad01d603bc07892710a6a47ac517902b24da2ac4240848b12aa3c644c2889d0e0a28c45f082151ad528c680487ce945f4b849d6824b0026004400a815b003a1fe452985911aae0a1410e95bb1b865c44b6649ad83de0c2c1258775023e0f340098011002a056c00e87f925c24eb419a830310fe05244d68a0f0cca1c141cf8a5314a2345c6ab8a751a822c144a889851302120444e84f31202071c94649ad84960f3451741ef8eea047c0098011002a056c97093ad060621fc0a481ef079a16848f597671282443c93896cd008626b45588955221126b60758f012dd629543828e93277a43a20f7c015002600440208ee1156e02146ce81ee8eeb0c0c43f852b1d6e47ac2d0893d25c24eb418597a3105e20c46f38e812d9a4354bdf92808cdb138438c913a8bd7092c51887ca8a570c0c214c6b310fd0c0e0ad8013002a0044020803b0e960c0cb6684290616208c2f5973e88530c0cb66874b02b6004c00a8011008200ec21483032d9a1adc29545eb86061adcb66452b802a004c00883032d9a20bc55b87c10a564b843a5874102b63d5c4a488df0bd619b4327800d1d46475c766466d9fae3b322f5c0410076552c2cf88890cd914ae18196cd0026004400a815b003a4f0c3ba830b114e0044009801502b60c0cb668775061600742f587ed0a5656ea3bac8232f4917ae97093ad27861c3c4b88b2f1efa17aa30dc62d0dde589a2f5d2e1275a5c1438783032d9a004c0088015029229bc5318d9d010a25c44d68b2f0c2a19943e58d5d162236948f593ef0a571d2c0ad8013002a0044020803b105e10a635b973e86074b849d68013002200540ad801d06060c2c3fb84292786229cabe44298026004400a815b003a0c0c18587f70c164b843a58741275a05240318bf10e0e47e455786151a2e355c5648a590eba2c1437089511eae259444e96b88607004c008801502b60074305857525c24eb4020803b010a3b8455b880306062ad44128d792f4a1f9c2148063113a36a44358bf111f25ccc58083fd08261854940961d24e10c0e0098011002a056c00e80411dc22adc401860b25c21d2c3a093ad029229bc5318031010a17ac18193c300c61d3c5f88b050e0e21ac3ce811f262e2ac42958ab915922c0487f876522b623e493290db03963b7a295c06317e24b849d68013002200546ce86151256) (ReplayFast.packedGroup 6 0x25a41ab8ff505da3a8a0a4c08d01160224018411f86ae11ac4a792e30f550106350856310463f6c878973e807f0d5c235894f12ce25a42138e1b1132062ca64822d291100f689685210fc900ee4a484051b3611d475b8b5d007a00ec6a486bd108100f623a89491b3610149c28e1b0f62345201dc03b0a1626140c890e2807712dc25a85050a220bcc1a7401d83aa1a5c3b340158f260b2442f4013995621ac65740118022004c00a8041006246f401d90d5007e0c2c04293c3077e052400e81ef0dd656ec3c1950d27b2227440c96cd04e6047c4cc803d163a345c79f937910d24bbc43f4149810a4f0c00980150022010401f830b006246f4463925f16f1021601891bd010a263c234408588d200fc1858013002a004402081490f16021444e950c810b00c48de803b21aa0f9c01e8b150572367400a8013010a00442d041498022021400980151b3a00fc1858031237a00ec86a83e7007a2c5415c8041160a168444e88a10fce4fec40a8750807b00ec86a8031237a052400a80130022249c6b895bb007a5b322d0cf5d12e62ac4240848f0b422c4201fc015002600446ce8085007e4f0c139811f0e8e2c442ef803f278600c48de803b21aa09cc08f83e70ffa05244c78939162a0ae400a8013002225d4c04876f275a370458281d9153a255c43f87052b711dbe43f8705002a0044009874728ba2c420d5c04303551d1e01891bd00764354139811f07ce1ff40a4803f2786263c49c8b151a6e092c73646f387aa44d201fc031237a00540098011007e2de21dfc03b21aa00c48de8d9d002a004c042801107ce0efc08f4679913e5d822d2c8830f0a48a201fc03f0076435401891bd0ffa052400a801300222524139811f07ce24e458e8b151aae34dc2d2902b15623af458294b324fa4fea2d2c03f04e600540098011001a25246ce808516220f04240803b21aa00c48de87fd0292047c1f38939164226ec58e8d171d7a2c142d293fb25f6279a2d2c7fd22a6227c4da8f3e807f00fc234c273023d0efe1e183d5077e2c4201fc031237a0054009801109a6266495e93fb0df200fa01dc5a523d611a401d452b8ff6135c52644698a564f0c13989490cf100ee0428013002a004402086eb2b76061418591eb04661bcc29593c3006246f40a48949001a00f487096cd213a1fec49c803b0f464cd201dcb2113762c543a392810dd656ec8f582330de6004c00a801108d214ac9e18273023e00ec6ce8085054a0a8c203832724e213cc0ea887f1bbe3fcc9d64185903606123a3c2771b411bce139811f04ee00c48de8015002600441e883dd1b422c42375c0310de519e608f8031237a4af44cc8ac327f511a6240852b2786018c1398277129216942348da12c8911a68f58015002600442348b2316fa05ac0c586708b4b00c45da4469802a004c00891eb0cf20b440b5806d08d24172295c273023e367400a8013010a00442d28b110a56177e24084891562168698d83c08a57004c00880150b4200742958b15057200c48de8273023e263c02080850bbe4d5c58290811d420c2a2efc52b162a0ae401891bd04e6177c08f45a18a562c5415c84f910fe00c48de8273023e263c00a801300221bac7e885a08dd71224c0545a189f221fc2958b2113762c5415c8031237a09cc08f898f0b420c2c6e08b05129621f456191eb07ba1bac5f881d912ea4eb438291ff123e21722d2c52b162a0ae427c887f006246f4139811f131e123c2d2830b1b822c144a5874727f62b0c4f346eb8dd6571c4b6890f08921dba3a3c11f091e00c48de83d102922bc22d2c273023e123c2d085a5103600c440446c1911221722efc98f1fa116964b78013002a0044bd245a18a562c5415c8031237a09cc08f898f002600540088041010a20847e887e68a5700c48de8273023e263c4b781490b420f4449c852b124e24a43f595bb23d608cc8df88e5242a2382295c013002a004401891bd0292010404285a489f300c48de8273023e263c0a48013002a004402080850a56227427c85a107a2169649c89270fd656ec3f3803d06161fecb6644f9962a0ae401891bd12de09cc08f898f09f2548400a8013002236740428d2112ea2c4498d8481078114ae13984f9006246f408f898f029200540098011007602142958b2f166a3a244dd85a107a2123c49c892712521facadd91eb001a08cc77182a3243649c22d0c031237a09cc4b780150026004458885a12a62249cadd892923d611acb6045a1806246f41f789e68a5700c48de811f131e25c227cc01500260044382870f0e165d22214ca3912d50c0e4cb89ee858b25246a54273806246f400a8013002224a48f441ef806246f400980150022010404287eb10021fd4add830b030b1e0c3f2415b869620e47d7403182920054009801102b6007497093ad006207bc1858273278626444c988a710fe047c0c297ed2d9a1fdc4fd8ae3141e3e9ca108a9c830b004c00a801102b6007401882732786264443f8993023e43540c28e65162106160098011002a056c00e81ef06161fe401882732786264443f8993023e2dc4582818523d64b849d6803b0722453412583c71eea2b9427c927084e700c40098011002a056c00e8d9d010a09cc18191eb058a2c442d2811f133a21fc49e86c1135a24fa162c39104e60da4bdd893d127e0b1421481ef25c2)) (q (ReplayFast.packedGroup 6 0x14e40b4c0db00e5040638e84a11922040464f816916f2249c4948c99189a252429e8ca32b6206ac3bf893915e2203c64d8f5f18651dfe4a68c951292328c2508c911236249c64c8e01192e1c2c4a5816918ca246434389331f464fc44199448894312844a48ca28943040464f816916f2246c25081ab0e3b253c63d44a1901a3e6c2508938835743340808c9f02d22c5415c935712963272080c77f1232040464889270de23262080cc65129e31ec4a48ca31296327448c810119361fec37981aa820331944a78c7b1292328c0b48b7912362464080889d1a562cbc7448913035730cc49389291932000c62641019292328c4a791b718f61c74649816916f2319448d89190356244c6198a45104237ec3f187e1002208fc13087df278a29440808b2f218a38ec3828a27192d244e4098d711f36128634a8929182e325c5888c4c835731944a78c7b1292328c8db894b193a1c7464988e702d22de448d891917c62e8c58e8b151c1a0ae469b9039094243146f88e751c761f7c89788b90e0a150c64b823f01be19fc35487e30d0e305c3f58821035630ca2fecdaf1fb6207c2fe97f88e3b1c743bfc94d19291c760b48b791232249c4948c99189a253c4a480030de246dc6518c331922076434783371ae105a60b4892918990cfe48d856f1a5e00649ee416996f231944978b7d182e1c740b48c33083a252465193bb2b1a579c9178c95236e0cfc649869301d6354c7b484e0867f188448d86a5067e244c397877f036619fa489c0110e562b3219fc94b193a48bc63d808f176a1e0474e895d067e244c48b88cb0fd61bcc64d4bb5923a582c0f54acd8efe29f6bfa877682d3252448c816927751c765be89191922252465193bb2b1a262c4c6871d02d305a4001c88d00051c764a58c9d245e46dc63d8ca3182e319448e892f1866107440986f319362b3438e838712be46440b4471da45e31ec44e8bb51c1a2ee4632894b193a204c3798c9b1192232c008819b0086579c64a8b791236084453e828906021c748978d5301be324c3978a268e3b204c34d891b17c62e8c5288b2f12f61c1438e87190356324c34e9064976b31945bc891b14a62cc45da4bb998ca2de448d8a2b057234dc5dac97b225e354c38280df144e324a566cc65194630cc4a58c9d245e31ec40986f31936305c021892f083a2de45da8211177208fc56687de97733d0c0b44bb5abce247448c838b070e11ec0c9918b12c2257c30f92d312260d34049808f062a4ebc3f4877d0ce61d225bec94912362c44ac64b7998ca561c6839359123a3b8c119816896230364582c6b50e2d2aee0ec8db509c11f0e38c87c303b11bce8a68d590de52ade4468ff88017252400584391fd52ad60fc8d7a9563328c0318c94893f130c262849f00212aa62738866953b012c8b080ff1eda06dc68f4a6fa1923e3c1338d191ae606fc1de856927d9293601a8037073e2e6a518c6f912d10c3e4b8830f12e910362068e5c945f1a2c3b049e7906635da4eec0110e6230124dac4ad0361239601d8dc8901331e463888092bd22b0c6378c6b1236252c7d58c73185e1fcc47288350d661be438b8941135b0e049b748e5927a290434386bd18d21e8c2a68c6690132024414888d158624645ba87b9127e3a741bf896c90135a446358c7918e231d440488a71b8610149908c67128231a43fb86870e323b9a404cdf90dfe318c63c8c7118ea229c4048b3513762cbc7be91b72ebe31943f5882f1062319c61795572ad631243e489fb10d2150c634947f0d4e3e7448d87170cfa1a04069872f020d21fe37f894926f61cb49cd8d49292e58d48744809aebe40e237fc94f2b3e386c37f846f12d11e8e38c943e8eeb20442c88e0d1eb241e42c1476f92ca1edc3a8c5d31b9d1bae62083fd18e5168626280108ae7252c4b486ff228d15664958cc886a732ec64c96ed1909052697b87c1007e05244a48eb720be259c4b4804d0bae3a8c8eb86450c9e427417d86270af6167a17dd497130617ec4c24149a5ee0d4c17d862f0c6205244b485239d4619149754353807e25344a5905f21ea3adc3e094cf0e8e5c5481b94db2ac62cbca938a511efa5944b2796ef0fda21ac55d8f012e1d0bee97b852101b60d4c04881ed05f50d4e3e0852101b6177c03880d325ee189c1a981490ab253fc0268523178915663e0852101a6036c2ef80710c4e0d4c0a485230b410d4e97b801b261215cc026859f0c9e25a217dc52101b6177c06992f7007e024c2ac8149261201341148387080a533c1a989690dde193c87a86eb2af60bea375c7c110d2222cb8a87471a7a41243754747ab4e33ea375c7c1206e536c5978b312a4e294468b96510fda23e22efcea300e625ac2ea86508ab300fc26880930f82148406d92f70a621564aeb865121ea1b8475185a1070e53fc9cc804d0a0e168c5e294cf0fd617fc85b95d92e2a384c8fa95a720720c4c5978b312c323df468b886b2dfa5bba2d0c5310f8200fc202840924d2533c2d18bc50fd617fc4b3914710d257648fa95a71f8640e2290c65308d3475c75144279d46194a1dfc68d1f9d0c2e06d8a388593308c6768cd71e4a32b20f7c6510ca61754554403f88d6253c4b4803f0dde07ba01fc46b129e259c4b485d7007e0d5c00b82c9228e01cc96d80b323ad0b260368195177107be235894f12ce) (q (ReplayFast.packedGroup 6 0x42ccb0e51eb8f1208da8f4d4a505de0d328f3cd591aa146561ac835b011129a615a854688bb27148f889cb14d211742168153232946f643782b110a546564e189cb223e273c53482b308ba10aa8a9d15308f611f470d9136a2a72524872513581aa44d289dc705168144de74e8d0aa26b0fc41c450f1953e25aa875c70b1e7543964b3896911323a7286dc899281143664cd88132fc11cce3988732a1ab08fc25450b790224de2856c86910a5428e5f28fc11df142064a48d48a0f325244c289832c7a41962fd87408d07252483886a70e5a13144a08f57075a35cc341505d8e3225ea82bc01d03aa1b243b250559f823cea824cf692c3940de3c2887b226d0d3e2858511062e0d3a0cac195080a417c851502d8e0e5baa80dd3791f823d72804d30700391cce39980109eff27ec7bf90ba9ff3285c5304fcd80361e3c8964b0b8f2e2124b73894b0f0a5b4a1b2c369109233a41b28ff916165b9c166436592b233a43c288492012485c7e68365011214dcb7387b6a0132c2c11391be9ff325643c292171f9a455c1b2853701113fd6095812d01560322254d76d0fca44b4a4384a89fe706d40d983c09fd31fb445495f111f13f466ac8f868c6f18dc31a80889cfb198433387071cf93f0e06b81970ca53ef619a88050509138e35d84e29f5f239c3a58ca3299e4de27d4c091012613327bac8a721753db6658899d19213d3e74589669e573afc78d84c1097e004278dcebf130a4ba477bc73d00213b86581875c9dbf00749b2839c803b267400e4ecf98ba304462a96c9189a0074627446399be328ca678cfb003b182c00e444188c64e4a0c5c44108c2062c03940d181a20222766ccf1194631e4623902b191d39d6b0581ec9cbb12dc25a82729c9f246c77b4a7b841e10fc11f8a7a9c774e8c04795c8961f18c43178089123e14f45874e298f1e09ac86f87e29c3f1e342b48da18cfa1cac5e6c6812ff219f25bad475198630a43488cb28c731a1c3c18639099e20545ba8073179a4fc45f090ae979b18e440a86310c5e18ac6d08089198630a411686911cfe14f465946399c3e30a431c86310c5e18ac04492b5045a32cc40c91e68c73387c61487830d0e4fc48578cb317c24ad47508639046a24745e686550f761ef40698e3a979b387c614868727e232cc95a8e290c7224748578be11d4208d403887830a6e39746f88e1305da0bcc17c925301a62f340448ddf041e09b4130841d1c9e041a72ec5371c3e30a434393f119664ad47148639215e2f8475082350f06206c73a4e298d0e18e448e93f1215e2f84750823500e21e0c4ab8959110a46549ef8e290f71387e3c186871c3e206440d90af28ea18ac31c8be1123a3a8403882351cba255c4ac91951c5314dc71480d31f5248441c5841d02da3d3a714c089058638a2750ce9d2741397672e86871c3e2064a3a862b0c7242bc40d8783046a1ef429b8e758b9201c448e862b215e1a1c069864f011238a410282bb1cea15ac31280111d2f1cbc73581b30ef139d633e94030e5a565272ec6871c3e2064a3a862b0c7224743c187af0f62384c32880d31d4638ee1768e292ee60222714c20f04da1f74bdb86809c3f1e0c3438da127e242bca3a8639123a2f846f888851c26034c5e6872d0cfa4f142b5822d273e39fc038864f1d19384e3298dff9a1e3a8a6f8c7b90f6e08d429f807297c3036c37d8652979b1a1c31c891d27e242bc3c18bcd011208b490e8e7f0a7e2f843f087e30ad609b4130826b0022189420e872f2a7e0784327877897c3437caca88e10bf219f25e6c783003614dc5f046398f0650cc5e686389b4318c4317862b011251d411691e69b3b30ac4508c249af33a743bb8fd712ca174444d4d3d802209c4ab64d3585ee08e2554d78f2ed118e6bd886388e9f1e2c4688aa90e9d117e9e2856b0022117c25581631f79347e58188fe9a2b33a466a870b1991009e0138b6e980b09841074be1a78a1f84b1f976e976b4f143f48265010d291e67e8cc30cda334231dc7e32eda238231cc92306b252422b3c63b0c720222132c1c32035022e86c8010801b1004006808d0baa17442eb8f5f176a224c5ae888908ea0e1c97a822501121e3431789110a4a19440278567278a022c523826500222f846e495bc97c30784767850a948f1a1c2a1840108ea0e1c97a882505361b145238f2b0a121204a25942d17c23014668898b199d301638c86610c2a2cbc4bd9785124e446c5f8c8a119f12f865dc87c3124e33225dac0d30c62195a045d3bf27650226044808a96f32a842d9408d880243ac2389702801b0034885835b06b22484bbd891d124610046a58b791ebe3a2c046889b29c60bdc06c8bb511352de620085370baa3a2c44d94e305ee03645bc400d923a1004410881b001a17548858e8b29c6193c08d400d801a02362eb8be081170234045801097c3247408d400d9036209c410835b06b210048858e8b11360034a7180d9009e52bc3ee9500977333f46148cd118ee3234661871920aa430a5dac34505522df6488804e96f317542988073009e38a2566d3b70855289e41b86bb144a013c74b82a69197232c4648010922720fcbcb85a68eff321c64d8c711e02308a0ebc8c316663f7c38c8b2d147e43fc5748a3d1142126421886cb03ae21bc429471d87e2096a250c9492b1d06ae48d86510ca6) (ReplayFast.packedGroup 6 0x294c4958d5718a23e1c97d89491296599a97ec64b26dd49f68898197106a207414c86a11d6e591a731cc35186e0a5461f4b0da59a065c40e88370fd60a6458682091cc6315c61e8c6f193233246708ce904964a1c247926d19c629447e2887d12962cbc4b38ff712f6335444e8e9d21170bac4304e63832e2074aa28b0d0412398c4958197106e31846168c49189a123cb948d509cc7065c40e8b0d04124b3441b87eb14a629446ab8b2f125631846298c49189a554c7fb8bc19e2e2f0462a4b0d832e20d414c97c911de065c40e883705322c3461e8c85197631bc64c963719c12c36ad18197103a0a64aa397270532065c41b881d106a01449668e630d7623bc586854d1f264c82843c55918a52c366ab8b3115ca295c5718a0f0a9a2bec335920701be1be45868fc51b02342c8db943912563c5c4bd4e9b9256313a731c197106e10544a0868705321acc47783532e4e0d4caa4892b10b123be4a7927c832f0a640cb8949129a253c49f893d07861a1c35086b30d7643d44778e19144a3eac1a9908b2e4e43d48db83531cc624ac9bc4e63965e2cd452889bb2f121d0ca624953a36e31fc65c8c1b2d7631446498c692d663482477c197129a252449e86a10d6643d435d86b70d0e24fc1e1894b129e0a64497908707e610141a98e6311de3314b5d8c9318d2558c69093b116663f7c74d48ef91de4c7460f48efa1fa23bc4a950fd991e30acaea8ca291df46dc87e8c651826319c63181d5132a2fa44778b3318e23f7c9d88760a1fb43f463d9383182943f69408b47171e2f3c60c8c1710165ad47fb8b2f16662cd46ca8a510c2a3f7c4dd839d24f615242a2915b2b99398e87a8e63198d421e0cb894d129224f435086b321ea1aec343893f129e0a6484383f9211643f44958c3d190a32ec6379281184143f66168c511892312c9408c10a1172524a1c5087832e24f435d86b30d6e1a84343893f129e25344a482992116421c674508b882a0e443008c5729ca4d9489c93668c0343d44958c2d17ae2e5c5a78c5318a231546258c4d2d96304462795ff24c6010c4058b2f165a2ccc194832f1526185451f8fdf0c021c8c87f915b1a85421e4a494368edb12646a9434d98e6322462092811849065e49e893f0eda065c6c0908b12d211e422492fd24460a6496686a10d661aec1a6935929ca5b94244966e9cb332542448c80869b1db484592fd127e065c6c0896908f224f435d841507221acc35b86a1259a225414c90fd220e32ec6748bb119564d4c1a690872fb222744638e592606338287ed2cd21fa303c61c8c3b188e30d461b870726a60d3484397d9113a231c72c9303187d43f696692fd125631846288c5521fa3044627935310160d3484397d9113a231c9818c58a6b34d649bc892b26cf335465d936719314de64b78c5318a25b2c0ec5367932a23a29acc41507220f0c59a89bb26b224ac9b2ccd5190a2ec458c8c98a6b33154625973b1899030606080888edb24f435981971b02422c4b48479244628943b6893d0d0e5a1c97e8299259a54bc91d90f513fb24ac1a9476d927a1a1cb43908b25fa488c51281971b0225a40c784790532018c104876d0e52552442c892b13f921666288c5521fa3134b758c108e871d0c4958c51189a3c04608476d8eda21644c0476d8e661db4810534da7c61ccc71b53478d9a5262999c98303863d5a956c0110e82233c4c05087a10e426274dd6bb1d35422e0cb88951d4542166398c9d19b23fdc666500f893252523b8ccbd0e32332a2cad2ad19911406616892b1879065e4b28967032e24f4380807305e2245c3b886b72d9d0a66414888d0b2a421448c893f12ca259c0cb82f10a0201cc2e985cf201e0a64ba250859052421449e47518ea22592842c6b30b2a20a444687b90f6e24fc14c908b0a0219244b64595911a20a42ca893d0d66421291dcc61182231346298c4b18a231248f4c7192dd516564468829122e246449e896512ce1dc4b5081972d9e01cc2ca82f5201d243e1918315121d422e84291e90f712f3635588230ac648ec2fd8bcc8da70cd44738c4f10221b4a08fc993211502ce1ab846b129e33fc22280b3030e047a746c4932e950646874806f03223a32990c92b18594c7e0f48510935318cc4d44e5f86aa0eec72f81b31ce94c6e4a48ac28317175c030818aa49b252471e80fb20ca260a033c0672671486e964924d1b490a060ea92631c720a0490d5317890a121c22693a6a613246c322896aa60f0cd40ea889f0cf2557457f8b0915d226ec4298423264910a64a58428a60b0d54a2a50f19296220c8788258a0f741ec3f05263891238e489c9262937326e400e500983aa0f3c80452f79fbe0072971c7071f9d4b869a68b03216d4b6e2b49418a57b212c78749778ec225dc3ae52b5889e05442164f4f913a2e424fed10706a50ade23e8f4e832b11d481482b7228e222c0ca42ad885a10ac056815913fa27fc4d382ad135d450e4a58fd70ae60184a3f487fa28648d2341ca410d4e1a0c417887ea51b314487e870f00c63182940c0eb07a63d347b4912ea4e358ec3de47c592961f12929d3050d9d406e408901a9ab3481c6ac94a0a4631f249124fcf933a3f3a4a9cc31186630e438389528f4715343d1522993263d7290dcb2f242f27c40965211880a2e92384d4d1193e1c2491a51ff81d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c9854bcd979a39ea11dc02d1d6a0bbc11d471b86b21c6a956c5110a1206d428251279946337c6239127196949f66448c83191631ec6188c7d11424d5c7e090b6a44f0ff4985521b8f1a1e3c04450a98ad242a28cfc19305ea0e1423f4855a30a253437797b30d762154bd74e4988261bb22ebccbf184a4124b2644c1930a39249aa84c1002112b63b28fc91e9911060419061095a175c220444791de3a8c44c92e6816f0d7425e93a9130617ecb1e88df233e0c7c28e844708de02dc0b54adb933a2b6a90bc8a72e6146d63e08c4d185a31848e690e9891e298a0f0c09103c21cbc874500398b6313462e811f18ad29f6a5d85f514f907ae0f58fc5836a43a2795cef1182e5f446084ef19de20f7c1ed8c329de331341f28c2c83d743a40c881ea9dab48848998c0e97ab4f3c3bd4bad91061e144a585a5256621724f5c67d217e2172308cb0d102e220c4a586a10c561f144f580b11bde00fc30849eb902e1e1429b92b7017227ac1058864961b5a0c3c28883237e252cb6a803f244d2b66b2e96ab1899242e385905091df253c9614771929e3caa38dc35506b64f1483d46018b5a4aea1d4ccc1183632e43ce8c3685331e2c59d88d12006070c3a082fb15b217dc798420980ce1acc8848940832f533c8858cf313223362033c299032e20741049547259a1dc40338de70d421acc16290f5032e442c14c9113041220d4be4881d0fd60cfc4958c211976513c981433f98223144b329302841349f4033c77100ce016c0cb883505325f240cb881d0532551c477877100ce46d41048197106a207441b82990d4218ac4a080b107864adc06f8103020a0ea49cd894b067e4dfc485871b0e0a180238dcce318ae32146108c9919aa33a42258489132a3b52300d3210e361802404cc150d2e320a38dd7c70d2e5a2a300d43712820f0cbe380432d1624ac62696cb2bfe0754597852993e204aa033c8ef053220240338c852cde1dc488c8c15032e20746438c7f259a1fac72392fb0d6625244a590f5191e577c981406790124b3414c8067210e20240338197103a0a64aa38299032e20dc40e880900ce56943b89119106a1fac2a6860112924d4c7298449161a2eb495685db119a42644c1870509022f5414a8aab155e2acc51f8e0d1aae27dc4dd96312f8e14a462b8c3d1932335402183df0e36075487f858509d61814194832f2e9514a62a687cd125630b45a78c4d18aa010c1f281d50a5204b409580ab27052f5634897c6975b25249a98b0d0a9a4ccc262889d1c6e1c1476493030d12307a586d32b0b424d32300c299032e20dc40e880900ce56943b89119259a20d43f594390e32180437c8fc52f8e4c0ca27892b2cc926b64958c108c0318043448691183d18067d38615165e1804a72936680cf1dc488c92cd032e207441b87eb05320fcc723835525f62eb434386b31292252c90d90f5047e019c0fe8f15291e112406189ad120a3314b5d9392935b30fc6118c9b19ae33c402183e517aa075490b8a74920b1534b1c48098ee24b340cb8835103a20dc3f58299195a324488c97c907e6391c97d8bad0d6625244a5921b195243d465a8caf047e26547ca4771832e20d441b805105321dc47788809264e5f247788197106e0a6440488ef135a241461e8c8518de3264b1b8cba920b3bc40cb8837053220d4028877110124c9c5868705103a23bc4d692cd0fd64c74482965f113a3d5ca1c8719210d481e61c8719188d24160cb8837053220d402887711de2202499392cd15ca295c8438ef1032e20dc14c883500a21dc44049327161a1c1440e88ef0e321c1ca1c92071292260437c890512c93bc68898770935b1dc48898197103a20d414c8ce10ee220dc0288809264e5512404c7710c564de23b8d2cd032e20d440e939f101232b46388c2325f649f44a48c9b19e226b465e87710d2236e24d6c809032e20749cf92fb129633ac4a48cf124fa326c638803f190e4b346658837187e308c1e98835195a0a6467086a1128226b466b870b0d2e3fdc4ca81d5165e2cb45988b3322e6294451f82e51fbe53849ad90ff26dd20269cf803f259a065c41a881d106e1fac14c92fb123625244a5927d236e3bc46328c671012304c63c8c7318da5ef445889952606529c98e854325fb1a849ac4ef1a73e49f40cb881d25f625244a5803f106a20dc3f58ef12b4230d465a96c7195d3bc69cf92fb129200fc93e91b7032e207414c8835106e1fac77897b9263a42842a684cb181e544c60a527da5f624740cb88350532101423a8e3525fa3ada778c197103a0a649cf92fb1296252448d803f259a20d441b87eb0d4249f44a09359236e0f0c4d685431de23b34b618d5126c94e7e9cf8197103a55149cf9727032e4e7c41b9321032e20d49cf8e9b032e20d440e82992c8e4e8460892b918a14e86495939f832e20d440e8837053230f46558ce118de3084b2392b91975242e37c85c92fe23d24485433f867e4a7404985f90be201c44499578a737394c49290131ec14e4e65e8f95197d4e0e0748bdca6f31aec0cb82991f3a250458687051b0a3d8c09986530caa1c0494e536fa2b6346c5c449ad832e20d414c86f9135a17229b2cc3318822654a534ef194a629446ab8b2f1f263bc4ada8c391fee30ca9acc67d0d0258840e0909b0ca94c766498cbb18d230dc65e8c7f2056) (ReplayFast.packedGroup 6 0x24642b5856904ba5004190823f04c202141cd8ead078639ac8b581bd18be03041e480cd1851097648e891b123223847bb825d25b20224709425d923a23847bb808f1236246462f894d04ba39ac3a285c901a2386cb8d8ea084bb037cb12839d079230a2089d3ef18ee126467c8cf5114232cc4b7891d12362464343869d0d463374614860b1ebe317c72890cb07922cbc5998e9114a22a4c7ef823f225e45d43b28185280218ec37081130a8615a418f825d0afe149c3db865701a2386a7c7ccf91966204462287f719de2b3c3f589191c5a4fb47c785f92ef93d7e48e891904663d7c96c864d12be0e3222ec45d2807252c67a501787ea40fa22ec96f1092405c661845d0e324fea80bc7eb19f2246c48c869f1f46340c7588fdb2f1e5dba22eccf9114225bc3f5891b12323cec596845d18ee500c7d18d770d0e1ae4614886915d2196c9f78b7f178e33e4603894d1c363344523817301d246f480b8852a8071fac67c8ce71a06409481f83ef29ed117667c87eb27de11749fdc94d19a111761c88f3b165a2ba451f8a3d166a196c4b7842112362464363845d19ce3e8c34386b91771117624c88a116fe2f1c603891b1af60ac41598ec50b5216b4365892b0dc210b462f81812c0e180422e8c2901d2072401453ef929e32329f6ccef12321fac40880a50fc9415682a8f10a7c718942f8872b1ec54f7677a8f3b0a861c147b1476b8ad2398219ec6f71d3a1dac19e53d99c5218ea8b0c6a922c14f3e72a86a10e814f363eb826d278b034c49253c3902e44c466b53bf80fe007461d53bdabd65b6a0e7c3e5039d402e4ce900a93eb1a244fa53bb933a5c229dbcad92f010cfe19f8c58850326541405173872245ca72bc99d1cad254e4b78952a763264cab540b780c602da3a1c4210e854eb656c97889fdf26547f753a9933a5cda256c68d0959485e4c992169dab267476a5263932a498a045c01b011521fe4ca887ea01326748044fcf8d1a3f3a83cc06720f14b864ce92e0a73726749cd4edb8fee3b6a7dfc7f71f7d4e9e9f994f08077019c01d452b8d1e14aa9d0c99b2fc11f7e1c887de95cf201457348d1a32a59e23a7c8d10e9d1bce3fe86f28d07019c34150d984ee436271cc9951c710c0e34a83029c430d7c710416382c65e4285bc99d216d2d463468b50a213019c884513586aa44d270fc6351c3d3dce37c92be9c2b1be4a37471d86aa1c72696c8d11ee518c63178e1482d734b49f940d38c5e05aa044c0d3011105760ae808882c7058c044410382060222066c0cd0111059e0b38088817b02f404440b5816a022205cc0b9011105ae3188088815302a40444019803205aa0b8c01902e1005e00b816aa73f005c0b84107802e041a084c01702114c361f2930ca7370f94bee539394fa3d5a5eacc27182e303c8998c148df73f04788418d8df6221c0c68bd49bb3035c37d8dd89f170b9c8174b0b99a6333c6658cc7194e229c7c5436586ca2c2a9c1c6911e4d4de64b891a929454dbe1ad8c26a577079c9494c01a5763122018c95118024b8c604873d00614b8e4a88c011302261446b84b7006146867888ba72341303634692e293bb254460684c513b94d9e202834ea143428460b8c3307a631929b2cc8318da325c60f96eb19714d4e6588ca9194a30646488fcf18cd292e5258c7ca69b25444c2898311b21cca995c71918d2123c649531d8c2a39f2985cced190e332c61f8c231936335c19a9262a5cf1a44b75450b98761c2c61c43178a220c5c28552cd913a08fca004e3baeda38ea404c80918f9416624d832b20b1057e0af808884bb089c12e47b18f62083a271c65b0e961c1c27194428e9f1e2c5c8874ea28f11d40068966862f0c5c9cc4d1d929203645ae8403266a43747514a698e06386a1adc35b10aa333a1adc35b14371aec49e435b943633ec3f59113193e0d6c88c8c751366317468e8ced0d76451c6588c0317862decbda8c4310821ebc4a492cd088e3af44b38a4f14a6322c6798449147a355ca87949908563e4cb6c815302aa29a2398c77b0f021cc43124a1ba226327c4d98c5d223231d435d91471a3a4c543f58ced188621049438ebd19e50d6e35d8a1b0d7625041ad8c43223231d435d91471962347467692cd14a6355c7c98543287a3304315937702661a02966d653129e111cbaa52c3923652dc75144e380c6333a1adc4131366317435d909328c1043606c840b0d7601440a58fb509c606cc9618f9d021a4c9c1ad853f25ea5aa41c552c389c6102c35d8fb503665814a03810ca4370364a5c51d581fe4ada361c4110d8625028a3d1b9228e31728dcc6c30a69451e8dc946089f7253c6f2846d09f63a8c4b24de592d21c0c8a34d8381ae19626b9d24b01ae10a268ecbc919ca36c4205969c97931aec6ea40f9a4361f5407c8680976b1b848ea436187fe03fc1b089231bca18da1b0c3ff0d5e458468e856b176a070c1b089212e312ed65e48d8286c31abc68e856b22c2070cb8c8d7306be0d845da447388e6141a6c1d3c50cf640d25a1c1c32efd28de53f8a83146e273c02f8d830e1a43fa41bc0d908750bfe41b840f16860d2c35b8a2701260bfa7fdd0511e3a1c142a1937e86cf24847fd921a86a30d44049831906ce5e3211dc82507fa08ea56ccad9182631241ed8c64a57731342478c60a56731b4bf18c689cf7)) (q (ReplayFast.packedGroup 6 0x47e49818bd91566227464489bb12a2260c24084b31bca410c63d8449189622f4846458d8dfa16347d595488b1b1bf4642858d0d4224ac4a084091895163613986fd2f5a31f47b58c7b18c65ed460a83cf190e321464587ed18fe53142a686910cce2abc5598d5714ae163487d889d12a2471c4c14f6b8dfa09cc0318c812226411c20797ad128239543508c8318fe1c1c8858f788dfb09cc37e8c831ed6414a6cfcd9f26fd414e4a482089ed71bf46418c852ece59ba37ec067186209cc0318c81190e322c37e8c7d108224f427286bb18fe5f7c60a46fd990a1adc37e8c150a6a59ba37ecf6b0d6e1bf46438c8504e6414c723966ea0a7322c35b894127ae2544087841520873794ace8fd69ed732147b58c7d0d6e501a7b5cc8704e6019c6459113182a30c40318c810aea5f7c42084e518fd22f64ce8f5e8dfb1bf464180671179362629380b0917b32141398c8b133a45e463d46fd84e61bf4642427380ce09cc8c28c8084e7321c6478c8b114e32143f682730d0e3624641870b117a26444b88de722162cbc5988c891efa345c435933d1e22410c63e48bd991e321c1398d8919061c2c3638c8b114e32143f68b5717be2e7c63d8f6b23362cbc5968b311efa28fc68b9795231a150ca0490531862549cb2a8335117a3ee443a886b120231fc30187532e0a1b3c2d98aa100be053c12b5409991e31ec7b58c830d0e322c4538c850fda3054404868d18fe5a0c315937f1b5a549cb2a804d020a21ac3a28c890be6252c5e293a684e7323c1398c831b13321c64588a728123624359893d128208244a594189b13321cb368d892a4d506663d8f6b1916321c9eb84132d0620ec1fe8c7f0e323de2a04c6b327d9501e75b966e84e7323c6438c8b114e32143f6870b132225c45978b311efa345c139910b191221ac7888c7d0d6e379c821933c84e7323c3858c871916229c4c88971165e3df45288c8518f6501c60a82732d0631fc2c6857726e6318aa03cc851916321c647870b114e26444b88b2f1efa2cc468b8b331fbe501c3728c7b2f2a150c3f6918d0c2a2d5c5ef8b9f20a630c4a939655066a22f49308fb910ea240463f9241138e0254b829700a80f31ec6438c8f114e1fb44c8918d16ae2f7c5cf87610eba07540e981cd0c063054763905311f630c443a88bd24814fb675b9548a7af31ec644889f190a21ac61895492dd20fcc63146fd8e6215cc4958c4b0dfa3f5a793cc8f132231f463f86891e4e4f5642a8c80a0a731ec6478f6b1b12320c9ea8c81190e019c8cd8b2f0c2a5a0c63f91f920a631f26c4c4131b114f5635d894d272f1bbca7d531189a621540328c830df259b43598941127a3714104891b0ca21c5c3d7853f24ef25b40c9927724db189404885f32a5901966408c87191630c43fc8335114e3dac269919b1662345c48093a90bfe20bc03286b70a7a5d0a874c3d921d1466e3859378a2f32394b3745518aa23b22398c9490e623524a4290e192923a0410447318e6232348709536a2d7189476850e18e6232348a994de8e63252403390e1190a370c37c8d0b12d2386c44b818f0d661cc2870c0670f2e2524865c6f902825d9c1044abf8ae6422c89b46e7939e2afc3734fe1a8fa323a713d195071920e631b8f0522c2098c8bc42739916229c7b58c31100a0cd42698b57173e25c45978b3116662cd47be8d171fbe26ec45e96551202074499288752e71079e39d873d1fc1056e1a586211072056c48b88951b02389cb1481e70bf6466c286832504e540ce4938929190a312c817cb112043438411680d29fab124c8194491915e12444b94fcb8e0a1c3c8b18c7e8eb7206ca85875a9f1f1ccc4c24f7792923e2441088c70b6a0bec999872d0e662d0c04390210f1a1f9c31093969ed7134c7e589931ebf019c6454131900a0cd476b93111cae273c9b59004810b18ac2e48da1124a3d7c05c8201040e1a7437c86510e561cbc33d8aa9010a3ae43f493d50266035c097813106320a7c7b588470b2e1e027b5c6f91c3625927afc62b0b92368449286f90d3a194469896729b431e343c79508980b22146f843219232035c70d87b70a7e14dc190807297a3246c48c8df101b61c0c3294957923a24641138c048227044c71f48e19236246442bc69f1f4512564d389a313a61254b25445d8d723e8a0ebc91b1232158c3528da0822725bc3f58cf9123a246c48c845d19662b3c3fb881119de311408981d71c5a02949f6903f0bf244b41fd94871faa215c12ec63b2efa3dac1e041d799664fbc67c8c770932075c2a1825d129633d44508973165e18544a68cc31966246c6688719205e19846148d090f871c5c37c80d70c62386c75083218456033212ed3ef0932330c343825d12ae1f0c668425d8d0e4fbc24c896f198633e467a8f5f114225cc62f8b2f14a2185483f8c290d6a50d433041d7a7de12644b78cc316fe2f1c67c891d12321f943f093d7047e22747488d2b07862cbc599916b14a23f7c62f83a320fe49b406f80f11852252c67a976f04ba176c4a686870d6a334466e94350c16487c0eb876505662f4212ed3ef0842247448d89192ede02444a68e61019a194c060870302d9044e67c845d1966204462287f719de2b3c4b787eb123624644a58f8f18ee044c12e97f71ec5097667c8cf511424fbc6958b2f14a212644b7891d1236) (ReplayFast.packedGroup 6 0x4bfc5f092d30b8f17349f1457d8016001435982739baa5522002cf5f190609cc647857d000a1b8c9ea457d8dca4f52139cc830dc2002c0318c81129225944b48869221a31fc3838d4f18fa09cc35d8c150afa31ec5ae84791896386c6ee457d8d12182c00588bd03aa1d942568acb18c6345c28a8c3107fa1bb228ac811200909ce0058c8300c632046a78c7d0dc225244b28969221a31fc38388e71baa24f46428825186209cc63d82990f3a050429a8c1484e7002c6ea93ec800b002c6a7800518f6444c60a8c8310aa320438586e1205232241398c311322239c5ab8bdf18fa5e9c404860b008615f48c985850a4e145497f8c7f21462f94435886f16663f7c2e3457d91423204385899116522a3a139c00518f636a40054005990609cc63e8005182a15f461893732d0653d4631457d990630540ea88e70016208c5d2899116ae2e7c13b8335009a010463f868d0e1e505c63183f3189615f430185ff0eca1a0c564889d11421854644878b20b61982301c00b174a0fcc62586b71046169c29e8ddc8bdb22744b8457d866a07544c88b0716123f7c4dd8765171a4c9422a95e0800b002c5d283c309a626444b78e492f3a0ffc6188c4b18c646dc19a857d0bda180c45680051662345c341c90111fe2014434925d190917b60058e4918620cd44c88b5717be2e7c2f684f309da1d3422a89c51a4a091c7c145ed94ea29c452882b91cda3fdc12386e68afb134c0058ed714ea2944736950326c208fc06f8d9318fd09ce2698c831322002c30587130afa17b472486bb0e4e09cc34186890e2a31fc1b08f9d18c65ca48b94273801615d447397a727522284644878b1322182c618900510d222bc44e8b5717be2e7c1398d25190a271440b8db31f4a1ee416b840b03fa08da393c5751906239c00585ed1c925e9c2be93a9114232244c8860b1862401443483350d761c4c3708b5717be2e7c5628ad1057226ec39383ff1b6632144a5827312d6124c0e6844909e117b62be87131906182c2ba84d31322239c0058c15009e20240ea85ed104a5a0c63f870f282e1d946318ac507fa0ae4bea8be511aa32222f6c60b0aea26444738b5717be2e7c61897a72752401402188af0b962b4454c86830b0a09cc2f6906c8b970f94021833503aa27dc02c89bb025a01fc5c685cb06d6116a2bec7131906182c2ba899111ce1b840058b5717be2e7c5808afd160e2c2454982b91fbe26ec38a86831d8e1cc460a81d50eca1c14385870f190231fc35092ff245a4dfc29393190a865e9c2be47318aea320c0058e490d76014439383ff1f9636cc3b28c85038e3ed4b3747278016392461886bb09a625bc64186e118c646dc1e68ff724fa13b464084491ae51c562ba84d3190626444b7800b10121d543448e4918fe30c41b08f9d066a318c8db972909e51c4e2ba88e71906002c38988ad0e2a1c9cbd393a9190a2bf458382b91fbe401c63187310d0e20241ff8db28e6322b438982b9200e318c4c8800b1fc6346c63f81d506c23052393cc31115a1c4c2ba800b10064ea43ce8afd182a0ae48038c6306c231fc3448fe28e2b320c389860b0aea26440058e492d0630544048c7f03aa3f8c7ee46838e2a5bfa139c8030c163b1c9dd8903115e273c9b541e7a32a2492032c3e500861e0c2c88775227a01fa00ac5630e4d002e1398c871ef230c400a800b1cca0fe48ec8c831732322c8898c151c46079c63e400b802a002c88c806520a6323a1d8c9dd269901960058273002a1acc7bc8065262231ea032c8291279002e63d868319060ec400a8f7904e6019c810885500ca323c4a496af00163fc2341cc7b0762005413980670d0618ac350873112924464be780b10a6e15ba398cc7b1ef2019c00a873104e51a0e64583b118fa320c00a8f79186209cc6438c7f0d061cc69888c8e8d07018c64097df223230522b7c103256d0ec66e2827283c314f435f86271aee1efc03891ea802b019c6458f791862078463d8c63079a005464387f9049609cc6e28c7d021a305402192b91eb231fc5158d8d2966184464441e1802a101472a8273002a10145cc8c7d222630540338c8b1ef230c46438c8303c21a840f3cc7f1e4e5f7ca3e41e19d6e00561398dc503c2320c6438f791862318c0338c8b18960054647803118f6444c60a83c70ff2092c63e8f271012182c35080b10a4e4adc8c980df07622a3a0f0cc871ef230c463180671916312c00a8c8f006231ec8898c1504e61acc6e28c7d257231fc05881e1256e426c2e44031914e264c87440159ef230c46318c4b078e321c0338c8b0ff209cc6e28c7d002a31fc2a68ebd1912227c6b184810e6241e200ac0310d76444c1398dc518fa019c6318f790c561a0c4a8888318125f142b7867d0d02079c39e962511b20052341cc7b190e30c464587f904e6322444f8adb0d06320a018c2731b8a31f47bc8c3118c6312c1e380671916321c1258c15257231fc35080b1212a4adc01880df191240641cf4f799ef25a0c63f4f799ef23eac2098c15081e31ec63182731062019c645904721f737e46415047917a505c0ea8c8f00c6320438384ad0c16371463e4faba08a09ca7bcd72f04e53daebfd9649243a1bf63c380888b1b3f248fc4273990e321413986fd0b1a2894645937318fa1fc41fe8e551906018c64097b5128230543508c7f0e0e))) (q (q (ReplayFast.packedGroup 6 0x37c6288daf27d6313a484cb3112e520e63538940901331344b78c5d13260c92281c62b0b8e1a9c2818e4b0d021cbc484883921362022484c62b0a06392c3978d630df2233e2e386a725fe221c7a4878128464f8a281c4e50a0618ac353929e8a071a9c4a084e50b8e233c28d864f253a435c03794230b9a4b4c281896c919f1a9c3158df6907318ac3538e4b0d021cbc41ad09b2cd2150432a46179c4220e22e3c6a712821a9c2e486f902761e042e392fe89fb047c62d4325989a316462497292369024604886b3127a07ae977934326f9077e07592a51e9902464a481df09fa1acc0f588c711ba236c7028733002202447e241eb89fa1acc49e8617130a0c940f588cd12125d9400841eb8d66250449e81df09fa5d5c420840f03d6024453e461783be13f439988cf2eae414a0efc4fd03be1ccc4be88d9119e43847af90ca876300140a086e11d89077e27e86b303be4b8c4a08b4d221e38dca5e861717f9077e27e8e37064a1acc4a08b4d221e35cc7748f5f106a0ec426384150df2077a41ac6b317fa58f4a4b966d272517ae19294d689fb3bdc41a86b3128224f42f584fd081e261e033884089fb13f40338c4d106a313c7408c490bd63b6400286b32eae30444c387050e5a4b9c6284987930e525c0f548358d6624f476c8835129210cc9ed9333002212d455f86f902812afe35989411ae63a04219894926664f6c00884b5082a24f42b98abf147201840f281931ef13b664aa8f19130212fc3994e81929237769ed93332c5600422f5c4331bba583435984fd1b4e25249ed86f91db2050227ec92b09fa10cc44e84fd1f1e1acc49e89411d02379c3f583c3081e30846378c3d129241c47028cbb19c203ac2f544fd9f1e1acc25a84b700223e94a5d84fd12813e967c784b50e663d5a7c7c0671dee1acc49e894920a628c437c8b131ebe050423f960d03ca035cbab8f798f02165c32c4f5f8df2252451890530d6625046988f27a58e196409d94d49def5d9c8294ee9807e1acc75b8e4712920beca3f80672ece1ccc7ab81eb1af22d1444588de9daf525c263808711ba1fa2757d68518220f4c6244e3b8a36455a719c23f1f4938169748f8e9bbb25546c9c4c12f361cca6b9c6bd2f55358e3538de69a3720947164c899e7e321e7e090ba99071b2c21640c7818e275a640cb571e7a482c0084c7f8e563cf25f6c72f17d931f61f892f498f701bc30f85d325a5318e35083ff07e602c2618c6a112861f441ff80b096af1cec77b4b3b869618847744b2992aa21b4399898082f705ec096426f84de5d1c90449dd810e1f9a45dc89d0cd9202637b8f44895f12bc258801083731ccc4c34017901206e400b4809aa5606e400c471f8d3a15ac33e471384520e321a3c3471dd110364a58d4a876b2fe41dc429991763812139c71f092625d2005c1e9081900267578b3b09660a62002c06700160ed440b90fb191609cc389804d1862002c1da881713ba31ec60a8009000a1d2c4d88c7d10120074032c06515951c4e00583b50f06205c4ee8c7b04e6305400280672d0637e46458c7f19061c4c631937304ce43241fe804f1c7527760048c4b1bba09cc60a80091896002c6d48c3107be21546408d4f102e1e0c6fc8ddb09ca320c6318c7f095253147b7961c9363205c35b853d0b46169c2b081e0917b084471943b580125522139c00b0d7609cc004c00b076a00247248755af3a0432004c00b0eaa499c64586b30012101463d840918620ed437c90531fae323c8db8dd51912047c64247558012101463d840924d20f0c1da8c631ebe305464181d5117a30c4002800b11ce0cd43898c7f008231f4bd38809008600745648ad113e236544dd812b13623d62389d417181a3f82004cc15076a318c002800b1de62e946458c7d1caa320c40489410dda1a846188c7f298a1c4c63d8009181a51f2389c00b174a31f43768c3100860ed463183d312821a8463f8c831de61c4c0318c812c3a2acc4fb812b0252071c0618475062e0e3a389cc7d1916320c3058005191e26445b6870f158a442c15c95248013323c63183d31022320c305800b0f822d5c5cf8c7b236e505c9928713001229d21dac3b50eaa1934723475580160fcc5d29119182a0ed47798355000a0e24a4787550d0e1acc35086e7254e31f46458c830c16084417a852718625e9c11c91930a7e2a64706847100b22b2c9df8c7a8eab0fcca47835507120bd45d293191b6608e400d86e7300215021dad11900160fcc5d28c7d1de6322c1aa8391000a2f7c5cf8c151c8e1a1c35986a1190631fc3aa86e701a6195c061874d011224643ba826718620ed470880df1e96066c4ee909d191d277602189910e1e45d45648ac513e20ae47f1812911d20c3c1f28282876b002c1f98ef31916001424083b513ba13142588c8f18f653444748d970039277600597792e691dd61f98355077236940df8f4a8dcf0fcc1aa826d0dcd1d561f983550c960e24a4782f51d451d361aa97db0e632494393c78d01111b9e1dc8da50afb06fc0844005800a1acc3738e470af91c5687783c08dcf318c00580050d66369c3708b45127a37544a08c7d0fd620941e18c310afa043475b8c150c0631fca6286910d06194448d82088d07149c341862f0a8201bc2e692d28d07010c5f0865325a6030c2ff92970251180e3598eb70c56) (ReplayFast.packedGroup 6 0x449c19a89b916021b844a24a1f8e0e287a558c6bb1bce052ca1b4a1f99f6311c087879d19460fe4a1b88f186aa397c18b8683896239d226accf719f62a0440b978510d6208c65a8825188e215466987eb18f21a0c47884d52382533c5a69113198a30ac344804307a658745578d170b22383450f879f05191a0e5d284d598f233ec54088172f0a208c65a8825188e1fac359850315621be44a084d5198a24ac8e5810d1856442434880eb12361a0c3284ba599ee33ec54088172f0a208c65a8825188e2294451885519a6302c5c18bcb0fd647043058b4d21ea3314344892b2396043461596e1155e185468b8ac924ca2b7a5a6c86b286e1a843158cb50c16311c7ce8c2b26b2010c34b85430b0a2a4c5808eb7224d2b7e34b8707243e48ca558c6b31d6e50da41bc6b31d6d052e20586bb029620da545c69727352a068fa8cf094fb32b444f8cae94c71e9432a474d8e9a550a31ac6a70c6a392c340872f2cd128d640b9124943f182c4088ef9232630aa231c463196926a64918650862f11d418b838692fb09cc4e7935d255d23d63508817105e02c2457c79722ee20c4b7746d387161b4c1c748ad924e24a464c85cb18991ce6383870f1561168e56f8f7483c314f441786b70b4e168c2f881e08e4b030c90246fd8fd20f0446d85a08da72484bf391948b97172c2dacea308f616d22e5d0210b961a9670d80db08fa195c3da85371c4d172e2e585c50c67178c302c7bd070a25b22f1c7890df9172e81086570b8b14fc2e0d18b12d916d63818ea31c3608d4246838d1242465429b87bc891b3a8c11a87031c36193c24644fd929e111a246c7bd2cae1bf2245c7eb1516336c6d78fdb0ac6344c0e08aa8888730bc63390b718c90b864948c4518ee328467c8c8d066a120c39c406980e2225c03441a381be0e72043ce1b12d902164c08983097e2d5a00acc2d09fa317c00a8c590ffa31346249471010a31844a480871f0e2b9452b902b088e312a043c949185a317c62c87fd1822313444e8ebd1b16223468592ef0dc2315499f8b40810b0214629801509fa317c6088c49189a5ca4616897d05c22f048e64085802a13f462f8c49189a5ca461680632b8e31844be91cd1e2e227443e9471237e1e1482040158346005427e8c5f18223134624808518a21a4c0758f011896021c6308c01131e2aea043c94f010e364c62a42e38e66584c008408798a203ac3498c4d185a266c9468095077e283c3708b1f244651344078c5c810b005427e8c5f182231246268c2d17ae2d3c5cb808718ba0cd44078999010a110c62a961703aa0e94a26848d0916120c58e8b1f1642345c7ef89bb171a16d417185c103a21c147ed45c188b649042e2900485c7266440782e31e7e22748fd942a8b6b30446268c5503aa31745eb8b4f189e1b4c76785c50dca172a221c94926f61cb475f8f570bd6377a042cc4d09fa317c0438c5d133230b440781a3002a3044624972917ae2e5c6308c0112fa49ec170889d239622bc4568c550f16252c04285b5163a2c545908591057226ec4ba82730e0a020450f8443189e010c03f82db1eb2088411f8797108e1f8a221c563088644443f4408598be1a6c6278fdb010a36ba043c1a3002a13f462f8c1118923134b948c2d010e31844be82e11892227462a94711e861bfc11f87df189516d66b8863285c331344c78c2d0d323fdc5978e89289a249c0e78c56810f25247c488c71d7e16d439e80871e8650aa0d1c01509fa317c6088c4d1892068c62882e11332266c62e8c5527ea263c63042e19892304427e8c5f002a068c6288a5716423134b948c2d124e315c31581cf289a3e6c3438a80839f203c8f7888d18b9068e52b8b2114aa283c6268c2d0d264244382871918c23e2462e880f1332513200ac4fd18be30446248c4d2e5230b4629806318c2263c00a8693282e31540d18a571642249c6b88c5724d6313a0d1cc491822018c63085771899005662884fd18be30b46248c4d2e52314c0318c6112fa22746008c11002a1a1c0d1878b1352073c62791c30d4a31741d28c54839f22744c78bd7169e2e5c02188131f362c7458a8b210b22383469b89bb1cda41ac9ad82db047e1fa42a185690b0a160c2a585e30b82312c6928f65039d068e3438c51113a317c629806318c2263c3e08c492e5230b45eb8b4f172e316c45c88b705c2313c02188131f362c7458a8b1f1642164470682b91d2626ec4ba82db03464d7412b8725151a07548b7812d09de1814ad642e185c2317a00acc5318a213f462f8c2d18923134b94806318c225f444e8c0118220054319cc4f05c347eca384015989a314c628801511ce18cc0318c61131e2f5c5cb804310263e6c34d8b15163e0ae474982e118b622e445b89750e0a068c33f88f50e490b8669b82b9189a018c630898f0f822f5c5cb884920d64d6c170401580c631844c78c5d074a203c62a8015146a313c06f8d391f3513f620a8c2d14fa298c6248c4d18222e9462784fd00c602447798c5318aa3174b648707157f075430584ac89fb30446248c4d174a313c34880eb18c23004a0b8abf18aa2aec359926718a636cc62e920f09fa315a55fc9931de6317253ec41514fa1adc4a04a7d989230b420a8c591822313c95c8a639c4631424becc1112de30046268c49131e298c62c8973165e294474490f31aa6)) (q (ReplayFast.packedGroup 6 0x35b444f8a55197e31cc50786be80772524048803b08122d746cd97b512891afe42a8ccd15f6587465786c31849177e26a81e7078a18243ca889f18e6085465f889d0866120483f911318490f1626a8091113a25249998f57042a1d040f387950866120442a84d3292e00fc6c585151ada227c6668c73078a175c2ef8d512f6a31022efc1e7113a13542198795012225249998f57042a1d042699497007e362c42a84810a2a227c65f8d6d0e0a29545078afb195e24ac5e04515a6de333c66d8915198108560f38795113a135421984811eae252404887eb010a2d5c00282fd096a18242ef9683105e0ecc28a86bf17862dec601835b26de33cc6218cdb18ea4284021869703aa40aca89824b149e294c52a8543147a16447498289025604b410880df01ce038c061854703ea0ad410a86370856317434084492a9d1afe451889f120e3e742258c5a8a2b079c2ef882f07665a0c26a889d08663d5c5ab84b50c12252404280050f2a1204382809119da33ac66b969b278631c461f85151b163e74611869703aa34e49924515866a112c899933714ee213468b85148bbf079c26a889d08663d5c5ab84b50c122e942ef8f9d1561182664f8c9d113e326a2efc1e709aa22742198f5716ae12d417e8949010a001439d879509021c14999809110aa1fac475883b0d5601344a08415056e4cd431588690d7e44344b485df0dc20bdc30488a3188631d4b29824b14a6355c3e685430b3e36b45e28a9f020e02e2451cd6d113e310461294d318e518266768ceb16e62fec5dd8ccb19ae5a6c6118c71187e228c0ea8335264a2ce45398a710c1228fc53e8f651a4a054c0738a0094fb3b1499b49079ada227c4ce955091d7079cb4188408ab335b44ce82c9113e5c4a1d9ca7d1961079e3ca889d09aa3d5c4a48817104605145ab83b3195624ac6278f9d03ce241c31b92fc8767227426a84331eae05145ab928f129202143ca93330766079c76b878d1242205c48388250ab219de044919c8ab3227426a8f57028a2d5c4a487950766079c4838637102e3e74411893b26b1079e2b486770faa079a1d9c89d09aa3d5c0a28b57251e0bf44a480850e76209440b87950e0a4ccc04888550fd6050437083b30d423a8c4a082d707861ca42ac8b4f18b630b462a8c532d2a2f5c5cb8c4d2d2e0cd43058b3903a6073430045599292001444e843309023d5c38280910fd656046fb899d0896156427688eb17391566002885514ea29cc6ca8a3d147e04642ac892b0856338c5db8b6f076137de64c8c9d10d62e764958c3d193251cc4ce844b1e1e3ccc5ce43b386b610549e78940828b208c40b88250f2a227426a8433090225249998f57012221543a083b32f9205149b78ccf19b6330462e891598ea229648a961c876704341d94145904620943ca8df7021a205c42a90870f2a205c39487eb09aa2274219894926663d5c3828795104a205c41180910e82024c2ed87a72b0637dc2fb8051090238146718c3d18ae229488983c71932267471b839d0736037c11f87e9123e1e343c786bb2f9603340a24e378c161a245298a551a2e283c7ef92650e22487c8ad974a9c0b135444e843312924ccc7ab87050f2a209440b882301221d0404987a72b0637dcab4889d086612047ab8705264221ac3058949012224ac8898db1189a5a5c1e183350a2a2c1c5848fdf13764be48e484ec9bef135444e843312924ccc7ab87050f2a209440b882301221d0404987a70766560c6a9c89d0866120442a8d531992308463790492f1535ce62d8c41199a31cc1e385d69aa74c8442a8eaf113a10cc240892b1a27314c6088c492c3a3da46a949459d4601844a243b381262524048803f056e0ecc17d90e312d2259c9b3840512891e9e02889490122329465d87a70752324c4958c5116ba4cd41d984051d46251617992ac8f4f32ec99395a28f2b135488c889d12924cccb1580110bb610cc25e80051eae2d5c2598705012221543f587a72e5e4dcc41283fd12821a1c4a2933510d21e5411f829326da16dc6898a7d1ada35cc5b98bfb1776332c64d969b197a308c0ea82c9158e2b2c5688a3f1a2e43fc7878ec71b2703a40144d73913e241465f4d13996233b44828cc08f2b0d547978775017604243ca8fea928b2ac45d247a7913a10cc25e80051eae2524b158b5709661204382809110aa1fac4a28bc10f4e344c6c58d7317862dec601936f19e632c46768c43199e336c64f8cc12c8250f4021869123f21d5e5578ab30c2a38344dd91410b0a1d5c9104d7394fa35b46b1889f1882333465f97df1849358e3058c9b2d3632f46118ed503aa1a2469cd3d114f1344e00287c1102e45dc6728cd5197632ac62b81411daa2674370959914f11e9e7ab8949266658ac00885f707e61e9c420874d1e62034a3d3c7a720423faa5e0c823105e2e966708ce3113e33924a2c89d128a208c5588b4d8d6e391a558c92b1b1525163cb8f5712924cccb1580110bee10cc25e80050966120404887eb10823cc4069874d02821b8474d8ab10f2e251449597249563310c6198c3b181e30b400e92591da92516b4e96e51256304419a89b92d15135667d8a81102e5e1426a89450d66391ca1b494589aa33dc67d8a81102e5e144358823196a2094623805110aa334c3f591c10c162ac46158697143e33147338de71946) (q (ReplayFast.packedGroup 6 0x308c04b81e71502018c665889d086612044a480911ada362c25d80b7010a31c44528cbc8977025c0f38a810122227402d8d6d127e12e4b4d8609127a1a1c21984811eae1c14a2c8a791fbe1adc2ac44b99846018c66583c3086612047ab8ddb096a103c6388b57187e32f482491b083cf025c67d889d00b6079c67943c5942e2952168c707077d084e06f814d0181079e04889491eae4ccc0f38dc9007e5abc17d84e50e81079e49e8687086612047ab8705127e2524999809119b6018c667936f18062dec5e18c5d09ca33043a085150bee12cc25e83ab07fa327c00287e71886112c67686b7196250f4b6291f900861d5a04bc05b12de536c0f3936f10aa0f1404b8c75042609bc66080eb0e3219945598a571bf24704a0b91a5127e37241e191cb225e41fc64584812eed09be02d84e48427016c088c6871279025e0f38855078a25bc9b794db00b622742ef8ddb234a37e48e081d50e16084c8e582af1916025c0888481097212ec4ba801116661e547ef89430ec20eac34687e70ad63302088c09703ce4dbc4b78855078a016ca6d8ddb234a37e48e0821323960abc645894f0e1607542ef889d04de3304346876115922b1c30a8a3f022109be1ae90a90d4218aca17810302c61c54340411186ba3304a77906901be1b3c2a19035029a09bc168409783ce4dbc4b78855078a016ca6d8ddb234a37e48e0821323960abc64583db0e1607542ef839119e622dc45c8c0316f62f0c3e086e10dca1b8c04b897d04e625d455189c30102120422a8a29211e310c1978219171a29d453c8d95149218547ef837101863d14660868d20d213843b281110c1e15e40fb409792de536c02d81e71bf247049b7835b0f2a489c02680970d2e1a3465880411981025e0f394db0f2a489c621835b009a2cbc30a89f112de016c6fc91c10dc2084c8e5936f1bb646940ea84d5198201047a280972f0d135642a83c529b625bc44e84d48f2b2cbc30a896f0426472c0f38855078a536c44e86870d42330426ad0690a8637ac26a42afad1e38e2109c1e710aa0f144b794db00b637e48e0870b1bb646942ef8cf3116e22e49b78c0316f62f0c01f87d1000a1a1c35086b7091238e43848cc12f0e2cbc59a86e50dc62aec30a83a901be03942a289cf1a4a4eac6d289a31386310c11f82af042628122efc96f00b6376c6fc94ce8baf02245d443a99faa36d439143979d563d621a6c78d0f1e02220f3c8a129b625bc02d889d10aa079c8d28df923820d346ce839707520ff49b98d1b04ce432402789210f1e0a9415383b9047608bc01543a980b6228442a81e7234a536c6fc896f23820d346ce8397078a1c2c02683a90d6e1f448e589b109ab24acbc243a9914231044b78d9d238246944c994db2f0e5cb434b91a700ca5c4a1cbd08518e655d459a9417137632fc992968318810d3642a83c512de536c02d8df923821c2c0f391a51142227453583c307fe102c63991cb1256469c7c187831c65079e450805b1bb631cc4b794db127a1a1c49f8411078636a442a83c51bf213948e090f5197e175c24081b10699016e0f3896f00b6469488983971b3a4dba1cbc1e729b6016c8d2911310aa0f14411978712de205cbc28825072e22841d48cbf0e321a442ef83f91cca13522efccbf222621541a6803f2eee1afcac184811ae50ea60f3805b234a25bca6d881707525e121cbc1e729b6016c8d2896f102e5e141cb83a98d423adc2ef439783ce536c411978712de205c42a83c500b646944128c43072e5e1488983a907f2135647885de875333040f394db10465e1c4b7881710aa0f1402d91a5104a310c1cb91c10d2e1c2c63a9281191600fcbbb91cb090214521cbce650a061afc63a8cc1000a085638c86912501016e42a81e7078a536c411978712de205cbc28825042a22849b78c4300b61acc28186bf1982001438c8691250231d44958e472395016e0f394db104a08544508c4326de0f944119787008625bc1ad84d310aa0f1440b97852382533c385869703aa016c8b48c75165e2ccca0b89f11fbe0ea40968bb50ec1016e0f3821511424dbc4b791c103aa536c41197870d2e21541e2870b09a6533c4128c4307ca010c6018b7b178622dc45c805b19821e5407489cf13be0e5c51985911b2a3a4c7ef8a7709aa07448ad8b8d1fea11544e1439783ce085445c88a1178622dc601936f10aa0f14a6d88251886208cbc3804307ca1a5c0ea879501d2020451480e501be0e44385896f16f6205cbc287c10fd607dc26a9807042e24ac1448397239513565648b2f09a91e5695284e080b7079ca6d896f102e5e1402d85de842b079c679899329b621541e2896f102e5e14411821519b21acc2818941197e0f0c38c86bf000a24ac91a91cb165e102c7238a51184a1db463946bf8d66250437c894f1a6228c47938208842b079ca6d882509a62154411896f102e5e14028874b042a052c2efc92b239513563858697132a0cbc4be81d122b90f1666788a119990856666870b2f41079e0f38795113a1354219809112924ccc7ab82150e820f14a4b803f1b16111c4958ba4878b079c10a83c5197a1e5463884d50122335c44e8433090200ec6c586bf1566295c83f85de8d7f2154665961d0bbf444c61143c5842a079c3ca889d09aa10cc2408f570e0a024442a83c50c1200ec6c585150bbe) (ReplayFast.packedGroup 6 0x118e37584630dc24a6c97f46eb8c561a849bf8681038220d2231cc471ce630ac65a80430c4a337c34b854300ce33ec015860b0b0a3834565910b08c518962e685f580ce33ea2e6c8e70056173475e8ce886cb3184674881706c9177e6628691198a31e4075854d2d591736473802b228650da0f3c6bd0df225944b6891b0e2e19440c9859725a604ec3c0413d990e2402020c093011e1d22015c04119d250dc01586b30a6a00ac3598e4700823adc01f86f919f624f44a082090812246448d95a717c219445a292d30b9a189494e8541012617d400d935e808300ac35986ff1b8a3754020902f1c8e013cb7a8eb70e8d01060158dc50df21acc49e80412cda379c104891b0e2e19443d7853f12da064c93692d2808300ac359893d1062311c37f8dd519e2371465a8cf719f631e43a3911318564ae4020402b99be33ec02d8855005633c40f3813d188e5eb4b418cb5198a43d43fb966a827b33c442a8cdf19f6016c3fc86eb198a43d409e966b196904f667b805b0d8615d467d87f91946533c2ef83350eae33a45cc9707027a22f46b547578d7621ac49596e918c2391c63c46eb99f645f437585df0e2a33a44958f9d18c11c56417853d1c8a04f49bb45df84ee052c2ef46eb994618ac67887f904ee1aec66f8cb500a22b6c63c91d522c63eb46f7930083cf33dc0158cf110aa337c67d805b18561c5462381e7198a399c3158757196a1bac75b80408eaf00ac678805b19f62154615871503ce399c02687570bbf177c630475799e233ec62387f919be33dc01f8eb7000a328ca6787952b4d079e02d8cfb10aa30ac38a804d188e334c66f97df0e0e32d435b875718c200fc75b80051856337c67d87f919ee328ca6781e70f2b0f943e8882f19d221ac983475786d2177a38ad7ad2d0632d466290f51ea9177e0f0957e808330ac63083df19e2331473384e51bce31e4a598ae51256295c6748fc71b8a23d406f92b6805721546698cdf19ee33ec02d802b0fd620944118817196a33a4305886b0082444c2ef8b0111fa0c9c0f694368c1303a40728d2683db101423a85090a2206d480f81ec8bbf444c6158cdf0c2a24ac63084051d6e23c4733961d18f1010666f8cfb0056208c65a860b102e33a44128051188e1fac42a8cd318162e0c5e58cf700b6533c7d7892b15fe2c1c6308ae91fbe00fc0a58d7b000a30ac15882b30b5a010456f8cc48057215402d85df299e328c66f8cfb0c125eb4b418e49196a013c66290f51856182c0ea84ad18f20ff40158eb506325f52304ccdf19f6311c30486e3185601340208715123e18bc06986e704da3184896892b136233a238ac6e318561bac65a86b727e21f44a1c46eb8dd6328a020cca319be33ec3158041196a1bae4088faf012e2c1a304c4e5127a24fc66290f50d0e1aec87e803f0829177e42a8ddb265236a46e48d4f09ca24f46158c47198a43d434396e128722acc3c18a57095208fc2ef40658a4e28d202dc06500b637e224fc449229d0eae4aa8093011e1d046de4271893e4eca032c05b076e0192137c03f03cf30ac34690fc816f1adc9f8853d01a607f473f40658976227402d81e7016e09bc03283ab00c63d5c4a4893d08661c1424081c3127e1d041e180930bee5e3c17d87e71bd624843c7803f04e2392430446778d0e405460e86eb19291826ac186872b4a344c4958cc9184219dc3048ad1156658746328c670dd726747924677989a313c6249697157d18264dd8a5720fe3194633899d03aa423430584490eca259c4b48ac720e61b8451f89b708890eae03280b700b622747ab84330986070c49f8011075617dc3f3409787ca010c40881d50d2e182c7498dcd1fbe04b48c9801d01863bea032c4bb04de02dc0f3809700b6328ca678cb52382331430586890cee311c30486e31856075442a8cd321ea287c3b2806519d11b8e1ff8a6a8c13079c04b8cb50cee311c4088051238209bc66286890c1612eca678ca3016e016c44e8c790c1230ac0a591cb1256215467490f50f0637ac25485430ce64784330460983ce470413780970c1607543044677812e32d48e0826f03ce182c25d94cf194602dc02d889d1c92013c61581d5005631e4304c855005b331487a84ac805700b468d826707fa3ad449083b905de00aa25dc05b1c3212ea26ac78325b112ee02d80b7265209bc0f38097113a12ec3c18deb0fc6150c11f84d507860fe43048783113a1f8c6f584050ce6521c2fb8ea88ce71eec0fe91568c1332d48e08c2b188e331463c860b0d2e204402180eb073e2a5c2c244d580b624fa25dc26f012e016c25d84d51b9231822efccc52cb231e22acc9210f1e1e3433b44d59b92376c6288d5318a912ee04b805b06d224ac6748cd51bb609bc05b889d1aa63d5c4a4928f08661c149c887a6897332746578cd9003a30921d9c93d12923d5c21993331d7e19cc4ee40b780b6139425c81e7016e227c04b8a81113a10cc240805b127e02446b68063197e0ecc6e48ddb081e35ca1d9c05b127a1adc0f380971502024405b889f2b5212e4b0c8063199a309444e8f570e0a016c49f8d6d07664524bef84ad0dd512e602d8a1a816f016c49e86bb012e079c540805b127a1a1c44e843309023d5c382893f12924ccc0488d6d184612e4304969b016e00fc1f9840905f630fc3a093250d5629e47ef82c8816f))))) (q (q (q (ReplayFast.packedGroup 6 0x3af4500d74b107623564958bd6915311d45f147a7924e5d2a37fc5310ca9189634984268c37249c60346119252301a2b8c92917ad109e06c8bce881337f42c242ff9c7641f2137cbaf21762eaa0b0c3552689022e8ca808c805f100c98f402d8f0a220cae38d7680571894017802d0056209449e402b80ce00ac016802f011633a441888830f0a1ee43db8227046214dc29f80d300e60344213408b811633c4033802b19f600b401782770fda5eb4885894b196a09bc377862d2bae1b5c36e94fb217a05846be87a702cd09be662854d19f6337c305868919462f2c6058cd321ea18448fc8ec9039a075455788ab11523f9a045d683005d00b60338cdf0d7630ac30d8ca303aa123435b8cb50d4200bc67d802b0c16022c1fe8c792f8200b2045c2ff005e00ac46a86b7196a337c67d860b0d7630ac30d8ca3011631841ed81d5091a20940278e670d421a1cbea93a318f208fc4a580eb005a0e7c8c28a550ae257d47ef8a008117186c01782ff104a1adc35d804f0d421024c028e4d0056034c46a878b007e252cbea892504de4654377808a8c370bfc6d4802e85ff1adc35d804f005e186c20786ff069638c417f8323144d1bfe37f861b805e1aec6158a1718c2186c51286870d42399c35b8cb519e2337c65181d510aa184666f8cd321ea47e47e48610942f019c41d802a94031c14308408ba41a022a30dccf1185631e43438cdf0d421adc7338cb514022b145388a17194612340ea8ed3191e019c01586110e0a186c87a4a1780ce1bfa500c54d1f1527ae43d94928ceb1cb433a8951181227769518010936f2f1c5bf8d26936324644c2498781a2195a4bed78f1685256648f8a62922b103c8494907981602445f948f580c62eba475c8130b0501ae1aa8f0500d6096a468c1670889159e2b38da29183074407293bc820f3f6c6d781c1020d22f6b1280c0916f40842da8fba914b14fc8c588a392da217eaee92ca909b408429e85b50c0b195c2f180db1c36181241dc94b208520d632986552fd615023e8d4710d6a1be4318475792e242ec695870518a2458462445f5a452359c03f45df819a19522a7c94d2b85147e17a819300e5057e4a6815f21690dc64b8837112e50c5e23a8317070e39d4047939888ab333c3858cda86e34cac28f4219a172115410c8b0114920dc2231c7f9165e2cc47be8d17284a42e46a1436b8f0a5daa1b2cc43184e31d49408cc080cb00fcb1d402f80ca00bc033802b061b1e1441788831aed00be674802f286d06564ac854b124900be032802f23564844032802f1a4600bc31280652f3a586c137414986aa55cc8ca402f80ca189466f8c47032a328c017835506ae3b348db8a5114ea46e41868c2a805f0654651862519be311c01781491f3a30ac01f8ecd236e294453a830d80ce4c9467d414980ca1adc017819519e21894033803f299e0524224955484df331466f90f504dd00be5a68064804b1a343f98d950c2a3df401780950a9e039430480250619065620280650d6e4d8c0ca802a80cb18946238cb508c60d94615806518c20dac20287571ce61f4467885df0bea2a3c6c68dc7047e3694964877509621f9e08488d08beb01946308c47196a1894231836506d630ac3e88cf119be331486085f48fa3101477986fe8eaf30ac65a8cdf0eae331467887ff0bbe476467d802b2fbe334c31696be8eaf033c3c188170056478c602436b99460d94615862519be32d42318c4700ce33ec015836b19d21e7487a8cb5188e337c67d8ca319d21e74382894b24863ce21b5c0670056252c3128cfb00ca318401f8ca306ca30ac65a8cdf188e1e1444191e3204237c404b881714aa3fac766406580ca019c0154065988e0d9461583df06d232d4021862519be118c66286892afe019c885888319f6328ca67806503aa2a644fb8059137604b403f836b229d01961b28c2b0c4a337c65a8463198a1a24623875719f6204430590c100ca464a3abcc47196a0d9461580430c4a337c2318cc50d121d5c81b922b1716149c2c187ff19e21e56460886080cb019467847578a8615348c08cf086cb019c312911918f204346308c47078e1e542318cdf196a33143448cfb0056204430586ff06ca33c43ab824b0a9a25644958ce90f0a220c3e887bd2926149c87a923c8fa3311c6518335102208445c5828510be365444e8b011f5d0d960159119021a0d923d3ca3925891e56033802b2216533a1b2c36518c11e068be848d80ce533a231c4631f3a3184357862500ce00ac424892b19d25b9ca49848c8eaf328c002844b2aa90d964958364891b2c3440b87851106252c0338bad0c5627aa231cc47196a30ac021862519be1a5c350862b08c61234340937f01be1c146f48ca303aa1d1c4f88ac900ce184666f8cfb299e27ba246c4630d42311c65a8c2b0086189466f86970a861234293861119e24adc3ff80df0b062a644fb87471bce328a3a3c1d507ca04aa308c463091a146c3158610891b118c315848d0ad218469f980670056252c6a6448d8d42118c61880b1130e1a8497f862b091a1952231c46300ce184401544638c561a84231874726fe1a043a4c1c12136600a3a3c463188e39cc6158c7907a632d402186250e8e1c0497f47478a861a8466f8cb518561a5c29385d30b063d1454c80c32f8627dc09681d51946369c37fd10b0055) (ReplayFast.packedGroup 6 0x3ee453813c81ab4ac46c49630815701d403b805500f2014c02b80871712027404c83c723c9021e10b8c0700ce085c60380fb17c602ac5eb8087123a248413b8c03120e24ac06a8bf70402205c8ab87b50ea1035610b8c07142e300c07d8be301562f5c0a18087123a248c4908277125603545fb8b09102e26ecb6f844b17be55c47ff82ff0a95085e055857081f702ac5eb861101562f5c0a18087123a248c490805500f2015c03b805300ea285c5bb809d013e03ec5e7841100ce300c02d83b3102e085c5f58a41179a2fcc5f3888f0d2e46bc1088e7f0f72149c43492b12a5223f210bc817013a026404d809f1baa085c6ed868711fa2f6c58080eb0a511046033827701f601340558c03102220145f38bf7168a078207dca1708225e0c5f38ef31806016c40880ab17ae050c043892104ee027404c83b31b66205c44786af21aa0a2a055c08704ee0d5405580fb0eaa301a07dc0ab010e46544938bf70a6e22da055c90d180602ac6038bcf010e465449182770c6a1a6c07d876e8c6b18d4043835517b646540a1891d124624843b48b1f124e24e40ef8bf681f7301c5e786870c7203ec42385310ca11da67ef8e930132026c04f812b01be03ac5f585690d02440c34295f70e0a1b843b4875f17e52436043891d25f518d604382770fd6204c3b740ab8a762f3c043891d1242015403c805700ee014c03a8a1716ee09dc04e809f11ce016c0558be3042e18d447e87eb10221dbe0a48be68c6b021c1ab8bdf06aa2f6c2418bcf232a2c045848a5113763c049928beb17e615a431a421790d221ac5fb88170edd02ae50b88e700b6021c8ca851306d2050c02a807900ae01dc029807516ee2e1c04e809901362cfc04f84051b923adc6c887eb0d0e5d2c435811111fa085c58089f1025a04ac7fa80ab13c5050e043814317ae0d545ed890d07a62f3a486c08702862f5c1aa80b7180e0f0c13b8ba10219050e04380b7180e0f0c524893e816f0f841ea8bd706aa2f6a043c05500ae01d403b807900a602dcba580870c3503ee34c86f917e5021e50b805500ae01d403b807900a602dcba58087042203ec08888050a75044602a807900ae01dc029807516ee027404f91af1b2a2c040338c0300b621ac47e40fb80aa01e402b807700a601d450b8b77016e5d2c043821104ee027404f83c3144e1fac40e88231806016c5f3886b149223f45eb8b011b2a25046d886b3179e050c1e98be311e22f6a05bc0870422285c05b8be701f6301c0888c0300b6204444791af07863642447c8170f06027404f8a331b2a373458088fd10d237543db868706d5044607d8067180d03ee07d81df1806133c2b08111181515860ef8c03131e26345f18bf3096f1be444693ca82231e0c08840fb8f0603ec605811192522f5c810909c81f702dc5f38813010e084402a807900ae01dc0298075142e2ddc04e809901f6300c450928916022bf46ca82b9235e0a1c9ab83c307aa08fc24083b917b503ee05b8be71026021c1088815022203ec8d7859112522c745eb8939111a1a1c5e840fb902a021c3c183e107aa0f9c1f58bd717b62f8c5e7823501f64e344658eb3111e2432088c929099e2f5c44685b52bd902de04384b7022220643c182110ac2301c05b87e48ac3300c40c8783101e077c04e80990fca1f8411f889d050e5adc94444b7896e353c60344b7a4ba21a40888c030ac2021c108809d013e203c25b8d951602240c0efc9991316265c0ef44b7813a02648d7828707860f541f3823f17b62f8c25783b882231e0c3784087810e2f5c0888610876701e403b807500ae014c02a8a1e83bf2f8c605908117e504460438bd7149204446fc8bf28223019c601885517de04444ce899117c6302c947894903be2fac78d83b316ae3afc31584b70bd635fc34241df8e0e077a524c05500f2015c03b805300ea205c50fc92b2e95077e04c809b127e24f46ed83c308221a1c5ed81df179d04460338c03142e021c5eb80d516022a4c4958bf7102e39fc40b853d0a4e019c6018be7102204449584087810e301c524838b0816287a524c0d9143f2f3c0438c071492285c033803f146a300c5ef8be301aa0f9458489bb2be6298c50f4a4980ce300c51a8be3120f264c4ce8906946b11d4acb453b80ce300a06ac05500f2015c03b805300ea2ddc473805b013a027c47f928910d221ac3f591c517ed021e29d80d514922f8c23a892717ee036c2da808681ab22a429d8a3500aa01e402b807700a601d406a87a694c7112423a96df17c522a61e183e711520e1a06ac7830186026404d8a63163a2c7c7068e93025a2f3c06a8e1b0f7a1ee429387eb10324ac2531c9391ae2203c5f386f1180514ee51a8a63179e0fac535930f071a2f8c224847b08fa5b7c53a8e89124e24e46b88bf70fd62f9c3c1853a94d729249878be294c728d45318be307ce29241c684492dbe29d474489271ae22fdc4268be694c7100c1c54a35925e015403c805700ee014c03a8a35084e2f9c3d387830c72206406a90db0a75109e34d84269493266c4c7899917e6302c98d8c02946b1a1c1c6847b124e2fdc8108e42945311c437b959a944b1a5434c868b17ce28945e7436b8a4e4ac2032c94b06d61e2c44191bf12960192513c3c3127d287e2418a1e944b1ab45f54a1f9e2a2f6a50bc05500ae01d403b807900a6)) (q (ReplayFast.packedGroup 6 0x1ac5e98099013e22844538bff17f6099c3c587e91c5a150c413858517cd03560358bd3101a20043fa8be717ee2fec0b5875a814701ac5e983550156028a05bc8332ff502ae771822501a5028e0358bd306aa021e06c8ee3045e3a12035c0ab180e035405b83e107aa0f9c1f58bd717b62f8c5e7806b17d6021c343868f0d1618945f38bf3145231f2043c06b17d602ac60380d507ce2f8c051807500ee015403c805300ae021c5c4809b013e085c5f9898d0e1e5c743b28bff1596345c0a1840d1805085e0558c0701aa0fac5e783e103cf2f5c493902f17ed050e051807500ee015403c805300ae021c5c480ab180e1ff404e809f114e2402035c0ab180e03541f58bcf07aa2f6c1f08bd7016e0f0c04382771e0a01ac0fe88a881ab0354051807500ee015403c805300ae021c5c480ab180e1ff4601898b114e4a245808afd1efa3a2415c89390d0e4d043e487050cba150c7b18bea81ab028c0558c0700ea01dc02a807900a6015c0438b8901aa2f5c0f38bf3158648bc4a58bdf16ee22c410b8be3131e3d7419b8142842f028c02a807900ae01dc029807501aa2f5c0f38bf31586252c5bb80ab180e021c5c4922f17be1bcc5ed88b12bce2fbc48e891b0ffa026404d947b07da06dc0618211235e28ac51982b91b1a3a4c784823f07720ef424080df12f6048c3828719179e45845f5414383ce2fcc06a8bd700ea01dc02a807900a6015c0438b890156301c3fe892712722fdc0a1902f179d079e06a8bd7014601d403b805500f2014c02b8087171202ac60387fd131a079c2c88b1d124e24e45fb86870d161a5497285b523a1079e05180ab180e263406a8bd700ea01dc02a807900a6015c0438b890ffa027404c828b235e092c1088bdb036e2f8c0f38a6308d629c45ef82b90912249c71c8dc117ee2fbc4f58bfe83cf01d403b805500f2014c02b80871712027404c80ab180e1ff4145824b17b60d548d782110146263404d8387071a0fc40618bcf0d323a9c49c41b786aa11d4a2a41438d361a4c5f38e0317d5044606f8122814702ac60385711816028c9fc8c02814702ac603805500ae01d403b807900a6302c08880a322a61e9a088c0ab0ae2301a051cc0b0156301c5f980a317c615c40558c07132e252403a807700aa01e40298057010e2e243fe809d013e2d7423a8a250dc2259cb0088691655028e0558c0717e6265c605894900ea01dc02a807900a6015c0438b890ffa027404c83e701aa2f5c088828b0146050a088c0ab180e0f9c03a807700aa01e40298057010e2e243fe809f0b22365453b8b0114c6249c8028bf710d216d44b540a397ae02ac60383e717e6265c03a807700aa01e40298057010e2e243fe809d0132027c14591af048a08440888221143a2bcc0518a6314ee345c4808e0f2009028e5f9811117ee0d540558c0707ce265c03a807700aa01e40298057010e2e243fe809f21e20e1c5bb83f1113e2f3c593869901450446055861a81ab1844055c07500ee015403c805300ae021c5c4806718061fe406a8bf301221acc60588a70222379c41b8bdb17ae092c6b480aa822303545f980870d665ecc5f7807500ee015403c805300ae2e240338c030122302c45386f902221fe404e809f17c6241c09e81e717d62fdc2e392ff119e180c84a8105256d035606a811990aa2fba06ac11117ce01d403b805500f2014c02b80871712019c60187f904ee027404f80d5036e2f3cbef811917d61a843158eb717c6241c54580970dc22c1c53c8f451202298c06d842900b506de35d8e47021904660888be700ce300c03a807700aa01e40298057010e2e24bef83d307ca2fac5ed8de917c503565eb8119179e0f7c06a41198e9609dc088805117ce01d403b805500f2014c02b80871712019c60187f902321a245f5917d17c604cc5ed8031125602ac6058bf71456252469b844720562f7a099c62b0d76458c7d681b72f9504660888be700ea01dc02a807900a6015c0438b8900ce300c3fc811917d65794b1841198d7604445f3807500ee015403c805300ae021c5c4806718061fe404c809f0c5645f45f1890702324ac42c285270a864ddc34081331281046604d809f1532383402c8acb01561d945ed870522c503560888be700ea01dc02a807900a6015c0438b8900ce300c3fc809901362f3c34b97df17d61a8405880d5256e2a6406f93b48223021c0338c0304ee04445f98217181604644ce8be311ca2f5c6e283b282330464033805b00f201dc03a805700a601546e28a00823301d403b805500f2014c02b80871712019c60187f904ee4a245808d951efa37147c38bdb2d1a2f3c35b8e471bce3bc408c421782222fcc03a807700aa01e40298057010e2e240338c030ff2229c4c8928915fa0ae40f38bf70d6e49241868bef0e1655da0f3c07500ee015403c805300ae021c5c480671806229c3fc928915fa0ae45808f7d13a23e1c11f8bdb11aa420c964411180ce300c03c807700ea015c02980550122370c35e8c0b2e9604445eb803f1d6e450cb3a8be316ee46dc08f41118d7a370c10b8beb12820f0c520808700aa015c03a807700f2014cba58b8900ce300c3fc821d02222dc42b9910d03cd085e0488c0b010e5ecc5f7807500ee015403c805300ae2e24ba580671806229c3fc809d013e04f44c98be31d6e23520a1c24b17b5) (ReplayFast.packedGroup 6 0x774605818517d61cb412d8be70ff6027c04c802f12722c7470685850a862c844dd8b151a6e57cc1ce8be301be002c3428e4f1cb9077610b8c0304b62f9c3fd809f013200bc49c8b1d1c1a161459089bb162a34dc15c808717b60a9c5f1800b090207744b942a7810e2f6c017809d0136123c279400b84b6000c5f9806b17a6002c1a5804f054e10042b8436b80ea01dc02a807900a6015c5c48217180601ac5e982ff905a1e9a10bc25b17ce1fec0178939164226ec58e8d17030a2fac0018bf3013a026c9448217113a227c6058bff0e5a19d44a889891f322f8a0c2c25b17ce00bc03c807700ea015c02980550cb61a3c0c28b890ff6381cafe418585fe096c5f3868f0cb600bc04c809f030a00f43f58409127100f648f803c830b096c5f3807900ee01d402b805300aa06143d342ff80f201dc03a805700a601543d3825b17ce000c17f8bf2830b01ac5e985430a9a06145fd430d8d6a1f0a17fc08717b600bc0358bd312522f5c8178233179e0b8c07585e301b614ac70d93df17f5000e0438bdb00d62f4c04d809f000604e44948927095a2f5c5fb8bcf204208cc06c82e28007096c5f38695005e01ac5e9809901362fac494892725ca2f5c5fb82330b6a504c5e782e30186178c06d812d0006386c4f98c030f7a3834406836a85c716d432b853f0a6e462c713429f93322f8c4a4928f13b9098e4aa8b2910da2334171425b80d62f4c494892717ae2fdc41982330a7a2c3c2da87bb0bc6195a110c06b17a624a44938bd717ee11d44199295046614f42f187ba82b72cec0ad88931a8d085e017809d013e1fec49c8b1d114e35120eec7c70735050e963937c816f2fcc3839510810f021c2b840a3932e26346018dd11815021e043806b17a6249c90d823317ed021e0358bd3124e2fdc06a802f179e026c04c808700d62f4c4938bf72c92030c0968e93163e27cc70680a317e60fbc03c807700ea015c029809f00aa2f9c05b8a6f17121fec7cd8587132e149c2f18ab7180504e6383870f2fc9028e5e7806b17a601e403b807500ae014c02a80a3016e1e9c06ac3ef10663daa05bcbcf00d62f4c03c807700ea015c0298055016e4ecc9d581bf1e960424a8496490f4d02de5f38087005e01ac5e9809900f201dc03a80570136014c02a8b890ff658c454c89f7025a249c061964917ed028e043802f013201e403b807500ae026c029809f00aa1a743158bed01461cac63f8f630cfe1c7c5f3854301be2e243fd858522f604aa051c087005e01ac5e98099013600446998263098612042578e2518162f8c06f898f2be6427c095408780d62f4c017809901361a1c0438bcf0d321a6c3498bf317ce2fac9728bed18fe00446998263098612042578e2518162f8c06f898f2be629d44f8812301861c5a043c35500d62f4c0518beb0d162fcc055808681471a1c0358bd307de185c7108bf30c6e289434a8a9d17cd00be0358bd3078600bc5f980a317c60fa41e883dd179e2f6c5eb8355016e1a1c345869517d62f9c0558a9c816f02dc60180a317c60f745eb83d117b60f0c0358bd3124e2fdc4168f6a816f028c5f183dd17ae0f445ed83e9179e00bc5f9899b00d62f4c03c807700ea015c0298055027202dc5f5871d1e0a12041338b890fea229c06a8908816f04e40518be307ba2f5c1e88bdb005e2fcc4cd83c300d62f4c04d809f0e1e1d945658ac501aa0ae4406880117ca2f9c5fb8bff0f0a02da09cc0a317c60f445ed83dd17ae0d541f48bcf005e2fcc4cd83c300d62f4c03c807700ea015c04d8053013e015460597e502722fac383876515922a4c30a809501be4eac1dd8b89098a1fd4b18979904bd04e60518be307ba2f5c1e88bdb07d22f3c38e8f0509864fdc8b140d59a2e38340a140a38786028c4948bd708ea03541c340a3814611d42b840a3923a01ac5e980a3068a03fe751896881470f0c0358bd301462f6c1e583d717ae2f3c23a85090a2203541c78387027224741ac829f228e5a0206ac06b17a601e403b807500ae014c02a82330f4d028e01783c301462f3c1f18bd708ea0d5428486830a21028e0518c0301aa00bc5f9899700d62f4c04d809f03ba085c60580ff17d61a2c3b28ac915962a4c68b814382864a2207fd16300d62f4c017821718162fcc1e1822104b6247407f4221895e17dc7dc40ff81fe17bc71086370a12143c12d8eeb1a8e13e49f985f72205085e25989491c7a260c28785fb20ca2fd49f241dd80f201dc03a805700a601543828e3d18161c2c5f78e6f0f4d028e2b8806b17a6028c23a894911022a42051c06b17a60f0c01780a3179e0f5c5ed834b28f611d4715851109624f1a051c0a317b60364a3d40a3981600bc5f980a300d62f4c1a083c30722085c238834b1c56144426881e303ba188c27c8d812791085e605802f17e6028c1c8806b17a60d2c1e1847511261424288960909a207742e793c909f105ae0358bd30fd6201c3fd8bf717f6055c26a40a380d62f4c03c807700ea015c029805511221e9a017c06b17a6028c5ed83cb07ae0f445eb8bcf17c605ac1a58475005d05ae0b58c0b124e42045fb416b980605ac4508b7117fd05ae4c5806b17a60d045f3880d013a027c4808afd057234acab28bde814701ac5e980a3179e0f8c1f48bd717c60d54493808d0dee2fdc44b88b28147028c2b84143913a))) (q (q (ReplayFast.packedGroup 6 0x3a545df87fb005a2e9a05bc09b178e02dc07a8ba70d1e580a07ac09b178e49ac03540b78fea1fbc5e194e9176d026e04d80a38d665eca04dc0631796026c04ecaaf1aae021c01b803901e9026e0318bcb17661c3c03cc035007219aa02bc057178e01e4043c067178501e601c80370fd61f345718a0f00ae2f1c01a8079176602445e58855013501e601c80370fd602743e68ae3141e373403c8b9700ae2f1c01a80872c0619ac3468707171e2ebc20594ca813f26444b8409d80ae2f1c3f58037007220a44178bc3013a2ecc6c78086813b015c5e3882917861fac01b8035007202442e688a70f9e2b8c50795d101372ebc38c866a810f2e9c34491fc80f324ac5db405780ae01de4948b9680af1fac01b803500724bcc02b806b924e2eda02bc693171e1a2c5d9868f174e1a1c29e805700d501d63c487870bbd01ae06c865512b2196449187bd1a1e3a7202bc929172e08b406c80d30ca9015648f865b0f821a1c5db91f70f6e1eec06982110d0e2edc1168227172e2e4c0268055127a2f1a02ac687006e00cc01c868b07c21ff45d982891bb228ac0ab88851b1a2f0c77a8bbe80a7563c6cd8d35036d00ee1aa826727660fbc9d58bf91b420e22017cccf00ce3342010cd2b256625c2005c0030042496c02440038006301c08c803b17d600bc03a807700aa01e4029805700162e240018c0700d62f4c04d8bcf010e302c0488bf32f5a1a345f3858d016d021e04d8bcf0006301c0338c0300762fac017807500ee015403c805300ae002c5c4806b17a64e0c38c808717ce1fb435b937317ee2f6c48a8dbf01d62f8cbc98bd68137000c60386bb00d64c545e9408780762fac017807500ee015403c805300ae002c5c4809d013e03ea01dc003180e01acb418bd2805f000c603806b17a6019c601890717c6103c0178c0b13222fcc01d883917d500ee03a807700aa01e4029805700162e240018c0700ce300c4838be3005e302c4c88bf316e22ddc0358bd32fda2f9c42a8bef0e322f64bda8bce805f01ac5e98003180e019c601890717c6103c005893f005e00ec5eb402f80d62f4c0018c0700ce300c4838be3081e01d403b805500f2014c02b9045143d002e0058003180e00bc03586ed17a500be017806b17a6000c603809d01360f0c209840f07fa2f3c5f18bdb091e13cc53a8a510aee5a0c5f5402f80d62f4c0018c07104a026c04f8c0b01222fcc0058e49127e2f3c1fe8bdb09ca2fac09c84ac8017000c603806b17a6002c6d48be28017000c60389070a75000e02a805700ea01dc03c80530f4e01ac5e9808700062ffc3c289e7005d000e0058c0300ea01dc02a807900a6015c0b58b890fea077c001823f013a027c44f81351a8100be0358bd317ce24a45eb82330016300c03a807700aa01e4029805702d62e243fa808703be000c01792d90f7a0a5c29380a31c0e4ac20b5c08700d62f4c3c193df0ae1021e0438570814701ac5e98233084e1b4a043c06b17a6021c5f184010466577436940878016300c0ef8003047e021c5ed802f013a026c0518bdf09063e4481140a3912e01ac5e982332bba52aa005c88d03ba06145f1800b00d62f4c4168003047e021c5ed802f013a026c0518c0b02d612042798a7514a2408c1318bde814707740c28be300d62f4c416808717b601e403b807500ae014c02a80a3054e2f5c53892d909aa0ae43c28b891b762dda0b5c90f03721ccc46389b102d609d20eec00b00d62f4c416834b1ba612da0d1cd471d050616005806b17a620b4001808717c6263c605888d245e243c89b8f77045609d2051c003047e021c5ed82a7091e572c53a400b97e6002c0518be3030a302c4948bd7111a16d46854185800608fc0438bdb005e0a9c8d18a7482d707f43dc40a380d62f4c416888d24fe028c2e78eb312322592051c06b17a60d2c11096ce801701ac5e9882d133626345f18c0b01460d2c44696a11a8e3c82001c00b000601ac5e9818503be300c0b58bf30346302c4c7856117c60d2c6e941a3800606140ef8c0302d62fcc494915317ad061603c807700ea015c02980550f4d05ae4cd898d17c60b14605400b80aa015c03a807700f2014c0358bd305fe002c001825b125e300c0ef883c8017000c0358bd31042300c4c5899718162fcc14f88db27b5000e0358bd300f201dc03a805700a60154005800310361e9a04cc78f0bbd000e03c807700ea015c02980550f4e06140018bf301322f3c972830c8133096c5f3869b02d6002c0c28beb00062fcc0438bdb005e026404d809f25ca1a740d18b1d162a2c7c70682b91d2604b409580c301be377c34081dd0cfe302c2a1856b0e5e12642bf801117be149c19e8658834700bc0358bd312523e6c5eb87eb100e003426a8bf682d706145f5800317e6096c5f3802f17c6068c5e7869b25ca1a740f389291f362f5c4068be102d6300a0f3c02f0132026c58f8b211d2626ec09582a701be377c60541a3801606140018bf317d61aa40438bdb25ca068c247848318162f7c39689551b7a502a0d1c6a9010e2f6c017809d013613cc53a8a7114a20ae40d181dd9bbe19fc19d8c0a8017000c5f9825b17ce002c34d8bcf1252079a005c07500ee015403c805300ae2e240018bf3010e2f6c10b8c0306d60774605826317be0e44240848300162f8a1c8c08717b6000c5f982171806) (ReplayFast.packedGroup 6 0x8445d388131e15015601c8075178e015c5cd83d1006e00cc4078f5880732e4c01c8b8f00ea2f1c02b8b9b07a200b45dd8037006600d44948927073e2e5c5db8a550c7240841198e930252030c171403980ee2f2c0318baf00aa2e5c0358075178e015c5cd83d1006e00d401c8b1127122ecc5d590b3283901de02a8b9701b2015c5cd8075178e00dc01a848f074229545288a0f165e01dc5d98ff7175e4e249258bab0d0e01e203bc055172e2c44035c075178e015c5cd83d1006a00e49728a4d14aa283c333868f174e2c3c035405780ae01d45e38927176e24a48108b9680af015c03b8bca819f1ad458986f926fa2c443288fc3233211fa03bc075178e00b45dd8929124e2e5c9ca8bb680af01d45e38033006a00e44c7805717260f9c0678bab25ca03545d9869d00ee2e3c07a8ba710263a9434d8f9b01862c747068fb111d503d634e802d177601d45e393f100d501de34e8bed005a2eec03a8bc71f7243bc782807681ab01d45e380cf25ca2eac0168bbb01aa1a5434c8ba723662e3a06ac075178e033c9728bab00ae2e4c1f3898f005a2eec019803501aa2e3c3a389271d262edc58f8783023224e45d387eb10ad035603a8bc7019e4b945d5805717260f9c4c7802d177600dc0198039016e46cc3c18ba7102635c408b80f4819f01d45e380571726263c0198035019e2ecc34580790e1e2acc30a89f7165e1d1c91a8929171e2e7c5cb835d08d631f2067c075178e015c5c980cf00d601d45e3898f005a2eec01a878301f62e3c08c8ba70d62206429e926b0f762ebc45d80d4823300b45dd878300ea2f1c1f38037006600e44098d7112c6045e58e82110b2238347ac88eb1786149c40a87ba81f701d45e383e7006a00e407d8ba71ea635c207dc02d227e2eea07ac075178e00dc0198813022e35c206ac02d17764fc47a081fd01a5033e03a8bc700ae2e4c0168bbb0d0e1a3c5d380cf113a02dc3c1881927e214f47a08f0301a5033e03a8bc700d601d45e38693171e1a3c5d38687131e00b45dd925d24d637644348157175e2f0c4078c8880af00b45dd80b71036015c5c783fb1ed62e5c02ac07500a9015e05b8075178e0fa40678075178e27b44948057172d033e03a8bc7016e033c32d802d1776432444e8783131e0ae47ae826f173e18b480040cf80ea2f1c0168bbb175629bc1f78076816f01d40358bc6810f25248a3407580ea2e9c0168d4f177501e601a80390cd2025438780d480eb033c5d5802d177600dc0198087016e1a243488bb3171e444c07a8e4917462e4c19a807514563d6414383d9079a08445cb921b173501d60678bab016e1a445c786891766444c5d18075179600dc69b80790e322ebca0f8b971be659b45cd407985ce033c03c8baa816f033c5d580751796021c2ba802d177600d401c80b7171e39245c9881101f62ecc387923f23f903ee0438075179602dc5c791131746264c35d80cf175600d4b3686bf2f6646dc55d8bae816f01d45e580cf175600cc01c810f016e1c1438c870f175e2eccb3e86e90c5a4a6429380f50b062a6402c80fb0db103d63f58df8816f033c5d580870aea00d401c8669155e164470680f5172e03ec5d991fd100602dc5db40fb810e00b45dd8037006620dc3598ba326322e4c1f280fa81eb00e40678bab006a19a45578591010e00b45dd80370066419c5cd80f5176639943598ba3244e0f6c5c980fb90223d6207ac039019e2eac03a8bcb006a19a430a8b2f155e38340438575005a2eec4c891fd100620445db8b930bda432203ac0870aea033c5d5802d177600cc01a803900c602445d78bb300ea1a243318aaf156638344fb91fd100620445db8b93016e58546d48b97171e2e8c1ed916481ab23d45e540cf81ea2e8c06a8b8f01f62e4c1f2802d177646ac5d380cf176e202c01b80330d4218ac6d38bc30a063d645d98097146503ee0168bbb104a139207ac02d177636a45c986a11d6e2e5c07a8de9173503d6067802d177646ac5d38bb7101603545c783df251628ac69b8037006a0e7a06ac02d177646ac5d380cf176e00dc019803506c21abc7ce8b9b172e39ec5c983c71016087478540cf805a375c5dd40b7805a2eec0198039019e2f0c408860b172650542bf402d816e00b45d58037006600d42728e230fd60f0caf58ae500b2295c1cf8b9b07f20fcc1fe8ba3172e2e4c7ac928b10522f0a05bc02d175600cc01c8bc71252249c9728b97176e16d44269413174e2e3c3fd869b2bd62b8c6e685830a4e181204dc3fb1c41015e1aa8033006a08cc06a96491dc62e9c0618b8f0d3604a202ac929178d00b604d8055005a2edc3f687f101e900b60168baf006a00e404d80750cd62acc52b805500ae02dc5c987f90ffe03d65e18e9f174d02de49f83c32e5e293204dcbc700aa1fbc5db87fd17261fec5d387f51786026c5e58057129222344b2809da3a608c4751409b80aa00b45d78037006a00e438c866b155e355c74a8bbf01362f1c3fa87fb0fde2f0c5d38bb70f0a21ec7bd409b807200b45d780350e3202743354055805a2ebc01b8035007201545e3807525e219aa03ac7190e0e00ac0488bb280ab580c3478693174e2e3c035868700ae1e5c29e805500ea3e8a016c09b178e02dc5d9868b2c06026c5e380b717661a2c0318bcb007200d43878669124e2edc01b8aaf1aae)) (q (ReplayFast.packedGroup 6 0x339c4358d7b231a3fa4ab785af05b2177c22e869f0cf911764b788e707ea253c6468cdd1c82044c7ca9051165a2ba44508ce71af607e466885af10d62cbc7be8b311a2e3fa4ad98a3f16fe246c2f781df0dc224acb038c5e87eb239c66e8e41022641445978f7d1dea2cd44dd86151f2a08fc450896f19a224742f68cc30bee311422e8c29177a58745238c7701be0ef471283f518be173c650445d9066246c48c845c8bef33747209051165e3df445088e70226330cb8295fb19a22cc468b896f24c2509485c85ef1c8241445968a3f16fe246c35c91cf0dc21b3c2d4839127dd17be6618b7f18522ef42878a468bdb150c4b7891b123214f442b869f1b5a20cc7b181c1188a1d1412585f318ee167c7dc804c8bc7378c13145df8e0a33745bf894d129e334439f8c8d0cb6154c54390ff042d173e58c93ee8b9b43dc622965b18ed163648e891b1d5a06ec060457f9932505c66a457d914e37b48ba457380be2de22b8c28704c515b61c283810551158657d8c4e8a571204295454784ea085229dc06719c900c66708c99187a00c462b452ba9d61f2a001c003136d14a600188c088c7000c880402d805a000c23143b1800600b41d8450f805a000c3044025805a000c01244f9805a000c56f44d5805a000c51b4495805a000c24a44c5800600b43004131800600b40984283805a000c14144b180063d92257c02d262d12960168976855b00b400182ac88e3000c016918688b700b40018546843f000c10f4427805a000c5ac4413805a3e7a208c02d1cad1026016800320150fee001937487c7000c43143e1805a000c9dd43dd805a000c76343cb800600b455643c7805a000c79443b3805a2a9a1d0c003005a12921c8c02d000644521b5c02d00064d721b0c00308b50d3e016800310e10cf6001802d25a90cee016800323e10c2e001802d223d0bfe0169240854f00b44d5429f805a268a14bc003005a4502143c02d134d09d6016899e84df00b40018d2484c700b400189d284b7000c01689ce84af00b40018256846700b400189c8810300b40018080845b000c4d742218006272a02fc00300bd087600189c6842f000c4e242158006270a0f3c00317b9077e01680031d8907760018d5c8373000c6aa418585de5b3a0b5c6ef2bda0c2c9254169992e1ce464941578a7217620a5c7ff13f505163439349177904d63689167187901e60dd939e80ef01dc03c822903fa08b411283591d3a20ec09a959126fa4bbc235918b08fa0dfc8cf85d10baa196435888470d6a1a1c4a481f301ba1df47e6870528ee249c1a940dd877a03741dc4135ac3601e41148e9d00ee07f4116835900364c6c9178ac312362c4405b8b7501ea224c4b6837f026a04e61de857d077104d609a813919a2330c63b8c8d185247a467e4139931e4f4a09ac101194103d674e8169204d028e0518650816f3a7435881aa80ef01e4114822d044a03d403b40a398f6150203bc0910056019c01f80a3000a01dcba9813510825d444a396af219a5d7ca298993016d04d635e8e9d2286019cbb3894106fe04d203bce9d2286019c7ce80770d4e29041bf8841026b25b4745969f113503d603c8091005608a4116822524ce2d14bb39751007e450c74e800510aa03d4353894106fe25b4745889b022f174496940f5aea61b9cbaf80b7132632546198215182d02de9b78c43042a333a03cc079016e019c07a969b19d903d605b8067091a0d641018949124a03d441180fb044a01443f58063007e00144b7822903fa08b4108801b1426052c751883b266a051437390a112d221a417d80d506fe15b44a087e90d0e2374008819b022e325c64f8c951866327460b8c9300865874075873915563c2c51f8ae9048e43fc73b802d0006009c8de8600822f0354002848d00c6045c08c8cce822f267461d8cb9022e3aaca9e4119a6de33048168cda822f267403f8c1e81f73db465440f5840607f400d87e5127a5db43378d4f0ad901e605b848d129202dc3e08229045a089403c40dd898a042206acc6d18ca26740338c74816f128497d8ec080f7519c1dc407980ce3a8c4b4837f127e3d1c4a04077927e2504355884080eb0ae469b90c51d9901ae7ed928f16ad015620186b901b200d471a4033a32a248c35c803280731444179834e806b4654491803381b21bfa016c033174600b45dd80b7007200d492e80551786133c40a8d4700af5b3c4b683491d45015601c8bb300ea2f1c0168bbb016e00d492e8ba70d2a00cc5d18997101a24a48fe8b97151e11d42da82b9248e153c6858bbf175e43ac5e54037901a3c4201ac075178e00e45d980b7111a2f0c4cb8e1b02e600cc5d188971a8e220c5df88991d4621a40168bbb006e01ec01a8b37278223bc4b48baf173e24744a48bcb0e16228479d8b2f1662294468b83a317361d6c5c98929101e42e45cb884d234100e605b8033174601d45e3802d177600d46a4942116e21be4840891b175e2efc5e5941b00aa25b444688971c362f0c95d898b11421a1c34e803880ab02dc0168bbb00662e8c6a4891b28362e9c8408bcb16e22efca108baf0df201d45e380351a8e11dc23c84cf0a7e3a845e180dd0d3a262c45080398cda2eaa019c075178e015c5cd83d1149a00e403a8bc700ae2e6c1e8802d177600dc019803514a616444938bb70f0601545e192150de2) (q (ReplayFast.packedGroup 6 0x25245ae937d1af2462c23e86b50ba207cc3be40cba8e2032c4a79762872724e413fc00d204904ae0ea83d101d658742568ab3141e182c4fb8a57163e04ac19e839f23be26fc13f804882cb25bc44e967f234e35f4670878b01a63ffa065d471124e24bc065944b12922d7464c816513324bec6724165924e51c449780cb28962d7464c8949020221a402a896910764becafb82b70892338c67285b70baa17442d6839301b2195c32c892301561ae435a81648727249c6728c99125e512c6428cbb16de30842fb835307d2188c66a83930c35188e6108ddd25a607cc358877d19563dc43998bd925d2338230dcab914ea075487f84ef09ea121c1ee4393924e339464c8cbb28e21854744809501be185c1c98c2106a60fa4251461799ca24bc6558acf052a501449c8ce1187a0f449d58c6e872724bcb038033072602ac81289388c2330f48128f3e8c1f007c1f481d507ba13cc25784f48b8b00cca4144dd91ee0f7449c848702a613742164309839a0f72065c92728e2032c7eb8ce2830332144ba90c329ca51ec63740cb8b8a25bc4938c85197604045b7947100aa24a449785af0b5a16a40658a891b02352c56181732b1e3264a7285e119aa340471c844d0b062aec5978b2d042a30845288a3d226a03b4637815307220f443ef824d04b5032e02a85a90b5a16bc42485c512de249c6428cbb020221a45b7947112523394bc2898b1e762cbc5968a3d147e2ba48de885303be0acc15a86cb0c1e043c0c08215043a03b413a89e1019602ba0c0c18102360c22307ccbb16de30842fb850f0cd917164b78927190a32ec080886916de51c402a891b123a252c4af8ce30b5e16b419b8c210bee171406d8d8119ca5e144c58f3b0cda2cb457488530c130acc302c2b50a1d171649394710202246c48e895f066e30844a58ce31232321432b860f071a175417b889b0b8a02dc66a858328f652c463792811879171665590d7271e006c28d8ce11a6a20847b3433781b2581c32b838d290604d686b82f7003608e2080d47100aa1b1c493867112ca246c4a48ce90c1216543028cd50b8a263406c96071956183c20383f1080604d48628101066e4e82307c927129233a44a58ce3123a51c45b08e3508921782076c215061610c415982b504b603b413a460580aa1b1c4938965129233a430485951296338ca38867111661812304c92712ca2524674894b19c6246ca388671282630842e288b30d3a3264a728651131e0fa430487051ec6150c28d860f1ee6028a307c91b125e33943019357294e2cbc6708e891a523e6c6554609924e2524674894b19c618162f084491d05180e3f58acf03ae340a2f0c927190a32644c79235165a28fc51e94e516de01542d583088b8b249c610805512ca252c671894919d251c433886c719aa345479188b30b0516c621685ab88561b2c0ef4583931a01542d485ad124e32145b78c9929ca0fa40ea8e39165e2cb45998b351d1228f47ef89bb12721d843b284ef09e61b2c22684b111ee10c45218aa505660ce4409860e894724bc30a8e89012a24e406f8d032756409224dcce519aa24bca098c211e4607541f4848b19562b3c7f68302891714e4928439392460fa41f38c21015630f216cc1d507d21c847cd41ad949e294451e8a3f14ea10b421590ff09da0b641ee85ab0721015602a949303590c266428c9929ca10b48bf9234850712248c44257abda14fc0ed41ad80aa24a44938c53199206b40edd0210b6a18cc32b41ad9252314c02a8927199216d42e240559252249c02a8c53199202062da90210d4901569e0961e808b24a44938f3b0bce4d5c24081ad12de0114184825704de2a842d886c71186180430188971c3605cc3028216808b21a44938f3b0bce22844b788e710a62ba457f804509364a1424888fb11fe22b4406860d15462a6c2d886c7118651e4300894f1a9243d42458ca8808b2284434885315d22bfc5778a1915d627c449489271e76179c3439357035a25bc12d825704de0a0c4df89df142229fc5518a8d154214bc2d886c711861b3430086030aae386c0b98217008a203440789350c1a012447f83dd05ba22b40ed842f1fea51e44a78d4918aa307c02a8ca8808b0204536825b154626fc4298ae915fe2bbc50c8aeb1d122a4c49c88fb11f242e489082dd0c1a10bc2c184a307ae0112141c6871252249c9ab84811e7606b443487f50bc2229c4b7825704de2a842d886c711861b3430088971c3605cc30182170c0a214c5758aef15d23df47448a1915fe3c2449c88fb22420e4c16e842f0505181615582b128f24b1c3d5843d18a231540c385c88c072dac34e8b628c03345434e8cba8a5f16ec29745e1914e17844b88b2f1efa17943e4452b80b614aa050cb0f014117de6108693197514ae5f88cf487770ef41dd823f0a55159e45596fa82cf059c2b345ed9d5a03022e7ccdd198650d4383806319a105e64a48cfd129e32343a58e5119a2239c0898b7f147a2ba42e78853232e32cc43785ad12e22cc45998d171fbe05e437286cb061610c20bcc60b22ea1d8c0bc815302a2177e204846282f310bc21881790615173e5748d7b19ce1d2c4a48e5119fa0fd467790ad24b911761c8830b12f22cb451e843087eb239c66e8e41022641445978f7d1dea150c5988d17165a2ba451f88a112de334448d857507ea) (ReplayFast.packedGroup 6 0x32ac5678c3d18de0f5423042bd924e3354672899716de51c44978c211e46099415e83a586aa023461e90251e0d0af66108ce5125e31bc1eb8939159e340c8128fdb1b5e02340e08eb884cb2c5458f82b91fbe0c3c0e884a480d7249c363947102fa1be466a8ce5132e1c048c58ea30dc22dbc4978949221611cc6cd8d1d19c621a417982ed05ee3c8c95680b307863214230893919562c540358ba5069d05f631586f91d461c1468a89491c7a3aa46cd8d1d130a1a1433e826505ee3ae4325930e824f249c15f8ce50c56032c37c8cd51d460b5ca38870123161c0c37080550d8e24bc64c82bd0e0a179c68a870d129211cc210812701b24ddc351867d0cfe146cb1291950e25049e4938c99187a0f9c6729473125e11cc66a89970c562dbc4948c211e4607541d2893909022c7458f8b211312345c7498fdf012e26ec44e88fb0ece32ac70485bf0d3e12bc1b0817d024e19fa210c92719aa265c315947104ee4e241178c211e46547c1f481d5127231bc58f8b211d263f7c4dd801d2e1a32ac12d869f209e26fc33f838d00921c9215ec9271932339466a86c7125e108422f944b057a30845a084738c22409215ec9490c5651c4493892f01b24ddc9c48c3d204a0f9c2308cab190200cc298808f057a284c1c6816d040622f2230c997137a1a547f6445f924e3354672899728e23cec41d8ce28843249c66a89970c5651c45968b33147e3f7c36789bd0726053465580d926ee00cc298838d045222f215fc92701961be466a94710e02462c75186e100aa1b1c47393f919d234544c6810119320b740f78ce30766321491a8b2f166629447448fdf07261a8c15f938906aa00d461e90d919550afe06c8c85057e108438e9483071a5cf41748d7519c10e4e1c98cd4884318ac26684c91f522b840828d4d0cfe1a14492869f0f590ece4938cd5131a51c41ab83b325be41d20f7c927193233544c682d728e201542d685a903de0d5c1d99589061e4d3c1398c7d147e5d2c6108f23158e07421d9c92719aa51c45968b33147e3f7c367814d08ce03641c9cc211e463e320f7c0550b52249c64c8b6f03de321216ec9270202326406586f919aa51c49fc8ce9131a01543638d1511ce3a8c16b86e116de252c4a78ce3190a16a40f7c5e1246a113c596821500be28fc5748af70d9e077c43c813582a60dac4294101924e032c37c8cd528e24fe4674898d00aa1b1c68a88e71d460b5c380918b16de0d246a5840d123a253c671808d28a232142d685a9187a308479192ad07d60fb463790c3165e2cb45998a511d1228fc7ef82911ae243fc12383b2819751c402a86c70202032c32d862b05ba07bc4498d811a96036c48e97f3293e52c432b869f026907be493947116ba33a423a9413184218ac672898b072607bc34389331e461a6c329865112d22dc465585d50106247405b8531011a0bdc04481b7020e556a1c9c62b0cb61c1468a86010ca21ddc2ea93e30b1219f20f7c92728e22d746748ce5131611d4a098c210c5624bc0f7869d12d22dc4328891d0c06338c2ea8f3b011a2cbc61e8e891e0d07be493947116ba33a4672898b08ea21a466a81ef18de51ec98280db05ee28e40398ce32f0a122c79d8cab05972cc468b803683df249ca388b5d19d233944c59413184224bc1eb81ef12ea2bc45978ce11d120e4a0f7c92728e2504c61083d719aa2d746748ce5131618ac434892f09021264642894f06ae2c8c3d58461209607bc34f8cab159e182c49c8b1d162a345c15c803712062274b3f91a7064e338451c96f910b60b2c239845f1fc90b7649394710196504c610810110d2015464c85950bee31bc210849b2316160c4a4937d19aa3c8c16e848129ba1eac1ab82ed1426216c44d42dd83aa249c672899907d22dbc49783a5187a18445a089390dca2c7458a8b1f1642345c69b8fdf13760e749a8876509de13cc07382dd05fd18463f58acf1a064ff42b188dd1abd160e4938c99084233944cc85f718de1654a3880cb282630841f4862b020221a45b7805519d2123c6908f83165e2cb45998b3514a23a245748fdf13760e749ad80e30b061a745f08a3919c65e142d785ad10a60c1c0fc85708b07266461083e919aa3c8c0ea97411271108649385f718de1654a3880cb2826308464c83e902022dbc02a8929125e360443e97ff27f205cc6718cd51e46563c67485a903aa160c24784212ffa13bc27982dd06c117de2ca8927193251c40659413184218ac32d81010bee33a43088d8110fa5ffc06d8ce319aa3c8cbf986570b061a7c4a784391ffd18464938c990bee33a44c79471125e126cafb918b19ca33a4434894b11365e144b882f71662547c68b86108bef51c44a493f92bee126e4938ce5133218aca3885d52bc6126a2cac927193251c406594130202015436389290d9216543118fb31512462c67289990bed188e382862b0cb6345430088870ca22fb433e8f490a361de42c490d68b2b01543668705124e032ca3894130cb60404363859512d2252468a8601110e39ac3bd81b31d0d17de4938ce528e2504c61083e90c5624bc2ea848b0ca232ac567869d1f36335497b8b1e8b2b249ca389413184232641f48929125e1124544846b231633946429097091626642168cab159e4f8452e40cb820251c402a86c7124e24bc06587050b2a441ca258b132636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497411a880d189d061e4948c4d132e239c330854318b2344457d944d23be099462740f380d6015438380ad0c2a19842a18e610cca037c28c85e51d123df452889291c36225c441888d18ba265c1348d4708de313462580f304be061a134c92900d6223462e89971106316c70d870302e621a45a780550e0e02b430a86610a321794332826918c2472c4618b2d147a28fc5748853057e23bc62542bf8b5246f40ef82bd8d9603b2134c7031f65099629e883304d2304212fc7030f0608d43f581cf101a1f946168c4f04c203440504235925e513449c8d191635061e5a78c591a220f2c3e58939189208fc1e1812ba7e60ef2079c89d1b161e0c3f087eb10365132056c0550e0e01ac4948b2f015a22b408080f31c36220c446870308f2316c62e89971e763ecc63040f380d601543838b2f015a22b40808ac914ba24a4079844908ca351c625853f0e02176468585ff18c226345b689710d96227421782ab10a2218462d40f380d601543838b2f015a22b40808ac9157224a40c38c5d0256265c627925d18b23dd4079418792522d3c02a8d4b058a10344a7896d18c2316c62586e11d4626344ba8a650b5243fc16b830a82571c1c4948c5d132e4c8c3708d0b248e31848e58970820316d423a88a2815b01ac09580ad231614fc44b81da815b04ac02a80ad0dca16f4370899b09a62cbc383806b125204040c38d0b02fa31844a792c712e2133c44e84352cc9061e05686e10b7a0154372812b0202266c597870700d624a462e8187189e497462c8d111eea31844a481ef1b1624a492e8c590a7a1124370899b09a62b247648543046a028441991d304d2467c60895c503aa41ba11ac99b09a62c0453a8c2d21f21d620f7c53d0f0a279c2d241a58bd215420c3cb2f00aa1c1c0358929030e17a47ad85ad1342318462d8d2d18b1061e5648303039a20345a78b0103020f8444e884b2902316a080c929169e266c2698b2f16020154383865b00d621a470d8883111a064c2378c5b18ba05f42d681010302313a095c055015a1b942de86e113362cbc5808ac90e0e196c0358929248e25b44348e1b111a217c5a78c5b18ba16b44618c610302313c08080d718220754095876483032c04564880d06060c24787417dabfe3182095d24713362cbc5808a7514ba1c1c32d892910d2386c446885f169e316c62e860b1186313c6308101030e035c60883e9025631246b78c4b0c36183c2578a0f09e62c7c26e41018a7a134c494892f0cae028432c892301a630b435c8679083e005462c826d01b902b64cd8b2f15922ae402a870700d624a436787610eba05340e381d50bfe16e42ee80ad182216d4065918b09fa305491a8c2b129225ac8088e1a819714fc44b85d8815b266c56487070eba17fc3b081d3038e2ae4367814d2dba134c5978aeb125202b45a780cb089204040be88691c36220c4af846f18b6312caff81df052e31847a8885282fb3a8c2698b2f02fa3184aff894f258e14fcae2417d9d46342a093c19308fd04062248b4f09a62cbc16b82f908da0bac10b8c4b2bfe09bc2428c61052e252462d878510c9032e4948ac913361d840e380ad169e1d742ff81d32dba2cbc06582d71132085c137830f01e73c8463040cb9d46032c70d80730a7e1762065c0d7033102b62da9021116e036429f82e3231608d4a91406b80aa1b1c493892f28e22dbc06586e10e023a8c37c918b05ae33540358cbb220e34040808c991336049c06c817d19ca02b455c8ac9165e1b3c97c8a2f2dba1d7422f814d1956071c0e982ff289600cc12f894918fa30f48128d0d08ce31bc1238939212e34ea056c92702fa339409380cb0df233540808c99133601ac68080550d8e441c65d94710e02462c370892f1d1202b451f8ac725f228bc65581c70066097c63e90251a1a24e2056c1811292249c0358cbb01961be468080550d8e441c30a866501be198428c85e51d1229440be9471024e03640878cd5020232644cd8ea305ae1c048c587030dc21b3c0a680ad08ce321487f80f30b7e16a430b8ce3006628e4696948318fa3b72079c1a516de0e44ba5821513ca03cc1e8824d20450606493806b1976015436380cb0df2441c68086150cc21464528817d19ca049c66a81011932266c75182d728e21c048c586e116de33a422f883b165a2ccc6718a3f1fbe16a436792f9145e02b465581c703a600cc12f821518fa30f413a927b18dd05f6a38812701b2249c06586f919aa040464c899b00d6340402a86c7220e32ec75182d70e02462c3708b6f11ce4fe416e8ce903de338c1d98c85030221fc5978b2d0b72177430a8a3f0cc243fc28c8572824f249c06586f919aa040464c899b00d6340402a86c7220e32eca38870123161b84610839307d20b445648ac7158a31bc51f82b906aa049c9fc82dd19d24d3c71c8c84824f128c672410181961be4493806b1a02015436391071976335475182d728e21c048c586e116de24bc0808ce5132e049c610817d19d2099415e83a518dd0af64cb80eb2c3a0f5c3368615127223b45648b6c82fb308466a8997125e25246cd82f305ee4ab40db83c3080231bc81284d72c39049e06594710e02462c75180d928a2100c48e90dd12cd01ae49380cb0df2335475182d70e021b84a3880550d8e24bc15f8ce5024e05f40358ce9057a0364356938928f6) (ReplayFast.packedGroup 6 0xfa449c8b1d162a345c15c9121092209cc262417d925204ac608803718aa313c5a7809b00d60154224817d10d2386c441888d12be05cc23c819318b6317462685c90b5a16a4406899907d2314449c8b1d162a2c8468b82b905ce26ec461801f18c20f744fc417d925200dc62a86f900d601549778c61030e246448d894b129e067c0f28c4d131e05f20f2d2ef0df2351c23c853f03021edc32b869d0fd63e5c19f881b00d105f6494803718aa4bbc809817c833f1c1438c8c51110e1a7473581932551061e4948037211231520c0c53f00e201bc75086591f2e034a08ac929006e31549778c6100aa4b1c0be8c4b0d9a0452095c929006e315437c806b0d6a04ac48d90891c36225c44681e5252504ae494803718aa1f4435a86f9169e01ac02a8b05061a194406b8e15019a1ebc29f807318c207d416b8181030e491c4b58c5b129e16bc2d49033072204aa0c3c929006e315437c806b0d6a194418687af0a7e2c1470a8c610302035c03987a500aa351c96382eb02fa1b34bf4812a8303263c4b68d47115904ae8198929061a2c1470a826918c21be435a86510a7e1ebc3ab8b2d147a25b408ac4491a8e39a4216409b80d61a1c4948115189e1a3c972803718aa1be4328853f0d36304432980d700e60b5c70a8c610c6203340fa830d0f5e1e946288b4f126e24c402a812b124a1f1404d894f18b609a474184b7206616bc2d48757089231341c88282825724a401b8c5500d61be43298e1518c2194418687af0a7e18c402a891d0a964fcc4b58d4920663124224817d18021b348ee8e16813701ac3438929022a313c34792e5006e315437c86510a7e1a6c608865301ae01cc16b8e1518c218c406681f5061a1ecc3d28c51169e24cc49b893100aa24bc49287c5129e316c13490330b5e16a43ab8391165e2cb45288f7d147a026c0958c4922c609b476582bb28d104ae24c8e91086208fc15594688137317462c88451dea026c2a18c490d02037c89741158d0e16d481093490ca2194c858853f01b6462c70d8e82806f01ac494892f0e9600dc3458695022a34248588c4f0b6a504a08ad2e50d0e24a429e91cf0caa3a8c2da96572c2e3144066855b1cc102b64a487852a0a21744328d2d0f8a235c21b820b248e3a8c17482590a6e34bc32480b90d0100de49480ad00aa01ac2e58c511d7a316c2d685a9022a21a470d888d0e063174477899718964954627812b0e0a1b343858c61129226044c28969113a12042248037085a378457e412b9252317440689970e0605cc6288b4f025625244b4819308f25fcc62686a30302304474490c6825731744cb8c5b18c2472c1658f3a822b015403585cb12523af462d85a9169e04544b689670dc21c047518919129e252416b8c4b18c22634385812b09a6061c0cf826912e22cbc59982351d123f7c61689390ec20d141e191ba84d331848e588151e2d08d65978b2d16663a2451f8fdf127243fc367876107d6054c231419f931a1d2c4948d770f72313c17796cf18ba3cec6cb89bc830f24a43f591ef0f7208c4616412b8e1626344948c4b169e249c62695ff091221fc5978b2d16663a2451e8a3f15d23f7c87f86cf03be1d8410a805f02a610ac1b58af709be214c49c88f310f1045649480ad00aa01ac2e58c5125ca1d2c08a853f1a8e31344cd812b12ca2524630870b02f904ae4949199189601ac29f8d470a6e14f42248ebd18b624bc3708ea312c2192417a82f10256373c3f59539125231345a780551892341c2418939162e3a2451e82970d9a10b2095c7890f061e94a1396cf2c4a040c0278b6908323bb208ac4490e9624a40798d47258e3134625899b022a1b84751896105ea595c3df87bd0fd61e1c095865526ee1a7c6088c4f05b22d0424084890e0a2614630412b8dc2192ca8480cd0cfe44ec608411592ca195c48c919f0f7903ce0378701091617644b286570ca2246435187b71f2e4aa4034882d0c5243442f88684815b1d2c035892f0cb602b481085b5109a2294ade40ad80d6015438380ad0c2a19842a18e610a3217943328e891efa24a45a780f304d231844c6823518ba061c269812b0f06497416e8c4f0b7a1b944068939022a227479a91ca822b182c406898d12e22cc45998d171fbe5454181819f022a118a095c929169e037c62c8d11239a24e43e583c3047e07740958c4885bb1c1c3c1925d189e4c8c56282b91e7625c462d889d1e6908d6494806b00aa1c1c05686151d1203cc1348c610e960b8c11a8d471a96103448c896d18b63dec7518c4f06924e3c89496ce846b24a403580550e0e02b430a8e8901e609a4630898d0cc2150c16e83091d4608d462c8afb189e20ac04e8c2d039e513211ac929232208d411891ef18590c264948c4d12d6491c48c894f18b63dec6258c4f09124e3c62c881524be08d43f2889d126a47bc11f8c2d1d22346462442e38a7e1c0417142dd925231844c680550e0e01ac16e817d0a7e0b8e2ec84cf0c3a158462c417d889224a46268c61169e01ac02a92c7189605f42448b2d147a28fc216842b0d960aac0ef8c5b0f0a5fa216ec449189a31845a786e10e024b1c75e8c4b02fa316c2448b2d147a28fc162c1df085509a64948265030e31747908d0b1d460bd48c88c5915f6313c41591d284cb2524685896704bf1c046a34187932e19842a18929030e)) (q (ReplayFast.packedGroup 6 0x794610804f047631bc6d4813599aa32642bf899d03aa00ac2568063220d04163f580671256317440180a3876e313a043c7eb006e0b8c67380a31986041467e806327f2334467c8acf1a06429c8128803010e04d41388c770096051c9be86b102d7462c23e969e828f00dc6618c2901d632841e78cdd0b9e3b045de81d52c3a12b455985dd13ee295c19e93a48097036420386b90096581c8f68146826b328437087010df2462c66e8ec10076056c63b82d11851041617180370146330c6738b7f0fd625bc0828ca102d6311481287f3101633e46778cb3029209fc8c582810dc21bbc3818ea30df2334416b8cdd2b1e173c09a816f191a48d45968b33166a28fc7ef89bb21fe0a0c61480d90d720e3432a822901a50a0ea70828282df00dc668918b129e0ab40a6816f0d9e034c51f8b2d1b0e23a463b84811ffe1c9cac242adaeb6119c0698735011104d6051803705c60a0437c85cf020a25bcac78cdd1d460b5c0b5902519f21c0c6c086ef19a21b846738c45101632cc13f918b0fd61fcc67781491942330c3cc8b7f0c9e2a7c1c496770fb608a43ca8cf50b520ab409a8c8d0f56119c240814d24a623a209ad235165a28fc57490ff0d9e077c09a8214855b173c66e86e11232253c64689170bfe162443f92d120f50a0601b82e302d6409467c8ce7188a202c659827f23161fcc6778105194225bc0518cc316fe1fac14082ad0a9e3a0c4b5867119a23374ac785cf1236252c6468e392c0e051467a8b2d16622cd461483a9147e0b944dd90ff29c21312156c149112a360406d838d04723f4c3c78e530356162c3f2428185c6339c622880b1966409467c82811b02036c32b891b1ca50a062a78e8312d619c46688cdd12363234b038657028a30a406183e5050109fe38088930a7257ba0b5c03705c6041465080a319ce05ac224846b231611f423d8c8d0b6e1c04109817704fe2b3c358969e84ff00dc614870119861fac44995e7158602dc30f8cd1123232cc5ba85d90e321fc42998db919de31dc133912c82ef00dc6148ca1091225bc6618b7f19ba563c2e78bbd03aa23a41d48b2f165a2ccc30a8a3d1fbe198421687610a321b2c0bb82ac8427084c49180aa8427036465084890e0225bc6618b11028a195c66e958f0b9e14cc4749195165e2cb47718615147a08943328213085905ae01b82e3020a32840518cc319ce05ac13f80d9080e2d84729427f806e330c3f58c2904fe32cc5ba87f119de00ec63b94171b72337438c95e719a109fe01b827f0d623374a0b8c7706aa0fbca7f83891d46036c3268d812bde01ca13fc27f1d063374a0b8c7706aa0fbca7f8ea3035625aa13fc8951b023a8c06d865301a608945c2416b85c632844b787eb19f22b3c68195910076044c63b958b02b630a4a0b857719ba294437c86b1165e25ac9ab81d919ea3344444816a82b703642e2410585c600dc051815b020a33420adc47505c6153c5928cf904fe340a082c2e3020a11d46618ce70fd61c640ad8c45204a1fcc67c8cef1a960524a2881b50df2387405b41b59852352c4a78c8d08ea330c5de928118ee51ec1f680db1b0225b475183492559056e171810508020d0423a82e305ce340c6a58a911c56056c48e81b51ce90b9e23a800d228e25b448e87010119041623a8ce7159e32cc6a5880b0fe224746228cef011a0034380896c814700dc1718ce70fd60b9c67c83031966202c3f88c4519de586c41d92fb19a233d448e85ad0b52028c23a800d06960234b50896c81474bec48c8dfb148a00440cd894f191a586c6689389009e30a49fc944b0c562dfc650810518ee0c3c66e86f90d3a387c051430f879e12240ea89951c722cbc59a8a51137613cc2779063096209ba082d3b3275600ec08283ef06863b92181c2e3006e0b9c67c93f92896339c3cc87eb061e31143f9830319dd0c3e01b8cf90fd60c0c677830f0d3e1be431097ff15860d1c0d5430f806e4e24614869f19f218ac184883b25f633d4458830f091606ac8c5889512d90c3e97d894f191a247441d8cf52c36334466e93f916fe1b843808ea312ba0d3c0468347158a3284ac785ff219d0c2666e87050e16394479c8cd086073f6c2b18daf03822aa448c92fa85cf18ac17187eb11ce3ac45608d030d3e3f6c6d781c11552368448c89210a410b8e3f5893d0fd6019c35b8f2d1cb50b76069862b04da00f216cc39b073a090c12382cb81de03c400142bb83ca034a141c1d5219e1d842dc85dd0d2e085c1e342739922204464f4269995230ec4088cda84b3559c1ce8c7084a73fdc7c08e6c846b30b4627881118b907961308fcc83b741ac12941cf8bca17742c2419f93c208720c3c4c30b4105f64d2921282570e44218411582a21312035c7bd249e1efa02ac53f0a6e01cc05481730a8d01163c2895124e100de02a8929125e01ac01b80450a7a026c62a86f91c021ac448f891b25ca2c3c32c86f11a9230b42d28e1518ba472c6269591039e0cd463090bb027a322459685ff10d228f4065811512d5026e04081da808b01ac2e580371252315437c817d12da0154494806b006e315437c817d248e316c2d485ad0b5e4df4630812b1822313c5a7809b10d2386c44b888d02e631748e5880d1316061c4568d492576253c34e80451896314459687190cda28f451f8ae9057e214a0c3c98b00aa) (ReplayFast.packedGroup 6 0x29545288a3d0b22283c53a961d19ba2b0c08d8cf9194222fc19a8f59090611242758121085a1b347a64269806e31dc622862b198618b466880d303ea2dfc01086870c824c3c1c6838b194211241e1841d2046120c35a86b9149e294c52a85cf196628f42c88a0f085a003c2a2839084cf01c449280d304ae38a40c2862b0c5a18bc01b815919ce083c896827f266a222413382d30c8233fa133c7010cb2036467c87e50a861f8c44e82ab00e2330c44485d119ea0b4c31d85a71af611ac9be804d15d6547c66e8bbd2639095e0c289250c5618bc069822503fa08a43f187e5225a3a8c12b865901b2036c1c2804d00e64c242e885a684af150c06982291d4600dc3158cc30d0e163c3588cdd0b9e198455786151a2e2cbcb448237913a034c1148ea3006e0894622862b19860564673886903b2224c4448cf919ea2f9467e8b5d194201dc81e41d99d4657da0c2c9250c5618bc0698643030a07f489681958a7257da0c2c647006e18b466880d303ea18ac0ac8ce716fe4c3c1c68cff07163284224918b191a0f0c2db85d50a720b747e682bb18ee08fc1028c450906408ca5a8a4f14a633d451e82e50b5e0e44216415f879a00dc6598cc319ba173c77e8d870bba2cbc528861502bd05de01b8c7719fa3284ac5857714a22cbcac88d2103b21c1436b8cd082bf151416c41598b6a020412b41139222463a06eccf50e06144c2d7815f19a1021e0708c288043021c0c28e1b0e06062401b8021111a33e44418cf51132225c434815918be2dfc3f593c111de334464685af0b52037429e85370f6a32cc3fb881119de31140bb819501a6015411b8cfd0a56214c5768b31245232846a389690226405ca148c770b92126482e8cc2846f23bc646894912d254e42248d4718ee341465084830856297452f8a5115da408c9668852832b23bc64693c119a2317c0fa8261032a25a46a381a303ca500431588dd0ca654e485586a32a31068e6508cf919ea2dfc67e95910a563d74b688b2d07222ba48de4195923a25249ec41778e06064c068896904c2255c4a4831b0c75037601b8021010e061470d870311de32340c4888d19f2056462f87eb0f7603740c980d712d230a448d8949022637bc67e94292b22380434e8cb319861fdc4088cef188a574c80b80d118ee39841e484990a86132a06ec087030a386c38181890fd61eec01b8021110633d49e08cd10b5223bc646888d19f2225c0ac86590cae246c49180d30c5625a411381fd0892351c622881119661ac435c81772696107c06e8cfc8313247c3c387890f52261a0c2c021010e1fac01b8195030a2464729896521121c0475182f505e2474cb674185806e021c01081950fd635dc3dc87b70a7e062475186f90309062601080370fd6021c3db8751129233f44a78c8d123614dc29f8d7719661ee475e8cf5278233440ac896d08920bd428f8d470ca6328434381890912337418685c91852330c38c8db918ee068c67788b11b960a520d1d5d3225a099c11b41958fd633e40ca87b70a7e1d444a481132852068cac841958fd624643c1896512ce33bc75187f705ea474c659405585620ad402a4189806e00846468b7f091238e43858b2d147a28fc2d5949c82b3172c0434021810e172c0438dc5004101963c288830f6e0b3429b80d3032900863f58df9010e008483b8159091a00ac03296152d06019c49e93c11d7a5cbc34390f522d22cbc5968b33166a294451e8fdf137613f487a848d005600148db895324764d949d682712dae52648aa86cb26450566043802100ca41dcb0a96830fd637e40338063129224f475e893f2e5e111c343805b0786001417d827105020ab44348e1b05a205cc047819b2666237c3c182bb03ca2494b39912d015208fc0ac8189203a331c9b28233949e1b3494141598d0e0a04225899d04d2179c9598483167a0e6c1968a4f046628f44ff842d0d9a0562168c741002252fc4c242ad92ca3a8c324971e84d326743438281089609a41568b5318e6304c6358c6703aa16b42d4860b07ba08d2156c99d0896120c1418ed3211a13b426c9619168e307419984c485071a1c01b8a7514e629c453c89f114a228f47ef80012c9a10b433b86cb069d0a0642c8c4884e33174a87851484d31a1c4ce816f16a631cc6098c6918d607542d685a90c360f7430a823518ce15e433042359a3e1d920b7c99d0d0e00dc81188590906295459e8e93141e3f7c199832d0002545c262867680cb41dcb0a96830fd637e40338c17192e327c649816919221a5c3fb8c9b0f060aec032802b1292427449f972f088e59cc1e18c65225a03ac7b78f4c80cb327cb0a8c1729a25cbc56c8c6501d63d34559861514ae2cbc1cf8971047e48da010c7eb1bf2019c043806509a621546ed9113221624fc6e284e5127a016c1e196c504d21a1c3c184a9047e19cc29f86491a8e23bc4b48005129200ac87a8365132200845978a510522452c4088c2e80cb1fac6fc8067010e05bc02681e12d8a08d413880651b2109ce002848916322f52032c06700ca016c3c18df9009a078420a82dd127a1a84254867304da0e9c1d785370c9a27a484e80c1000a00ac246814d2da109c61398c3282df1fac50d41058e2a0782043c7eb006e021ca7c8067020a0edc72d41058fd637e40828cd50a765a0cad297ad19561fdc3058ce11c92))) (q (q (ReplayFast.packedGroup 6 0x34c16e822704da050c32c86b9083e0ed206ec037006653e43c180550f6e223467c974f1d46225c43487bb017232840108c7701ba034c317862d0c56089c0fe8cd1198631143f1912d113a050c32c86b90d6230a466e8ec12c3a3cfc0aecd17155d050e75181378a3e25a206ec033006e53e43c180552e9e3a8c3db888d1c3602e449286571bde078c06b89110ed630a43628cc31c2a05da02ac037006653e43c1853d0a7e14dc03680550c9e43b409f406d85ba54e202ac037006653e429f8783026e04fc29e8cb30172328462f802118ee341402a892301a618b4315863f007a0aec6688cc3047e09ac10281fd188a48543dc8cf910d23aec19a8cfd00da4b1c53d814314a62e0466e406d85c23b0417d87330321015601b8c77026e00cca7c853d196614dc05c8ca10f06317c01089250c32194c646848300aa081c10087e32eda1f9489692150f722274ab086a319f221a466e8ec118523c44799922080ab00dc63b80b9194200cca7c8619191a120c62f844b0f062494682853f027e01b429b8b7f017a1b74668815d237e1ee467a80dd10d216a402a842b14ba297c5288aed2046299c429415d806e00cca7c87b512c904de01b803329f214fc3c1815c817300dc01994f90f06352409b862b10ae50cc3b5953903c614fc6a389690dde1c0c751864f0c92386c3dc822b04ca08c417780b900a219fc4be81fb2f1e45420fdc41b0a0d078e3db974f0f76386c7518201130d04de01b803329f21e0c09b81fb0a6e078ca9c41fb806e00cca7c878303f504dea7c8783026e07ec29e853f0a6e191c327912d027e516c0684137a9f21e0c09b81e303f71edcba78e1b1d4639c20f1c53f0c86058e6a38968826f31dca7c878318be24940b18137040e080474c912c82c7111cb3941378f06249405e81630cae14fc6a38163026e25ac70d81e30331058e3c1870102bb1c0c70d8dce826f35242e78cc30f0630a45de83c901d63d345598a57073e08fc896853d15f203fa019c03312421e3c3c68089029209a4019878f0f1a02244908159021604dc0a2c145024302248c58121071904de019878f0f1a02240ae803a81ef1e343c7892107e203dc9c58558821700dc6508cc30f1633d43c7878d0112248448f815918ee042c58885cf026e323423592ed19fe520c1e18c4504721f6c69a9585088a23444b58481029a058a09bc037123e2c442e78c7719861e2c67a878f0f1a02244908159090604dc0a6815d06ce0e34a4183c3188a34d44b5854f02c71b8466885af0b5a1b3c1e282d882bb462c0a2d16d266904de2418037123e2c442e78cc30f1633d43c7878d011224840ac8b7f0182037c09b844923161c04806814519a219945558615147a320c14b413781be00dc3c58cf50f1e1e340448921123e339c5bf8367071a520c1e18137188a08e477f8653249607ec16b8a4f0dc2334451f85af0b520e44367410b806e31dc6508cc30f1633d43c7878d0112248448f8b7f18520574060810b21a606fc36f816319a232342418f010552295452886cd0d96283c14b8f4d089206145de415d806e32843c7878d0112247c0a682a9191a11ac0ae8cff06ce10741178ea300e645b44b542a9806e30a463b8cc309063c045278a55147a283c2168449030a173c5de8f4c84d300cc3c7878d0112247c13486570ca61a7c21c933484d31e3c3c6808904af2484234414982b24c3c71a84010243475c11c4033806e048413380330292330c38d822f03b10526090826700660d640ac8269029257b40068d34829309a46a5812112460d54133918b030a196c019837d06ea465401b87031d46538c17482f7029241f443282650a86146c67e852b04ad09a632d80370242248c1aa8267231606142e7803318ee46542898357191a328424195f70dde3a8c66882e905ee08bc4328c45029241f467a83cd1a12150c2d686611ed20b620c2c0370309099e1aa9195124600dc38085330cae1944a80891101b20dec2b48c290d8a330c561937d04d100ce0908355232a248c01b918b00661f8c3f2889d0a86146c2ae85691986061412bc037198632cc1aa8c7706ae3234491815919ce2dfc0108cdd0b9e56f468486610dc21bbc7518aab155e185466882d7147e383456490ff0d9e054c12b8ca11a9633e430586070b0a1d7c23182e70086311212bc6610c2a2b247f792f919fa4fe467c4033a31600dc0908355232a248c0ac8257071e00cc66185690e365404203853126b21924afb403382420d5449180370066061637c8ac32a664df408d8177185100ce11f80331942100c20081848067196c2e78cdd07860d5463b8357191a46548118a5514a2283c5978be919fa018c668961d185200cc2038d091a7e41f212bc03702420d5463b8357191a46540ac80c301b2036c614807304ce330c1548cdd04ae2d4465042a986aa248c37c8ac3162609a608d817684cf248c2b495010a6219349ac425781b601cc090837701b246544918037030a00341a295ed0552193c5be418598520d5463b8357191a31140a4871b15a62dd466185cf251e4a0467e4121924a034c12b812123160e345c28645261201cc176820f04c209b408d88be8243095c0c28037124a18ac661862d19a2034c0ac8ce7004216dc3808267047e0984102826d188a02cc63b8c8d04d2196406c8c2901d60f4c1cf8a4f14a6) (ReplayFast.packedGroup 6 0x5c403781208067120401b806d188a056467395f9097a33f497d8cf9023e33d43c5803282bb18b43778fff0f1e1e340b3413f82b21f6c18e811908d633fc07f813588d60bb4160930901121e347ff411982b21f6c1aa8119071a036c098807305da4c246a689250f1e0b52098c0710e0210a4169411990764cc2036c06d128103563a686e701a501b6000881d104a208c40b83c3080a0fcc205803f2c3620ec99a8869007a18ac9ac819125b500f602d8005041200dc06a803d01f6123417d82d1033601b40988cdb193e1a5c08c413181f60084ad481311876325c663814316d632e4a9e901d0b5216b412386912dd6293c13786cd147a12c42164131933a32545ad8169192658740758aab156628fc5748a5721fe46f496084c480db307c60b899d26dd00f606a805b004200f46108c1f168e305cb58936f183a303c60c8c1b184a1a243058f110e0e4b8419a85a90b5a2b9c58482350dca26ec0e6841304dd00f601e8cdb1982078c64f8cb10d125baa01ec03d194a329c6558c35192232a4b0e815d207900f6010803d00da32e465b8c93186e03763ce86c903f5035606e8c6c80db1a44075806d192e3254788815d012901b67808a531a2e3c4479f8c3a807b31bc65d8cd50c1604d2019c8d310cd0006019802100ce37e4000806d007a1ca4ac180d509ca569449e893f1a9e1a1c1e1804f026221a409f88551b52442c25d908702de5f243838501048601545558aaf1566185473b8d171c1a295c01382070c163c4447e899104f60cc401585850b0e26d428c85bb000a0e440f28497034203c40d7420798ba24ac29d41e58c16071202ad0870e520154b0e89ac838b008455c8b0121fe23f41808331038a24ac5a784c518b507165b784c519c504fe6fc958309ca569449f8d4f009e04c41e1872900ce10540f29759027e25a417c81c5047e21540b741c586a20a8a09fc7290dde3a8c0b782f3038904c61e1872912ca259c38086ef1d46351c0b782f505e2071420a40d5943600ca01ec0331b6e00cc6a7803c817332ec6498c37023e32fa01ec0b9007a00040c889250e3600f4019800101720644492919500da0d6483d851b01aa195c1bb893e81ab00f401980010322249406a83770c96250a06ac0331bf200f442a800101720644492919500da0d6483d851b0a86372432a86870dc2428401f800500ce008401b883b266a016c434813101f6035409f936506a65e8408c8c1716b6327c64a8c33069e182c0218a8f0b0904660338118827f05a42418207133a078a098c06700b63a8c16b86e1214200140108037027e179c88381692566120c0988ca9040f32e42658c1e8263078c0988c1b186e32940fdc335137104c62418e7d0e0e2abc5598c39199a2d9c68b89bb15ce04c20f1c4e3198104fe002806726ca4d4c06e813f035b182c7708f10832324843c7878d011211a432b90d712c902e679680328147306c6498f25194901b601e8001006601b4796874c80db00cc272806c80ff315c62e8c4d182230b46278c530e161e72036c03300021b8c01e97db00fe37e4ac18ddb00ce01b462b8c5d189a4a346088c2d0f3a028a03fc23b26e6013a036cdf92b0624ac29d8ddb193226743718c2100ce30f449e86b71956025c5198a7900fe0db4704403d806600f46a782dc807b18ac3168001006637e403686b70d7600f411f80b9127e37241e195a50e52560c0b7c16f1256314c8ff8c1082df3084b798054826f264481840b98c5600cc03686b705761aec05c8415127d02e6315803300da1adc15d86bb2142034c01e81fd047e190431e86870c5a18bc491891f000237e40338021006e00fc1c680050892462c2db883b12ca016c43480b900560becbd4819b0286037409b816f0233267408c802e82df18ac3168c17192a47fc6494143a142336c654895b183e325c61d8043072d04de033805b000a1aec35b86870c5618b401b80dd026e04fe0178119193d04de850862b004204dc0b4902314a6294468b8a751e22292a09bd0a101a607d43168137168e305cb588c1d035a408a09bc62b0c5a008409b8c951922050c64941378c5618b4241821b03aa0a0c56a40dd98de319463a8c13185e4acc3ce8c6681734284315896f219a490ca67897526ca0d947488b311a2e110a036c93d0065015666497cd18dd00060198055000218fc49e40018066286c02a80330002192449e400180aa14fc3c1813f1ce21e0c02a853d0a6e01b40ac803300025a0c20a8e44800305643c180550a7a14dc0368ad90a7e04fc0b980330c32001449288551bf2019c8968271047e081c06886530d0e0a044b288691106000424680d512d20bec1688449033602e49b2816f01ba305c8ff8c94817305a44ce8483204608cc663400180ce016c0028687050209c456c8021017225a417d82d10892066c09b85e702d24acc2419023167a294c52a832d0666345c749825b11f200042dc8214826f1a1c010936501ba04dc60b8c95192231940a1cf1102ba587209bcad9004205bc5a98c73182631ac0ea85a90b5a0f74aae40dd95b2324c0b78c68817300ac87a93b680ab00cc3c187b72e9e1eec44b8ea325fe03743c180d30c5e07f46e2912c806700dc01994f90f0601543db974f0f76225c75180b901bb04dc32b40b981ba00dc01994f90f0601543db974f1d46225c3dd80b91246)) (q (ReplayFast.packedGroup 6 0x444c10495832216215428082070cb6015401997c9155e2acc041818b0882345c52b848100563be4b2640358072000440b800d22260824ac18855210e2074103882510461a1c49d86a1006a56949e683b9077a120425980df0056264455d40398002205c40e800d2216018c74591130412560c41288231242248c01c893b006a54e436d89450cae25a42998d468073444c8858de7007259cc01e406392ce097c4b2403d9246435c74586551f2e02d2019d10b00b6140410380330c165f2201cd1132216215428082070a9641840d8844110d23a2c24084ab00561b6c75c8b952b4a5f248518d72806b560c885805b22261404103893b0d425694be4860b006641842328083036200e427f92ac8067215488980550c2a2cbc5598a571d5e1ca40b790870e0e442c002809f0056099443481c502a603c424b81a113b50036019800d006a1acc01e933500a707b408d82f31d4500f601a8001102e209400680330d42035440e8823007e1a84850961b10764cd4434803c806b00cc00080350c56041c02991952a02192429995f680a700d431594fd006e00cc34f8cb30d3a33740008107001a30a45bf868706d20084a1989250f1a1f5c3e9834d029232840ea806300f227c46ca80ff020601b49d583c1077a2ccc59a8c45108e12041e18fdf1376010c9fc812d00a6495c2e182db033e3fd207fccdd185232840ea8c772a0e0f3c4108cf91d82182c3b28ad113760a74224846b09de120c6464063806e3374315870506121a1467e80df0206018c9fc898918ee334467c8481079e1b2476f4079965e2b2466e8c29194207543158925069a50cca7e8cb300da541c4108cf91d8227ba036c62b124a1f5c3c6943329fa040c9d583c1108e12049fc8cfd00a625d201ac037001a30a45bf80330d0e0da400087c10042330c0ac8ce7006a247c49180d30c5a19040fa8cd100f24f34a3d8ca101ee31140368575103e1ac467c859319ba173c7608335113a03fc5578ab30c2a345c4dd8ac91202463479f9325171a074443a84af06c103fe332866101ca155207bc225298d01e601980350c8218f40698923123e056401b8cc3001a30a40008c7700f22b0c358811b108e3284112826119fe0e341078c8d08920aac7808483159901e601b8cc3001a30a463b80eb006a18b466880330c82034c975863d0c7e248c48f815900023374362961d0b36207c4138aaf156618546228d1714ae2cbc1e9839f047e164c0ec85d9046e0e2c987841c806b00dc661800d006600d4326834d124a46541aa837b12220614362403582b200d41aa89250f1e1e340a2803506aa00340198001104e0fbc36283890df2462c32b85d5266900d601b8cc3001a30a40198001006a209c41086c50df2046c0c2865702ee462c2ea92ee80db1b145618846806b00dc661800d185231dc075815900661a1c00092fb2c364cd442385990cae37fc1ab80fe801b00cc35a86bb0d461ae4343800102b200d409a806d08ea00344b5406d800200dc01986870d761a8c35c86b502b200d409a882101b201b403c80f712460d5c8ca82670cae146c8c595ed0e9e047444d40f78156249203cc15900661a8c35d80f7021501b667e95f712d211242358213191900d60ac80d9006e1b843808ea323160474622884727f2352c67e958f194200d463b835518f900d6247815e8067000403681590066036408c93490e023a8c8c58079006a047409ad2fb108d0476203940c80f300cc08c93490e02462c000806d02b201e4a28892501f2042a08cc15900660364069862f25d63a8c32c819521ae4cd203cc0d901ee0fc41aa8c7d28f624948c5847d01561c0432c853900a2211c561843a806701b400080370066330c31581070d0201e41aa939d124901e6000806d006e00cc661862b020e056403c9358820f1f5496d40798002056403680370066330c0838fdb1b5e209c0e0909b1d722ea40a4841c806701b432d8033177a2dd437c811b02d628c2019c03300da00dc03c846b02320574668896908d60d5c32d86e10e023a8c37c8cdd0b9e02545558a3f0d9e0534222813508cd046603c846b06ae196c01b806d185231dc08c86e10e021bbc75186f919a233742e7961d155628fc367814d2eb6119c069873082335d8c03cc0330cb600dc0368c2902b232349cb8cd100f231dc07f811b19425bac38285cf0e322b0c67e8b131af103fe01b8c7719a2323432d8c290df2173cb758ca101fe0b9c62240ff8dc2196c01b86f90b9e3374b0e8aab147e1b3c0a990ff1566295cb758ca11d460b5c5bf83d32582131488d4079806e01b49cb8cd1191a00cc32d8c2900020d549e680790dc21c0475186f9231633742e780950c2a2b24597964301fe0ee41f68ca103aa38e43b08cfd27f23b0203cc07927664eac0df811c80f305649cb835500024f3403c80ff07820ee408e808f1fe6046409f891f01a6083c1c1837f045219644b58199270d04fe4928da10ca504760848f4b01a6022432940ff82b24e5c1aa8001279a01e407f83ad037e156408493c481ff0d5400093cd077a04fc07f407986aa04749d58079078104861f68ca0806700dc0368c2902b2000406f80eb18ee0d549e693ab07820ef41f68ca1027e00cc07f81bb00f2519492540ff8242247c069820f06fe08a407f4121924a1e3c3c68089018101e60dd807902da) (q (ReplayFast.packedGroup 6 0x295c986963304224914646403da7f200dc06c8c2919ba2854668800100422d748858265128a53b41bb8ae31426283cb0e8cc2802b00dc0008cef0496285466880210e1600541298d5719422cc46a58cf9114e027a01ac6f91586046c5898cf91942557c67e40159f0e453444e8b9119e9003601080372c0e4d2465986870d46330c2e789048013010c12583d300423c2c14480e701c628b45158d8d1a6e3e4c7c381db10a2281c22d4001806e00240008a1519a1000601b800900020034a7c803500d6034c00a803d12ca034c3c18e1b0f5e194432b80d101ae044c730403d812a4bba00ac06b01a600d400a80370012000400694f9102a33e440d8c4518be008467e852b007a352404c8ca1066a01b4661813d191217fc43480cb001e25aa036c0d30b9250cc3b580b4807b00dc000800d001253e440a801519fa14ac03580d3006a33d42d485ad19f2206c622881919662dfc0108cdd0612182c4c88f3b165a2cc451e8d171df25454434803d12d6588c37286cb08923234185949c80d700dc0048001001a53e440a8cf9103232cc03f8cdd1036006c3c1806d2a72173463b8035002a33d46228c5f00420de4646806b0176328419a80830896120c58489bb1d8213b205dc037001a002406e94f880d700dc004800d29f201b41bc8c8d28660804000881519f22064659807f19ba182c00d87832a7231dc01a80151036311462f802119fa2644295903112d2003c434853f00d501fe00d8037001a0024a7c878300da54e40fa8035002a33d42d485af0002205462f8d49013201fc34e94d903d6068c64640999a9256444b280959c2a1ebc32b406d806a00540008037001a0024a7c88151032248c3158cc300da0254223896512d2386c44b934308f2063c3438ec12b221ad461480bb279a026205dcca1191a31dc17d916b2dd5025600480370c56330c0fa8035002a33d42d685af00020034a7c881519f2206c62288191966008404a8d4919ba342430580bb18ee035467e80dda7d2099206accf90a5604f4336832b059502ee01b800900020034a7c881519f2206465980951a923374305862b1a12330c49181f50d8e005467a85ad0b5e206c6228021279a02ec67e852b027a19b419580df0bde0fdc1de40bb924612cc6cc924d017640d204ac0010012003401b94f9006a01b43158cc3124607d400a8cf5102a33e440d8c45103232cc3c18021194201fc9e680d50132337468485cf01062c0430a80950cc2037c2a181f10df9035601b800900020034a7c881519f2206c6228ca1066a00d400a8cf50b5216bc62f802119fa068c295813d191a32242ff886901964b3a04cc783265e4bbc22382d30f6101fe01b80091986005467a85ad0b5e000400694f9102a33e440d8c4518be31dc03f84471919020e19a92bd216d01fe9378ca10896120c9898e8f05b101b644c8964806b002401b800d29f2000440c8815103600d201ec03719ba33d467c8b7f004214ac184831312e22cb45988a3f1a2e1b3c8f9819d02ea131201ac6f919ba53e43818e1b1d461b8467c805119661e0c223806312ce3234650844905ea01ac29b86490c86193ca9c8c77082e120c21d90091851005601b8009001a004e75e94f8801f351c9638ca1191a1224a9d91328013003400088171046209440e8035001e1a1c35986a10d76560cad28855210e004c383800909f627f400a4009801a000440b881d040e208cbe4800f0d66560c30587c1006a01e44ce86a12b4a1aec41285010d8e004c27d8009005600e403f400f801e250201cc92b066a008409e8165000a539489991391c71003e01a800d0002205c40e88251046003c49089230072105401e806d2b061be435f814080db00340008817006a003c4908923104a208c40e8039082a00f4bae805b0e525ecc84387c100f2140410380210e9601b44b489671d4621a4176899d1e7e2c0457f8afd15ae28fc57482b9004e214c7fb802b01060ec43828707235a4d54ad28395098d020e49083630ee213041d5932d1a7901e6b72917680db1124036800523324b1c380865080db1d2c280806d125621acb4b8c4d152a5a4a036ccab193226749898f33216d00f66f284fb1f8628e48a2847e8073248cbd9908707fe4fcc1ae91092b06004c6f29013106a064c36d400f8002205c00697b3210e00d440e88251046003c1ff93cd2212560c009878b1bca13ec6a693c5047a404c10782c32586049c78640138a02081c02d975d007221a4009886b12ce308464c8449133a42dc799914e807314040108039125632ac6108c9928e6182c34b81d5133a26e436482348073315c6278c1101ba3132007c001102e0034bd99087078600d44128501103a081c41180210e52105401c95a5007a034c31781f500da25944b4886921ae112417c86590186064c51c847f00e6016cbe486bf0b6e560c383860b0d125d742d78079169e315cb4b8c4d2d2606b419a8b0116121b9411a8d9514a218544dd81cd012a13b42138399001d01e6344860b0e0e24ac5b78c9928e6267497090b7046a08643728b01039a294430a842680db034cad290870a02081c37086f92586560c02d97c925c21bd201ec925285e1e3404c80cd1ec21c0432940398c5603e44924035801a000440b881d104a208c8898039006a25046f383c3007a5694315937126b100f6394806310d2) (ReplayFast.packedGroup 6 0x339c0008cef08ea00f40ad938919663e84661403d82b211d401b800119de33f467388a7004a28546688cdd0e1625c45978f7d0cbe14642f2854313a22cc468b8b2d15d200340108c2900ee25ac4348f112b6632cc01e8889091633d455a85ee807b022c01e808c80ef00dc37087010afa022c0468cb3007b14c4a80402591ce00dc0128cfd2b2226440358cdc804b4cd40068037004a3284200806b023600d668e8944804b00dc0ac883b19ea239c15b9335001a000467784d31d821be4afb85d50ba20054588865118521ac434e8cb3198607cc7688bd8802b248c069862b01564b4c32086b103e603dc7689476801b00dc0008cef188a003448f892301a618ac00a8035194202549fc8cf9004a01dc760883b266a25a4afb8cf50ba2227c01e8e81243658f486f93af0e661df2012c03702b202549fc8cf9006a3284006862b1986247c6228ce7142a33440008cef004a01ec65980972cbe2b8c7be8a0f160247e481e8cdd10d24bba012c037006a32846228159012a4fe467c8335001a00543158cc301a607d44918ce7142a33440008cef16fe00848c595ed26fa21a466e85cf013200f447d8c7d16022c1c6148bbd1fbe0f940ea81a503a2170c0124099802a57b48c5891f113a227c67a886714721f6c5c2407b806e02549fc8cf9001a247c0008cef00f6025e44e889f0d8233d203dc539006e00d46508c4502b202549fc8cf9066a000441f8cef004201ec43485d111f62c047be87c90a86167435c873680f700dc622809527f233e40068015006a328401e8539066a034c491800119de00844b592ef0bb2112466e85ff0c2624045808b091efa26ec3e5914f047e30a41f8807a812b00dc01a8ca1001a00543158cc3188a2854668800119de008467e80952316025c67c9591066a229c03f813d1efe21a42ff81571965025e01b8035194233f404a846b191a12248c5800d0c5600046778ac304fe563caa04095801a00544b4407f914e322201ac00d0236005629180d2801b00dc622815919ce2854668800119de2dfc00a8921001a352c23a945119f230a403580350dc23a8c16b807f19fa099488d894505da16bc2d6889f07860fb44ec8c77191a092ca598add15ca28f45748a571af635441cf82b5092e108c071849480ff00dc66e8d4b19f2339c50a8cd1000233bc5bf8021114e0c244c88971165e2cb45988f7d147e345c7c3865f24c21b3c8c68c770a3205341c884a7191900d601b8159001a352c67c8475002a31145ae896b19fa00d463b81b7040634d2035c6f90235003601b8c4500fe00344b4803719fa328450a8cd1000233bc5bf844908d63234244809519ba0c2471c8b2d147a28fc216842b0d96077c0354095994233f42358c8d091211245618b1119f2564461488a7066a48a41f2933a801b01fc01b800119de00849fc8cf9001a2c449be92ef231611f441d85d50ba233d4328889f01071a1c358869d03e632cc66192750ef9003601b815927f233e403f8ca1002a24846228ce7000233bc0108cdd1d8200340418cf510d6227c33c8b0115fe2c2456b8ae9137635ec155809501b230a41f2914f260e112428e8c8c812b008401b86570a4e1e84108921b071a127c61440839242311490c87910112195c5d483f11852020c224918b229e14e453c80971965020e4b58d350719003603f8037194200544908c4502b200046778c77007a092c44f800d19ea10743c987910bad01fe01b8ca1002a24846228159000233bc01087011d461be48c5807f27f233e47608335010631dc45f82110fb60bdc6b5889d113e218467a4083806e05649fc8cf90df23374380918b0dc200544908c45142a33440008cef18fa30a40ea8a8b1966025404185cf0ec22b1c5688a3f13761b3c8a79325029a10946b78c8c81071c048c5892118fa01349fc86f90d3e020a04ac7012316248463e804d27f21be43438bbd0107095c32789130e763cf203fc0370df2337475182d70e02462c3708ca1002a24846228a1519a200046778b7f004233f4ac7830900fe0254614804d03aa0f9486787610bfe16e43438bbd215e020c63b809919ea16bc458890b1f2a2cbc59682451efa28fc3e486cf0a8605341c88d5b08ce323204cc92124321e440448103274e030433f855f037a1d1204acc7d25ea31dc1e180838496094a00acfeb002901fe5638ac5147e0ae49a792351919005601b8c45142a33440008cef18ee092c00a8ea300fe33e49fc8ac31a9633f466e800d19424284129407f802a3a8c01b800119de311463b803519fa2d74650803d00db227c035c83b19e900f601b8c77000233bc0108f8715ca295cb199763191900d601b800119de092c0ac8ce713a22b9452b811b2dee328200ac03718ee31140ac8ce7142a33440008cef006a337400a806b1942352c67c803d15ba2b946ab8ae914ae2cc40368e7919f901b6125803716ba09946ff911b1a3a21a486e83570b5e16b444f8c2910a60f0c64682b31aa20e7c15a81a901c6000a035c037000233bc0ac8ce718ee00d466e824b142a33441e6825319fa4fe467c803d15ca016452b8fbd2c66084467f8c8c807b00dc0008cef049600840364015806e0004677815919ce311463b803519ba01c4125802101b230a41e9801519fa4fe467c803d194210740358ae500db3e1c7a794ec80d733bc63b824b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc4348e1b113222340b9870319f225a444f8449031e064c23c8ca11d82221c6618025188a02846598a5915ba2ba401682b510a5009601b8887198632842248ebd19ea227c5bf8021066a009406981f5005a2b7457f814b11fa32cc2ff8df4805b227c2d485af147a2ba48de885307220acc21684870989009601b88871986008470086571c86033c65985270d0e30a42a6817d14b1003e01b800d29f2003c0128e1b112e223438181632b2100964b280630df2563a007c03719fa0034a7c8a1519a200046778021004a31140078cb3005a01247bf8cc30c56012c0278d57166225c48448308809f18ac01b8c45001a53e40008cef00423e1c3e487cb18ee150c11f8e611f725f3c9f9810326720f0427b841e809700dc0078cb319fa00946228967005b00dc0068c5f29f22854668800119de00844348e1b110622343818cf519f2536c01a8f7f19ba330c6a4869d0c56221c650863101a24a1cbe78c76801f00dc0128c4519fa0034a7c8a1519a200046778b7f004214f42d28cf50b5e16b42d488b1001e012c4b5925510d2386c4468cc302e633e438c8f7500fe00b47ca8ca100fa09146a485ef0d72360a025c8b10b5216b42d7803716fe00843708ea30df20b5cb2b8cdd0e16242c7ca8b2f165a09147be8a3f0f921b3c2a18e610152079c13a814f0429003e012803719fa003462f94f9142a33440008021009e003c378882b0f12460c8e9400f806e00840008a1519a20034a7c8c5f19fa013c67780250a7a169467a88b1188a33e413e800e804b00dc67e800d18be53e450a8cd100020084012804b009f2dfc4348e1b110622340b9846f08f233d4a6d8cf9191a32842d685a92da2054c1ee86cd2add012e8448037000233bc00694f919fa01240128449142a33445bf8cdd0e1625c45968a3d147e259437087011a8e4b1c75e8ca1191a33d424482c480932274458843519e900f63518c28804b00dc00694f9004a1c0c70d8966804b00dc0128cb319fa003462f94f9142a33440008cef004225ac92388691c36223467a94db031233e42d785a91efe330c315803519ba35242e4869d01ae480c3188def009e03443d781f5034632342a58fff088a0b1c20c8205274500d637d890a804b00dc00694f912d2005641987031c360272006c037001a4bec67c400da66a005401e800d004a100401a8b5c804b21a401b801519ba0094006815919ce2854668800119de0084650804901b2101c9c490dd1986173c751804b19663424305854d23f22abc30a89f51a2e2b242c286071e1e0fec3b24049806e328400a8cdd004a00340ac8ce7142a33440008cef16fe008461481d500da15d402486e10e063a8c0308a3905ae08bcb2182ed19ea31dc05985af0b5a16a444f83cf181a3234241807700f6094415a960f15b901de2278151240213ba024c037194201b42ba801519ba30a40ea8025001a05646738a1519a200046778b7f004201dc2988539232a462c024865b0c561a7c50986530186036c0448a3900e607d4101820d214a33d416b964301660f0c2d785ad0b5231dc6468483072201ec372844f13aa2984216407b842e087454382870aa6038c8734049806e30a46508cdd11ce09dc66185cf177a051c63b83ef00920e2203bc575006e30a46508cdd11ce09dc9288cc30b9e2ef40a38c77009203dc0698656809300dc6778021034a21a413b80c301b628e403b8049137e01ec0e88ac915961854ad9801f04b501ee02489bf006e33bc67a889f0b52239c010800b00f644845578b0115fe007c7be8ae904b653b41838d7a80ef00dc6778cf5113e16a42d78c77004206940ea88e704ee2dfc03b81d100f627cc5578125003e037c1ee8e2511f608fc5808f7d29d901ee01b8cef19ea227c4738b7f0042345c6ab8aed2b664484a768d7b042a07e4510825480ef00dc6778cf5113e239c5bf802115922b1c56589f11efa2ba4ad9812529da35ec0fc850e80db00dc6148869002a33740128a1519a200046778021196642bc305806b1596345c03688f880d7182c82b4015807a239c0068037000233bc01086f926fa4bbc035918b08fa20ec2ea85d119ea005444f8b110106194201ec02511ce00340ac8037142a33440008cef004233f4453803d0df201ac65080770aea3dfc41e8cc30c56172434e93890ca22f84614804f00f625ac1c083850ada0a9418a90aa80f717548c58073045e590c1798c7705460f3c11f921680ef00dc0ac803d00d6328437c874b000233bc67e88a7004a00346738a1519a22dfc0108cb30d62012c614807b10d202548c580970a6201dc661862b0b9203d404482d7045e590c44582ed03ea31dcac58cf5016625cca5385af0b5a16a46468b2d0aa60e4451e8a87096240ea03bc8a70e3242ec5978b3116663df403b865e812f494432c89a90ca2330c06d891f01a6168c039823f05da088a04ac6f900961ac4037811680f71be4af6853916c901de28c85e51a2e229c47d95b311f20ccc2dc860d15462a94542825b042e154c0a781c9092603a4501403d806e00046778cfd114e0094006827702b2339c1b48a1519a22dfc0108cdd0e1625c45978b2d16622b5c7be8a3f15d2345c4e8865f231a179401e8ca110764cd467a88692ade35ec8908f112b660aac0fc84d50a5a1e84108821f016643fc646403d806e337467e800d02b2) (ReplayFast.packedGroup 6 0x1c1471183c30d4213940028dc50122000406f867b1cc200b45b4909506b658940fa80470092294c6ab88af133a0112024d559073d011e0128c6b16a62bfc2d785a9147a012c1c8842e808b3cdc2418c391696004a016c62b18c65f3c2b74025888631d200ecd9f1b09005600a80210002000c42a809100da371475e8447000a020c22486e1001a3a8c16b815900ce3144649907916c632dc660848100261c143668f5729322ff451e82fb14e65cbc88c8ed4802b0084000800310aa02440368dc51d7a111c002808308921b840068ea305ae019c02d81590cb641e4240800f194e313c5af8c910e0e004e14b8f7d00fe1b3c7fc9498801f196c01089fb0a9a1a2456e8ec9147a078c0b4842b0c1626744278fbe801b019c02d8ccd195e33cc67595a9001a32fc383966a801b3274675806719e65a0c35095511882445c5458c248007000401b8cef142a334400694f9001e000c5718a0f0026005467a8785110654140f7924710ca4bbc659843719ba47e40124015806e0034a7c800f00da32840098dd119f2000c56e8ae9142a33440008cef16fe227c00a8cdd26fa4bbc224844710d2386c646885302e60ad40164015806e0004677800d29f2003c0098dd119f2227c024802100063df4580806d1942448450a8cd10b5a2b9452b8ae31fbe283c56e8a3d18be2dfc00a8cb323f2182c788803d003a330c434884f0d961b24315896b0eca1124343842f0ca2323429f92c6802b00dc006801329f24954661800119de003c6e88cf9113e285466885a90b5a000c7be8b0115c6283c0248b7f004200544348e1b0cf223ec0b98c4507ba2c3c05091cf01ae1a1c00f8c28802b1d2c01b800d002653e492a85cf198614f40018ae514ae2b8c7ef8add147a01240078c5f142a33444b58449002a1b2c372804503364d840e68c77008e3234243949c808f25ac3a592c72b8a12f41ae85ff0c261d9400887410d0e2ef4be9832301290116009800d12d6112401b800119de53e40078dd119f2227c024802100063df45809121142a33442d485ad15ba28f45bf84c507ba159c480884f0bfe10bcae28c8c802b004c006896b089200dc0008cef29f2003c6e88cf9113e012401080031efa2c04890874b24aa173c29e8ae31fbe2b7451f8a1519a22dfc3678015191a57142ff89010ec60cb40e981cd098900560a98151008a0a5a009c0031efa2c0457289bb14ae01645718fdf141e2b7451f8049001e00dc0068c5f29f22854668800119de2dfc01086e10e063a8c37c8e1b05ae33741328ca1002633d40278cf9113e00746598015188a49bc19a8901012e011c03e870d0822069c367401d806e47e400e8cc2812f1be466e81d308ae4b7427a8cb307b200546224047913e16a42d6803719421be466e8ea305ae2dfc010821d08120f7426289c119660054622926f04920a2c142804706da453a027c037142a33440098cf50b5216bc006800f29f21c0c70d826519423a8c16b86e100062b7451e8b7f1ca6111c224804f1919011624284c4803b18ac2d685af006e32845bf8021113e182c00e92dd18520cb4351803d0ec61c14366870d22c619fc2628c771a0a037c22b8183073e03140dc403d83a607342044013806e00340094003801e00dc00694f9142a33440008cef16fe008404b8c8d000600f43818ea31c360b5c03f8044807b00dc04b8c8d142a3344001815502a61b2c3668049001e25bc0068c5f29f200046778b7f004200f467a85af0b5a01fc15884511ba233e4a76889f10de46f40dc834f15de2bf450c912111f610ac18083a0812f00dc006844729f10256a9a8658808b33d43c2804503de21743218cb3113a02b44fd8cc2807b00dc00694f91106491c01b800d29f2000467780210f0a54140f7885d10ca32cc44e843713f600965098cc2800700dc6468049001e003462f94f9142a33440008cef16fe008475e8cf500da32842258003010600f436786e112ca21a470d8899111a05cc0c7819319f2227c0128cdd012a32cc7888aff147a00b415a842e812b00dc65080210a7a028432c8c450d7249bc9838c28804b00dc75e8cf5004a221c6228cc301422964659403d801a00dca7c800f00da020c8098ebd19ea00046778705007a1be458992ef1c2a01cc4468887031e33e4661877b14b21ac4659403d8e0a00dc0068c5f191a53e4007806d1942112c024800119de008466e85cf235a18ac4c08481113a52743e48a3d0a8629cc33e908d0079020e4b38a6912d101b61328e1b0e0639c2001cabd14322ae42d685af006e2dfc010844b293210bc24084870906121415a82b110a231dc26280030f921f2c06280af0a8608fc06f8e6127e60f02024c00f006e003462f94f9142a33440008cef16fe111c75e8c8d19ea16bc2d6804912ce09944b2844919421b8475182d700da2b7403f80830d9e2af450c842f085a0ad4159848709b6000c26280c513ad020e0368add001e012497782651d8200dc0008cef00421c142e791ad213218ac4c085eb113a1164342407f8b5216bc01081530722054426288b5049d01b6006803729f201244b28ea305ae1b8400782651942259c2248a1519a23af467a85a90b5e111c6468b7f147a013e025842b085e121c2428114809728fc51e82b503be0e44b5391ac809300dc00694f91d7a33d42238c8d001e2854668800119de)) (q (ReplayFast.packedGroup 6 0x75424189ed00ee002c10e84c500f6278407380070192048a022cf3f260e2bf45a3834e807b332c6668c39260e307200bc003001a00e400080172d0600f4022800300ce003401c80170d4200f475b94cf007e001431596830056215402d8001004200dc985804919b64dbc6798c9f005e576422a8c4303aa498c1f28f951eba0fcc1aa954304f62cbc1dd80c313e20442024d4cf000a00ac02d80491aae2cc44b88973245239643858c96809300aca67930b000a1a84315805b0f921f2c2a1823f1ec61a0438281c101be46a43a28b2f1f522944964964f236e4284a3696ef023e5a8a01ec003001a00e400b86a12d0600ac42a806700b6000401082072eba421cac18501132216b42d4870b2aee2cbc5988f7d1a2e00f40248de70e523e1caa34049ab062644bae85012aee2cc468b90b9166a26ecbeb972510d6338464c943b18423824124932508ae3a3201ed75d00ce081c350862b2d06016c8be97d710d63384a3688c50f9100e603386f90d661afc518896504120be47458535222611fa00bc00300562154033805b001a0004010803721ea005c01e94cf2aee2cbc56b8a511efa00e401f905f000a012498587c90f96179428c805319b64dbc6608c9f005e594c62181d524c61a341f9835507ca09e413d80a680a700140158053199a32746128c41066a018e9318cd880a708fc002802b00a651b48db90a12dde21ac08f80272d463c4c0ee8c2e80a70fccb3d92c90eea06fc3f34049a0be011603393848073000c03380012aee2cd44dd8b311a2e2cbc30a800d007a1adc42a805b0042081cbae90872b4a560c022810f2d4a1404beb90b92e4a21ac5b7803119c23264a36943b28e62ec4124923900720f6411f800500da1042022c00d2b06000c42a90872eba019c103805b0002008402a93730a025f5c85c972510d62dbc6708c99287630847048249264a115c24984c4807b1adc42a80670d863adc6f382072eba5694ac18055132236d479d40178006215487a802b00ce016c0068021002e018c434802d040e5d74ac197c913224152016d11300a5005e001885521ea00ac033805b001a000401094cf2aee2cbc7be8f1f29360164495800f298600fc002801710d60a3a00bc02121ea55dc5978f7d1e3e01645988d17231a2cb45748a3f147a185456b8b331616576c01388fb1e2223e42d785ad21fe4484429821507ba077c65282b504ea054c3a982bf23b62732006c00d0105005630592f9062632f465f8b63053200f2007d36f19621a5ca20400d802a003c0018855002e43d40ac806700020084006802d008a0194441804880cb533c00186b70d761a1c87a802b0002008401b805b288255dc5978b31166618547be8d171fbe526c02c86770592028cb8985af0b5a16a42708fa722420a8460c801f0a5100b635b8687002e00ac0338831088e3af40029463288200b4022d3e700c500b6a679379165e2cd430a8f7d1376398c91c949a801b3af40018065106220bc2248015001e215400b90f50056056403380010042016ca31802d0dc21c047518d47258e0b5ca67800526f22cbc5988b351efa345c4dd949b00b209cc006911906b600940229224805b00b44b2406d89025c2a032c93d00050166a8d8cb880931e14a828865237e01940ff402da68624f200bc6f90d6637e4872934312c900560ac800300ce000400a802d0092171c00180670002056400a804906b645f401686a10c565a0c007802b10aa00843c080590b4a4bfc32a8def00b63a8c70d9657019a1e1c7308565124a1ef42a1967317160bd40368d8501be03f400b80111aca1204ae78b2f166229447be8d1724625dc2036d32d0e89016600780030002056400a80490f02019c1ad917d005a1a843159683005621540108537256e037c07e96250f1235841b1820b000a46dc02780591ec61c142fd937900ea219c5978afd00b635645288f7d244a0094b2796ef2e5243ca02cc06710121e5c2a18bad00b6573c7058b2f128629447be83c32c9e3c7412c404f8e8a58b2024c02d0d4218ac05884e52a9a4adcb178eb8805b5a0c0338dc303c204140264015ad06019c00a8b991b864e040f040158d4200b44a0400f800621540ac806700020084048806d1b8a111c75e800f18aa331c65480152d06388c6ac802d805a14dc6314015800602440008cd7192e019c02d8005004241e40238cb909020bec4fd911915ba307c51e93472605003e00180830892019c75e805b088e00146e2806d012221540ac8001002a21a488690790902011c17d972f22323cac02481e3001e332c3838cbc80933cac001805b00020084024800f26de3304025d3031961003e010800f01f632446578c35260e3062007c60b001e56a47df8cbe801f00840078c93183630dc4ce9306809332b462c8d6319d9011e048907900ce0b445fe9332802b000c041844900ce3af402d8447000a3714036809110aa0564000802112ca1b8475182d7001a005464d8b73199632b462c8ced008e41e465e848125c21c1c14b8c3f14a25854b97877e808f0004001806719da0244b4d8b7319360084b418e23003a30fc91283c30e0a441457f8b09147e26ec87f837309890056010800100062154048806d1b8a3af42238005010611244b286e1001a3a8c17a82d700ce016c0ac80152d061a8402392b7284e1ef2023c003003a) (q (ReplayFast.packedGroup 6 0x1162df9229165a2ba451e8489066a46f4427842b089e017c93c8b6b24c62d9a01fc06700022524a67802b129e00144a6894b006e2dec9b7802f1886327c6798cdb24c616a40ea83e509120abc19780770073017c50540318d420004033894b129e2524b418de70a06016c002802b299e391c00e401f8a16310461c8c330d2e3cec6cb806a803b1404ac197c90dea406c1034019923639ac6d28e110d02070c717401396022bf47be82b91ff500361af813880171a1c65296630cda4052003d62f256d000e2e9929d0dd50006001800100ce0034003910b00160d6c4d9801900260244b36801d0055004e00680010006001c00589b30032140488586f500ce0d6cac1899d09f6379488c800508921ca45b48f37002500763948809125600c200cc0032f6a002a009c92b19c1002e0018007001a019c005883b040d002e0018209000e442c424800d000200840058481002620ec37a8019133a00ac219898509f6379444e88d90e0a00142248b57090a121cad2801d1256304462c81d50d1a4c0c0d28ec92f9209bc28c97ad14b6140479585b3066a21ccaae401d8002000c00680070412002c41d8013003200ac2408985086623645ab95a522161bd427d8005090e12146f284490e0a22744ce88490042315c6708c2126060f6c0ea868d2f92069476497ad04de1464a398a5b2aba16fc2d94019801a000c003910b09f6005e00294e509125b92009c83b2b05002e003883b001500466118cd700ce2ccc59a8fdf13764c9461f968320be32f4a22868d0591002e0018209001a0004aa380030026005c003910b1092003403380010042560c42a84fb1bca421c00284492026007400f802b086626148d688d911ae2d5c00886272a3a569400c81bd10d2002c4b2892b0dc23a8c6268c112d920efc17593030e522194be4911d0af6503c9c08d5a803f26444b9401d80422cbc5968f7d147a1f2c3e4842b085a179428c830703f205540a9826f14b60a7c02e85b2802f227445384330055004e0098003000e442c00680670002008442a8209002e00aca6788a712e6006459896831a2e5f5a00bc00d00060824ac180071bca13ec42a910b00ce00040108017266600748868a391116018416881930126525c00f8867123e1e4432986570d6e435a00fc449000a0aac21b84e7059e10ac0848a3d1e5e29cc280801f12563b5464c401fade2313200ed08b1fb1005e44e897f003a0062009c003000e442c0068067000221a4005892b189a304410484fb1bca2594ac194a90dc23a8c17588610026235c4bf8187003a1ca4ad2928d1f9d004e47184cc801716fc0018007001a315c8858c9918420f6c5b788691092215410484fb12ca421cac180051d4626740ea807705ae088457a8876800f003400180670002215401c8017000e41e4240800b007e007c434933512ce259402482072eba421cad295832e4a1124370800510d621bc3838b6f19c2004c64c403f8d7614d4bda835b1b624464bae850107861ca4016d5470047479ca59401f801600040018017000e011c2ed800d007241e4240885500ce016c0108019007e0014a4b8e472d5e1a1c35b8841004e007c66d936f1982078c0258cec803f000c35b868700b600040108023003e05a4022802d19961c1c66b4045994e1c1c654402d86aa1534b2f8add15c628f4507866701be38941499447089210b43668cc7133a3b6a00fc021003e00b2011c6b70d0e32e465b8023192632944ce8f11160601aa016cc9b195a335cb4d82c916063c4200fc0211dce3b2407d8ca716be32a46488caf183214642d481d5005a448447c88fb0ace01145688ab303a2007c17f40459432364c95a83dc805b2c0457f8b070c2a3df45748fdf0cca007c8de8528804f338465d91071dce32aa00cc207210e5694ac18707004e24ac6708c991842267498180191955009eac196c9189a304462c93032f920066bd6850125425f5a005c0010006005c00380470bb6003401c907909022154033805b004209948898441005a12cc4348005040e5d7484395a52b061ca42d785a90e0e01545558ab31cee28fc5748a57004e43fc8de88532f16085415982b51256096c1c88c1101e2072c0d740078006005c006803900ce0004b4184e5003a21045ab80070d86099425a910d1d1610cc87183190a19001e00680030072001cac18067040e002cb4b899d2d31002e006800300ce005c003801902821b840028855210e5d74103801d0e0a5a0c02d8021008a002c4358c988033007439e873b16ae21540338085097e0c7c024910d1d1602fc21e843f003202f2024c9671f6e2592022c00300ce003400382072d06140419a8855210e5d742d485ad0072560c00b801d16ae0bf43828e2300b60004010800502821b8475182d700165c94435884f08962dbc670933700262ec42438b8d2e9629cc01eca3f21fd002ebeb8b0115fa2b5c013834e800f005c001801d16ae0bf400680012d06019c27288410aea1c1471183c30d42196c01c885500b600841b4803f1d6e4cd47ce8e47000a21a48868d5912d21b8475182d7001600f44ce8006807b33b463a8c431fa25942005cc9516b631948b88c9b18663e1c56e8a3f15d2077c4294007804200f40038ce116e633acb95834f15f9001e0038ce318825ba46394007804216bc2d685a9008a2d2c6078c2f069e) (ReplayFast.packedGroup 6 0x205c1578ddb186500760008007129625344a78013000a019c02d800912de000c00e8797102e376c01f848d008900764b790f500b6008401b9583040e5694bae90870d12027c4c8860b214616b43368b33027a21ac16f82a11fbe0cac27c8c2080271f04002806700b61acc6f38df9244e375403c82070a02005c8019229227248e2004d119000f25bc0018001000e0024033894b129a016c88994cf13660dc45988d17165a28f45978f7d14a2019c4b780090002001c88994cf129e00144a5805b06b6004c0238bc90002253c002894b00ce016c003835b0012000cac195a50066264400e4013800e019c1ad80011296000c01096151c923c7c495945e8013001c00086bb1236019c37c87170ca236c409d94232525001e000894d000e000c0048cb90d6631a460d8001004232dc00f80671296253c0098cc100b600144a08a532452355c6498837081e56946ea95ae803f001c0018009197231a460d8b2f14a2004e3598b630002019c4a5894f1bf2330465f8005128216b42d7849907860e6c1ce935b01c606e465e8dd5104a569475b80b88013001c00180010012007c01180671296253c009805b000a32a465384990d661c644a0897b07862cbc528876c80472534000401f8012001c0018c1900270004033894b129a253c02d80050932004c5a38c1f184a30743598df90b5a16bc38c894112f60f0c5978a51225e0e6c1f180f101de308c4128c0f0486091c2b840138002253c00280671296016c4a680370d22004c6dc801f0e3200ba009c001129e001424c80671296016c4a6891b0026008c35987170186009484a86f4804b1a44075896f12820f0c207876d14aa3a4c50781291e9a010c903402392de315487a948c802700044a7800500ce252c02d894d123a0084009883703da101451a8dc905360c5a009c691192a004c38c93031935007e2bb8f812451004e64b8c950d661c6498c92811865002600380010042304c6338c6d0d66019c4a5894d129e37e463a805b18d6001438c930318e2205c41287292e423adc61793b118c9001e00380091826319c3468b530e1e0004033894b129a253c63a8c7300b631ac00289911dde16a42d78be50cda2cb45998a3d147e2ba47ef90ff237a0af47c24009800e1c3c3a580030002002460c868d1e9a1854597806712965dd2004c00700061a2438780010042019c4a5894d129e016c002849912f62cbc5968b31166618545748d171fbe3d342a487112a2e2d1c9b78c1d0b52182c4c891bd243e177c3b240078e9625bc0018001183631a4652869700125694033894b129a253c3cb8cc1197e43d430589911e76254c5979077000e30da004c003194a31a45b1874b12de0004010803706d2019c4a5894d129e330465f805b21ea32dc002860b132216a479d8137165a21ac4378a3f141643fc02f400780860f4c0108a5115263df49ad91930b0a073c28b85bb0a5e29fc5428a9b04b6155ca1285b28007000cb41804900ce007c3508001123600844a5894d129e2524272805b000a00ac00388170a02140cac197c90e52081cbae90871d5e182c24c89910b5216bc09b8e911c2e21ac437884f048628f45b7812a800f00044a4802b129e001400196830092019c00f86a101624adc00380df2136172471183c30026065c0118b7b26de310c63a8cdb196233b462e86970012010c125836f26d1008e4c88c6d1876008c66b4013803e0004024800309ca5a0c03388410d4202c495b800721363d1484a89610b9214144a78949129a013c268850d064e134c71180df005600144a5805b0cb60084aec804b0026308c6388c3f004a32b2009c3c300622c040098a51225e31ca018c05b00622402025c01f0092000c35080b1256e001c84d85c92d06019c00084e510822524015894f000a252c02d865b18da307c6548025187500c61e1805b25ba44ac8a48c350047126401140038092007c3508001000616d4040809b1e8a2f4440b979f256d009624c804307a600847488d2b22be092c1238b2f22621a5c5288a9326b6073c8b78a3b04c5000e7118001129200ac20280670a065a0c00f80011296253c8db800319aa325c66d8c3b023e3362001c021003e019c02496830a060f0c202802b299e00044a5805b129e00148db90391662345c028823f16663f7c5968ae9165e29444a68031009615ac2b486a1123a246c48c8025225e037c73587050e8a023c31d800301b60e041c18089041e0aac09885410ca21b84029936f19621a5c3844053897235ec0228c3c80a33a4401281428097019cb41884109c9000e3508f4500061952024d68300ce0d6c2e3801f0002043402485012b065f244a5894f129245f402d800500561e0480d86f4809345f400f810d00ce0d6c2e386a10002252c4a7894900b600148db802b0f0225cc5978b2d166229447be8a3d1a2e3754023d1b700420c946ac964f2b423c44912884f14465bba018c6a112361a0437587491ec5007e35080011236019c6f3801f0df22fb4467401f80022524015894f000a019c4a5805b0d42379c4a680312fde01443cb8133299e00fc0228c0f186a007c61d4045804201145ad8c171922327464a8c9700861a5c38585a90c163cec5978b2d152628fc574906d21fe46f402f8a82808b008401b9229066a2cc459a8d1713763cfc480923914162824022914919b1)))) (q (q (ReplayFast.packedGroup 6 0x3a0c63b8e1d11260584a2b8239036d00360018037198600146508cf90002247400694f9129a2524017827f08ea33f404694510e3231140da80b7112a3a0a006c037000633e400089190de1002e4a78000800b00dc001800127de00dc0018001000a122471f400790562382002c0370006000471f8001129a00142698037000633e4000891b19a2001c0048a5d147a27c46ca8a5115261854596800d246a25ec4588cef00162c4458294f9102a0c82005c037000633e4000896f001631144588cef1172227437c8cd10b5216b43a584d31232008461483e5001e330c0088cb316ea010c391906906d6150c551925f0fd22d24673823f0f3e0a22008d2bf103e188402093b8801f00dc0018c2919de1be4269800112362464010869d0b9217f432880c31966149c021800f01be19fc340872f0a863d249398580801f0f94897812309d207242f181f6801b1be4382871919861a742e48e6b0ef604bc0d98f488017000c000891b123200dc44e88b119de20843b987e318ee08fc6f9829118be0f3c5888c28801300dc0018b7f085a10ac0a8815305660ac426240078df2000c000891d123600dc224844b1d06317c446889511263604bff8337016e03d406d8cc318522dd400d838d0e3236e411c959318ed001601b800319f22dfc66e8005188a008c668800b0b5e16a43858e39165e2cb459a8f7d147a28fc4dd90ff000e1124226844b043a317c00682b3056a131414381cd00520024043400d806e000c5bf85a9042a16bc218815300fe0e44262836b19de0c441268821007631da005c037000600142698001094233745bf8cd10b5a16bc2d4870b1c722cb459a8a3d147e2ba487f8007089a112c258805f1486282c19c830506020acc22e88530f362812003c03700062dfc2d840058006000401b93fb0006134c00084a1006e33745bf85ad0b5e16a43858e39165a2cd451e8a3f137643fc0028c29000e002400582b1089a10aa005c21504b60dac159831104821172004c00309a60004250803719ba24740e6815309e613c4a4c83c308924bd462f40078e1638e45968a3f21fe28f459a85a90b5e16b401b800316fe000448d8329065e13140e681530052526436780ed18be1b84a088cc2800b000c01b8cdd0e1638e45968a3f21fe2cd44dd8a3d0b5216bc269800109422dfc93181d529c20cbc262821502a600a421880e1056a09d2001c001006e000c35b800700ce252c4a6894f1292001401580090016417c007848d001a00bc66d936f16f6310c6798c9f08aa075471c83e524c6122403b8b2f166a0ca419784c514a2364c014935b1982037c00c8c74801b000400180071296253c002894900560024008800d1939004600089490056253c00284890021003600680011292000c003894b129e00140158009001e123435b8067129a002c29a805b0042305c64a8b5b1932325c2d785a910d61c2c009905912e255bc24e8b2d066200f4262400f8d6e001c4a5894f000a25240158009001614d448d86f91bf2003c2cb8650802721ac5ad802b091a325c4b990590e162cb45988b352ade28fc5748d17066243fc6bd88f9043a0bfc15a82870396054c07081ae8023003400080030d6e001c4a5894f000a2524015800900ce2534005853500b6246c010899324520cd45988d17120217fc0078011023e3084664926319a9004666680631849003e37c8be125a500360008003000e252c4a6894f129200ac005905f06d20014004806700b615d40108c3d187231046198b4b10d616bc2d4922909122cbc5968ad7147a2ba48de8d7b056a0e44216844f043e017c3d08a830a59002e002800900ce016c37a8207002e48a45978b3514a226ec006850126e6002a006d2392005002e39486b72d065a943a1400980ce1adc6f38eb71282443cbd68729040e5d741e18501093200b2003c6b7123624644178fa28007000400189490055000e0018001123a246c48c800700120fcc005801f001a205c88c86e7175202243ba87dd0a4a19344a0400d800e5abc004400b800e0024b57800700120fcc72a80072232000c4b78001129a43d44a7800500ce252c02d80070012008401b800d091a46a45978b330c2a3df47ef80592936003c24480110f9608fc6d280df1c8e1a1c00582950145003603383f3036e07b414d88f08013001c4b7800300022474010800900ce252c4a6894f00b6004c00a802521ea518c006801d183232946548caf194e32c465683f90d1a26447ca86d50cd90096033891b0d66379c37c8717128219441fe884103021ebc93b400d802a004c03380011296016c4a7894d0012001c4b78003004243d4a31892b003a379c34380272882003460f8cb92606335a006cde70d0e0fe403380011296016c48c8021013e26443058b311666345c7ef8f1112021d944348327038e14446a384770a7e2d543de81fd00190076495800500b625bc24691a9165e2cd47be89bb00b2526c78f883104e500560098001129e0014033894b00b62534004800712de000c0108df91bb643d4a31848d23522cbc5988b33166a3df468b8fdf13760164a4d96d7001e005458c96d10d963072009c001129e00144a6894b0012001c009801f003a30646548ca7189e5f2415788171bb6324200fc3fd104a40fa00ec001000e252c4a6894f00260014004801d181e14046168c3b1872) (ReplayFast.packedGroup 6 0x2524003800511ce2124a0d86310a7e2dd458880d7019a317c70d800d83ea4f2c0d1400b800a239c4248003000200dc2958e3e801300140018001006e337472080070b9e330c5bf8021129a253c4a48cd1191a33f42d685af0b5222844618b2d166228f451f8ae902f2345c87f91bd109e077c18582bf11f21d4c55d4007800a000c0008021006e001c659800919ba39044a689491ca2003467e8f3b1096002a004c69d001e002401b8003000e32cc0028001123624644a78949061a1be46468cfd18521944450853f002201cc70d87b9279608441188ca10bea3112007c0370006001c65980050002247448d802119ce53e44a7894910d6323467e88a1001a1a7437c8b110ca2003c9148ca11166435c2ea801b0a36023469a81b726b1003e01b80210002000c00280071966339c435800d0d3a246c37c86510a4e53e4588894911ce2cbc56b87a10422003cac888b3036e435c28d9358801f001401b800319ce00044a48cfd114221ac01080071966003434e891b0df219442938b2f15ae1e841088b311a2e53e45f08b110b9223e42ff8e970026175400788b30e0a4b5a009c69d12361be43288be11622150428d9359036e4b4a007c005000600dc000894919fa22845968ae91af60aac43580210a4e2cbc56b87a104223df437c894f191a239c424891d1232175429988b3011232841078ec3047e311413094ec801b252467e88a111ce003a004c0370006001c659800511ce0004010800919ce25244358cfd11420034007ccdd2852394482a400d800a000c01b80010012252467e88a1129e323400388e7108e20f4a7c8ce7123a246c48c869d0df217245f08651001a01cc2ea853311660224650822504c248a410796111659003634e891b0df219449c48071045e11ec94e951f26b100260008949006e000c0038cb3000a239c000802119fa2284004869d19ba50a4305894d1ca20032004c003006e00049fd86c7000a000c01b8cfd1142001c65988e7000200840048cdd1ca250a4305800d9e762cb459881791a2e213c47c4009806e000c000894f191a16a400288a1001a33bc40d8c450f2e2dfc48d86f90ca214fc3d780111d420b5c9e58ca1091248a45968b35147a26ec0049239089e00e2006c797006e000c0038cb3000a239c000891b00421f0442295c719a22524006869d0df2194429f87af0f660044750800f27965642007c2d7000600dc000894919fa253c64685a90b5e0014473884916fe004c00782ab056a005465081a3091224b4004844f045900566a3943080231a74003800511ce0632007c5a90b5a00440074013800a008452e8a3d1efa2cb49ee40118f82001442486cd0d96004c948400f806e000c5bf8431085e0cec1858453141900364a48cfd19a2227c4738cdd2852242c01a800b965a213c0bc4007800a000c000891b006e1a7c006800727e2571c677891b129238040058cfc800f003434f80050006000448d8919004200dc67394f9000e25344a7894910d633bc6468cfd1fb636bc2b1882711421c140e080df188a3b0c65086ad009a003c05b86f9110e22cc84d82f7036d003e3828c8d19fa209c6228ec31942239c66e90bf0e8a027c3f485f3165e08fc2cf8ad714a2149c3d083a3042206dc63b400d8006000448d8919006e215c4a68949000e33bc7ed8daf03ae5e3c8ac4007800600dc000894919fa253400280070df2002e72883f4800f1f040038003006e53e424585c0800f001400180370002252467e88a1129e3234a7c869f11ce212448e891b123200844ae895f1c2649440d5853105ee0bb40448387041e0f0c11f94ed15ca355c52b8b31052248a40908c76800b000c000803719f2002c0068007006e000c000891919f2002c006801719de1a7c0028ca1123a0084a7c894f129209fc23a86ad0022323467e808d002a25b46228e511d46003c1a48c7707da4ab200bd1c31fb636bc40f88c92ff1004644a895d035500360058037000600146508cf9001a53e423a8011002b5ffc7414011806e000c0028ca1001a53e4000891d08ea514467c800b1236004417380150e023a8c4ae83492d9e4ab41f68017003a4d64325949f0452006200ed1230fb252b200cc91b1232149400c96610b1a4ffc46587e88033247448d8505209617b200bc7011236192494e9358802b11d448e891b1c3a25b44498d8101b6527c32b904d0471004601b8001000639440028ca1001a53e423a894919fa253c6468cf9123a0084677801112da224c6c0808d01b63114a3d800f18ed004648e87011d462574046834910865b3a006c001129a00dc01785a90b5a000c4a48cfd129e323467c80051942002c5bf8021111a00440808cef18be22c40068d47096e25b466e8e510dc23a8c16b83492d9e20b4622800f18ee004c4bd84810616142422990ff02a20fdc2868abd1852071c0634013806e000c5bf8b2f165a3df451f807f0d9d003ea35900e801b2234000891b0e02032c29f861f01e5002e01b8003000a32840058c8d001a003c6598cc319f20004010894d129200bc67e801119de1e8c3438b751a1207a425b86f92555004644684cf102a351c25b8056801f000c01b8cc319f2000448e94f9129a2524017847519fa514438c8b75001e0234380889312d9003e01b800329f2000448e847528a230a44a48cfd198631140da92810df2)) (q (ReplayFast.packedGroup 5 0x24640108c29129a253c4a48cd1191a33f438c88a1001e31140098cb30f4633bc00a94f918be206c0088c772192029468c85f904b900461e48010802b00dc0018021000e330c000894d19a2252467e800b002632cc3d18cef001e311400288a1129e239c00a82e72b21005667e8cd119862ee433680df2755004e01b8003001e311400486f9000225244a7894d0016001c00288e712361ac470086510ca653e42988539011202dc8c5808b0452547cac88bb8801f001400180370002252467e88a1000e330c4a68cd10e32253c64680090df230a4005891b250231dc0078cb30d623804328865319ce53e42988539011221ac76194571941003e13b8005000600dc000894919fa22840038cc3129a334438c85a90b5a253c64680090df2002c4738b7f001e53e40099591002a4f2c70d8173002e1384555861515d22cbc8de830b12f5005e01b8003001e53e400486f9000a239c00089490026564413b80152796386c0b988691852317c1ef804319fa22840038cc3129a334438c85a90b5e16b44a78c8d16fe0084072860910a62bac57684711b2a2cc4146897b06620c2a00ac91b123201bc29f80691f2e195a009c037000630a40078c5f07be010c0028001129233f445080071986253466887190b5216bc2d6894f191a002c5bf8021118619b45978b2d01d227c46ca8a3d147e2ba48de80130d9e03b40bf817a802716a42d7815107223ff4262400f806e000c000894919fa30a400580071986253c646894d19a21c649408c7704ee001445085a90b5e16b45bf8369001e230c3368b2d01ca28f457491bd002624b450682a7045a0cec15a81510861004e0028037000600044a68cd1129233f40038cc311862cb4574800b114219b42d785ad129e32346148b7f004221ac6bd90590c09003e01b80030042001c6618001129a33444a48cfd00161e8c677857500121be400288e72b2222cc08081b7108e0bdcae982388017000c01b800127de00dc001800b19de1a1c00480071986001447380011236003c4a486f90e2e2c4467e865101ae53e429e853f1c3632cc9e5854d194256442448daa801f00dc0018001004633444a48003006e33f40038b75185200140058cef113e1a1c0048cc30002247448d87190df21c5c700865119ce53e4298853910d602dc044918b0025002e3438009000600dc0038cc3000a000448e891b001625344a789490df21c5c6688c8d19fa194438c800f19ce53e44358b1118522dd405b853108f60224009c229070e0f0c0088c772c8606dc6228ec31941004624c948b0ed9003e01b80030002253466885a90b5e1a1c48d80090df219444a78c8d0e2e) (q (ReplayFast.packedGroup 1 0x448d803729f2317c4a6894f12921be4582830d0c6233446468651019a1ebc2d785a90a7e0032003c00b000600dc0038cc3000a239c4248001123a) (ReplayFast.packedGroup 0 0xdc00080032806000448d8009000e2c4400480070d6a001447388490006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1544199 : (runProg 6 (evenMask 217) (s1544199,get4 s1544199 0) p1544199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h37 h58 h106 h123 h126 h128
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1544199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2658,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3452,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1412,Z4006,Z1412,Z1412⟩,Z2016⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2783,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z970,Z3635,Z970,Z970⟩,⟨Z1534,Z4081,Z1534,Z1534⟩,(R Z2220 u123 123)⟩,⟨⟨Z513,Z2884,Z513,Z513⟩,⟨(R u7 Z1116 7),Z3828,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1624,(R u126 (R u106 Z2372 106) 126)⟩,⟨⟨(R u6 Z653 6),(R (R Z3258 u123 123) u128 128),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1307,Z3934,Z1307,Z1307⟩,Z1822,(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2680,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3498,Z870,Z870⟩,⟨Z1428,Z4025,Z1428,Z1428⟩,Z2054⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2808,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3670,Z999,Z999⟩,⟨Z1553,Z4099,Z1553,Z1553⟩,(R u106 Z2252 106)⟩,⟨⟨Z545,(R u121 Z2943 121),Z545,Z545⟩,⟨(R u71 Z1153 71),Z3864,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1681 65),Z2399⟩,⟨⟨(R u7 Z694 7),Z3318,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z3952,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1848,(R Z2564 u49 49)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z3545,Z899,Z899⟩,⟨Z1477,Z4043,Z1477,Z1477⟩,(R u106 Z2147 106)⟩,⟨⟨Z417,Z2833,Z417,Z417⟩,⟨Z1035,Z3756,Z1035,Z1035⟩,⟨Z1576,Z4128,Z1576,Z1576⟩,Z2268⟩,⟨⟨Z569,(R (R (R Z3101 u122 122) u123 123) u128 128),Z569,Z569⟩,⟨Z1194,Z3900,Z1194,Z1194⟩,Z1742,Z2430⟩,⟨⟨(R u71 Z730 71),Z3353,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1374 u123 123),Z3970,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1918 6),Z2594⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2749 u101 101),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3595,Z928,Z928⟩,⟨Z1509,Z4062,Z1509,Z1509⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨Z475,Z2856,Z475,Z475⟩,⟨(R u6 Z1074 6),Z3789,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1600,Z4147,Z1600,Z1600⟩,Z2329⟩,⟨⟨Z616,(R u126 Z3194 126),Z616,Z616⟩,⟨(R u121 Z1258 121),Z3916,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1778,Z2458⟩,⟨⟨Z775,Z3415,Z775,Z775⟩,⟨Z1390,Z3988,Z1390,Z1390⟩,(R u7 Z1967 7),(R Z2641 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2662,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3462,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1416,Z4010,Z1416,Z1416⟩,Z2025⟩,⟨⟨(R u71 Z308 71),(R u126 Z2787 126),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z975,Z3645,Z975,Z975⟩,⟨Z1538,Z4085,Z1538,Z1538⟩,Z2228⟩,⟨⟨Z522,Z2891,Z522,Z522⟩,⟨(R u7 Z1124 7),Z3832,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1635 u128 128),Z2384⟩,⟨⟨(R u70 Z667 70),(R Z3263 u123 123),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z3940,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1826,(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2684,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3505,Z876,Z876⟩,⟨Z1442,Z4029,Z1442,Z1442⟩,Z2062⟩,⟨⟨Z368,Z2812,Z368,Z368⟩,⟨Z1003,Z3716,Z1003,Z1003⟩,⟨Z1562,Z4105,Z1562,Z1562⟩,Z2256⟩,⟨⟨Z551,(R u58 (R u57 Z2950 57) 58),Z551,Z551⟩,⟨Z1168,Z3880,Z1168,Z1168⟩,Z1696,Z2411⟩,⟨⟨(R u7 Z703 7),Z3322,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1351,Z3956,Z1351,Z1351⟩,(R u37 Z1860 37),Z2573⟩⟩,⟨⟨⟨Z164,Z2700,Z164,Z164⟩,⟨Z905,Z3566,Z905,Z905⟩,⟨Z1481,Z4048,Z1481,Z1481⟩,(R u106 Z2154 106)⟩,⟨⟨(R Z446 u42 42),Z2838,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1043,Z3760,Z1043,Z1043⟩,⟨Z1582,Z4133,Z1582,Z1582⟩,(R u37 Z2278 37)⟩,⟨⟨Z578,(R u126 (R u121 Z3132 121) 126),Z578,Z578⟩,⟨Z1204,Z3904,Z1204,Z1204⟩,Z1751,Z2434⟩,⟨⟨Z745,Z3376,Z745,Z745⟩,⟨Z1378,Z3974,Z1378,Z1378⟩,(R u6 Z1924 6),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2753,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3603,Z935,Z935⟩,⟨Z1513,Z4067,Z1513,Z1513⟩,(R Z2195 u59 59)⟩,⟨⟨Z481,Z2862,Z481,Z481⟩,⟨(R u70 Z1089 70),Z3803,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1607,Z4152,Z1607,Z1607⟩,(R u106 Z2356 106)⟩,⟨⟨(R Z627 u69 69),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z3922,Z1269,Z1269⟩,Z1786,Z2462⟩,⟨⟨Z784,Z3425,Z784,Z784⟩,⟨Z1394,Z3992,Z1394,Z1394⟩,(R u37 (R u7 Z1974 7) 37),(R Z2646 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3469,Z845,Z845⟩,⟨Z1420,Z4016,Z1420,Z1420⟩,Z2035⟩,⟨⟨(R u71 Z312 71),Z2792,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z979,Z3653,Z979,Z979⟩,⟨Z1543,Z4090,Z1543,Z1543⟩,Z2232⟩,⟨⟨Z529,Z2908,Z529,Z529⟩,⟨Z1132,Z3849,Z1132,Z1132⟩,(R Z1639 u128 128),Z2389⟩,⟨⟨(R u70 Z674 70),Z3272,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,Z3944,Z1322,Z1322⟩,Z1831,(R u121 Z2531 121)⟩⟩,⟨⟨⟨Z88,Z2688,Z88,Z88⟩,⟨Z884,Z3512,Z884,Z884⟩,⟨(R (R Z1454 u25 25) u61 61),Z4034,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u65 Z396 65),Z2817,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,Z3722,Z1013,Z1013⟩,⟨Z1566,Z4109,Z1566,Z1566⟩,(R u106 Z2260 106)⟩,⟨⟨Z555,(R u58 Z3064 58),Z555,Z555⟩,⟨Z1176,Z3884,Z1176,Z1176⟩,(R u106 Z1721 106),Z2416⟩,⟨⟨(R u71 Z714 71),Z3328,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1359,Z3962,Z1359,Z1359⟩,(R u37 (R Z1874 u5 5) 37),Z2580⟩⟩,⟨⟨⟨Z190,(R u37 Z2716 37),Z190,Z190⟩,⟨Z913,Z3575,Z913,Z913⟩,⟨Z1486,Z4053,Z1486,Z1486⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨(R u106 Z454 106),Z2843,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R Z1053 u69 69),Z3764,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1586,Z4137,Z1586,Z1586⟩,Z2305⟩,⟨⟨Z590,(R u121 Z3142 121),Z590,Z590⟩,⟨Z1213,Z3908,Z1213,Z1213⟩,Z1763,Z2445⟩,⟨⟨Z752,Z3384,Z752,Z752⟩,⟨Z1382,Z3980,Z1382,Z1382⟩,(R u70 Z1947 70),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2760,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3614,Z945,Z945⟩,⟨Z1518,Z4071,Z1518,Z1518⟩,Z2200⟩,⟨⟨Z493,Z2868,Z493,Z493⟩,⟨(R u70 Z1097 70),Z3810,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1611,Z4157,Z1611,Z1611⟩,(R u106 Z2362 106)⟩,⟨⟨(R Z632 u69 69),(R (R Z3232 u59 59) u61 61),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1290 u25 25),Z3926,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1797,Z2472⟩,⟨⟨Z790,Z3434,Z790,Z790⟩,⟨Z1404,Z3998,Z1404,Z1404⟩,(R u71 Z1991 71),Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3483,Z856,Z856⟩,⟨Z1424,Z4020,Z1424,Z1424⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u126 Z2797 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z988,Z3660,Z988,Z988⟩,⟨Z1547,Z4095,Z1547,Z1547⟩,Z2242⟩,⟨⟨Z535,(R u121 Z2939 121),Z535,Z535⟩,⟨(R u71 Z1146 71),Z3860,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u37 (R u1 Z1653 1) 37),Z2394⟩,⟨⟨Z682,Z3282,Z682,Z682⟩,⟨Z1339,Z3948,Z1339,Z1339⟩,Z1839,(R u58 Z2552 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2692,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3519,Z894,Z894⟩,⟨Z1460,Z4039,Z1460,Z1460⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z408 65),Z2821,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1027 u5 5),Z3737,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1571,Z4124,Z1571,Z1571⟩,(R u106 Z2264 106)⟩,⟨⟨Z564,(R Z3077 u59 59),Z564,Z564⟩,⟨Z1186,Z3896,Z1186,Z1186⟩,(R u106 Z1730 106),Z2424⟩,⟨⟨(R u71 Z723 71),Z3337,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1370 u123 123),Z3966,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u37 (R u6 Z1909 6) 37),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2730,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z922,Z3589,Z922,Z922⟩,⟨(R Z1505 u62 62),Z4057,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u106 Z463 106),Z2847,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u6 Z1060 6),Z3782,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1595,Z4142,Z1595,Z1595⟩,(R Z2324 u101 101)⟩,⟨⟨(R Z602 u5 5),(R u121 Z3149 121),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z3912,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1773,Z2450⟩,⟨⟨Z761,Z3390,Z761,Z761⟩,⟨Z1386,Z3984,Z1386,Z1386⟩,(R Z1952 u101 101),Z2626⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2779 u62 62),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3618,Z952,Z952⟩,⟨(R u126 Z1523 126),Z4076,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2209⟩,⟨⟨Z504,Z2880,Z504,Z504⟩,⟨(R u70 Z1103 70),Z3823,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1615,Z4162,Z1615,Z1615⟩,(R u126 (R u106 Z2367 106) 126)⟩,⟨⟨(R u6 Z647 6),(R Z3236 u59 59),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1300,Z3930,Z1300,Z1300⟩,Z1805,Z2483⟩,⟨⟨(R u1 Z804 1),Z3441,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1408,Z4002,Z1408,Z1408⟩,(R u71 Z2003 71),Z2654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2659,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3456,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1413,Z4007,Z1413,Z1413⟩,Z2019⟩,⟨⟨(R u71 Z301 71),(R u126 Z2784 126),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z972,Z3641,Z972,Z972⟩,⟨Z1535,Z4082,Z1535,Z1535⟩,(R Z2221 u123 123)⟩,⟨⟨Z516,Z2885,Z516,Z516⟩,⟨(R u7 Z1118 7),Z3829,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1625,(R u126 (R u106 Z2374 106) 126)⟩,⟨⟨Z656,(R (R Z3259 u123 123) u128 128),Z656,Z656⟩,⟨Z1309,Z3937,Z1309,Z1309⟩,Z1823,(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2681,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3500,Z872,Z872⟩,⟨Z1430,Z4026,Z1430,Z1430⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2809,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3689,Z1000,Z1000⟩,⟨Z1555,Z4101,Z1555,Z1555⟩,(R u106 Z2253 106)⟩,⟨⟨Z548,(R u121 Z2944 121),Z548,Z548⟩,⟨(R u71 Z1155 71),Z3866,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1682 65),Z2401⟩,⟨⟨(R u7 Z695 7),Z3319,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3953,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1849,Z2568⟩⟩,⟨⟨⟨Z161,Z2697,Z161,Z161⟩,⟨Z900,Z3546,Z900,Z900⟩,⟨Z1478,Z4044,Z1478,Z1478⟩,(R u106 Z2148 106)⟩,⟨⟨Z421,Z2834,Z421,Z421⟩,⟨Z1037,Z3757,Z1037,Z1037⟩,⟨Z1578,Z4129,Z1578,Z1578⟩,Z2269⟩,⟨⟨Z574,(R (R Z3102 u122 122) u123 123),Z574,Z574⟩,⟨Z1196,Z3901,Z1196,Z1196⟩,Z1746,Z2431⟩,⟨⟨(R u71 Z732 71),Z3372,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1375,Z3971,Z1375,Z1375⟩,(R u6 Z1920 6),Z2600⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2750 u101 101),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3596,Z929,Z929⟩,⟨Z1510,Z4063,Z1510,Z1510⟩,(R Z2192 u41 41)⟩,⟨⟨Z477,Z2857,Z477,Z477⟩,⟨(R u6 Z1077 6),Z3791,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1601,Z4148,Z1601,Z1601⟩,Z2331⟩,⟨⟨Z618,(R u126 Z3204 126),Z618,Z618⟩,⟨(R u121 Z1260 121),Z3919,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1780,Z2459⟩,⟨⟨Z777,Z3417,Z777,Z777⟩,⟨Z1391,Z3989,Z1391,Z1391⟩,(R u7 Z1968 7),(R Z2642 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3463,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1417,Z4013,Z1417,Z1417⟩,Z2028⟩,⟨⟨(R u71 Z309 71),(R u126 Z2788 126),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z976,Z3647,Z976,Z976⟩,⟨Z1539,Z4086,Z1539,Z1539⟩,Z2229⟩,⟨⟨Z525,Z2897,Z525,Z525⟩,⟨(R u7 Z1127 7),Z3843,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1636 u128 128),Z2385⟩,⟨⟨(R u70 Z668 70),Z3269,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z3941,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1827,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2685,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3508,Z878,Z878⟩,⟨(R (R Z1450 u25 25) u61 61),Z4031,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u1 Z370 1),Z2813,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3718,Z1004,Z1004⟩,⟨Z1563,Z4106,Z1563,Z1563⟩,Z2257⟩,⟨⟨Z552,(R u58 (R u57 Z2955 57) 58),Z552,Z552⟩,⟨Z1170,Z3881,Z1170,Z1170⟩,Z1705,Z2413⟩,⟨⟨(R u7 Z704 7),Z3323,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1353,Z3959,Z1353,Z1353⟩,(R u37 Z1863 37),Z2574⟩⟩,⟨⟨⟨Z187,(R u37 Z2703 37),Z187,Z187⟩,⟨Z907,Z3568,Z907,Z907⟩,⟨Z1482,Z4049,Z1482,Z1482⟩,(R u106 Z2156 106)⟩,⟨⟨(R Z447 u42 42),Z2839,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨Z1045,Z3761,Z1045,Z1045⟩,⟨Z1583,Z4134,Z1583,Z1583⟩,(R u37 Z2285 37)⟩,⟨⟨Z579,(R u126 (R u121 Z3136 121) 126),Z579,Z579⟩,⟨Z1207,Z3905,Z1207,Z1207⟩,Z1752,Z2435⟩,⟨⟨Z746,Z3378,Z746,Z746⟩,⟨Z1379,Z3977,Z1379,Z1379⟩,(R u6 Z1925 6),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2754,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3610,Z937,Z937⟩,⟨(R u126 Z1514 126),Z4068,(R u126 Z1514 126),(R u126 Z1514 126)⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z484,Z2863,Z484,Z484⟩,⟨(R u70 Z1091 70),Z3805,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1608,Z4153,Z1608,Z1608⟩,(R u126 Z2358 126)⟩,⟨⟨(R Z628 u69 69),(R u126 (R Z3209 u122 122) 126),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z3923,Z1286,Z1286⟩,Z1789,Z2465⟩,⟨⟨Z786,Z3427,Z786,Z786⟩,⟨Z1395,Z3995,Z1395,Z1395⟩,(R u7 Z1976 7),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2667,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z846,Z3470,Z846,Z846⟩,⟨Z1421,Z4017,Z1421,Z1421⟩,Z2038⟩,⟨⟨(R u71 Z313 71),(R u126 Z2793 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3654,Z981,Z981⟩,⟨Z1544,Z4092,Z1544,Z1544⟩,Z2233⟩,⟨⟨Z532,(R Z2909 u128 128),Z532,Z532⟩,⟨(R u71 Z1139 71),Z3854,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1640,Z2390⟩,⟨⟨(R u70 Z676 70),Z3273,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1327,Z3945,Z1327,Z1327⟩,Z1833,(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3514,Z886,Z886⟩,⟨Z1455,Z4035,Z1455,Z1455⟩,(R u121 Z2102 121)⟩,⟨⟨(R u65 Z399 65),Z2818,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3724,Z1019,Z1019⟩,⟨Z1567,Z4110,Z1567,Z1567⟩,(R u106 Z2261 106)⟩,⟨⟨Z556,(R u58 Z3066 58),Z556,Z556⟩,⟨Z1178,Z3885,Z1178,Z1178⟩,(R u106 Z1724 106),Z2418⟩,⟨⟨(R u71 Z717 71),Z3331,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1360,Z3963,Z1360,Z1360⟩,(R u37 (R Z1875 u5 5) 37),Z2583⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z2722 u49 49) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3577,Z916,Z916⟩,⟨Z1487,Z4054,Z1487,Z1487⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u106 Z457 106),Z2844,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R Z1054 u69 69),Z3775,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1587,Z4139,Z1587,Z1587⟩,Z2306⟩,⟨⟨Z596,(R u121 Z3143 121),Z596,Z596⟩,⟨Z1214,Z3909,Z1214,Z1214⟩,Z1768,Z2446⟩,⟨⟨Z755,Z3385,Z755,Z755⟩,⟨Z1383,Z3981,Z1383,Z1383⟩,(R u70 Z1949 70),Z2621⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2765,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3615,Z947,Z947⟩,⟨Z1519,Z4072,Z1519,Z1519⟩,Z2201⟩,⟨⟨Z495,Z2871,Z495,Z495⟩,⟨(R u70 Z1099 70),Z3813,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1612,Z4158,Z1612,Z1612⟩,(R u126 Z2363 126)⟩,⟨⟨Z633,(R (R Z3233 u59 59) u61 61),Z633,Z633⟩,⟨Z1296,Z3927,Z1296,Z1296⟩,Z1798,Z2474⟩,⟨⟨Z791,Z3436,Z791,Z791⟩,⟨Z1405,Z3999,Z1405,Z1405⟩,(R u71 Z1993 71),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3486,Z858,Z858⟩,⟨Z1425,Z4022,Z1425,Z1425⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2802,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3661,Z990,Z990⟩,⟨Z1549,Z4096,Z1549,Z1549⟩,Z2243⟩,⟨⟨Z537,(R u121 Z2940 121),Z537,Z537⟩,⟨(R u71 Z1148 71),Z3861,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z686,Z3283,Z686,Z686⟩,⟨(R (R Z1344 u25 25) u59 59),Z3949,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1842,(R u58 Z2559 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2693,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3522,Z896,Z896⟩,⟨Z1466,Z4040,Z1466,Z1466⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z409 65),Z2823,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1031,Z3739,Z1031,Z1031⟩,⟨Z1572,Z4125,Z1572,Z1572⟩,(R u106 Z2265 106)⟩,⟨⟨Z565,Z3098,Z565,Z565⟩,⟨Z1187,Z3897,Z1187,Z1187⟩,Z1731,Z2425⟩,⟨⟨(R u71 Z726 71),Z3339,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1371 u123 123),Z3967,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u37 (R u6 Z1912 6) 37),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2733,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z924,Z3591,Z924,Z924⟩,⟨(R Z1506 u62 62),Z4058,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2170⟩,⟨⟨(R u106 Z466 106),Z2849,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u6 Z1069 6),Z3784,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1597,Z4143,Z1597,Z1597⟩,Z2325⟩,⟨⟨Z607,(R u121 Z3150 121),Z607,Z607⟩,⟨(R u121 Z1252 121),Z3913,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1774,Z2455⟩,⟨⟨Z763,Z3405,Z763,Z763⟩,⟨Z1387,Z3985,Z1387,Z1387⟩,Z1958,Z2627⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2780,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z957,Z3619,Z957,Z957⟩,⟨(R u126 Z1525 126),Z4077,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2214⟩,⟨⟨Z506,Z2881,Z506,Z506⟩,⟨Z1105,Z3824,Z1105,Z1105⟩,⟨Z1618,Z4164,Z1618,Z1618⟩,(R u106 Z2368 106)⟩,⟨⟨(R u6 Z648 6),(R (R Z3237 u59 59) u61 61),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1301,Z3931,Z1301,Z1301⟩,Z1806,(R Z2484 u128 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3443,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1409,Z4003,Z1409,Z1409⟩,(R u71 Z2004 71),Z2655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2660,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3458,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1414,Z4008,Z1414,Z1414⟩,Z2022⟩,⟨⟨(R u71 Z302 71),Z2785,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z973,Z3642,Z973,Z973⟩,⟨Z1536,Z4083,Z1536,Z1536⟩,(R Z2222 u123 123)⟩,⟨⟨Z519,Z2886,Z519,Z519⟩,⟨(R u7 Z1120 7),Z3830,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1630,Z2382⟩,⟨⟨(R u70 Z661 70),(R (R Z3260 u123 123) u128 128),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z3938,Z1312,Z1312⟩,Z1824,(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2682,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3501,Z873,Z873⟩,⟨Z1431,Z4027,Z1431,Z1431⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2810,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3690,Z1001,Z1001⟩,⟨Z1559,Z4103,Z1559,Z1559⟩,Z2254⟩,⟨⟨Z549,(R (R (R u121 Z2945 121) u122 122) u123 123),Z549,Z549⟩,⟨(R u71 Z1156 71),Z3868,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1687 u101 101),Z2404⟩,⟨⟨(R u7 Z697 7),Z3320,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1349,Z3954,Z1349,Z1349⟩,Z1850,Z2570⟩⟩,⟨⟨⟨Z162,Z2698,Z162,Z162⟩,⟨Z902,Z3563,Z902,Z902⟩,⟨Z1479,Z4045,Z1479,Z1479⟩,(R u106 Z2150 106)⟩,⟨⟨Z427,Z2836,Z427,Z427⟩,⟨Z1039,Z3758,Z1039,Z1039⟩,⟨Z1579,Z4131,Z1579,Z1579⟩,Z2274⟩,⟨⟨Z575,(R (R Z3103 u123 123) u128 128),Z575,Z575⟩,⟨Z1200,Z3902,Z1200,Z1200⟩,Z1748,Z2432⟩,⟨⟨Z735,Z3373,Z735,Z735⟩,⟨Z1376,Z3972,Z1376,Z1376⟩,(R u6 Z1921 6),Z2601⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2751 u101 101),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3598,Z931,Z931⟩,⟨(R u126 Z1511 126),Z4064,(R u126 Z1511 126),(R u126 Z1511 126)⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨Z478,Z2858,Z478,Z478⟩,⟨Z1079,Z3792,Z1079,Z1079⟩,⟨Z1603,Z4149,Z1603,Z1603⟩,Z2333⟩,⟨⟨Z622,(R (R u126 (R Z3205 u122 122) 126) u128 128),Z622,Z622⟩,⟨(R u121 Z1261 121),Z3920,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1783,Z2460⟩,⟨⟨Z778,Z3422,Z778,Z778⟩,⟨Z1392,Z3990,Z1392,Z1392⟩,(R u37 (R u7 Z1971 7) 37),(R Z2644 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2664,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3465,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1418,Z4014,Z1418,Z1418⟩,Z2033⟩,⟨⟨(R u71 Z310 71),(R u126 Z2790 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z977,Z3651,Z977,Z977⟩,⟨Z1540,Z4087,Z1540,Z1540⟩,Z2230⟩,⟨⟨Z526,(R Z2906 u128 128),Z526,Z526⟩,⟨(R u7 Z1129 7),Z3847,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1637 u128 128),Z2386⟩,⟨⟨(R u70 Z670 70),Z3270,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z3942,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1828,(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2686,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3509,Z880,Z880⟩,⟨(R (R Z1451 u25 25) u61 61),Z4032,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u1 Z379 1),Z2814,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1009,Z3719,Z1009,Z1009⟩,⟨Z1564,Z4107,Z1564,Z1564⟩,Z2258⟩,⟨⟨Z553,(R (R u58 (R Z2972 u42 42) 58) u62 62),Z553,Z553⟩,⟨Z1172,Z3882,Z1172,Z1172⟩,(R Z1715 u42 42),Z2414⟩,⟨⟨(R u7 Z706 7),Z3324,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1354,Z3960,Z1354,Z1354⟩,(R u37 Z1866 37),Z2577⟩⟩,⟨⟨⟨Z188,Z2704,Z188,Z188⟩,⟨Z909,Z3572,Z909,Z909⟩,⟨Z1483,Z4050,Z1483,Z1483⟩,(R u106 Z2158 106)⟩,⟨⟨(R u106 Z451 106),Z2840,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1048,Z3762,Z1048,Z1048⟩,⟨Z1584,Z4135,Z1584,Z1584⟩,(R u37 Z2291 37)⟩,⟨⟨Z580,(R u126 (R u121 Z3137 121) 126),Z580,Z580⟩,⟨Z1210,Z3906,Z1210,Z1210⟩,Z1754,Z2439⟩,⟨⟨Z749,Z3380,Z749,Z749⟩,⟨Z1380,Z3978,Z1380,Z1380⟩,(R u70 Z1944 70),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2756,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3611,Z939,Z939⟩,⟨(R u126 Z1516 126),Z4069,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2197⟩,⟨⟨Z487,Z2865,Z487,Z487⟩,⟨(R u70 Z1093 70),Z3806,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1609,Z4154,Z1609,Z1609⟩,(R u106 Z2360 106)⟩,⟨⟨(R Z630 u69 69),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u58 Z1287 58),Z3924,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1794,Z2466⟩,⟨⟨Z787,Z3432,Z787,Z787⟩,⟨Z1402,Z3996,Z1402,Z1402⟩,(R u7 Z1977 7),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3472,Z847,Z847⟩,⟨Z1422,Z4018,Z1422,Z1422⟩,Z2039⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u126 Z2794 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3656,Z984,Z984⟩,⟨Z1545,Z4093,Z1545,Z1545⟩,Z2240⟩,⟨⟨Z533,(R Z2910 u128 128),Z533,Z533⟩,⟨(R u71 Z1142 71),Z3858,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R u70 Z677 70),Z3274,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1328,Z3946,Z1328,Z1328⟩,Z1836,Z2537⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3515,Z889,Z889⟩,⟨Z1456,Z4036,Z1456,Z1456⟩,(R u121 Z2104 121)⟩,⟨⟨(R u65 Z402 65),Z2819,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1022,Z3733,Z1022,Z1022⟩,⟨Z1569,Z4112,Z1569,Z1569⟩,(R u106 Z2262 106)⟩,⟨⟨Z560,(R u58 Z3067 58),Z560,Z560⟩,⟨Z1181,Z3886,Z1181,Z1181⟩,Z1725,Z2420⟩,⟨⟨(R u71 Z720 71),Z3333,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1365,Z3964,Z1365,Z1365⟩,(R u37 (R Z1877 u5 5) 37),Z2586⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2727,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3578,Z919,Z919⟩,⟨Z1492,Z4055,Z1492,Z1492⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨Z459,Z2845,Z459,Z459⟩,⟨(R Z1056 u69 69),Z3776,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1590,Z4140,Z1590,Z1590⟩,Z2315⟩,⟨⟨Z599,(R u121 Z3144 121),Z599,Z599⟩,⟨(R u121 Z1246 121),Z3910,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1769,Z2448⟩,⟨⟨Z758,Z3386,Z758,Z758⟩,⟨Z1384,Z3982,Z1384,Z1384⟩,(R u70 Z1950 70),Z2623⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2766,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z950,Z3616,Z950,Z950⟩,⟨(R u126 Z1520 126),Z4073,(R u126 Z1520 126),(R u126 Z1520 126)⟩,Z2203⟩,⟨⟨Z500,Z2875,Z500,Z500⟩,⟨(R u70 Z1100 70),Z3816,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1613,Z4159,Z1613,Z1613⟩,(R u126 Z2365 126)⟩,⟨⟨(R u6 Z635 6),(R (R Z3234 u59 59) u61 61),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1297,Z3928,Z1297,Z1297⟩,Z1799,Z2476⟩,⟨⟨Z792,Z3437,Z792,Z792⟩,⟨Z1406,Z4000,Z1406,Z1406⟩,(R u71 Z1994 71),Z2652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2678,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3491,Z860,Z860⟩,⟨Z1426,Z4023,Z1426,Z1426⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2806,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z992,Z3663,Z992,Z992⟩,⟨Z1550,Z4097,Z1550,Z1550⟩,(R u106 Z2250 106)⟩,⟨⟨Z542,(R u121 Z2941 121),Z542,Z542⟩,⟨(R u71 Z1150 71),Z3862,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1675 65),Z2396⟩,⟨⟨(R u7 Z688 7),Z3284,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3950,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1846,Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3531,Z897,Z897⟩,⟨Z1475,Z4041,Z1475,Z1475⟩,(R u106 Z2144 106)⟩,⟨⟨(R u65 Z411 65),Z2824,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1032,Z3741,Z1032,Z1032⟩,⟨Z1573,Z4126,Z1573,Z1573⟩,Z2266⟩,⟨⟨Z567,(R (R (R Z3099 u122 122) u123 123) u128 128),Z567,Z567⟩,⟨Z1191,Z3898,Z1191,Z1191⟩,(R u106 Z1733 106),Z2427⟩,⟨⟨(R u71 Z727 71),Z3341,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1372 u123 123),Z3968,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u37 (R u6 Z1914 6) 37),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2747 u101 101),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z925,Z3593,Z925,Z925⟩,⟨(R Z1507 u62 62),Z4059,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2175⟩,⟨⟨Z468,Z2850,Z468,Z468⟩,⟨(R u6 Z1071 6),Z3786,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1598,Z4144,Z1598,Z1598⟩,(R Z2327 u101 101)⟩,⟨⟨Z612,(R u126 Z3192 126),Z612,Z612⟩,⟨(R u121 Z1255 121),Z3914,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1775,Z2456⟩,⟨⟨Z771,Z3408,Z771,Z771⟩,⟨Z1388,Z3986,Z1388,Z1388⟩,(R u37 (R u7 Z1962 7) 37),Z2630⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u126 Z2781 126),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z958,Z3620,Z958,Z958⟩,⟨(R u126 Z1526 126),Z4078,(R u126 Z1526 126),(R u126 Z1526 126)⟩,(R Z2217 u123 123)⟩,⟨⟨Z507,Z2882,Z507,Z507⟩,⟨Z1110,Z3826,Z1110,Z1110⟩,⟨Z1619,Z4166,Z1619,Z1619⟩,(R u126 Z2369 126)⟩,⟨⟨(R u6 Z650 6),Z3251,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1303,Z3932,Z1303,Z1303⟩,Z1820,(R Z2485 u128 128)⟩,⟨⟨(R u65 Z821 65),Z3445,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1410,Z4004,Z1410,Z1410⟩,(R Z2005 u101 101),Z2656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3460,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1415,Z4009,Z1415,Z1415⟩,Z2023⟩,⟨⟨(R u71 Z303 71),Z2786,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z974,Z3644,Z974,Z974⟩,⟨Z1537,Z4084,Z1537,Z1537⟩,Z2223⟩,⟨⟨Z521,Z2888,Z521,Z521⟩,⟨(R u7 Z1122 7),Z3831,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1634,Z2383⟩,⟨⟨(R u70 Z664 70),(R (R Z3262 u123 123) u128 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),Z3939,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1825,(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2683,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3503,Z875,Z875⟩,⟨Z1436,Z4028,Z1436,Z1436⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2811,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3696,Z1002,Z1002⟩,⟨Z1561,Z4104,Z1561,Z1561⟩,Z2255⟩,⟨⟨Z550,(R u58 (R u57 Z2948 57) 58),Z550,Z550⟩,⟨Z1163,Z3875,Z1163,Z1163⟩,Z1693,Z2409⟩,⟨⟨(R u7 Z700 7),Z3321,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1350,Z3955,Z1350,Z1350⟩,Z1851,Z2571⟩⟩,⟨⟨⟨Z163,Z2699,Z163,Z163⟩,⟨Z903,Z3564,Z903,Z903⟩,⟨Z1480,Z4047,Z1480,Z1480⟩,(R u106 Z2152 106)⟩,⟨⟨Z433,Z2837,Z433,Z433⟩,⟨Z1041,Z3759,Z1041,Z1041⟩,⟨Z1581,Z4132,Z1581,Z1581⟩,Z2276⟩,⟨⟨Z577,(R (R Z3104 u122 122) u128 128),Z577,Z577⟩,⟨Z1202,Z3903,Z1202,Z1202⟩,Z1749,Z2433⟩,⟨⟨Z739,Z3375,Z739,Z739⟩,⟨Z1377,Z3973,Z1377,Z1377⟩,(R u6 Z1923 6),Z2613⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2752 u101 101),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3602,Z933,Z933⟩,⟨Z1512,Z4065,Z1512,Z1512⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨Z480,Z2859,Z480,Z480⟩,⟨Z1084,Z3801,Z1084,Z1084⟩,⟨Z1604,Z4150,Z1604,Z1604⟩,(R (R Z2354 u42 42) u62 62)⟩,⟨⟨Z625,(R (R u126 (R Z3206 u122 122) 126) u128 128),Z625,Z625⟩,⟨Z1263,Z3921,Z1263,Z1263⟩,Z1784,Z2461⟩,⟨⟨Z781,Z3424,Z781,Z781⟩,⟨Z1393,Z3991,Z1393,Z1393⟩,(R u37 (R u7 Z1973 7) 37),(R Z2645 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3467,Z840,Z840⟩,⟨Z1419,Z4015,Z1419,Z1419⟩,Z2034⟩,⟨⟨(R u71 Z311 71),Z2791,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3652,Z978,Z978⟩,⟨Z1541,Z4089,Z1541,Z1541⟩,Z2231⟩,⟨⟨Z527,(R Z2907 u128 128),Z527,Z527⟩,⟨(R u7 Z1130 7),Z3848,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1638 u128 128),Z2388⟩,⟨⟨(R u70 Z673 70),Z3271,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z3943,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1830,(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2687,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3510,Z882,Z882⟩,⟨(R (R Z1453 u25 25) u61 61),Z4033,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 (R u106 Z2098 106) 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2815,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1011,Z3721,Z1011,Z1011⟩,⟨Z1565,Z4108,Z1565,Z1565⟩,Z2259⟩,⟨⟨Z554,Z3052,Z554,Z554⟩,⟨Z1174,Z3883,Z1174,Z1174⟩,(R Z1718 u42 42),Z2415⟩,⟨⟨Z709,Z3327,Z709,Z709⟩,⟨Z1356,Z3961,Z1356,Z1356⟩,(R u37 Z1869 37),Z2579⟩⟩,⟨⟨⟨Z189,(R u37 Z2710 37),Z189,Z189⟩,⟨Z911,Z3574,Z911,Z911⟩,⟨Z1484,Z4051,Z1484,Z1484⟩,(R u106 Z2161 106)⟩,⟨⟨Z453,Z2841,Z453,Z453⟩,⟨(R Z1051 u69 69),Z3763,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1585,Z4136,Z1585,Z1585⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z584,(R u126 (R u121 Z3138 121) 126),Z584,Z584⟩,⟨Z1212,Z3907,Z1212,Z1212⟩,Z1760,Z2444⟩,⟨⟨Z751,Z3382,Z751,Z751⟩,⟨Z1381,Z3979,Z1381,Z1381⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2757,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3613,Z942,Z942⟩,⟨(R u126 Z1517 126),Z4070,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2198⟩,⟨⟨Z490,Z2866,Z490,Z490⟩,⟨(R u70 Z1095 70),Z3809,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1610,Z4155,Z1610,Z1610⟩,(R u126 (R u106 Z2361 106) 126)⟩,⟨⟨(R Z631 u69 69),Z3211,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u58 Z1289 58),Z3925,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1795,Z2468⟩,⟨⟨Z789,Z3433,Z789,Z789⟩,⟨Z1403,Z3997,Z1403,Z1403⟩,(R u7 Z1978 7),Z2649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3479,Z849,Z849⟩,⟨Z1423,Z4019,Z1423,Z1423⟩,Z2042⟩,⟨⟨Z315,(R u126 Z2796 126),Z315,Z315⟩,⟨Z986,Z3658,Z986,Z986⟩,⟨Z1546,Z4094,Z1546,Z1546⟩,Z2241⟩,⟨⟨Z534,(R Z2911 u128 128),Z534,Z534⟩,⟨(R u71 Z1144 71),Z3859,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u37 (R u1 Z1647 1) 37),Z2393⟩,⟨⟨(R u70 Z679 70),Z3281,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1330,Z3947,Z1330,Z1330⟩,Z1837,Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3517,Z892,Z892⟩,⟨Z1459,Z4038,Z1459,Z1459⟩,(R u121 Z2106 121)⟩,⟨⟨(R u65 Z405 65),Z2820,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3735,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1570,Z4123,Z1570,Z1570⟩,(R u106 Z2263 106)⟩,⟨⟨Z563,(R u58 Z3068 58),Z563,Z563⟩,⟨Z1184,Z3895,Z1184,Z1184⟩,(R u106 Z1727 106),Z2422⟩,⟨⟨(R u71 Z721 71),Z3335,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1369,Z3965,Z1369,Z1369⟩,Z1905,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2728,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3579,Z921,Z921⟩,⟨Z1493,Z4056,Z1493,Z1493⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u106 Z460 106),Z2846,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1057,Z3778,Z1057,Z1057⟩,⟨Z1593,Z4141,Z1593,Z1593⟩,(R Z2323 u101 101)⟩,⟨⟨(R Z601 u5 5),(R u121 Z3148 121),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z3911,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1772,Z2449⟩,⟨⟨Z760,Z3388,Z760,Z760⟩,⟨Z1385,Z3983,Z1385,Z1385⟩,(R u70 Z1951 70),Z2624⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2778 u62 62),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3617,Z951,Z951⟩,⟨(R u126 Z1522 126),Z4074,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2207⟩,⟨⟨Z503,Z2878,Z503,Z503⟩,⟨(R u70 Z1102 70),Z3817,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1614,Z4161,Z1614,Z1614⟩,(R u106 Z2366 106)⟩,⟨⟨(R u6 Z642 6),(R Z3235 u61 61),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1298,Z3929,Z1298,Z1298⟩,Z1800,(R Z2482 u128 128)⟩,⟨⟨(R u1 Z795 1),Z3439,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1407,Z4001,Z1407,Z1407⟩,(R u71 Z2002 71),Z2653⟩⟩⟩,⟨⟨⟨⟨Z35,Z2679,Z35,Z35⟩,⟨Z866,Z3495,Z866,Z866⟩,⟨Z1427,Z4024,Z1427,Z1427⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2807,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3666,Z998,Z998⟩,⟨Z1552,Z4098,Z1552,Z1552⟩,(R u106 Z2251 106)⟩,⟨⟨Z544,(R u121 Z2942 121),Z544,Z544⟩,⟨(R u71 Z1152 71),Z3863,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1676 65),Z2398⟩,⟨⟨(R u7 Z691 7),Z3317,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3951,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1847,(R u58 Z2561 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2695,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3543,Z898,Z898⟩,⟨Z1476,Z4042,Z1476,Z1476⟩,(R u106 Z2145 106)⟩,⟨⟨(R u65 Z412 65),Z2829,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1034,Z3742,Z1034,Z1034⟩,⟨Z1575,Z4127,Z1575,Z1575⟩,Z2267⟩,⟨⟨Z568,(R (R (R Z3100 u122 122) u123 123) u128 128),Z568,Z568⟩,⟨Z1193,Z3899,Z1193,Z1193⟩,(R u106 Z1736 106),Z2429⟩,⟨⟨(R u71 Z729 71),Z3351,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1373 u123 123),Z3969,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u37 (R u6 Z1915 6) 37),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2748,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3594,Z926,Z926⟩,⟨Z1508,Z4060,Z1508,Z1508⟩,Z2188⟩,⟨⟨Z474,Z2855,Z474,Z474⟩,⟨(R u6 Z1073 6),Z3787,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1599,Z4146,Z1599,Z1599⟩,(R Z2328 u101 101)⟩,⟨⟨Z613,(R u126 Z3193 126),Z613,Z613⟩,⟨(R u121 Z1257 121),Z3915,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1777,Z2457⟩,⟨⟨Z772,Z3412,Z772,Z772⟩,⟨Z1389,Z3987,Z1389,Z1389⟩,(R u7 Z1965 7),Z2639⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2782,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z961,Z3632,Z961,Z961⟩,⟨Z1528,Z4080,Z1528,Z1528⟩,(R Z2219 u123 123)⟩,⟨⟨Z510,Z2883,Z510,Z510⟩,⟨(R u7 Z1113 7),Z3827,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1621,(R u126 Z2371 126)⟩,⟨⟨(R u6 Z651 6),Z3257,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1306,Z3933,Z1306,Z1306⟩,Z1821,(R Z2486 u128 128)⟩,⟨⟨(R u65 Z824 65),Z3446,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1411,Z4005,Z1411,Z1411⟩,Z2011,Z2657⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1544199 ok1544199)
