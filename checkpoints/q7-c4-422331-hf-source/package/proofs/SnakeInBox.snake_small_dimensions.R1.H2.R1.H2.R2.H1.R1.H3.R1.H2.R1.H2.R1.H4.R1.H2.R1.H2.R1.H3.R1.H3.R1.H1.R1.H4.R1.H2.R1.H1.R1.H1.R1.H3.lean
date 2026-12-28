import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 16913399920) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 66527500755045)) (node (node (lf 1695889) (lf 12214255621) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 128106595147973) (lf 130307900350637)) (node (node (lf 100615985488019) (lf 12080021521) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136297) (lf 186922882998292) (lf 15168323762)) (node (node (lf 35736342749209) (lf 17047126068) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 1135028616360984732) (lf 3211529))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 46734412161093) (lf 66528037642281)) (node (node (lf 1712273) (lf 1916933) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 5436448837) (lf 1957999)) (node (node (lf 84628054252200188107210772) (lf 15435874321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719529) (lf 1761367) (lf 141304224653533)) (node (node (lf 12013887651) (lf 16107651184) (lf 12013887651) (lf 12013887651)) (lf 106115691405495) (lf 15772459235) (lf 3375385))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 8412670172895966150788) (lf 136904835899561)) (node (node (lf 46731190509587) (lf 11275395112) (lf 46731190509587) (lf 46731190509587)) (lf 103915996995733) (lf 663631) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 105563317338136) (lf 102814874558611) (lf 102814874558611)) (lf 7084382990303170461848) (lf 66526426882073) (lf 141304359002361)) (node (node (lf 125906229436579) (lf 131954818023496) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548590) (lf 128108474425509) (lf 3457321))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 127008023044291) (lf 129207851638955)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091735) (lf 14027448521) (lf 132507192107217)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 16711885013) (lf 17249018097)) (node (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691323553) (lf 1612345848116068390) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 2081020) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 62129454243913)) (node (node (lf 1433759) (lf 12885426181) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 8560262142083443769540) (lf 132507057823949)) (node (node (lf 6715326495144419672198) (lf 1523729) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023605) (lf 119311307530389) (lf 1693423836756377656)) (node (node (lf 106113677910169) (lf 15704965174) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 14832836817) (lf 3244301))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 112713432342723) (lf 136904835916005)) (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 13758980293) (lf 132507192090855)) (node (node (lf 88520954929301) (lf 16107044881) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297257) (lf 118211661586583) (lf 140754468831420)) (node (node (lf 55528088969251) (lf 109964048269376) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372703) (lf 15504007363) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 47834058006599) (lf 132506789159081)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 14027448523) (lf 70926084202605)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 9150449853405299277976) (lf 66526426767385) (lf 141304358969585)) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 1417349) (lf 1089543) (lf 1417349) (lf 1417349)) (lf 7449468967) (lf 8486466157489704943750) (lf 1062978719843958954)) (node (node (lf 30238650343447) (lf 1917063) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 16174948553) (lf 141303419347177)) (node (node (lf 270367) (lf 131952670539816) (lf 270367) (lf 270367)) (lf 35738221977629) (lf 136903762026649) (lf 3162371)) (node (node (lf 127004935774371) (lf 16913301604) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 131407277777095) (lf 3326271)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 15235375299) (lf 57731273269289)) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 1253401) (lf 13422362641) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 121510599237781) (lf 141303956185273)) (node (node (lf 10805813401) (lf 17047142454) (lf 10805813401) (lf 10805813401)) (lf 9298023808194401632412) (lf 17248755873) (lf 3162383))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 125907840311491) (lf 132506789404873)) (node (node (lf 12013723795) (lf 2080773) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 14832771277) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 2064401) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184565) (lf 118761685827734) (lf 141304358887615)) (node (node (lf 55528357437477) (lf 15705047104) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 1876069) (lf 3277089))) (node (node (node (lf 7379454313395251101828) (lf 3408249) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218155) (lf 56630687948871) (lf 8855486620552901755048)) (node (node (lf 117108257235091) (lf 12886007872) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 16040714443) (lf 62129856716849)) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 119311441764505) (lf 141304358904001)) (node (node (lf 1368103) (lf 17047388244) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 1044961022799544484) (lf 3359031))) (node (node (node (lf 1679533) (lf 1089553) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 44535120437257) (lf 62129722662957)) (node (node (lf 47832446984211) (lf 16644104312) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 14295916691) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 136903761928345) (lf 3227907)) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 1071984270166999238) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (lf 101716705222821) (lf 55530236715075) (lf 66527500738633)) (node (node (lf 663569) (lf 15301640197) (lf 663569) (lf 663569)) (lf 7084346957107568115856) (lf 129206509461699) (lf 8855504637150434525356)) (node (node (lf 48932092846103) (lf 14362001425) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719541) (lf 990910679573217428) (lf 140754200232120)) (node (node (lf 2617548835) (lf 14362820694) (lf 2617548835) (lf 2617548835)) (lf 35738356211759) (lf 140752254009504) (lf 3293455))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 125908377215173) (lf 128108608430249)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 1387141674337476644) (lf 15906611405) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 66526426882133) (lf 140754603065534)) (node (node (lf 99517145063587) (lf 116561655005256) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 13134568226422339960868) (lf 3309863))) (node (node (node (lf 368645) (lf 3506553) (lf 368645) (lf 368645)) (lf 12684992677) (lf 118211393167559) (lf 131407546245291)) (node (node (lf 117108525703317) (lf 14228185172) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103861798) (lf 62127843434569) (lf 111225898279995991730552880)) (node (node (lf 14832378013) (lf 100066832859176) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 136903762043081) (lf 141304224751809)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268019740704) (lf 57731273252903) (lf 3506487))) (node (node (node (lf 647185) (lf 11274616837) (lf 647185) (lf 647185)) (lf 16040452267) (lf 99135754527523827993837576) (lf 132507057873101)) (node (node (lf 118207768879251) (lf 2080903) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 16980353229) (lf 3514795)) (node (node (lf 8486322024707362447494) (lf 16644915320) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 3391811))))) (node (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 17047617648) (lf 57727112241189) (lf 57727112241189)) (lf 13624713411) (lf 57731273498697)) (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 128107132035271) (lf 139104127639757)) (node (node (lf 118208171532435) (lf 12080783412) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136281) (lf 1531272257522401300) (lf 2039929)) (node (node (lf 35736342732825) (lf 12483739702) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 712783) (lf 3227913))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 55531042054213) (lf 62129453998121)) (node (node (lf 1204243) (lf 1917061) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 7315529805) (lf 62129856897103)) (node (node (lf 84628054252196339615170568) (lf 15436226662) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719513) (lf 5839052823) (lf 141304224653501)) (node (node (lf 8338730055520019054755) (lf 16644522104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 15369789635) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 1630279) (lf 128108474212521)) (node (node (lf 46732801122323) (lf 12080021511) (lf 46732801122323) (lf 46732801122323)) (lf 99517816152213) (lf 647239) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405433594024) (lf 66526426865737) (lf 141304359002353)) (node (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548574) (lf 130307497681093) (lf 3506473))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 127008023109831) (lf 1071986469458690250)) (node (node (lf 7822230220957683957892) (lf 15435874311) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 16174948559) (lf 141303419363561)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 14564368537) (lf 141303956250817)) (node (node (lf 88859811120685952352403462) (lf 15705342052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744801) (lf 13208364209916567142438) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582280) (lf 14161600707) (lf 62129454243881)) (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 7969930299079227113608) (lf 132507057823917)) (node (node (lf 7895918115861830975622) (lf 1523857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638497305) (lf 121510330785989) (lf 1693419987324829752)) (node (node (lf 10805829785) (lf 131953610063926) (lf 10805829785) (lf 10805829785)) (lf 139100905971885) (lf 17248788697) (lf 3260685))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 117111478853827) (lf 128108608659657)) (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 14832738507) (lf 140203907735787)) (node (node (lf 101715094462613) (lf 16107315312) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 118761685926086) (lf 140754468700348)) (node (node (lf 29140078338083) (lf 117660629778496) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117047) (lf 15504007331) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 56630687899719) (lf 136904835670185)) (node (node (lf 46732801187861) (lf 1523719) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 14027448519) (lf 62129856946257)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 105016045559987) (lf 14564384981) (lf 17249067257)) (node (node (lf 6641602578041397330052) (lf 15705210964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260913) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 1679493) (lf 1106053) (lf 1679493) (lf 1679493)) (lf 7449600047) (lf 1646665) (lf 1071985919098699946)) (node (node (lf 47830836387863) (lf 16107044871) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 8855378520966094717072) (lf 141303419347153)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 1423172670715166748) (lf 16711885001) (lf 3187075)) (node (node (lf 100617059377319) (lf 17047519332) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 131407277777063) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 8338874188302428700867) (lf 66528037642341)) (node (node (lf 139273) (lf 14228168788) (lf 139273) (lf 139273)) (lf 106114751766697) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 13422960712) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023593) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 12953329821) (lf 12886425664) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 140752254075088) (lf 3211535))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 125908377182403) (lf 132506789404841)) (node (node (lf 14161207443) (lf 2080901) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 15906513101) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 2064529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 118211594469526) (lf 17181958382)) (node (node (lf 55528894308389) (lf 136352327729216) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 59930162274341) (lf 3178789))) (node (node (node (lf 237585) (lf 3424633) (lf 237585) (lf 237585)) (lf 11879686309) (lf 113812943986883) (lf 9150666052579047833768)) (node (node (lf 117108525670547) (lf 13422362631) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 16040714439) (lf 111225898279995991999184976)) (node (node (lf 14832345243) (lf 16912678936) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 14564384969) (lf 17249067201)) (node (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228421268288241712) (lf 1062975421309026468) (lf 3408183))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 99135754527527676485877828) (lf 1639370194458083372)) (node (node (lf 47832447049751) (lf 2064391) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813353) (lf 14430134467) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 12483723316) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 14832804045) (lf 3350935)) (node (node (lf 127005875364007) (lf 16913317990) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 1071984270166999206) (lf 3473729)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 46734412128323) (lf 66527500738601)) (node (node (lf 1187977) (lf 15301910628) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 113263389532354) (lf 9298240007368015970476)) (node (node (lf 18143619751945) (lf 14362484822) (lf 18143619751945) (lf 18143619751945)) (lf 101717107974313) (lf 972894631594852500) (lf 136904768684216)) (node (node (lf 11208532131) (lf 15302344804) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 140751985574048) (lf 3326223))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 125908377247941) (lf 136905372803301)) (node (node (lf 29138736029715) (lf 10200743943) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476628) (lf 8707854109071898132676) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 48934106603545) (lf 17114710206)) (node (node (lf 125905424130211) (lf 117661166649416) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 1603338648727093284) (lf 3375401))) (node (node (node (lf 368669) (lf 3539321) (lf 368669) (lf 368669)) (lf 15906218149) (lf 127007486189767) (lf 130307900334251)) (node (node (lf 117110136316053) (lf 14362001415) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103861782) (lf 62127843418185) (lf 111225898279994892218925104)) (node (node (lf 12684861589) (lf 12483625000) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 119311441666201) (lf 17249050865)) (node (node (lf 56628540137507) (lf 136353804124246) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228420168508112928) (lf 61029808136231) (lf 3522871))) (node (node (node (lf 9961593105864873607174) (lf 11275378728) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 99135754527527676485877768) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 10200743953) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 48933972254741) (lf 1859795)) (node (node (lf 12819095703) (lf 15704948788) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 16980353181) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 2064618) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 1071983720075411622) (lf 3342661))))) (node (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 16913465464) (lf 26940786663433) (lf 26940786663433)) (lf 14161584323) (lf 57731273498665)) (node (node (lf 1433735) (lf 1523717) (lf 1433735) (lf 1433735)) (lf 62126769446959) (lf 128107132035269) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 12214255633) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542185) (lf 186922681532436) (lf 1693423836756508760)) (node (node (lf 10625473221738958618640) (lf 105565330604086) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472885) (lf 712735) (lf 3178765))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 55531042086981) (lf 66527500509225)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 7315497029) (lf 62129856897071)) (node (node (lf 84628054252200188107210760) (lf 1916945) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184567) (lf 1540279456911376406) (lf 139104127525053)) (node (node (lf 1351717) (lf 2064570) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 15369789603) (lf 3473689))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 47833655337027) (lf 136905372803273)) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447589) (lf 7449731143) (lf 9372026984762097385646)) (node (node (lf 86871888846994) (lf 116558433779736) (lf 86871888846994) (lf 86871888846994)) (lf 9150449853405433594008) (lf 48933972287513) (lf 17249067261)) (node (node (lf 125905692598437) (lf 16913072200) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588483047582) (lf 130307766132933) (lf 3522857))) (node (node (node (lf 1679505) (lf 57349) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 7896134315035445444742) (lf 1071986469458690218)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 14027432137) (lf 132507192074449)) (node (node (lf 2214846487) (lf 126455112319016) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 136903762026697) (lf 17249018049)) (node (node (lf 96218610196643) (lf 131956697071716) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171377) (lf 1612349146650951718) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 89464347826477860678565896) (lf 15235342531) (lf 66527500755017)) (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 91880723694654925561987088) (lf 8560226109437932765320) (lf 139104396091597)) (node (node (lf 7896026202252887867526) (lf 12885426193) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279119913) (lf 121510330785941) (lf 13872528070709319761976)) (node (node (lf 12953329823) (lf 136351656640566) (lf 12953329823) (lf 12953329823)) (lf 139100905971869) (lf 17248788641) (lf 3293453))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 125907571876035) (lf 128108608659625)) (node (node (lf 14161191059) (lf 2064389) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 15906480331) (lf 140203907735783)) (node (node (lf 101715631349911) (lf 16643981329) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 118761685926038) (lf 1153060608667254972)) (node (node (lf 55528894275619) (lf 125357211287616) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 15772442819) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 56630151012419) (lf 9150666052579048063176)) (node (node (lf 86321931657363) (lf 1523847) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 16040730831) (lf 62129856946225)) (node (node (lf 10805813403) (lf 15704719384) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 119311441764553) (lf 141304358969537)) (node (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260897) (lf 1062977070778040516) (lf 3506485))) (node (node (node (lf 1417373) (lf 139269) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 44535120453701) (lf 1941613)) (node (node (lf 47832447000599) (lf 16107233392) (lf 47832447000599) (lf 47832447000599)) (lf 855784546461073558) (lf 14430150867) (lf 141303419347121)) (node (node (lf 253975) (lf 16912810024) (lf 253975) (lf 253975)) (lf 1423171020843745308) (lf 14564270233) (lf 3195139)) (node (node (lf 127005338443943) (lf 15705358438) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 128108608413863) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 1613893) (lf 62129454227529)) (node (node (lf 270353) (lf 14362001413) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 129206509478091) (lf 9298240007368016167116)) (node (node (lf 18143619768329) (lf 14227767313) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023577) (lf 121510330671253) (lf 140754200363224)) (node (node (lf 12953329817) (lf 13423296584) (lf 12953329817) (lf 12953329817)) (lf 9298023808193998979228) (lf 120960776274080) (lf 3244303))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 117111747322053) (lf 136904835915977)) (node (node (lf 14161240211) (lf 1187847) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 14832738501) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 2080785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 1777753) (lf 140754603065534)) (node (node (lf 55528894341157) (lf 16913006656) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 1603340847951945796) (lf 3227941))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 12685025453) (lf 118210990497987) (lf 9150666052578913616040)) (node (node (lf 117110136283283) (lf 13422878792) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 1071971074416656582) (lf 111225898279995991999184944)) (node (node (lf 10805813397) (lf 17046896664) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 16711885015) (lf 141304224751857)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 96718788228421268288241696) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 253969) (lf 10200743941) (lf 253969) (lf 253969)) (lf 11745452199) (lf 99135164195684672269221896) (lf 132507057873125)) (node (node (lf 87421443301523) (lf 2064519) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 14430134419) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 16980353237) (lf 3416479)) (node (node (lf 6715398561535624495238) (lf 17047535718) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545760) (lf 8781695141208057757862) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 55530505150531) (lf 57731139051561)) (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 128656686547147) (lf 9298226494919463764140)) (node (node (lf 48930482233365) (lf 15301640209) (lf 48930482233365) (lf 48930482233365)) (lf 101717107974297) (lf 990909030104334484) (lf 1153058409375531192)) (node (node (lf 11476967587) (lf 15436562534) (lf 11476967587) (lf 11476967587)) (lf 1432179870104141854) (lf 1153042465383121056) (lf 3391763))) (node (node (node (lf 1368199) (lf 3195245) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 7822338331541218279556) (lf 132506789388489)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 1387139475112755220) (lf 1695823) (lf 140203773452495)) (node (node (lf 7969822190145161560200) (lf 100065759117336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 66526426882121) (lf 2105473)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 130307766132963) (lf 3408169))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (lf 15906349229) (lf 127008023060679) (lf 131407411962027)) (node (node (lf 117110136348821) (lf 14362402902) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501730326) (lf 12396576851988690042896) (lf 132507192107241)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 136903762043033) (lf 141304224686273)) (node (node (lf 56628540203047) (lf 16913186902) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421873) (lf 1612349146718330950) (lf 3178813))) (node (node (node (lf 1302673) (lf 12080021509) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 99135754527527676485861384) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 10201735192) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023607) (lf 186922882998340) (lf 1859763)) (node (node (lf 855771900802187414) (lf 136351522422836) (lf 855771900802187414) (lf 855771900802187414)) (lf 139100906021037) (lf 139103053717709) (lf 3383707)) (node (node (lf 1384489) (lf 2081002) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 1908841) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 17047683192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 66528037642343)) (node (node (lf 1695879) (lf 1523845) (lf 1695879) (lf 1695879)) (lf 35737416605737) (lf 128107668906181) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 12215001142) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 119311307530437) (lf 1693423836756508728)) (node (node (lf 106113677910173) (lf 117659958689846) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 192420306862110) (lf 3195149))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 97926090784102505085681668) (lf 132506789404901)) (node (node (lf 150634569564179) (lf 16107217008) (lf 150634569564179) (lf 150634569564179)) (lf 12550856883) (lf 14027432139) (lf 1648378493358686254)) (node (node (lf 84628054252200188107194376) (lf 1917073) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107875993) (lf 119311441748119) (lf 140754468831452)) (node (node (lf 29139809902627) (lf 2080954) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 15772475619) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 46731190542357) (lf 12214255623) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 909391) (lf 1974385)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 66526426865689) (lf 141304359002305)) (node (node (lf 125906229469349) (lf 17047289928) (lf 125906229469349) (lf 125906229469349)) (lf 9371806279240076607646) (lf 130307766132901) (lf 3211569))) (node (node (node (lf 1286277) (lf 1105925) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 8486430125394151096454) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 1916935) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552530070) (lf 16174948557) (lf 132507191877809)) (node (node (lf 4228128799) (lf 15704850472) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 119311307448473) (lf 17248952513)) (node (node (lf 100616656707747) (lf 136354743648356) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728441) (lf 128108608643271) (lf 3309887)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 14161633475) (lf 66527500754985)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 8560262138234951729288) (lf 139104396091565)) (node (node (lf 7896026205551422750854) (lf 12886089792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119897) (lf 117112149942421) (lf 141303956185305)) (node (node (lf 106113677893785) (lf 16912924726) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 17248755921) (lf 3326221))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 117111747289283) (lf 136905372803303)) (node (node (lf 10403111059) (lf 2064517) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 14027432133) (lf 140203907735759)) (node (node (lf 101715094462601) (lf 16644186232) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 15772442787) (lf 3244321))) (node (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 56630687883331) (lf 9150666052579048063144)) (node (node (lf 99516071190675) (lf 12885426183) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 13893198023) (lf 70926084202577)) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 136903762043093) (lf 17249067249)) (node (node (lf 8412526040113556504708) (lf 16913170516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 70922862583869) (lf 1062977070778040484) (lf 3522869))) (node (node (node (lf 1679517) (lf 1187845) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 44535120453641) (lf 62129722662989)) (node (node (lf 30238650327059) (lf 16643981319) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 14295916739) (lf 9445818464107210014928)) (node (node (lf 516127) (lf 17047027752) (lf 516127) (lf 516127)) (lf 106115557187765) (lf 16711884953) (lf 3219847)) (node (node (lf 127005875314855) (lf 131956831289446) (lf 127005875314855) (lf 127005875314855)) (lf 141300197630113) (lf 131407143297191) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 46734143692867) (lf 62129454227497)) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (lf 132504104607913) (lf 129206375243971) (lf 9298240007368016167084)) (node (node (lf 48930482233367) (lf 14228267092) (lf 48930482233367) (lf 48930482233367)) (lf 66524279021593) (lf 990910679573217476) (lf 140754200363192)) (node (node (lf 7084274890716363292816) (lf 14228602964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 140752254075040) (lf 3260687))) (node (node (node (lf 581639) (lf 3506535) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 125907840344261) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 1105937) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464596172608667668) (lf 15906480325) (lf 131407411994799)) (node (node (lf 7969822190145161576596) (lf 2080913) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 48934106603593) (lf 17181958334)) (node (node (lf 88253503491431971867082756) (lf 17047224384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 1603340847951945764) (lf 3227943))) (node (node (node (lf 630801) (lf 3473785) (lf 630801) (lf 630801)) (lf 15906250925) (lf 127007083520195) (lf 131407546245323)) (node (node (lf 99516339658901) (lf 14227767303) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 1712209) (lf 111225898279995991998988336)) (node (node (lf 12684894365) (lf 98967321215016) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 14564384921) (lf 17249050873)) (node (node (lf 56628003282983) (lf 15705227350) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288176160) (lf 1892455) (lf 3473719))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 12819226795) (lf 99135754491495030974873608) (lf 139104396091627)) (node (node (lf 100615582834835) (lf 2080775) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136309) (lf 963886882651390098) (lf 9445818464106941382832)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 14832803997) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 16108044400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595480224) (lf 1044962122311188646) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3277151) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 55531042021443) (lf 66528037642313)) (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 48930482233353) (lf 15302008932) (lf 48930482233353) (lf 48930482233353)) (lf 136901614297269) (lf 990910679573102740) (lf 1153058409375531192)) (node (node (lf 11476983971) (lf 1917114) (lf 11476983971) (lf 11476983971)) (lf 1432179319744348190) (lf 15504023779) (lf 3522835))) (node (node (node (lf 1630343) (lf 3342701) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 8412634141899923931268) (lf 136904835899593)) (node (node (lf 29139004465171) (lf 11274616839) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447603) (lf 5436465223) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 12483493912) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 48934106505241) (lf 70926621089857)) (node (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 128108474425541) (lf 3424553))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 118211393151171) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 15301640199) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579666835849238) (lf 114912858317001) (lf 141303419363565)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 14564368585) (lf 17249050817)) (node (node (lf 88858040197222780681601030) (lf 17047404630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744829) (lf 1612349146718330918) (lf 3277117))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 114912455614661) (lf 130307900350669)) (node (node (lf 118209782161559) (lf 11274616849) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 1531272257522401300) (lf 1728691)) (node (node (lf 1318945) (lf 16912908340) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 139103053717661) (lf 3178761)) (node (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (lf 177026070249539) (lf 62129454243941) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22443d183b511091f963cb88410fc91dde452877711591f0e2ba87270cee22823bbc86f003a1ddc2bc857b00e61f06347838b0e511dde437801d0e561c9c1c6838b0eed1e9622585dc8f470a7c4378867003a0b9c176831b03a221e40268aaf0c42189430d85fd114a223444c855f09d22a223cdc5a10e01078e00088a901ca078c1778303062a29c4440477d8e7a1cda0f1c0e502320004454889503c622243be87090e7a22c456287368efb1e6c44a41e38042007c3cd87090e7a22c40f18aad024e22740bf877c8f37009401088510eea20342818ad48efb1c24385873f0c1a2294558888c8eef1a3403941e38f461dd440681e28ee70a841b782ca87a301ec3b9879a83c72a5457c4001823203943be80ed01d622041e8887d00020bbc1838a70800322041e8887d03c6008c01082bd00021f343bc88111572158444843d183c62b241e88a87150222221e8ca7503a21ffa000c88100021e940bf8acf10fa00940118021003e1c6438a8af3065217f4446887907a208343de87c30eea1de4406880308fa135c456859d0aea2b2a1e8c5fd004600841e8828b056e22943e5863b0eee22644158afc8003220400087a5952e2222000c01f0042049c3d2877710021f04440802500461c6438a8af3065217f4446887914e611e4104820d0506112c0004a9d8dfa19923bec0e50efa2252538ca7111111df60f185550efa22c254bc32514e32b44442477d90de219c29887150e6e1ccc53085e902ea2aea08cc53502321df407685410a7e2a5c440477d81ca22543be8ad711511df644a81190a6a03943be8889153a2adc57388810f9229c43ba87bd157d1df6072889515c2227457f888d023214d40888023003e0f24581871515e61df42fe864b0c7e220443c889905ae08245788afc8efb1c6438a8af30c9622043be8340960722c43a288ac8d131a240394b01870a1caa3e2c77b0f892ade19287188f7f21543df4a97915222340f18af28efb2a5c43c8023003e076416c87d10efa1eec1048ab711612bfe2a28ad495fb009401185ba95f710e42e64ae38d1a2b8a559c3ab15652a1e1778025003e0c1c188887d10f229d40f78717113a17f4325888d15f6112c543883695f717f40e881ef0c962274446844b0bc12be655c889095a30e845684af783de17ca57ac2a7076a0d72579c0250046007c38c871506520c942fe86450c7e21e444488a511320a2c10685bb15e3209c3de4aef8d7a1cca576c45d0be12bae13d808e95d318bc38a4acf863e1c623eec7dd06d52afe29a8023003e2afc38c85fd06762b3a573c02300420af438c833110f92b9643087c895c314d454a8ae0904f21844134ae38d1e01ca3d3c8230f4d2b86448854515b6223256fc6450e292b7621c85d095b711742984ad9886a145a3f6c7d110c61fb2538c535152a22442a2888d0e2a07445388ad890a7214c42a87f095b3227432581d910f12a5e3258a9695af151c56aca9511212b4e1bd835c95a30a9c1734acf841221e23ffc0250046008400f8a75063e1c6438b85610ad617f4448888d0a0620343ba87bd0ffe082423c8879089607bc44e4acd90ae293c2ef4acb8a062242564c29f063e0b9a563c7770f812b161d2888495871a4c0394ac18afa1c9a55fc5550eca1c5255ec54f0e312aee2aa874b0b3614b429884f309961c542418466957300940108502956f17f43058611114a22343a48ab58ab21c52513c3a5144d2ace14f831905cd2ac62a984e90b352abe011801f04121c2c432c8650f812ab6384873d0e7e2aac45247cf8ef61f3a555c6ad0e652aa61c38072954f21843e482bc954b1de44084aa38eb21c62550c503153f20ac425880e953b1d344584a9b90461f3254cc86110192a5e19a871a952b13b42a5852c952715d428b4a918bba2a3e537884e951b214c42a88469517215c386486d90022196425885683c71d2c458400190da0004432807b03c61e543dbc84d0f6d2a2621c8492950f11e4542c77910052a0e33e872895030eac4584a7f88a2131c2ee4a7d863229da53dc6ad0ded29e652a87c894e7009400f8a7294ef0e141fd4a75853e0c7c1744a7388f212fc23e4a7188ba18d42ac85f70df614ba537c863106129b625a807294d7108c2dd4a698e9615bc38c4a5b8956296a533c5d10b9e12dc21e4a6189a62982532c6bf09a6023a531c2370cd5298613f808e94bf1d243994a5d85e217fc14581d90366177c103883110c61eea52dc4ad0e4d296635787430e65295e4138a5590c22142529c0f301e22932528c2d90bbe1f5c527c84b106929360ed81dd144b289400340b181621c02525c3b90e75292642b85b5148f1ddc4154a4581da0b6a521c1d905b129062d38700947f1a8439d4a33800e06d45194a3d86fe28a251dc6650cd6097425680729473159c28d4a378e821cda3c9c7930f0f017c3b7c76f0f0d1da63b48006946b001c519c05f0ed221743c24a3185b228be4278a2d90c61f42515c6130b6d28a6342868300e5289e150836f06b9289603d876d10be1e4a511c79300f528860f485f6943f03fc2974a1d8c0e1c1a50dc45d0a5528660f785f6942f11842954a158c261c1a509c6070e0928461848984941f2614506c31312b1282e4f88985061225c24f8c2f705fa25d24f0c9e113ce27c42ff89fe93c3282c4f0860713c9282e300861313dd) (q (ReplayFast.packedGroup 6 0xf40fb4441805a110221fc02d087d073e01581ce839b00ac0e641cb8056072a56ac02d15a92dc6320871a96df155438c4b6d84960a725b5c07107292da6025813a96cf137c2454b6588c617ea5b1c6770e512d86025813c96bf10dc2ea4b5d845e0d6a3c8c79100f51f1e128823a8f1b09ac13482d88edf017c410878c8edb1db4003428d851a017c3b787c6953b2a741ad426384c6098416c4b5b846a0d6a5acc3750e512d5e0ce81ce96ab13cc2954b5383b6177a3f2c6a30d4a01ec3f2839c8e3b192c2ac871c96a308dc1ad4b4f89ae122a5a6c6410e2d2d2e325871c8d2f10dc2e6468b86c60d6c0a88a3a8d131a2c34446958d2a01c434b4b4983de0b925a3c1f105d92d16037806d0d310f0e2cf845b0bed0f061e1808907812c262d58b08968703b429f8524967b29e415c4b358afe15f40394b338af215ec0394b1d87ce0f7c1724b1b80de01c41c74b158c021c1c578ca8f0bc12bae16782cb02b6038256fc3a901f60b9a533ca67155700b42e84a9f807a2baa54dc6b1076e1cd2544c029005a146a53ec55915bd29ee31d85d494ef032452ac33109f924be12a838e90bb0ef439b479190ba1e42495c02902b62b8a493c4fd153e16ea491c3b505d9247e3a08732923719b448bc28b0db5244e2ff85b4921f1acc3994855854e1c02414c855105115362a68b348fb71fdc3ed458b8b3e160614f870080cb1a843324063872e0f62030c0a1013a01840328063168616042c5893692171d0c55548b5949e2062431c5490e19212e05a870c9093212c42448358eae166a418c2a10e01204630f8543101b1c143ffc7ff09f9162e3a2859a81231d6c2cd408189da14aa031c06100ca162c031891b1512152c49785810b16152c48b85531226155c47e8a7d0102247c49b80910cfa249a3e8c59f038e18b42e840918aa6244c53d855711fa29f42a5891701222b9c481433190222a6c15d40918e520dec48540818a6a1864211807f89fa01f652a880c80c7162c29a806100ca024449785610ad6245c2c0891300c6247c21184fd1016218c41889370e661a8459e892308962c742ee4063926e0244497856f11fa019403085610b02245c2c585350e6e0e5c0318b33120e01f448182f50fa101f604f809d066229da031c58b00ca0184048892f0ac2160439b83970e6615bc47e89170a4214d403f80630102243c48583b5120e0bec3e8890305420dec39486870cfa1b042cf870100fa0d8411d8815802a006427b47d181da032428082db145a202a048c58b00c2019449b8b43122e160458a8091120e1cdc1da890a812324dc2c285830a6a2bc4384885110ae213c430884b10c6203441a87d1102a140427e809112462cf4399486f8c5a1732048caf112562c6c1cb87390d42024429182d70bc5024629a88b5012221bc292844b089e244c2b688fd017a293416e4b1b85b622d4048886f0a4603b447e856d1226105c52985e092572c6c303892a96430b6c52982d895e30bbc5788b2112052cf635989268f2b1e5403d4b15967a243c39f8b14968715d44994b418896149253ec31506060c3c487890714fa240a59ecb3d0e6d2cfe3438b069637028404f85fd16352cf61d2890a96770c3c3844a7b8bfa183430f892314f624aa59cc7470f852cde16d8a2f0e112cd62768a1a96671d3404f809d07560c941fc4b3185420d72597c3650cda1ca2596c3970d421cd2595c1b30b6d197632e8362965315743e44b2781920af2592c1d90bbd1f5642a87d496470af427d85ba95cf151c0648ae70e152c8604f809d05de0bf453b890e963f03fc09d4a7d813e027453e4b1d8e8217fc58ac92b162a249a58dc6f70df21ab434389230c02247a58ccae70e112c5e145820a816b078c427407d80fa018405a8144962b028404f86ab0cee1bd2589c28b0da92c4621184fc961f0cd438b4889911216da586ca570b6d2c2e0f885fa961307c42fb4b078e861ca23fac7430e4d1dee3bd87f4960b18043824b038e7a1cca57fc7d110c61e82062c183018a04823b6c85f0ed91e4e3c9807a95e3027c04e830905ee2bc44874afd834a19b42db4a7b8142027c3a18a7a8f0b1e1402f4af981921402579c619084616d23b5caa10b691da63b5876895e32b844834ae790b22a942804ae187560fe256bc0c905752b5620184a908812b063ae8ad115521a345604ad18e561ca42bf8ae295530e245544acb896612bc2e64abf957e2b162bc86910e4d2afe5618abb8e4e1ca42bd8aa894b7296c24d4ab18e661cdc1d78a60955f12e4039857b0d392ab625a843c952f12d42204a89813a028448d85550b352a1e2cf85d095030ce40ca813a94e70e141664a7188b617c252aca550e1522a631885f2914b215c38348918e0a22363d188509113295c3824881872e1cda43ec293045121e60f282249057079c174480190962002401c1d105b11ffe54c88508f930cdc38c47a3953213fa3bcc1d105d11dde27486a90ddd078e431881482330a2c106400181ca000445481e301da220408c830f062a21f44448ab311611dd657e88988233078c0768881000222a408c80e500460084458877710fa0af43e487cd0eea1de442888110e122ae439e88910f4622243e1c3ab0e6d1e8e39e873f114a1f0c456477791621e8c3848777156622223bbc73d0e7e1dda3d1c8b1022221443ba880d1572) (ReplayFast.packedGroup 6 0x1c1a3e3cb3106c209dc3e34c3f838e173a61ec28b0c421b62414c8290b6d301e2ba87270e5609746038073187712cc2c94c0782ae301a61cc3b506b528ce0d68a32986300dc3c38c30986f0cbc3b94c358ea61cda619c177021130c6261816f144530be16d826705b911162228524985b07bc1948224985702ec15d48cd8dfa2332614c61b0e0d309e0088013007530960ca813c98471aa42f94c21805200b428f4c1f8a9214fc4ed4c1d8ac22ada60dc099012611f44884c198152037a60bca790575258e3098962982b06542cb4ad7860e2b5a603c757180d304e12e838e89031204200843e976315ec3954b898ad62ec21c3cb890af60e1a608c4d70b35303e018803511be06cc1044c0d8132025c36c4ac38d222b0a605cbb503662472604c1950ac6301e2ba8596980b10842394bf997f2300e2d0867d005600b42e94c01805200b444985750a3d2ffe2ba84ed0a310e1e5c48ba7070e2cca5fec037006614925fdc4250cde2ea25fcca83071223125f4c59f17d1286e2a98a1a97ef100c254843e97bf18ac5ef4bf58f061e225f9c7fd08e51ec63d8818497e3173c2e9863f08791ff60f187fc97df110c2094bed8ba6232433447b18f161ec25f5c14f0156037a5f4c62b15d92f9e33e872e97cb110c23d4be38cfa174a5f0c42108f9240e481800f0026004441e4bdf8b3e2bea5eec4ed0a352f6e30285ba97b300443fc4bd780222182000c021003e00040914b8b919e235c5c588ba97ab10e42ea4bd381fe04e25e8c4390a2d2f3e2198516979b030c2804bcb884a1e4a5e4c42308f12f1e3188aec978b108c4064bc3818e02f43c2841b0ed92f062d085ce977f1e443ca800708361e125dec19f0471074e06580c30f0a1e243b4878303a6011c1044bbb8aba2e3a5dcc55b08ba14ba5dbc1f108c62eb25dac093012e0832132c26504d2081a20dc41b09f92ece21184fe976318fc38a4baf81960aea5d6c013001e00f25d5c5a10d02174a5d4c1b30b712e9e5148728974b153c38a4ba39242238c3c94ba189da15445cfc0ff0a592e760eb81d314492e6e186870897330a2c1e94b9781fe0b9a5cac67d172a2cd43934b958d2616843948259049e174c33286690866134452d4b9389a611925c8c569171f0cac38c4b8b8ad22e2a5c6c6350e292aee5c4857f0afa28a455d4b8b867a1c625c4c7270e560e245144b87884a13f25c2c9d70d6627525c1cb8306260c244ab4b8392ba0c344ba4b8197020c0418689709703255c17b8958881b2ddc206852e8d1708dc3454b7f81ba0e0c1664b7d93d6186c4b74b7b8876174a5bcc27904fa068a466c66b119a08e25bbc03f007614ba555c02b15552dd60158029059d2dce2d78b6f85461c025b6c4ef0b5a1c025abc43509152afe30b862113cd026e16682d305460732028c09b00a123e6004800b056123d600c81a1093619aa478c51b02ba145a476c2a509e21c02125c24b0cc92376201842f11b923a6158803b007a0baa472c02b00520b4a470c03f007a17ea46ec663119a1a7a464c19d11912366310870691ab1e140b2879091a3159431a871a919b198c128866a919309340e547ed8fda0f4a462c75f157d23063a58b6e8037229c00d48bd912e230245cc893117922de44588b8915f220c45b4867915e219a430c8ab10c1217e459885e909b228c4264841911e210241ec87f1079208e43b88229043227c410481b9136206a3fcc87b0ff11fde44387f6811f21cc04747eb90e61faa3f4c8710fd100e60138038805f21a401747b5803a1ed2435c02b16ad027e136809e80a3009c028404d804e0132027c027009d011e0498046808b024c022404981260122023c031008d01160188044809300c4024408f90d6023a009c013011d0046008808e801f003c047401b91da006a460c8dd003522f646c801a9173234400d48b79192006a433c8f500352186478801a90bf23e400d484d91d2006a420c8d5003520f6462801a904722f400d482191ca006a40dc8e100351fe6460801a8fef233400d47eb9172006a3f4c8b700350216042801a8107020c00d403f807e006a01ec03d003500e601c801a805f00bc00d47b590ce006a043c087003500ee01d801a80bf1fac02f47a98fd61fa203dc82100f51e2e420878a8ee321043b84007909a001a3cfc84d0f691e0e42687828f3b217c41e43ff90c20ffa053c861014d1e3e3fb878e8f331fdc3d447979046206a1ffc7f907fd029e3ce80a68f1f1e7c053407b8f3201ea3c5c79700f5017e3c7805e8f131e2402f47718f16017a003c771000d298e2d78a6294a700cc5294a4d806a2932573c30f15cd2ac601f8ab0818b0c1c06243c38c560f0a5a3c2a9168d2b7e1918ade95a70a845694b2b8c0a2caa532c03f14c9061604a8184836f008c0db41e1806a07820efc03503bd109e012842689bb026426e4047803e011a022c01f0089012600f804896af09345ab4b598eb22d6204fc09f16d92ab60168aac952f00b454b4469807e11a2232c03f08c9119e01f846680a300e402844eb814213aa06fc02901bd038601480e081c700a4071429b813e0a6a14cc09f0531065e04e8196809b00e4026404f8072013a530c03f14c1042601d8108821700ec085410d807604320fcc03d03f107d601e81f4821f00ec087443d805a10f214ec09f053907ee01e81fa83ef))) (q (ReplayFast.packedGroup 6 0x21dc0c5817f1926224c44188f911160bc464c83d505b60b6465383d906ce03c407982631166045c438886900d2019c006800b003a00240a2835d06c20edc047823b097a29045df81db1041326608b806700120e5c0a2835c992f148408b800d00160024087817702f60d743fb4c81805a009c3248c809927080c43b8c8f801a002c00484f9191b30044334c898052009c0048139027a05cc08743cf94b22a6c047833187721cda101c00d00160024198886111060acc47c8111068a222c17880270056322444980c90a8e2b9c58c85010bfa202c4098a2d0f9e0aec15e83cf05b20744101822510f5319e63388b2991322cc006800b0012044415988f918cf219c632c06900ce15d43a2872b0e660e3c62b87370b320edc1dc8a55899a023a1e6c54f15110cc644188f911160bc452a8897190630941988a55112e320c612853b0192220c07688f911160bc41e685008663032429d833115f1318e38c87150c820d0252ac0090016003452a88668fbf19143ef4bb38a8a2eca52ac5550222220c47c888b05e20acc3ab8c250e321c5406483410bfa1904325889b111e108c52a48f991f222ca57fc12315fe0b7262cc56f18b118760d9861d14d5317e19c8b0298b702d429247df805a009c274855309251dc63b887de98030024006800b1172158c6004a8989da2a2262cc33d16053096006800b001222e42b08c00960700a40138c2494a31f6c16e48f991f229443994aab945a0b7247cc00d0016002447c83af15552b361d78c349563112c5a14a51801a002c0048a5095571cdc528c74710cd23e662f86bb114523960ec8301159a236215fc1d9057e29421a5c3a506ea0d6a15fc11705de0bcc5ba887e822f01a4006800b00d60024630886118ca006c08b873f116e22cc4728c9718c60afc1a58699075a0ebc35c808e91cb0034005800918c22184632801b022e1cfc45b873d190621cc5fc88a28697045c39e8c66857f045c58188b285630e5c39d4117801200340058c991906003400580090dfe21cc4728c8f109e28b465082db01ca045c45b82b1117a14cc459874715610ac664182d5001600340048117116e31644728c8f109e28b465082db01da21dc64488b319061d1c47c425f8a72140208bc00d00160024632801b1556318443088e5191e213c516811719420b640e882d51906009c015825f05020a2c43d821f18b6310433688b30e8a1cdc394834b057e0ac262dcc830d4222cc588c7450e65097e08b8ca1001a002c00488e5191e216c3bd88571092320c5558c6500361b6c1e9866d06ca22cc3a28728822f0034005800911ca324c44983c9191e213c5168ca105b20b6c42d877b10ae21244288a991556319400d86fd005a00ac62d82851936097c1ec866d111e045c2e98b111135316e006800b00122394647884f145a328416d8c8d1926224c62d80e510b21e9c4288a9918ca006c37f887110d2007465588bd0a5a322c29a85531046223c26d84d914461e1c0c180c7024e11c427f4cab801a002c0048c6110c22394647884f145a328416d8c8d1926224c62d885b0ef6214454c887110d2007429c8ca719521e1426087909953128427e4ca7994a0f540a48500994b052c2804c8b8dfe322a646c0e50dfe0034005800901e603a46464ca38ab614b212fc1d100d2009c015825f03aa077414e887b113e18e41114c5b99420034005800911ca323c42d877b18ca006c1448c5b07a5328664183971166327e3a28736993b0d4411c4c63990631643a3872891cb0b54641800d00160024630886105de318c17b88b710fe31644724c5b801a002c004836718b5326e142878d0da932664578c97854e221a64ac75f0e55324e006800b00121bfc648c02d005214742ba886695570034005800918ca006c63088610dfa17f43098aaa991f0034005800918ca006c63088610dfa00b40158a15113617442fe8706991b22f443b8c8b8aae14b2644c32f11c9319663288b298c70034005800918c2218418482fd18c53196632800d001600243a18866822f05fc0728029004e14d408b813510ed321e0ca859a95572aac44d4c858d5e1cca47cc737074a0eac47c4c83801600240068866990313a42494c7d8c3606cc586cb0d0e0d3196006800b00123194459886718fa1cda63fc029004e062c0bd813298fb1ccc52c86b1011e0ee41de88f898f731cc3994c7998d222f263bc17f026531d614b822898e71ac4357808e98e301a4013802b044a08a4137829c96732ce44594a558a8a2a842da866d0e520d9452a4c6f867e1c62636c1b314d531ae0ec820698d300a40138bd298c30034005800918c2219a633c737116531961508886905306cc30b828b10521fc41e94c61916631844434c63915e0a7c43f49278366249a630c7410e6e247c13f83b918bf023c35c88a298bb192c38d4bcd979a06d40d680cb146b109420f8a3498b721fc15087f698b3002c004838506ea0ac262bc19702ea1cda62ac6810cfe01ca34ec06f00da1a7245ac525116a17823fec44b0a7e010c5a187fd08f5314e20584cb08d128962278451144931461c5838d00e529b6394872707160e3453643cd9016204c516879905b60f340904c4f86fa0dfc59a8073189b12dc3934a778a7629da625c4e9092131262008468988f14ec57c4c4584a20d82621c35d049e0d8a620c6d3151a) (q (ReplayFast.packedGroup 6 0x3262034c88b001a002c0048c6110c2106c1eb801b18e21fe410a88a31136184c38688571092213c0f1806b022e22cc223889700d2110c292877901ca227c173845b011d01a6006800b0012006c14588a31136184c0168027091a123c26b86db187a19b4350884d00d2023c2c7873480d301ac034800b011a132439d8667076a08e2223c02d004e111c2a9848e888f228c44d806b022e003400580090886116422e808f10420b940e88b1487af111c443408f811e01aa15ac41b001a002c0048c6110c2317c449888b042a228c44d806b004e00ac30c84230e1a214442d88270ef6319443d822503de08a4410828114d61e8c06482b510ee0f5c3a64779842a228c44d806b022e149458a80e50ef1111e0358c8311660ed45c8441b822e00a40158c99042a0034005800918c221842fe870d10ae2004563885115ca2a6441388a31136317c449888b10d2007460188a718da21ec3248633111e208421185b514d609240d687a30186032406584470946106c23e87690efe0112223c87110d200743c387850f021da4022844708f131b62fe88a311360034005800903663194420863110422f6c21281d3883e228c44d81b310e221a400e82bd035e03240e94c65914631b444d4c03842a0034005800918c221842fe870d10ae2b1c451889b111601ac08b8c030ff206cc14582070fee07441728c59876a22ca601c6c7042a0034005800918c221842fe870d10ae293c035811718ca208462c82e503a2177c3508c0298cb01ac08b8069004e00ac6554c5f801a0024005886716ea323c63288b298b301ac006800b001222cc1da87f697231d0c39b48c1801a002c004875910cd16360358029004e2e442b4813d0b1a30823a4c74900d5085610a88b28e93157463442158016002400682ef18ee22ac5ba883d042a222c182830710f621dc616882111821d243a6864b108123060358029004e2304171856f0271230603480270056087c112864704e11d36451889b0c0601ac08b82e705ca039407f81d1112e112c45a421598ee22ac62c806b05de045c1d582e505ce1d340058009001a2dd441e8823061621ec3a4821507f205cc460810a8e930bbc39b874918bd2dd608b8b74985b01ac013802b0c6e30b263bc2ef022e00a401588f919410f5e0358029004e0e5c1718c7707ad32ae0f78b4904e2087a650c88b06123266167887e84e309c414e46e38e761b8c39b4c938a721c22047c3bb077a023a59cc06b001a002c004873f167222da644c06b00ce247c39b827f0d820ef42668c7f832e166a63dc27b03ed31ce0358117005200ac18f82ce98bf1d346384c038e7622ca5f1c1f705d92f86035811705ca0bb407f834897bb14d444b854118be21da130c26704c12ba60cc82b884c309841e948a3801a002400588671806228a52ac5a117c5220e4338117005200ac439c37b05a1069e006800b0012151c29c8877117a069c63d411d90e221a400e85e10bbe13145118787084a13f408e850480d701ac43f811700520034005800900560b44433837b110d06be1b381af057120d61b382b90f5f09041e9455181861e3a1e7c36506b90afe2a88bdc840718cc2f941ab846a0d8a035c00d001600240358866834f155c0148027031603f409a406b80d622ca096c2750cc9024613f83c480d7080c43b8009001a002c04888bd0aae220c3a287330e6e220413f806b10c2069c0d5812d01fa29542cd41ab8aae21cc0148027026a14c40c58a60834f220c13f820310ee0024006800b012222f42ab88f911160bc40148027027231fc072808f18e60b6c35e801b0fb6208439f885b143901ae006800b001229a419f806b0ff1024610188771106003400580090a4202442b78c89067e1fe4459874b19062204035c56f0e961c542fe806b0e661cdc350827f057e227c57486bd171a023c275818b1069024664988931106080c43b88f911160bc4006800b0012218429c80910ada223c4598be10e162144427885b15ca28b43bd8baf192e06ac1cc8263079e06143d687af0f06069a1e7c00d001600241ec873d0e7e229c43383cf0fed325e178839b01e60b6a0d5c87110d206ac2c18a22835723e4445888305e2324c449800d001600244308539040621dc048856d11662f84385885115ca2ebc42781e310ae2004447887110d200740d3877f0f061e442248525098203c42398421082e1e243b6836703560ae25d7c369175d069e29c870b10a22a64438801d034e0d9c3c3842109f92f86447860d0c3e227c45386ad06871d3c39941a78a721c2c428885715ca200415d82b9018621c4434801d0dce1db40d381ab008a0d0a373c41709f91b96384885307a90d0e3c38ca917c10246649800d0012148427b82b311f2080c43b852119120d0c006800b001221844458c970e7a1cfc45388b310ce02440c58c7a812300a4013800b001200ac09a810f011205ec48580910e7207ec37286e70445325e0fe8c93112614e44418521040621dc47c888b05e221c44348029004e0074004870910a2213c42d8a9915ca28b40f1877b1906326409a80e5021e325c61782dd0a4a058c1b284c305760ae43ca80c303321edc51281e09933003400580090fee080c43b818b02fe220c47c888b05e2045c03480670016002464c836507aa0e5c4598745028a0d8c39c8279011e1ae411d4c998406) (ReplayFast.packedGroup 6 0x2e3430e888e82370074006800b00122ce443341178c8e1c7a015c8b3003a1cf439b8a59011d009e00e873d00d6003400580090a6a009c43b802b10c2045c45e8c690646222c39f8867114e22cc0d38c00822f003400580090056218401388770a723232015c02710ee14d400e873d171e01aa013c535003a1cf4035800d001600240888027112614ec2a28547117a2104455802b0fbe00a455b88b6805300340058009003a1cf41e4886711661cdc48f8c890d72023a013c00d0016002408b401d80d600340058009003a14d4013887f00520c7c18e88611046151c2a088b9151222f2014c02716ea21fa013c01d0a6a0034005800902360bbc01388ab005221dc2c6889302422104581888b060a21ec640864b18e100a60148897004e22ac035800d00160024183853b116e22e43b28c1c8053009c45582ef0a6a00340058009079a1d24449882302420c2c183884110f622dc3b28b4a804f0bbc29a806b0052009c006800b00120c24186830f116e21ec43b8bd317b9046e00e853500d6003400580090236047443085430a8e14e44208877117a03fc08f8adb113d047e451889b001a002c004811d10c2007408d854710ee01ac29a8539117a31a419387f90c3606cc3838851104e1d3427d8bda823b046c00e853500d600340058009023a21ec1948121108232043258c7111821c7a08ec01d0a6a047408f41218a6a01ac006800b0012151429b8c7910ed047e006800b00121c643ab8866823b228c44d81b302360074035800d0016002419583251046222c2a2853b0192210445e802b10421d3430287bd0fde01a4595866d023a219c3ab8a7d00360a2c106811f07b50476006800b00120d9443387570e5101a6034882e82370074006800b001222e408bc8670a6a15d4610401d91660024006800b00d61fdc1da801d113e2134075c6b30e75039e3598734818f05dc08540698f9e0af2016c42315421872015c635005a009c22e8559091d0076004800d001601ac034801d063620f41948861064e208c0158893042a032458c402b80d601a400e831b064e23e40058009001a319a00ec00d0016002400e80c7184a219a00ec00d00160024015801d104500ae451889b001a002c0048861160a215c5638851104e074c646401d801a002c004886101d60f3c44b88f91116175c0348117005200ac088834905a20d9408d818103060074221844b108204742af84f6803b228c44d800d001600243fc8605079e225c5828857149e213c0f18a7f10b61dec428882711f2222c10a806b022e21c4434801d162a14940e881d701ca039c51182ed173a0e5c1e9828703fe1e1c20e8bda8237045c014802b00d223e4088834905a20d94451889b001a002c0048861160a216c3bd884f03c60f3c44b888b042a01ac1ea839702362c5429281d101ca0bb208dc8a311360034005800910c22c1442d877b042a045c014802b00d223e4088834905a20d9444583d502de0f6c3fc8605079e225c42b8a4f14fe21643d38ac710a22a642eb84430896148c4208125023a08142af85df0242224a075c00d0016002406388b9001a002c0048c90818f228c44d800d001600243fc860500d2085403580eb018e20b45238aa510ae1c34455831f065620f457c882281d7228c44d860500d20854035800d001600243de8ac710ae1c34455831f065620f441180c90e99031e451889b079e225c006800b00121fe430288f9111601a410a806b03a6208c06381b3035221fc18f8861160a214442b885910b62a6452787a70ef629fc2c280eb162a177c28088a3113618144388869003a02f4512828304d6082c08d83d881d7228c44d81a9036221c4434801d03ae08045118791178603aa063c00d0012002c0e988231146226c1e788970ff2181447c888b0bae01a410a806b10e221a400e8bdb14d6107c42080c711560c7c2b5883d00ce032426b84e90e9a006c40b8833108a0a2c53f8585040e1b645ce85db01ce1492063c8a31136003400580090ff22f6c20f860503a6208c1e7889711f2222c10a8b0510a2215c54c8a4f14fe106c063850088370f3c44b88a311362c142c2800d001600243fc860510ae293c53f8851153221c4434801d173a02f428040c7818e081c2c2841a83a7228c44d800d001600243fc860511f2222c034821500d60cac18e8861107a2c1463e81b310a22f6c5358ae503a51c4614381b1040d04861e788971146226c006800b00121fe430288f9111608544388869003a048406380bd08360f64103826b0352289220dc8a3113621c4434801d050e0a0c5e584fc823b228c0168027083503ae451889b0a06107c302887110d20074091812701d6039c0c18b9d0412082c0d882830239019e033802d004e0034249848b0e2211a40458c7e83a712940e9474d9146226c223c1b3154d0f3e1e788868837122c24784e90c9d0f3e0358c590012019c2eb841b028a003400588a311361fe43028069042a01ac223883d079e1f345728aa510a21c34455832b079a208c57c8892888f0024006800b11050f3e006800b00121fe403482151146226c0358117056606cc223832b079a208c44980c9079e0ada223c8f90bae045c0058be103ee09d41b1441b80d6045c0058089020e2f8a096c12d03ed01a647c8068856b0eac61a412d84fa04b2034c117005200ac034888f056a)))) (q (q (ReplayFast.packedGroup 6 0x2a7a3a4c0110e912cd654c85009027072c2e947998f32204a599c3750e55163600a81c10b192c1e17882b8960713b43804af9854e0ed41724aeb9556213a571c29f01fe0c7417440df802a037a568c29f0b1a028400a88e89587032417a82ba9583036c19982ce94a3294441c4abb833a073255bc0ab02891dc61bd872e86db1dc41b64ab381fe2aca557c2370cc92ab61da87369553079c1724aa78666159c06d8b6095431aac3a883a50e692a26204849a908706642db46a790861a9a454c6ad115129f600b80de856f2b9415b4a6d88e2049a524c313185128663388784926f13d438049338cee1c9a46ec43311b9202e142880a8233188c021c04306220462260c4c1098e1b4a40fc61f0e091e2e3168a188b0f188458940a1859e02a42c6409d8f16207c2c3406192660184050809d0b321d1449b4a3d85da085c1734a3b8e0a295c2dd4a33880e10fa514c407083502c605980b0925704f409d80a9021d247e06d8518920f07a411148fd8922312424948778c5a21da1c4c389050523e61bd82a106b523a61748c7b05cd23860ae8aad002e0382462c2370cd122ce16782cb02b622ca1bcc2a105960dde1bb837900e5230615185a5059e0b2c2e785d102b612dc459c25d00e5210e1e8884291570ab415788ae914f0a2c39f88d9151a1b52451c5a50ba5227e25c815f00e5226e1508870912f224c2bd85f507da0df439448938e561c9c1bf83ec911f0a0c1c6872a911713a42af8592910f07b42f94883875a1cd243fc9070022003c00988ae90f70a942d382a30dd60a7c15088cd095a100c20485f10bf607d43e888778c661a7a438c0db059921a601280230b71208e47e80110026003c411484585e20b6241ec6ff05ca0ba40bd810a905b124c629848e815b0b3c056858c90170a243c94009801229b23fac009189d1fbe0048c508fd7002461347df80122b0a3d1c00918a91e060048ba68ef3002455d47658012301a3a6c009176d1d260048bac8e1f00245ca468b80121a2a042c0090109020e00480828077002401d40878012021a01ec00900791bb60048b76807f002401f46eb80122382206c00908191a260048b348c3b002434445f580122cca2c6c00915d513ee0048ad0890f002455743ed80122b8a1f3c00915810f7e00488c487af00245544073801201ca160c00914750a0e0048a288403002451e41d382be054c1af41a9979a14020d3c3df0abe06a4141872b040200240d482830e561cf437f81a707ae106c28e803d007e1bf40e985f71042206c420860307be14d4336808500722c1442888270b6e0694160806d01ba20f459587f90446089437683ed05390b0600481a70fd60f9a141c0090dfe06a40d383d7083614743f5815b07cd074e1ef83d70352069c37f81d30aca15a4387841b05061caa0e9c00907be0f5c0d481a70dfe1fac0e9872b09f6121c28e892b02b628a416044fb8352074c39583df07ae069c37f856308360a0e28e815b0505106e25b843e83a721841eb881b034e1cf437481d300350f7e00481a70fd60f7c1f3ca2910990f7e00481a70dfe06a428b84b707ae10fc20a8b77117a146440d866d007e00e406c815b10461cac39e83df092217f41f38a4710ae106c100c20110c1106e2a0870487cf17f42da43df8e7a0f5c40d81a70dd6006c3ab81d310c10f5e0d3867d1099074e00485b10dfe06a40d387eb03a621345148683087e14740d4815b0e561d1442f41d3909a002401d86ff007e14cc45e81d30352069c33687eb023a28a441e855f0a32145c06c8415104615045248b3a879f209c2da42c184ba1bfc34c8b45086a145c28e856705070b0406f41a98012069c3f587210e4a15fc0d442158ace04d20d3c5750e4e069c100c74110bd069e00480850e5e0e1c3938215116e1cf40d3801b0dfe1bf4043886104020a0c28e83cd0cd221321e6c4a909350e1e1278c9c850f095414e41d380121bf401e803f0bfa181c0e9428382b60b042b180de8403002437f86fd007a00fc28c82c1050620f4572830910a22874100870685070d9405c82c1107a0c2415d421580120e141ef83e706ea23a20d3c1a70fea217a0d3c1a700121fac59a837d0fed069e583885e811f023c0d34205849a08e2100c5fd03a717dc41041b1870a056439541a9974e21320d3c3850e520474426412182a6051208fc2f7167a1c1a08ec85f00121fac3428b3300121fac514838d02371d14395408f8e8e217a035c2cd05a20cd40e640678b4e17ea005c009001500ae3a287268053109420f8a32804f169c35485f4803b130c292400d83ae09942ef400b8ebe0e1a004c8b3001a002400e873d001622ac2b58b8c801b01ac00480290a42007439e800b115615ac38c8b8f156e019c270808f0e6d002664180090016309445540098012223a005c01d0056320a004c01d190600340058009004e2184015cb390056229a013c01d0e7a01ac0138877005b15bc5c74027801600240068c73107a228c44d8423004e0324281811b005a1fe208dc80f148e202c537806b1146226c2118029003a1cf4006800b001230b419488210e2e112c30186470b6a1774364801a80d3032401640298012003400588bd00160024006806b003a1cf41eb801b023622ac2aa8acf107a0f3444988a311361c645dd8ab705de0ca4411888b0ff2032401481b300d2) (q (ReplayFast.packedGroup 6 0x2d761be8b5c823715d408d4cad995a250417e893c995b0c5418189849943253418a89b0993b1ca4393857d0fdd08f6127823c99331bec27784f1087222f45c9c1bb0ba11a3639587270d1a1fba4e9c5f3172617da1a5c4ed06962662119c233002126ae2ba802a930f05fc1ea48958d7e1cd23d7c1f103ce194a3b9c77307160e343d747738dfe0b441b9850d0fbe1cba1a5c34b09da1cf43b989d90e7e26ac4ee857516651dce27689df0e7a1dcc4ee43738dfe0374168434b89da0d2c4ee437186e60dc4039434b912a13b41a5898713a52e163158a708a171bec2e9843b0a162dee3978add86fe27561be8072930f1d144b0c57511371cac393837f0fbd225627689de8f5f1bec03987df16f50d2e27689df09da27741a587430ee7225c27d837d0d110d2e27689dd11361ebc42b8a4f09e213bc45e86ff0df62764309834b0cda275c3328b950d421aec35c8b8514b600442ef873103a20d6c1b188f903460d940bb8979034a0bb408f8986869713b44ee8c9f09da2764309889b0dfe27741a589ab0f5e216c3bd884f145a215c424885115ca1dcc27884ef117a246446d8895072e0ed41dc83b7130e004425e896106ca0dfc1bd837d07aa0f4c03989790512127c15d82db02920594612496189e21bfc090811a913713b427884ef117a08dc4eb48978e86224a41ec75b112d1ebe3b984ed0df61ebc2fe883d13aa2b742f9889b13a628544ec86ad13bd226e3d785fd09da20f44ea86fb15ba17dc27785f309a6119444d877309e222f437f843917be17440ce81bb06b60d8c4b0815111b218744ec4add89da20f44ea85fd09e213bc45e86fb033607a44b0861b0c4a274c56e89ba913713b43d7883d13aa17f437d85f30bee29841dc89de907b17f427684f109de22f437d860d0c1e18044dd896113a606ec56e47af8e0e1dce2768773130e0bdc3d789788ee70bbc27684f109de22f437f877312f20c3418489611356079c1d082e48ee70bbc27684f109de22f437f877305d20b9441e83a101b626ac640831312c11dce177819b03ce1dcc4b0831313551ebe17782fd060626ac4a3836f1135091e12387ae87131bec50d406180c20e2244fc061113d22ce03088b286f301841bc488f80c2223a44bc061112d224e030889291830184460400b80c2002a004c06100111fd603087f48fdf01843f747eb80c21faa3efc0610fbd1e8e03087a28f0301843c0477980c21de25fcc06117f11d9603087648e9b01843a6470f80c21c3a345c0610d1500460308010801f0184007401380c2004a344c0610d111876030861c8beb01842fa44fb80c213ea243c061090d0fb603083ec87cf01841f343df80c20f7a1ebc06107ad29960308a64809b0184026404f80c2013a530c06114c101ce030807285830184160428380c20a0a100c061040104861b0835b02f20482648c60f03b228c43834c8f874a1cda646c45b0bf132260308749001e004c008803f0bf1320e30085b4963f0c9c58f4c818dfe13bc2788c7f859e06e401d4c7d8e7e0c2450e4c7b8a721c125a0c53d1681073e12c81ce82d713b41538a950a960414083873b0a56134c5fd816b04f20d8c0a8814498f301843f7872918ef096c1684bd780c2004c5eb4c73896e12e428e4c7180c2071c61f85d1096e22ca40fc543103d30065378c5497b3165c2cd84b109d52f0e39b873304fe0efc60081750a62120c2cd482f80c21cdc39983b914c214ac29884f502110dde0308376904b097412d82d28137035c197809a8fbb018414186648f9f14ac299855b02111816030801317b1131603082e90bee2f0c2f9416b876e0d6c13c873a801b0bcc0ec8605036616ec412882f14de28b43e287cf0bbe178416c82dd001a081c15c82bd098a05ac12183cb02961e443ee4bf397e61492636c0610ae615dc0394c6780c2317c633857b05052c363098b0c823b01840078013023931a639b89a698cf01843948c5f071617d2632c0610022003c00987f696430bf45904c6184ee08e262fc061111e1c9a62cc06108722f442e685d111e212e412d807298ab076430885e0822f0cec3b181169513133c5444c538032126411d4c51820a0bb2627c1bb16f1312635f873a987b165c2cc855309d530e60aa81969867150c30c842308e530b631585f292e30c0c4b84c2783b2076c0db4c258f0a326c3c841038206020a610c0f5010530760f48224980f09641ad4c03933606cc4ad495985e20c144ac4c0182f60efa5ffc0610e6e2f0c3994bfb80c2003c3f54be382b60e525f0c3a513492f761da89a497b70eec3e94b358d721cca3e9c6bb0e690bd6064853b05ea291459a87d297a71d2c39b4bcd80c20044009800f10cd2f2e2348441891e12442578440978705ec5304bbd809608a213ec27d0e912ede083852c8e9301843a44bad85ea2912414c061029e01ca014c3051051008e011802891cb183c4724a25806e28925d1c30d18f9237620388dc91eb1bf447a489d913a2e8a0d7c305035d2e9e30b8bfa973b1cfc61e440d8df610325cac5af1189019e3598066971f152c5ff4b77854e30e25bac275177928a62e18a28870f06841c34205833a08125a5c0af186520860308011001e004c41048b780c200440078013116d29c65388b38967b018435e8a65153e17da063c0af018d2ce6030800f002600443754a9f80c2) (ReplayFast.packedGroup 6 0x7044604291838e0cd44608229044a0a440fd4d85887a09e613c82050cd1053e055814f01c11c6e19f871a8b7b190418f85bd0b011fb63f688449b071ccc35c8d669a772fec00780e284f709ec0fd4d31811634c2623cc4712a52dbe25c869e8b8316945b745bd8b8216f469d4a11802228422c6c2a30b19360621189c69ad7003c6b5407d8a7201f412f4d7f85e625f26bec693037e174a6bdc7df0e5e174c12c838e9af3071c68b43bf81160efa635c99d1342256c4c9828b18d51b0604580890d8131ae4ad8c6b13052eae0e28baa9acf1cdc13f8d6687230b0412783909aef0cb40dc82d29a1b0cb46864d7590ae31f26b9c3ad075e2f326b8c29307e1311e4e789dd188e25fa441c6b1110535be4e7853913b935b64908d55122135ae0088013103535a61dd87349acf0ef45e64d65832616626b1c33907f1347607c803a804716dc01185b499f709d40cf81fa99cf15b419980d703222d82668c72f1a02035c14142bf8ab60afc668842b1a39334615f891f19ce33ea0f2c1e519a1358617b82da9abf08dc0d14d5d8b5e068a48fc567123d34fe1568d3e9ab70ab41b042b7856e2142446cceb019222326acc32d0386087a6abc37d045e349c37e836095530aa45544d558132024c48c844b08f51a2e2d782ad0d15011e023820c9aa7025404b83d88c0b003c3024d51897e1772664c7ef0e5d2aee1178072937300dc01a85e0849b093455d4945999225142a489b89a9f0c4c18a89389a770a7c2e982cf0b46169469d48b38b8e19fc4594d4d81ae0b4a6a5c30b024535264e2844b13b9351e1d983b100212f5e0078bd699ab0044009800f117a14f442048ab854e22aa5adccfd16b5301e60381ca87430e8466a423b96620d8413b823a992327cc4b68a05136a263c1898c909a8b00fc01d85309a87093c3344d1b853e346a661ccc3140d2756397842f13a9283e50782fd060225725a8c2ad16a134f61568d3c9a83079c172821d034534fe11581a2801b24d447b89eb12de260400689909a5734ac4b64d3d846e0d8a69dc0a911d134e616882cb066e038260fc6ff1a392a2e4008a8a8fd71fac38049bb85ca04ac1764947928e307c2a089ba815f02bc01d4d3781b2146269ac2330345344e4c08309136d33de14f831b059527260278345043d262e4e0894f131633dc5a142458db20914369479f8f3e276c4e6853b12a11e7e68989c90a8225120dbc79f036d305e60b8706815302a401d4d33865a0b3a13cc66304f219a249ec2f7061e24f2698c0890d8934be0e182ca9a5b16bc1168668928f251c29e89429a5706cc4bf4d2994021cfc4da4d27845e19a2376c701055e0ab43764d2593ba25fc4c78bad12a5348e0bd8bfa9a430c046484d1f8e022dcc15280829a3b0a8c15286ec9a370b44165831d01c134660ae815f05a1342e0458d0a9a2f0c6c6824d1587022ec2689c5470a72251a643c753190d34464da8a050e7e2802687c31d1a0934361c082cc9a1702341e34d0985fa1c1a43ac87513a110f625484030879341e1c082d090eb271c29b89de8003000443a43bf811a0efa682c29f059d300e60189729a07264417b89809a030ccc1664a11801e006a4f8c9f1131a0bc44d949f193e2284267fc29f14e531ee4e78c7b13b908c6156827b0462068a67ec27f04ee19920aac3bd07760042071c139027605540714cfb865e21c267cc9e911e624c44f9896d131e00344bf4cf793de112c4e04cf585960b4419980e099e7293416c4cf182f605dc1b14cef83660c141044ced8c02177c54787069763071c19682d287bf1d7c5d883de99d70c3c306870a90bf004442f4873854221ca674c56312a930760dc8c1c99cf12d41c04ce58abe179a671c04108f5338637e82ce998f167c0f48cc699bf167c2f885fb0c5a07d266ec5a70d662bb266dc4150fa133360e182d288c714ac296846301fa2fea3f3c7e7073d0afe06d82be9997167c31685f297331cfc1898b98970b167c5c247eb85560aa40d345e78b3e18ac62c4105820a179c66d4105802a04143f583bb077a32223f5c10505561cec2f78c508bcf179c39d8ccb168e33342998cb30dfe00f417645e787760ef43988b391912179c04385a908be0b8c2fd45e78fd6179a66dcaef0e6e33661da83bb077a319266bc0ff0aae14c439b8733077a298266ac32305d5334e1dd83bd0025333e1938cce991b18e46464cd1851e087a22fc01308be32ca646c6bd1919333e1de80fb05d5080e3568202999b118401f4ccb820e32d2664c5470a86250a3c5c59f0f15331e31685f690bf003c009885e820b041427a853287530ea454f829f06320e9c5fd82e8998b1adc35a8bfa998726dc39f8a028f3f1e7c3c44b49853e0c6c5a44c8988c2118c007803e967307c42d580110d7a2d9245ec013001e004445e45e799122ce42f386fb0a651d360f9874d0a650a760ae80e084a7089c11282530539330635c873a997f01cc21d8516997b0eec6244cbb8ac631b428c4cb983820b3a65bc1f307760b9265ac6bd0d7e2fea659c4f30a6532c622c853084af0ed439d41d38672065409b415989721d640e983f702b201cc128835f06b605c4157814483a712e412b807302a6074c1ae826d055a0a6c33b823a86770cec1f983f5052605640394caf8c4a1c2a602cca91809316e29c8c5b18f50e061c1838100e5))) (q (q (ReplayFast.packedGroup 6 0x3692203c0f50ada0ce402580db019e035c09488790152101c247845308aa2fec087828f1b4521e600c81b9118221e40088dfd08b21102203c0a908520e040398293153d03d62b68339009618e460e8e0101ea2fec22d8dff0922123c06d80cf01521334216840715ee2bb408740f58c720ce40258c1d0ada03d40bd818901062d8422b80d70922123c2578d71870235c40394e0183da0a3c1134a9f953e089c1f882e303f52a7e0468089051e089c54f83f09bff0ce40258b610922123c0c784af199b0e04666807288d307ec046808908d137f601d810f0372079c112446988d237ee00b810e9bf3167c31585cc8b3713342cd4df78eae1ca43938c558af21fba562cac518a90de615082cd06f2037412d807291eb068437e88f50cca12b433547318e6205f26fac6b90d66119a6c0c11b0056056c3ef488b8eb6222a652cca5057505960b3816505b519ee4e88d8113d50bee17d8950849719ec12586f09be707242e74a11802628426f8cc2507a61b346cb484d8026003c4264def92ba0c5c4a04ded8a7a1c123d8c9cb0a72275a0eac28b03aa1ec41ec4deb8d7e1cca547c5dd151e34226b1c1891ac535a63588d689a7318dc5874cd39a3234e2313c59f0c4e17c2101c1e90405328e07e8ca295232a443824ca98d4a37aa0fac19f03e931ae0ec820a803b300c63540078f121e14003801d01e230ba19dc3bd19a6003c19d4ab9981a2ae436a86d31952202a6f5c1dd0bbd374e14f8dd294cb1e2c0f78de9199e29926f4c1ef1995374e07d8dd2991b00dc019852511b531de0f78c8c803b1e443b480f1003927fe01b803318b6236a4afc61f0c42257a4f2c0b910e5258e4b189ff18ee27924b1cabf12c625aa609c61513fe279e4f28619138118564f3861513852136008884c941b005c50649e78c26279a506c4550f9d119617e8a0c87f311942fd40478516011a1c9c3f307f20dc41c0825d02ae0e4a523c72b18261c9a452ca471149085602582149bcf012c1114de597061c22605c901181623fa63bc61b12d12e4e44f8c76941717744f949f1868a08824bec9f1141625f24b8c643172524f649e89711275378e27084cf0b2a04c42454de1838a08826d4c62b0b3e36a25b4c33916d1228e0e088a29bbf25fc08f898e9bbb167c3804ddb8b5617ca6ecc4570825375e327804d091937563a387789ba70c741734c158ac630524d4c295038608a24bbc9a9061225da0dfc5a5037e173a4dec6010c1a26f26e8c7df00e61cbc12c85ce94af2c1452b8c829b9f0ccc6384dcd90da11f2609cb451825372e3fa872a974727a44bf8ba312d93726656870893cf187c4de46158c2a279a6e3ca010c2627a26e2cb83182d370e500896d162626d244ac1ed19950eee1dd8894818f031c1764939860a24e262ac5a118b128a65fb8a290cd515a62b48c6e94a3112c0ec82ff01da294462a48878d6e221a6dccdb7081236e2361c03f007a02146dd85f90b4e1b0a624c3b718912eb64ef898113222eb44aa4dc1845e19ec332447f88fe16525b5c06f16d52c2e26884cf161536fe115836094c336e454f8a610be536f613f86c29b7700f401f85f68fdb0a2c3f6406993a2271c4c0896f12aa01a44f54db98bee09f42f84db789a2133c2f84db58be6134c2fb4db3886e2b72534c33714d136c6265859a9b5f012c19f80e29afb208c3028d6b108235f403489029b5b15bc63786510e2936ae02782289b53174412d85cc9b4f0cfc5b848a180de01b434f47939142239c49287929133226446f891d0f25369601f803b0a65368e0f5822684e71be437782730531362e0838bfa9593190419a8d9294eb29d454f8ac898bb0ca462e46239b1627bc4b28623137d36861948b4c880f123c20384409b3f1cbc25d8adc9b3b0bc416d4aff81922bfa6cdc25d072920ae07f882a867700ec01e82e882b30cec0ac469b80de01b434d4d998b420a840e08d5e9247112c62a48ab8e92004c5fd887f1156248a6cbc44f0bb9365601b8033006a22d238dc5710c961c6a6c9c1c7118209be114822504de07ea6c8c67d13f9363e20b83fe8fa70eb43e94d7d801e004c6be4841801e004c00888409afb004445c4d57819614026a0c671036a16da0d4c5390351229e18988a68ecb1d5c3b2415982b22d6204dc383013532663428d5698a3180c3d24ac58c8632623e0c2ab18a11a363ad87c10bea1a321efc75f07be2b141eb4cf38d661d2c3994c2585b603cc0788cf290d321a461241a9804a06a25e1c553178516f62c585bc8fdb0bc43f64c058a6e3012453c617114d1d962b0876484770a8411d4725855235020acc72502b131e60388c78813701b404d47fd8c221ff23e3c2a10f8d35666b98d2880d315140344caf8a8632ba675c54919d532662768c98823b004408e416b876a05aa15fc4ed057d313e1498d58961716ac5854c2d8b3e30b2441c6010e150f8e2d28c4e83630f8c0d847518ea2220a67fc5a51af927c615989f086330c6467f49478e06251a65cc2a31971314e0468c5291c314544704bf98ebe2fe21e6c4030799227e12e889e977b0ce45de4bc1812a025c1ed4aa98cfa2f02129caa903ce0eec1294d8d8d4a09842ef4d858b4219f42e68d850b9d2d7e3918b5f0fdd362e6c586110c1225a26c5c9c10c16257a6c4c8c1038e08a4112828f03f5361e0e38cf69183) (ReplayFast.packedGroup 6 0x217c0088013001e219c3fb884d0ad31d140c7c18f01f115865168a448a770a0c39744f78022004c007803f17f61f3a206c0e317ae0044009800f007e1d242fe86130c0e35ac41083878b3e17da19fc5830c0e112c2948b4085232d0405a8cea804f18cc01340e38022004c00780e310ce1cf46328129109a063e100818e81c7217c43088b70522004c008800f0e96038c2b0856f0ad613dc411833f05660c1c4338a5b070e1ef40088013001e22e40648841052222f4206801b022e1824426853b1036108c53b8b2f0ed514ee320867d025236121c3cd7d109a1684541867d0e020e1c334433f81c615ac420856f10460044009800f0ac222e414888bd0e9600fc5fd8749120629d443f833f0c0a294429d8820867f0a4445e8bfb14ea21fc0768011001e004c206801b022e00e45878d39159217f4410881b0896108c5a18bf3102e20644138a4f12261b2c3d240e38e9621840098011001e18d43fc80e312060cd438c40e380260044007803917f60acc31b8823067e15a40714637916e0a4445e81170e321c5419485fd0c9618dc43f8841104203b422585251032207452787db0f4a2cb46ce46358022003c00986350f9322ac3fb46358022003c009840d003618d44108291117a218445b828b0e960be40ec87d501da208c3e489030fe2220442247f1852222f40ec8011001e004c206801b0c161d2c3eb8ac7149e081c0d98d6b1712248c42047d58c6a20840ec8861116e0be4008800f0026103400d860b05161d2c16e87d70faa21243f887370e660e5c35083d90db205fc60848618022003c0098867001621323dec8210c6b004c008800f007e1d2429dc06710990a462aa82908a6f0eac175440d8022004c0078867066f20f43fb432b8aea24ca08bcbcd091e1d9424785350022004c00780391172103445e853b1046045c69d8a6910bd045e008800f002600e401f8535091e22e420688bd0a6e2104430801b0a76208c08b82ef067a0cac19b833f116e21fc48186050516283431f8635103620840d981d9040e1ef44138ae51645283624780110026003c45c840d117a00e401f85350a6e2104220885f0e962e22430c64518951d861cb8844891f14d40098011001e3514008800f00262f5c29a803917f622f429c85411172208c361848f10bd1b0e06c81910269123e29a8bd70022003c00988bd0a7222e401c803f19aa123c0398bcd0c07046c2ba825d0055123e2728b56890715d428c440d8a6a0a460088013001e351208bc5350022004c007803f007217f42068821022e2f5c30686071431045e20688210bfa14d40088013001e00fc01c8bfb022e006c2ff86090c1635ac42087f9091e317421c8ac9117236bc411853b1a8a22f208bc117108214d40088013001e00fc2fe80391895045e20688210bfa14d40098011001e00e430886030ff235ac24182910a6a120c08b8da70ec2318a206c5fd0a6a0044009800f081a218438a87610bfa004c00780110e2a1d2c361440d801e1d240088bfb002600fc29a85fd081a22f401c8cd5141a14e4247801b1172184c21c8d6a881b10342fb4a199422312c4204a0d8022004c007803f0072335427486310921247e2af857517a123f6036822f0fb921e63ae8b628f9f154c29847c18aa62b6a294ca530bc104f60ca8c87027a135c67144df853e31c2245c04d09250f8e3c5846103de18b42cf8db51bd21f046dd82a9168e0f8c6c5448386522dc2203c89f02be16b42034453913e057c2d685d3080f12d42018d4300e50fbe1b0835b02f202421f0c5030753271421189e8874f1a3450442bf98862f8c1ae42418aea372a113c2ad1b7d07fe697807283cb1cfc50a41b78cde28620c7c72b0d0a17d20c4c5b70daa210c12081ff036d04a63ab80f98e521c9c1be85f481ef227c64e40a98ada02a207ac6fd0dfe104a054c0a900962a02054c56d01ee0afc07c80ff01fa03d405483e10076115427987ce815302a45f08a0881eb0ce406b818f16c102a607b80ff01fa03e42b68339009602a407a810f89e6283207acc1f007606e40f28bfb08b2122c26f8381059502a607b80fd01fe03e407a856d0672012c0548129031e043c5fd8ccd085200ec0dc81e4821f02340878019085207ec6278072821f307c63f40a98ada0ce45b080d71ae210a405481b9186e269207bc339021e03ec1f780d7025203dc27084e517f60e9c6b840f780960ce42b68227021e03dc14f818907de035c0948407070a0f8468d80a90386086c03983f108520ea42298b6687df15b419c819516c106262b6833901b6320428d8d0d096a247a087c56d06720fbc55380db1902062428d891f021e12d41528d0c87df15b419c804b07de06544954469816a1c121f7c2270ada0ce4025817b03122d8406b8d7100e20fbc24185950bea101e6438a0887df05ec6b883ef015210a4272848a87df05ec6b88643003213942458a970b290f860dc82a3070a33d2113c0f50ada0ce40258227011603f407d81891b122a9c1f0801917950f862b68339044e06245b080d701fa03d407d804b011623f40bb817b04de0b0c0e182c900e612c4259835d0e5e2692113c0f50ada0ce4025840716c237fc2348bfb08b2114c2698dfd002a0a9407b8a7303f6089c1f783e10e722822234c56d1bfe03d419c804b051e2ef411381b903d611a407c84550a52)) (q (ReplayFast.packedGroup 6 0x6e00d8060810f18e431684b7087e18cc34a887711ba01842f580db009e313a01ec62d0c7218cc15282a30dfe1bf401e8071095a12e428e80db0586013c0d38695051e03d468f8085810e0214304428f8c5a18cc34a832d0bda17a410f828f10f5069e3af8b00807b18b431c8633054a0a7c15082a3065a0e0401e8695168a1a640d38ccd0526036c0278c4f0bda17ac07a82d3093a342c3af83f285a71d1c399403d8c720a94151806101ba036c1418073009e313c0f685ed007a03d424c860914120ebc075427d87f605d41c9421b928e1c120b0c06105860a8c37f80dd0506036c06a85a7065a36ec0c3816100e60a4c114804f08ae37640d8c6570be1061e25b842b00e6013c43e41618b4e221c37f8071095a21ec2098dd90bde013c11240618b4e06c40c3888700c231cc0b0420f865a0b34686889f096e14720c3c6ff09e213bc69981b91b75058619688251a2a343434f86a910f501860d8832d104a169c33e828300c21a0c3448a7305a635dc1bc86ff054a069c102851d0856100451485f70d6a083c13e818702c205e41f841b1865a20941fc81b10902375414180610d061a2418c82d302c20de410d83f102f20f1a240c3f90c5a18cc19688250b4e2dbc34f8679096e1ad428e860911da1bfc2778d330372020a1fcc62d0c7218cc19688250b4e023435b81ed09022dbc34f84b70a3a13bc27683f8890320942d386830d1229cc37f85fb090214720d8c18d065a182435a8679050601840d88a73029a35dc59882a5034e126446646798c5a18cc19688250b4e2dbc34f887b096e34cc28e81b909e213bc37544e795ba269a14ac6a90b4e19e437984a70cc5009e013875b1411009e354863309ce169c14a802715121b2433144e78cf2139c37742958dea0a5431986a90b4e282433b85f50cca198c377872d16ea129c56e46f58c661aa437886c98cee282231bc37107460fda31ac1950ada2da203fc54300fd181619e855d0e3d14de2d38c2289ef379c4f844c3863a2e5a208c55f17a110363568bc68797036c1c3c56309050cde199804b0c86071c6e788c11b262a1c152842d1b750a0614086650cc631840388a88850319fc3408a8918c219aa13bc27719fa19ac33f8a8884c700cc01a823b85ba231a0cec64315f505a659a8608826703e43ef857b06fe1caa090c6c90d9a0f6a00ec757031e002c090801d132504860058757022e0d940c781330f9a2a94090899482672b5c5618984824303245d9401d8eae045c1b2818f15ae1f2c5638307001615ac5c685b105661c542fe86450c96007208ec3bd0c11045e395857b0f01044e33382c10dea1044271849a81c70efc39b408f934e004e3ab801280d702341e2401b81ba0a0a009c01b06f61ca439584b900260a8400a806b0f0201cc3e380ab18f101ae036815d00d5006e1bd87290e5612e400982a102420944344807319a605740ce806a80270a841bd87290e562a0c3ef869302a634640e0823a8023274c20585f6801f217c00d860501c62f5c3078117001e1c2c0478850801f006c30280e317ae2fec00980110e92003c1898112811f023c5e64113826622da047cae5104e004c008800f011e206c0718bd70036181430781170226240c186870b03662cac15c8857109e19b41b28ac7145a1ca43fb8747115622dc0ec88450796081a089c11d014b1d140158c550e51023e00d860501c62f5c3078117002600440078113014a22e4382885110ae2a64563886718ca22ac18081d90a0202e40b4808f06f621cc45b81a5040e0a2c59f8a1082d3045c0088013001e029445c801b0c0a038c5eb860f0226203420a8867109a19f42d081690ba6126c03881ca82d319f42d08bec814b02945e6414b83b2215c527860f0bbd052639e87c282670bbc1808537115d044e5e6811307be22da089c0e317ae004c008800f0e7e219c19b8a108037217c0098011001e006c6b5802f1172219c052c84d0e8a1c3a01fc60d10962d0201cc62d070d006e5e680110026003c01788b910be046c42f80130022003c0a48861116e038c5eb8309056604cc08b80a500361cfc206870510b61dec42781e310a22b9401788b90b6218d401f87e900721ed45fd874906ca073c14382bb07a60f5415c821f01720a140d6814b10460d14615811303020b544558745152a291c45e80670a4a2894410414b82fe004c008800f005e22e401c8bfb0ac604d20a4c011001e004c481814906f61fda0a4c90302661cbc08ec11d109904ce0088013001e1fdc0098011001e00bc45c857d093615fc0a2868919322132052c0110026003c01788b90aea217c0098011001e225c3fb402f81c62f5c43088b7002600440078867005e1cfc508883d18c900be42f80130022003c3e4814b01c62f5c08b8861116e0bf4384885b0ef618d41e9828107aa05a442f8b19029205fc4278a2d10a22b9454c80b90022004c007803f0fd200e43da802f17f61d2416c82db04c62134052811300ce208c410813303b60ccc481883505722efc0d284c3098e088c2fe8a8e8297038c5eb811710c222dc17e8709109e28b44288a9910be2c640088013001e219c31a803f0fd21ed40178749029618dc16c82db109a05b40528067104207740ed8bbf0b06130c26388bd151e183427b88408c6f0d9442f823f0e8a17d43954635979a217c1cb8c9e8c13) (ReplayFast.packedGroup 6 0xbbc18488c112fd010606c85630aee147c20a81910d8604dc02082ef151611e2002c9b51a52277450089f30c0e273c6b78c7b10a2215c4248a09000a263c2c18a990c0e23cc2c282d795721a84088c257134900164ee8d6f13e6181c63d884f0b06216c3bd8a2d10ae293c42488511532273c088893111e622b417e858515721a943c887ab030a001462d85db05b900162c180f10a4614a400285e105ae0f541ec8243177d1a4e157879a829b055c0a6825a8cf7064c2cb46798106096c4d240b181620432317c1910b2d08c631781690cf107e62d081c11b321a2c11881f882d31d2c5e983b9076e05a233cc67d1349192e4768b6d0105182e30589168c5f19f45044589910e162230ac5390ffe324a157c2ad055d162630486b514e115562a98cb089f7331c66f44f981ae0c6225ccc01109d12d6348843b0afa12ea258c5750e4d08b6277857d0d121a14696822d07ce126a1f2c0db1a1d0e4e57e81a285eb0b8c1be82010d121c9a171c72b0afe1e02139ca611b6a0b8c3a6419782b60964164838e8253267c4fe89fb0e820b0c094415995de37ac1dc8608825327f44cf8741026627f44f6800d133e1d0455689890eca272c0ac89b1002625ec4fb89e304e6259c094833b168a0e4c4a6839707720edc0cb86091622166c2aa82f513ad09ce14581d90c160bc41394393946e27f20acc74116662d641d284b902b10cee38d8dac84e706cc52e82070d421eec39a8a2d072e290a10cc219128224e449d421984320c2c183895c843325d4188895682ab0ebc11983c680d31ae435d8608801b003413983930eaa269c52f85750dba1c9a006c00d107a265a006c00d04e601a43718a5907720f92047c155067501a600687550e661aac4cf400d84e619144e3808f09f209cc322864704321d5400684b1177601a2258c4f904e6191432385fd043226044f5896f10ea19ec493400d84e618bc4fa821913d609cc323842304320032089c24f04aa044a1c9c755072613ea08eca59172235a408e40b7816e020a139c7550962224c1398677133d12c6139868f043219dc24343e58c121ac452f41018772267a01dc101007509ce3aa87270e52057c38a857900e609542c486f884331d5431d86870c2a1c5c393872902be09541f28073096a12c453d821904e5185634387550c761be438a85890e4d17be1998d4c8a7f2b8c29f42d3871a0b4a2decc5f022e227c6fb458d966a2f6c42e86088a9f1a2c1d7453f902a1702293c641161d0a9615182a5010513d627a838b071a1f7c29344f58e8a13d2293c5f5005513d6394872b0d2617d224ec6931be512062d0867d15061c9c0af807304b2114c5f842af855e020a223c0190b56274a220c3cd09a21992182c305088d0fee1d78ddc87f317fc3518d510da501ae045806a87e70ebc29643f18eda10743c343e985420d821f3c6fb0cca134433443dd8d6a2d921e3c6fb09e60f16332866b095a126a1d7c4f509e6020a0d5c3b103550eb606c815f0a310e8e1458617040d0e4e56e87550afa224a19ec33d154506262ff8d410ce206221c1c2af126d0de61b0835b02f20f12196c4ab15110b4e5a2872885872bbc39b829d87720edc304428f8c962ad20acc3710eb20562069c0d3010509f62ae87130a9e1634314829f15a223a42e485270b79096e11b8d5a843f1d9c6b2400f875e0eb4007420f83460d6c0e8876083ff13c427780830df610e44b841cd928e276c4a8853f138506c66368cbe830f05cc2ca416181ba15dc28c40e18a6a1e7c0c3816103621bec37f84f309ea020c0ff862b038216346638be916122a1c2e78347009a10dc0e68d0709220384370869b19ba28220ffc5350f3e061c0b081b1041e07fc4aa854713a107fe0b08535030e1e7c0d886fb09e613d404181ff0f82087c03385fb196a05ec64f89fa841f13d427980830df61f04503820f03fe087c03389f8843f07c42f5810902f61cea107c62b0b1a331c5f48b09068e2b3465a41ff888217dc0f4804c839b0e143af8b010e520a745c985f483631e7c0c385350a55069e12d81cc815b1bfc05641878f3e11740b0c94512a227342a289c281cf169c2568a890361021e1d1835a810b1adc304406180de01b41c180d717621a7a01ec0610e09006e196801b007a12dc25c8187010e0e1404282ca810f006c01e84b70972061c3e8832d02c2021c0f481b90b562b040d181a70d2a19642f98639009e087c1f483dd01ce28220d3c633052e08820c3c0d509e21472043c161003600f425b87d1095a0cb404185a909de376410780db0592013c043863318e9058600d832d059a0b2c06a80858372020c2d484ef0e01020e0418084810f290434a40618c2a279a01ec32d16fe0e040ff401b865a1bf415182a5003636ec0b0803d00c210cc25b869d199a036c161818680c300f400d8161054a0a8c37e8dbb0dfe0cb43e88695052e018425684b91bb2147406d82c31b55018601e801b02c21f4434a82970d3a0a9415186fd1b761bfc1968381199a01cc06d89a9009e115c6ec85f11b721b7c13e403d8036058415282a30dfa36ec37f832d07ce00f43e88b45010e1a64666825b01b60182043c4b9034d018634c82930452013c6ec8db7093900f61968433096e2d1434c8ccd04b6036c0c3401b865a18cc31c862d007a12dc043801b168a333406d88e1034d))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc50b413d8aea222a09dc5751b0104d62ff8ca882230a9c0d5410d853e130a06ac4ef179d02ce27780b281470aa4051408381aa020a085c141010504260a18082819b033404140d181a2020a067c0cf010502ce2788082815702ac04140a38556020a04ec0b3010501f60518082802f005c0a24061802e043200ac0150289014600a810a808725944a589bf13de010c4d740458a8e0324448402f943a1c1c3078968800b08c434087a30cfe19f433a866d140228144f98607000a018469489b500fa273c09e80d7005e1c1c2a3854310ae213c4a989c5109228b40228dc30d422824084839702223242022c191136a339c025897f163e263c0228a0900a21aec35c848e80a31cec1cb8d9d01ca15540aa852c808b064402580fd0a6204d422a80cd02b620a433c402f8cfa08c45028061136a27cc002807d027a273c33a8d290a422804303893111e619b4382885710920114028813b101a182c36d86d3138a10544b682850d421a8c321810902ba00bc0b1809c805f1684017815504ee14aa0aec4e108b21222084ca3f1411011633e8675140208c450289f30c0e01f44e780611a521c1442b8849000a19b450480450daa04241cb8a3e821319f433a8a01046228144f9860710ae212433680611a521b5435186a50d42216c3bd884f145a1e8c4da80d7126223cc456814707b20f4c088898f021225fc1b388d51b3904261b286a1000a19f43d180610b42269441883af0d1607e40e085ef0211044633e811081af0c4c18a82fd061225b44a9898f12fe035c6bc40458cea19f43d18147140a34a44da8a010c0e1c1442b884f141228b4400893111e622b414582890f121e0c0ae86a30da2202c51f839702c61a844d28257076e263c30482fd05b60b6407280e90bb61554022847b1389057633e88ad12621e8c0a389b50cea2804144805f101219b45028d290c0e1c1442b88490da6057454884dd08da20320aec6070e0a215c42484c0827b19f450485530cfa19d45008a050c0e273c69485350e0a215c42489b5126223cc45687a3028e19b44e2813b027a1a8435d86b90da61b5430484d902c6202a09ec67d140a19d450086071a5214d44e2813b0e0a216c3bd88590f4e215c42489b5126223cc45687a3028e19b439d83970aae254c18a813d18821b5426c8289101606041ea815d12fe0324536888c82bb22b449882b306d904f633e89b5140a254c18a8675072e216c3bd8d291402181c0ae818107b20f54145813c82bb19f433a8a010d461a944a9839710b61dec42b8ac7136a24c447988ad0f46051c511880b0f0e0f4c1238043027b04244b6413b88422032084c365109e28b433e89b50d0219fc2d089a5076a292c1db8383131e042422f8083055e06ec12d82371052083c168897e80fb00142a5807c826f1a84399407d800a13b43d1867d0b4223c421c843314122c0c295869308ce37d4660867f0b422a2414081a10cd5018633e804182760102028c4a1101901065048c35166a35ca002c67d0cea28041188a0513e6181c3d189dd000a254c2a080510e7a34a4504807d0326263c18180ed00821c2c428884f1532078c5a089c503a6052c4b6813d0e7a13846ac8736808319d433e87a30cfe15dc0768d2903261cf42cb85990abe135c4e287fd052225b4020897e80a319f44ee8231140a00144a985410cea28044f986070f4619b4030885110ae213c54c8849145a28240f1858300a2263c18180ed007e161429289c5026e26d43a981d3029605744b6857703fe10420e9c6a10e720e5c2b0415d8326215c42488511532181c33686d30296135c4b6813d8b32227c0ae8bb1188d04de221895301da23cc0a3813705ba273c2ed8ab880a319f433a8a0113e608c450289dd0f4600140308a0910ae21244288a9912a6150430388f3028e19b42c18051168214942c289c508860ad44da813705ae273a09bc577082210e40ff855f12da01345a7860a80a319f40288bdd141101864ee8a0512a6150450940518cfa27741188a05000a254c2a08675140227cc509867d13ba08c450289f30cea28043038857149e282451f85230bb9010606e8d14800b19f44ee89f30462281433a86810f46001409e804100a2158c2b68061131e0ad4504407d8e7a1f0c5044061939e28044f9860700fa0184385407d93ba27cc4e28931115a214442b884f1532293c0f186e7067d014607283c903222804303893111e601442948635139e25b403e813705de0c8c385898f109e03cc0ec814b145a1f9416c407d81ca18d44b68a010c0e02e406b897f061a01f2028c1911402181c02881d302ba19ec09dc753141101464e2844b12da014409d82ef06461c2c25c898e827b277429a8d6f0a7a14a44e240418cfa277433a8a01140a181c3d180410ac615b44e789c51682112c3cb8c5b10b21cf4504870b00c21f0c4c7406185ee0c044bf806112d901063d181910cfa19d45008a050c0e010409e8a090ea6321c2cb84e1113e003c1fa452981b215dc21c851e827b0bbc19183390e16263c4b6884f03b22aaa020c19113ba28045028607138a112c5a088190f2e200442c80410e7a282433d815d0e160bbc09e40419402181c63d8a090aee1d4c2cb400593ba28044f98607028e19b469489b5000a03642bb85631976147c27884ef0b8a10e404189c50a7a112c02080e5007e) (q (ReplayFast.packedGroup 6 0x8e448c83dd14820ebc325834b015a068c488820f046504ae2fe8bb5034a025c049820b03a207cc0fe8c0b00aa015c03a807700f2014c44c85a705960a8c1c0823912320f7409580db11f615242a68910825708e448c87030b4e24540708543025624445dc820f1a6a0eba1c0c0b90bfa024c04a80990e16214442b8859104e21243d3812711f6036c1978915121a2bcc488863112521cfc48b42a3817217f404980950b660a8c385885110b22a643d3812711f6036c27f891485471c0c2d3823912320f74151891501c2150c488845d041e02142fd42a38472169c1a587008473150429c891501b623ea090c09506ca0e14090890c83e70a8c31589110c5224b42fe81f312020c3411c8911070224b20f9c2a30c5224b431589110bfa07cc11c83818a6a14f4325852b123107ce314892d062e07cc47d4239925a025c04980990e16215c563880104162ed423e81d1034a10540338a55141107ce1518629125a0bbc1898301121a241414f88b315be14fc2f581f103e60e8430482cf059a07241b7838104721254333453f8b4e17ec66282e88743169c2f581f103e6033c30484990cc50a8e31589110c5224b42fe85a7088617a42f689090b8224041518443106219242058313062e0c0404e890d11f60e8448242a3925a0a8c29f45c1888624b42d3830d0b82152429e864b11f62464380846107ba23d468e8c8a8a7f17f429f8901061a170432587008b83024c04c847b10da1c2a29fc5fd012602642e0864b08f6200442b870b05de0c5c1808cb911f6241406d853e8c97150c29e834b1229192604980991b320a84418864b075e245448c8539195e18fe436847a804f009c3098a028c47215c582460b80e631b456c45ef8eae1c5a2dfc7530fa616fa2edc753121d16fe3a98b35159a1822258c6fb0961163609489348aff21b46b6457990ae200460d45778ebe1de22b8c42b14fa146a2b7c855132115ae3828467951a1b6a1b5c85115ca2eba023c1b30c420c34233876f0f121f843c1804706d51596068851a8ac300642d7849a8a4709640ad807288831684554867d119217342208668840b18fc55a408d8b422aa433e82790b9a0f3421b842d011a081424d4515855e1c02278c4ef0a32145c06c828313a913ae2d386ec89b3039429644c598a227d2261c1790029063e00e8a09031e27f224dc6650cd2134424d44c186b60ecc1d886088973167c61f44b18b7e146a250c0d90a3d063e3ab818e804f16c45be8601004e27d2247c6ff0a2d00f623585430079121e381873d09623442240c63915ed11b6344838b08d903de2d280f688db15fc34487df039211b416886fd054a10cc2e9446d8d1207242bf87df0a2a174c67f80f688cf19c4515445f80e21a4440944558ab614aa229c981084325fc4b98745031e25ea208c70b10ae293c59243bf877e25fa161c74505850cc61988608877f26043a2890f12f50a460a1829086cf14ac6d88bd884ff15d4523416984fe348a094c01d02d204a219ec98b13b10c7618e8870867731b460a432b8a5602be37d8a21075d005e00b81770029005e0578177002d0bc63a98ae085c71d6c19542d7898a0b920e9c557143d01460bd8050835b2dcc04141ab895e06aa0d4c565171906160cd81ca822f140c3cc81228227137c6bc88c101ef168c04140e385c603dc62f402983aa267a011c571067900764d2899f0052002c4c989a70e8a044c0ea8c671342260c4b9802313461c9c67981850af215d44ce86a10902265c4cd801d14ba24fc4ad856f18dd008e4d387450052038c2fa85790046266c2d08a83030a093c12c86b90cd2114c24d402381c615d44cb89a70e8a002c08989a113261cfc633897303aa260c17888851212232c1b381e510a2215c42d882715ca293c3bd8baf022e06141b286a10d661aec35c811f182e267463281ad018617740118d8d02c606dc3c8844d0ed1038e4d3802b0053002c01481d5134d00a64c98283028e1a142fa867d0cee19b407189a70e8a31a41cb81a9132e104401489988353260c0e989a305ae19f44cd86771342264c0f2884f145a19b40718367134e1d14634839705b207443428271161a319c601897310a2209c2da8a99034a24244658af3035226544cc8bc309ed074e0718283028e1a142fa867d0cee1a0c3368757022e055c0e98bd3134d074e4c9839707820efc0148c3d1331038e4c986850bea19dc4d0868305061cf439f89a71346045c07181570b2e16642b584ea830b2c444d24029934a07544c1899b022e0d944d08c6712e600a44ad8185134633cc19d893f0eca00744cb418585e2221448488cb06ce28545868851109e216c0da8827145a1dec64b8a451ac20f54078818503a61eb2089c6770d5624cc2bd85f50af2044c08b4411971e045c393815b05050e0e212880c86cf17f430986010c3226844ce89950eb619dc3bb43238196329216bc2fd0016264a155c2a505a10a461d781a0843f0a5c27486490df219dc343868f07da121c10f4289838a17d213bc773038202ca107c0fd0f8107e6061889083b319c40da8a2a83ab1d142c641d38b6e16d40d683f0837f120c2ba80d901aa1f7c0d881bf01a106ae27584cb010106862ab8b9e83132f046f8415d85f207520aac05d0311010e3118042828b0acc6e2403d8e0600f201fc53d007d050e154882a8283) (ReplayFast.packedGroup 6 0x9b6196885710b2247440087a70072049c22180c908ea336c480424b8416023410f89110242004c47f80930132092c48a8543065a1c2448e885700722004221847b005a187c494424b9232155c1a5893512123124231420b843e244403c807700ea015c0298055113a1834125820b07422432105c21f1222082c2a488fb0a8624543258535011a24640ca8935152a09b4643875101fa111e271860886cf24d4136c75306cd092e1cb8935193e24c2105c07500ee015403c805300ae2274105821f12221834090870d10b61dec42b8849012e025460686a1126a018e49285bf0e76018c486408d843e2444090807900ee01d402b805300aa148429e808d113a18345458d54811b023410f89110a7a148409080930132092c00885fd0c7e1c32008c6fb0021092e04686fb043e244400988ff00f201dc03a805700a60154221848f0bf617dc44c86a10c6611f4494408d843e244429e85210242004c47f809300f201dc03a805700a6026402a826d11321864125870910ae216440087a7183635b423d808d082a110c47d8563088e18cc494847d0d4217ec2d38924888f111c2fb85a90ac909b610f89110a7a1484090809300f201dc03a805700a6026402a870904da215c400848f08f6183430f8921093b24a429b8792891f004c47f8443089600e449041bf8ac606fa155c46d0a3a10ec21987ef0555087e03c807700ea015c0298055043e1e4a21ec91503fe179a10fc43d043e2484359893488fb04843098a15151a303221ec01311fe087c490863900f201dc03a805700a601542f985a70f25087e10f832f8e7a00b4494873f121a0cbc49a421f843e24d421e844192120d0e3a7833186862a6c3578330887b24a4303890d0242025c04c83a1143a0e5c42b8935109228fc36c421f8242025c04c8909043e24a43038a1d10ae212436c86a1126a0f5e1d2873a843f004c47f89310eba087a0bdc04b0672065431a892b02f60cec1498d6287430b3c48281211a12214c6a9439f821601ca1c2c9310e8a03e21c0c6771261023616789050242024c04a808c865f323c48440a1814214ac0dc83ae865b04840498099084618646e6870a82270c6c321811284730a6411c4319802623fc2fe86190c1a2474490861d09710486167890505fa24340908930859f24c449281d512690a6656081b9016509b600988ff0bfa18b42bf87048497245448886191bda108c2bc423981b62b040e18cba8433028c215848e8027004c105c929005b24c441e8908802724c449a807500ee015403c805300ae004c44e858d125a183c04c8745005a13d444c8121121a0c4c39f8a490472215c1b2884912361ca2090c05500ae01d403b807900a6002c3c9402d926a16344968901005a1cfc48685bf124900b62c6892d061a01d403b805500f2014c02b8013113a183c090802d121a06cc1ef891c82431634496831300ea01dc02a807900a6015c009889d0c1e025c04a809918fa215c42d802d10922b1c3bd81b3122e04841ec8673073e1ea441f41f39baa1e4a090c07500ee015403c805300ae004c44e809701260bcc635401380f201dc03a805700a60154009879281c310ac28b40ad8e7e24c41ef890c8137186c3854013802624c2046c0ed024900b638388651769004e009891d0b4e00b433e809b093a02342fa8770811b2aa424e867d0b9a09e404684a9087a1a24664409b83fa00b400984411239004e04d892900260384486873f058d004e01680ad125a004c17785ee802702b4496812100262422090c02d0016243404d89290c2e16c42d381fd012e02646058ac70f7e1fcc4238bc10db630341b2866d0d421cbc2f8832d0cc502b604d89290c2e16c40fe8097013202b448681f304161c1c42b885b10922b1c3bd86db181a302c33681210e51082e18b8301061a23ec482890109f20e143c041f3815a24343a38934815b026c4948617005a169c04b809301320c4c0f2823910ae0d944248ac70db63034105866d0d420744331872f065a17e204dc02d03fa026c3a189348137169c35486770cca198c37886ef049609b4253829907ae21e2016c1fd015a24c404d892d00161d5c167890d043200b44ac8900813724c405682ef03e6169c0fe8313062e0c04186890d11f6241448083850632026c14f82cb05062b7c12683a10a7e17a43ee42cf8eae16f2056c0ad058f24b4119c129031d02b61198857158e02b2119c05500ae01d403b807900a607cc44c8c290e7a243c49a40e18bb624d2056c05500ae01d403b807900a607cc44c85fd03fa025c0498c0b04162ed40e881a5015a0384385885710020b1c49482cf05a20d9411942cf85422422163c5fd0b4e024c04c86a90c6217ec5f28910846708e4486838512610386381823305a20b3c1b28a410c96244431889290472243419788fb01c215041a542398e7e07944298bc0846714d437f82a5142e246429e853912222454095c42b0a3502b62fe8bb503e607f4605805500ae01d403b807900a6226405686ff054a04ac29a8239142e2462095c0b90bfa024c04a8232815b02e42fe8bb5034a025c049820b03a207cc0fe8c0b00aa015c03a807700f2014c44c809502560b1c05682338e16214442c882715321e9c09388fb01b6245411982a38b66140a119c5fd012e026457989110c6224a42b5873f1262002c48640ad8b4e))) (q (q (ReplayFast.packedGroup 6 0x236c04988d30ab6003c3038035006e2bc402b88db0ab6025446380ff01160fca04ac7071a120bdc46780a91185003e03c873f11e6233c64f8b11032a166c007409391d6181c47b807900ae236c66b88c70126023450e870b0e7e150c47988cf1812235a049c8f700f20bf44678c8f1195022e193814280f3022c03c4063862e0c04031407980f223bc47980930c0e1d6c4754093919e01e44778095118e0bf4049409591e6233c03c88ef00ae236c01a80310132025445f860f11ee1d0c4758b170f7629bc4dc4095815a237c04a88c311e6071c67b837b11950266467809911dd02b602b88db119e01e4477873d006a00dc58a809985de0c5418988bb052222fa049c07911de1cf40494097853e00c401981c7022635e456088d3017222ec2a48122812b01e447788f7012a181c475874311e5025603c88ef0e7a022c467830901271c1c046c857149e26e2045c8f70e8e23ca044c2c1046e0e4203cc08911e5018e45d810d118d015e03b88ef11e6018c30088df0c1e22fc30688d30c0e23ac47b80570a4200d401b87430d0e1c9c03c88d70a72323440c8a4f026e1792004c1c70012175203ccbd5038a1a22031c8f300c623bc03c80898e8223da03cc06311de015c01a8033006e22d429a871480c7018c46b85391b29018e479806311d620f4465406391e6018c39f8075919e15dc473406380ae14842eb89ff11ae01d429a853d0a82234c45d89b91066209c47b806311be01e4641841511e61d142ba85970a2e147c098882c80f319b44d588f280c714d402b85b10872018c0458c5880eb00cc01b84690a490036475800d11e5015e02b807480ef04a447b402380ee237c2fe85d7006a00c445f865119de303c18588cf1176008c479407791be17f401a80310c8a191c46988bf19de303c18581b3119e29ac3b18b8a80af17f42908035006e01e446180890a6a14f429c854111a6235c45d80570bc2293c42b88f7011a1c0c2eb88eb0c9e31f446781950ea60ce40bd833b05260bc202bc0890a8222ec29c88d70a7a234c29a8079118618f4321843900ee015a044c5fd1b2901e62fe8035006600dc45a85d70e06148429a853d0a72150446988d7117601e4044864f011b04f4479408981b62a9c11c804b0666062c152829f1bf604e203cc53911ae150445d853d11a614d431e8643087201dc03c405791d617f401a8031006600dc02b864311a62d0429e88190f2e2004527885908f6178c367870480af175c38185fd117e194c1868439011214d42a088bb0a52015c2e986fb011716942d1856481131c2c05a8bfc80f3036c28d84b10a3e1bfc2e98b9318d901de2fe81a50b8e01dc46181c101b602cc28d4077917e00d4018830d04121eec5638a2d10ae098c01788e70e7a121c47b8bf91b05018e37d85210bae14d446f882d0b9a174403180b311ae14e403ac23311dd018e46f81bb009a018c477823111cd018e29a853911ae14a402bc7a311cd01562fe85cd13c1014e11b822f021204fc24b80728073022404584c106f100b617682e7064e04b200fc5d10802299a00dc013003e2fd40244013858e01e403b807500ae014c02a802d1132004c3008613124224a449a890b1261004e197805500ae01d403b807900a61e4c4848013121a00e44948aa11269004e02a805700ea01dc03c8053005a2264090801b03a2004c44e8ced0d420b3c67d803912521c1c42d877b17820e844848365072e0e0454e4013807224a43548013121a0e8415889348027242400988ff0c660a5c14a86a90b4e006c0f68dc100e61d9c0c986f70c6e111a01cc12100aa015c03a807700f2014c01688990e0e216c3bd847d0d4224d40908097012a018a016c02d126a0e14484402d805a24a40568121012e026433680390e12215c42486d70d4224d45888930807300b449480930c3e244400d801311fe023449081e90a6a00e447d8161123214e421e4161875e117422a40938cda00b449480ad0242025c04c84670e0d0236336802d125202b409080970132181c2338a1c8073004c47f86430a6a01e403b807500ae014c02a85470a82245456287928037023448a89350036087c4888039123a02b42208928811b006c03c807700ea015c0298055005a24a439f8935126207cc48640398a860cb200dc21f002623fc04689190416058400d88fb0aae065401c834b012618cc1b34093811a00e41a5801b11f6024c48e81bf1261024e12588571002082c0468919003623ec2ab801311fe0cac22180390696087c48880930132186423b8415152624c2125c21f1222048403c807700ea015c02980550496226430c87068497006c47d801311fe00e40b08339043e244409087070c3e24a414b87671bc20cea01cc20b043e2444090801311fe024c03c807700ea015c029809900aa24542a1832d0e12247442b862d00722004221847b0c3e127200dc20b043e2444090801311fe024c04a80990a92006c48a826d0e11006e10f89110a920584105808d1232048404980950696152c00d88590f4e1364092401b8a92048400988ff1676218c48085fd0c32006c25c891c82c3023448c821f1222048412588fb0a9211d41a5854b091e2cec43189010c3e058418c8928891f0484049809510b21e9c09280e5152911d610f8911049623ec2a4820b059e048400988ff0126025404c89151b92) (ReplayFast.packedGroup 6 0x2e542558560806b12cc01a403d807a0e9c01e868d0686269201ec2330e7a06f468885f518be1cac01bc37b133d00d662b859880670ba402882e48063153c41840238c72169c2c4401f87ba021200bc0170a5d003e15286ff0ace036c095400d91e6003c03a88f300ee23bc00f88c705fa098c47b87d7158e003c2ba800d00ee23bc00f88c705fa1d1408d88cb112e0dec09988eb11862afc607400d80ee23bc00688e311e600c43ed885b00461cfc47b890b11d500c603b88ef003e231c17e82628047003c03b88ef003e231c17e88bf004622ec00688e30e1215042a488db0a9a234a011c8f700c601dc477801f118e0bf4007800d11c600cc01b86fb069602cc0f482630fb21f6c3cb885b0a4a14f446988f7115207fc47581e511bd007e007807711de015c37f801f06260c2418a88bf11860a6445d401f80460034471800f00ae02cc0f8807711de0d2c37d88f7079200d4018801f0a7a150446988bb115223ac03c88bf007a18845ef8c2d162e19b435087bf108e2c4a03cc63900960c9c129401f80460034471800f00ae02cc0f888f700f222fc479801f0e8a1ccc45d83bb0d7a333c304402391ee01dc01188ee80f301dc477800f06962ff43cb88590136237c5cd88f304ee230a00fc05700ee23bc007834b0a822ff43cb885903c60c5405986fb11ee0034471820311d61cfc0f2801f11bd015e02b88bb11ee018e1e4800f11e6158c3a286030aea046c1e58517075a1fd41c7405791ee015c46d807711de0c542a08bfd0f2e216438480238e7a008a02bc8f7001e05ac465403d801e01dc47780350062237c614861b10ae2b1c6078209118606941f2401f801e01dc477884f0f422cec04b88c2801f23dc46b807711de00d4019801f117e00f44638301001e234c5758cae801f01dc477801f117e00f44638301001e236c00688e30f820e2420688eb0c42015c383873d012a2bbc0b4873280af01dc4778621060200d4018803310ae213c5638a2d162e0b7c4678397186900f600788db001a238c01e807911a500f600788db003e22fc01e88c300ae01dc477806306260eac467407994361f0465e83af020e2ce202bc03d1186235c00f88bf00ee23bc657854310a22a6427e842311be13d4479403d803e22fc00788db00ee23bc00688e3061a00f40828262807b007c45f807711de0c3400788db11ae0034471803500621f5c3ed8ac710b632bc4698389081a23ac3108b17181e233c1ef88f2803f003c46d88d700ee23bc00688e3006200dc01788d30a86007c2fe86330c5a237c21184791002215c01e88e70e7a243a00fc8d7001a238c00788db005e007c461805708c201e437d83af03d217cc6fa88e680f30034471805708c200bc469807711de023445d830f00f102362ab852d08c6347435f81ed1bb501e603b88ef0a86003447180310066032408b812308461e8446f8a2d0b3e098c1f183bd04e5015e03b88ef001a238c01788d30a8600c401980af0a56155c45d830f0192045c09184230f42237c516878b04c500be22e8639015e286a00fc00f11b60034471801f0c723374473401f91ae0034471807711de00c401b88d30a86015c27e880f100211e42fe86190c3e237c475859f038e1ab400f8626801f235c03b88ef0a4214e464688171532003c463802f06060bf417b83011176233c46188bf0152234c27e8057801a238c20a84230fa2237a017c52100ee23bc29c8c8d103a1f6c017400f8a42235c03b88ef0a7232343cb8859001e324c39e82b5119e008e39f88f3023a23aa007c8d7001e0ad4467400f85de01dc477800d11c60c4c18a8309117e22ec461800f053e2d244698cb718ee023a007c52100ee23bc29c8c8d1032200400688e3006200dc0078a6511be18645e4400f80ee23bc45f8625062627fc0a488ce801b003c011805711be17fc006405780ae236c0078079004617f45d288d7006a00c401982050e2e1c5446982ef0a6a157430888bb117e368429388c715fe230a011c00f00f2015c46d8035006226e44198839104e1f1404688df0126026445f8023181e33bc18588cf0c0a22ea04cc9b9011a237c41c87db106e2a14007807900ae236c056871d0132234a056c2ef0652098a04cc05711b6003c03c8031006e0262049c9b9011a237c41b8a8500ae236c0078079006200dc4618093051e0cd44698099957a1c6446b85351791024e00788c31372023446f8833104e20e403c805711b6175c45f8093118e0c7c5678099157a15640d288d714d6234a049c07900ae236c0078b2911761f6c01a803305fe0b72046c8390fb61f1402b88db001e01e42eb8035006200cc04688c30a4e22fc0498209034a08ec04ccb29063e2af4568409380f2015c46d800f165222ec29388bf05de0bfc38b871904fa231a046c8390fb620dc3d3800f00f2023446b8093118e098c17782f3169a22fa049c00f00f2015c46d820511a600c40198bbb1b4222ec45f80c90a8a352a046c7db0f8a003c03c805711b600d40188ba5157a18ec32082ef11d622fc1318b17064a233a017c03500660b72007c8ef11ee003c1a188ca801f23dc4758607011a003c45d802f119e024c04acc9f11e5024e1d288ca805f0c5439f8a1c801f23dc4758607011a015c46d809311a6156c0078095117e00bc18683130602230c4678ab3118d025647b88eb00ae)) (q (ReplayFast.packedGroup 6 0x14f43858851109e209c5168c83083204120a9c9a5068628220a6c73b1411039e17e8a311a1101461198a05134a282400c82370b5e09b453182b50d160f144c784c90cda12b41cb83a5136a0bf4073825b06ca0144160837702ae25fc12a814d13d222845d1817913e61804684811f109e069451688030275053600c89a5046e16bc1e28a630992282434583a501ce096c02882c102ae095415a84ad06ee25fc1b289b5099e0edc1cb826d131e19d40028a0109f6019c4b681d10fd9039e11989a5141209b44c78a050d160e944da82fd14c6006411b85af078a133c1db839709920ad42618153029a09540738675000a280427d806712da074451888d881cf08cc2648a09134a0e942618153029a095450289b505fa0e5c33689e9114209ec37480e713e618046848851109e209c51685b705b206940e8813a84f7321450442558e7a1662044c23316d625fc50283650172056c29182bf182e01cc6cd8089069a17f412a86650b4e168413d8c9113e613dc4de42758dfa0b1a0a8cd3d16a2054413a42cf855e197428a4017845e0d6c1af86fd055e349c204801680a308dc44f8050812301a4048415f82be0e5213acd9b04e904ee2d7813a85930a9c52042c78b5a196c0858360831f063c50340e18d12038215bcb5b0cd219941bc84d109810aae28e82ab0876172c66442b58b5e2aba106c6210419080e06d8d0082f316ac10140eb874a03aa05ac0b502f10ac63a38c8e821f043c68e42ad85421e6a154c3af046e0f9a14cc2830e460dca149c73f06120dac38341f1853e169c14983af03e208dc1ee84c0850308bc2fa41b7834a070c51585f50cda1dc20d0c1d119d9022e04581a0806f26ac08d81b7006d004615386830b4e29040598011172a08dc32a8b0b1a8e1c92124c06f0ac6036428f84f1087d038605980e10531020e05980e1010507d655d849a80a708d411780530c121254629839e83df06e416480b30a31052632181c70292137c19b41bf81e202620d4c39b011d05e60bc86d90bba12fc04741858e8a2ab20bcc6d90daa0924251807682eb2e4452c8cd882d303cc0b782da82770ab46af4101875e14ca011c62b0b3e040459e83b90046267a080c023112a04045c240238c56167c3598023199617c41dc81e9050104de67284391b5204dc2af8c6d0a3d04de0ff84391b5218ac54382a9030a30b41e186ff0b3e2bec284813b026e05a406c89bb0f4633646de41698dfe18ac2cf8afb03fe10e46d48a87055206146168509027604dc0f7850d119202cc06f8beb02b60d844d28765192a0d2209dc4390c3a1b8406c848a826f14240ff84390c562a1c15488c909da1bfc0d2859f15f605d414481a917d604dc0b4836307be04ec1df8cc30172268c15e81bf14f237920bac1ff141218ac0fa89fa82d3142428681ff087236a43158a870552061461683c30b3e2bec53081690926013414480d90f4627ea0b4c17502f205a44648acb0a46165c1b08731078232544d241ef8c56167c16b84391b5218ac54381ef03e20614059858a855310e405981c1150d0a6605985170a3210d40698072810702cc04140f784ee0aac28980f70ba50a5e03c87e6836f1d142ba888e835323440db81a8852b035428c851701a2036421d85a51ba10a4e2d388308523353c6f7428f83ba0e6416c428d90b61dec4278a2d073605941ea416787a6059c1ed414982923382144c7df01b205aa13ecadd17ce0a24554408b81160eba13ac23716a22dac2b0427382120d7202fc4dd00be20220fac5a70d6617cc2f8845b08ae0f1413a81f484db0ed434542638b4613cc41840938186032c04942538c1e1042125cc330d962bca11dc6ff0df6314422586a10bc219940e8839284731c8c2ba815b04ba30ec03942318096241a0dfc575037e1cf4395873d0aea056c3ef8726837f04ec05c85350e0608c41b2815b0472247c0d881cd071606fc2fe823b0a7a271a11dcc1712f108e63ef813b0a6a1bec13b850f0b9a17f410f8980846315d429a8703046208e448f8517039a06fc2e2872e847304ec37d834b0a1e08e42e94231827615d4381823106961cbc11cc5410fbe03644aa42318aea14d448f8517039a17240df421f82d602e437d850d0ba61c9c39781a50e7a0d9415b870684171bec28c40898b5e0222104c8c9180d03d607a82ae811b02343db81de80670aa401942058372345a0f9c29f0639031e1da80c715e907b614f831b1a5d020e0418518837b169c35a866a836f1d641a041938e4234dc141417b80221faa0b5c51f0a361a2467f80b282c31bfc14c4011816613b40f8801082bb12ec03941558a9627720a4c5a30b4a033a0a1ca0713d633b44fa413983a2015c03e82371ab904de5c0896b1afe2632098cb5301321772049c09300e9011e2ec8c270b75004e00980468257004c0aa4129802606da006c013001a0fc2091c013067d0486009800d0d4d047600680131469001e0068013000d045e009800d02b9044e0068ab8820b004c61240b580260a32057c00d0026202a056c00d00262c82054c013001a21a204dc01306d902660098a24812f004c6184095801a1db2049c00d0ed1023e00680131445023600680130f290216009800d0f2101ee006801307a101e6006801300f5017e009805e80ef004c3c3407580261e12031c01314a5015e0098a4c80a3) (ReplayFast.packedGroup 6 0xa1c04f837710d613dc1108223025e272204fca09134a0034034817307721df400c809f08260ebc02b409f8466282400686b313e628143558a010c0e01a420a8407095e10bc0c389cf0a6a2032024c23314122694006806907721aac5028cb302fa055c0398049031a34a2024c23302fe2774504800d0d6627cc50286ab1402181c03481630d4222b4472870719da215c42c81dd149e1e9c0988a0b18a203c46a4845108520214209877f09de01246b78125012f062c4a940799412003435989f3134a01a41dc86b9131e019c1198a09131e0d9400686b313e628143558a010c0e01a40b186b90d4222b407d81071ace254c4ee873d022e1504676885110ae216c0e88827149e1dec58e8a7f136a36340428079052e1ee43728b9903be060c0948842811b08cc504800d0d6627cc50286ab1402181c4d2806907721ae435082ef011a263c57c82e703a203ec08385df1ace254c4ee8a4f0e7a1504311408d8466033450240898466282400686b313e6269403483b90d7228141ae8177027e05c4659807300ce263c02b806385de0bf44da875307e9015e119849f13ba0ff4504800d0d56280435989f3134a01a41dc81630d42281445680531a921144214841309de1cdc4e7873d022e33b44288857109e216c0ee806300ae209c4248a2d05b61e3c060812b012d019e11986a1140a359c17382ed0e7a0bbc0d040538466282400686b313e628143558a010c0e1a845058a4f10ae1c2c08b85351ade15cc2cb40518466008c504800d0d6627cc50286ab1402181c03486a1134a0a8415380f512fe263c17b804500a2282c52788570e0e2b346944045846628144d282a112fe105437f8a09001a1acc4f986ab1402181c03483b90a4232cc295873701fa1cf44a9804502aa273a028c2330b62282400686b3082a33e435d801903f621ac35589f300d23524566809f09ed008e1198a09001a1acc4f98a050d56280430389a500d20ee40b186b90d4222b432f83cd081e008c1ad835f16ee0a840bb898f0a661cdc4bf89dd0e7a0bdc08b8ced10ae216c0ed81dd149e282c0988d49037e15443c780bb139e02e451c8952804708cc24b840f001a197c00c85b114121acc4f98a050d562804303806902c61aec35089a506ca0dc41bb89b51a220a1c4bf81cf061231f4676885110ae216c0e88ae5149e1dec15c8ae91416363469581b3004633c465989dd1a92114427b82d50119008e119822104461acc4f982a709ee0d146a4812f0a65003611980d713d2008c0288a05115a26945048257131e014c37e85ad0b4e1cec399807d13e60e5c1db83b9074a1cf43008d210c1226d44b684bd05fa039c68481db03ba214442b884f10b6293c516877b05b60224085834f06b202ac33384cf092a03ac03989dd047e02b4522806701e606fc1ff8953011e3404006836912fd02261198a09134a095c4c780530e760e5c50283a5136a0bf406b89e90b4e27cc30087330e7a34244278a2d05b603944288a99076e0ee430485ad0dfa1bec0118051016e02e4067808906c208bc33080d313ba3494068825f139d034e05c85330a5a1164265853507c2273c06985110a260572067c233017228244d28257131e014c39d8397140a0e944da82fd01ae27a42d389f30c021ccc39e8d09109e28b416d80e510a22a641db83b90c1216b437d8051019e06b44a989cf01da151c1f0855513b9033617e82f7136a289c4bf405380a60532033c233140a180439e88ad14120b6416d81dd01e603c4098874f0ea628044da86a303120412029c2330046198c4d28665046a28241dc8609092a12640fa8257131e28141d289b505fa133c25e8357072e014402980d713d222b4399873d01d6277408b8851109e28b416c82db148a074407280f312a6019c06689f3016e0a3c05681db037e02cc1ff841f139d045e119873d140a282450a874f140103ae1d7852b0a6614d40728b3681af08cc0118051140a269450485a10cca198c11a80d7136a095c4c782fd01d61ccc1d78a4b0e761cf41568609072e25fc267852b0a6614d40728709145e3672075c23300a2008c2d08663134a035c4ee80eb08060abc20a89b5140a282412b898f05fa1e6c39980b3139e1cf430a40eb8466008c2d08663134a199411a8a09029a0ee430484cf097a0d5c1cb89dd04ae263c06b89b500a2281445685cd0bfa1e6c3998cdf01661cf44f989cf18f63484428884f12da28b432180ad138a35246c740d794120f5c4d24023934a28240a9800501d628240a980050cea280402889a504ae008c06b8a4b1892322466f40238466281430f8621138a25b4011873a81af08cc4ee8a09134a054c33a800504ae1e8c50289b501ae051c6248233140a3444383885b0ef6213c516898f136a282450089a50e760e5c1dc80e705b6291430481d101e612f4665811712d9054e4d28a0904ae19b40a9898f029a08cc5028dc7140227a402889a514120e5c1db83b9074a18244da8d11097a0bf46848b0d01ce214442b884f0332209c4248a2d0b6a326c16d80e502f22774079810500f204843dc88a703c105e654a85550752273a082c233140a34844b682fd1a12213c51682db01ca2c3442d877b048e215c4248c9b10a2209c2da80e7115a291405680f3020a254c1fe841f083a02144e289cf01521ecc0688c27042a0da44c341058c02)))) (q (q (ReplayFast.packedGroup 6 0x27a435989f3140a1aac50086070d420dbc1bb89b51a2210c424b8bef151d00ee504800d0d66269403483b90046000c4f480050d760abc0208d3d06ba00ec025898f008a0ebc39b817d055a02dc1f582be80970abc17682e703ee085c10885ce808b08cc4ee89a51412003403483b9008234f403e82af18860d7435989f3140a1aac500860702c61a8445680ad008a254c0248a4f10ae1c2c6b780b301a232ea024c5df0bba2d4c0ee8098808b03b4022403b934a282400680690772010469e80231842040c01d80b0808b15043858857109e293c51685dd16a630bc04c4041934a0abc504800d00d205dc08482331412003435c89a50d6601a41dc8023000627a40028b95079a2d441b289f3140a1aac50086070e6e1cf42e981a5033607041768dde80471bec2d785ad02120b3a001c233009616c4504800d0d6627cc50286ab1402181c4d280690772058c35c86a1115a008c3368659114201041ad8cf106c60d9444f825d02e201cc03384b3131e02b40228109019a2774055805300061144024870b022e14d42ce404990a2215c4138a4f0b6e177c0d28138808b2694504800d00d20ee4011865900820d6c35c86b313e633c41b18067131e02b435585b11142097403981710cae012c6598056808308cc00686570cda012c50486b313e628143558a010c0e269403180f510a210541e740238466012c2d88a09001a1acc4f98a050d56280430389a500d20ee40b186a1115a008c326864f00a22d4403c8041136a344403086ff05420a9c031897f12fa263c428885710b633b45478a4f03b60774022865f06be05dc09f8171196627740df80490aa2029c4e780b90abe08542b84045846626940288061054e263c02082a112fa25fc504800d0d56344403483b916a201e435985b10096008c32689f3140a28043038d2701ea1054022842b0156273c6b781f880c32694504800d00d20ee45a880790096018203cc2af04e501861ad822f0cbe0222028c2331412003435586b30b62012c011864f03fa27cc5028a010c0e269403483b902c61a844568365011a01e404b807b01ca01441fe877d0e0e33b442781db03ba28b416d806107920dc41b7839d093e25fc3f180b5012901861198a09001a1acc4f98a050d562804303808d134a01a41dc804b00a233c432f877d045e05dc03c83650b62193404f837712fe057c15f8c17019e08cc02882d51412003435586b30b6219340348061015615b40618187139e121428f409f80a201e4025809e816b181c3838ced182e047c42b81dd017e06d44248a4f016901ee0258023141200340348acd0466023403c8a09001a1aac35985b10c9a11ac02589f3140a280430389a500d2058c35088ad136a34440f28ced151e214442b8849149e02f41598377093e011c3e789dc808f209c0ee81db009206fc228844f00f602143fd88090f66137436982450252011c21380c1014d02f611983651412003435989f3140a1aac50086071a2202344bf8c17134a01a41dc8151136a079442b8a4f10a22b9403c86a119da07742d8864f0c9a012c0b188ad017a04c408089dc817b02e461580c312a6273c0c58214812f08cc0258023011a01e41b28a09001a1aac35985b10c9a27cc5028a010c0e269403483b902c61ae435088ad0dfe0a84157835106a6018c4bf866910a2215c1e68ae5149e0aec05e8cb313ba01240be8c2b012d02f60258a09001a1aac50086b313e601a40b186a1017a033e2a98b54817b08cc05c82d5140a181c45689dd00c201242b680c30a36273a03cc9a5131e0a9c03c408d8466282400686ab0d6616c432789a500d20ee4056898f054e28f40bb808c815b08cc0568a04809708cc504800d0d6627cc50286ab1402181c4d2806907721ae435084431416293c42b80630096033c04681770179033e1198a09001a1acc4f98a050d56280430386a10886282c5278857134a01a41dc877d0e0d018e1198a09001a1acc4f98a050d56280403489a5054225fc63e8acd1369012e1198a09134a003403483b916a21acc4f98a050d56280430386a10886282c52788570d720d6c1ae822f021205dc09f817100e6102c033898f00961c2c02985350a59012e11980631409008e50489a5001a01a41dc8023055e012c5a88272809708cc0118051134a0abc504800d0d6627cc03483b90d72281402580bd80ce263c056c2fd05ee26d41b7897e809708cc1b2802300a226941578a09001a1acc4f986b900d21a845028079015a042409f817106aa2e540fa83cd00e2129c06689dd0156014c0788d490912123429a8253110625b4428804b014e254c05e855f139d03361198a09001a1aac50086b313e6269403483b90d42281429887370a6a1cf444188e519da21444b681d115ca068c0d281b901770ae44bf40ad80a226941578a09001a01a41dc8d3d188601f408080ab8466282400686b313e628143558a010c0e01a40b186a1115a27740248a4f10ae1c2c38381171ade1504694833b12a5014611989a5055e282400686b313e628143558a010c0e01a41dc81630d4222b46788177046e0d74046807d1842040c03c895313ba15044418857149e012609a81308047269401186691a4e01440448355011a01e40248233140a282400686b313e61a843558a01134a01a41dc80230efa23944b686bb00320b540fd85b1159a) (q (ReplayFast.packedGroup 6 0x250c30f806106f615d401e81a5032e071c0f7851d129214d420a8a3a80c315d402b806f021207cc29d809880af0114084829f05de1fbc0f982cd0596037403981c3052100f608482ef0e7a01843f7857d0216341401e80b300ad042e03087ef0afa0e3439e80db0d1a01fc01a89aa80c3042414f82ef059a037403040d78d1a01fa030c5750e7a1cb408d83ed00fd015e626851c808b042402280d70039011602b8109053e0bbc022831100c2042c08e87ef00e60374166411d80de04740848057008a0c44030810b0d1214ec029411d86f6007208bc04f007e08a208ac4ed01660584087c1e70065042e1c581ec8213001406181610795030e0618a0f00ad041e363855f0aea02cc37f86fb031e27f4055800b13d601fc50a8851104e0414397866d190616e45d489f5034a25bc0f48639034619642f9410580fe0d9408280b90a3e10d42734105982e063a055c2b313fa002c04f818f0cfa02ac4e3855f0872087a055c9fd01562f9c1b2867d0566002c04f818f0d8e01fc383885b0ef6213c0f18857100226dc059834b0a7a041423984790a4a135c08383db051625bc0dd850b134d041e0bf811519d21652082c2b3013e063c363807f0e0e216c3bd8857158e26dc4fe8443089611244fa8cc712de0a2c5cc8167020a11bc58b820d03a2069409d89a6820b063c184870710ae212436c826b024101960c7896f119201945ce4103830602ba053c3990351025e34c80730d1214640ad872e8093029c024809702030ac400e404b8b3e21ba024c04900960bdc229404b814e025c4c787470096040449e82ef032a0fd41d289828203025c0018375130503f600181ff123d03ee059850b003202760cd81bb00c6027207ac3af173e14b4651810e81e70dec47c8ad3029e0b34168831b049903c6064830705462c9a075c56715b1035e153837b0639034e4af89690c4a2702067c23d03450276019809d05d103363a2890e818f17342e986431191030e232804b05f20182060c6d509461b62050c5530c121164050405b812e000c4c98185136d016602d8058817b02f44d540bf8c3e0a4a049c2770125016602c812a817b08e408d40bb8ada378a006c543001902de2af860a812711b415540878c022222010c021012500e60438038804b009408e401f8b4e007a05ac2a7098102c62b38528815b0ccc0a44027804e063a055c22d0165029e681818e813f344c0c740999942014a008c2330021025e119897c811b08cc4b140898466050a03fc23319850156119805480fb08cc609407b8466073203cc2331bad01a611987ae80cf08cc1a3406384660d22030c23312d5015e11989b280a708cc4fc405184660d12025c233131901261198a04808b08cc4a840418466194a01fc2330c9900ee1198654805b08cc327402384662782006c619178900161198cad131a0bec4d9400393f608cc50489a5140a003435080690d761acc35583b913e628043038023000627a4002803b00320104153804512fe00b417682e703a207dc19085df136a293c6ba402d846628244d2800d00d21acc1dc8023000627a4002803b008201144bf8a0500320a9c0168953061e27cc35c80e502ee041c6b3835d13ba1cf4024803f085a2712016c0fb0059012650489a5001a01a435983b90046000c4f480050ba628244d2800d00d21acc1dc8023000627a4002803b0082011400c825903961734109821d15f1011615380190772098c2c08dd3080a174c0e3812d15f20b140634041846600ec504800d0d66269403483b90046000c4f480050d5628044f986bb0d4228144c78041008a0a84598835b027e05c411780730862174c0e3896d0536239439e83f71a510116119898f0076282400686b3134a01a41dc8023000627a44f98a050d562804303897f05ee011420a842d0866271403f89ce808b08cc0208045140a263c4bf82f70076282400686b3134a01a41dc8023000627a400289f30d562804303804b0ba608cc4bf803b0032282400686b313e6269403483b90d422814024896d0412052c0314049834a26940068a0900d20ee4011800313d20714024404b80d20ee401186a10e6e1cf43838857149e177422184131966197c0bb835e809308cc50282f7007626940068a0900d20ee4011800313d21acc4f986ab1402181c024870b0a6a35bc63680d4809308cc4ee8a0505ee282400686b3134a01a41dc8023000627a400289f30d56280430381630d4222b4428885715ca293c15e85dd00923524061819d139d0116119803b0032282400686b3134a01a41dc8023000627a400289f3140a1aac50086070d421bfc27783af080a174c2e68d6f04121cdc321873d1a922a42020c233131e00ec00c8a09001a1acc4d280690772008c00189e9000a27cc50286ab1402181c3508365015a010427783af080a174c6b781a50e16094c428896d15ca071c05d4041846626944c783651412003435d803b00321acc0fd80690772008c00189e913e628143558a010c0e1a84020897f008a012c1b88d11050e239408f896d034a190c27b404b801a28240348acd16d501164c78041001a28240348acd046625fc1b28a09001a1aec01d80190d6607ec4c789f3140a1aac500860700d21a844da8d11050e239408f8a8f12da06942218d49139203f46594041846600ec4d2800d141201a41dc80230006) (ReplayFast.packedGroup 6 0xfc0008011174200445c780010a9613b45db8c390aea145c019847f0a5500ce0008011171e152c2768bb7187215d428b81ab0b2900460008575001e00442af821900721bec059803d0872147c67f803301620a246bd80730a1613940cd84b5137602ec6a340338022157c2ba803d0872147c07e80390166000410c800f00c62fac06f803302b6067c5f38361133d00f60c789a7007200442af8575001e00f44c0809f140627ac309808313f900f601c80b30aea0004008855f001e00f44c08a0313d6184c4fe8043009d00f6177810f170500e600780010022269c2ba855f0a2e10ac21a8483123e086456e803d00ea03640688039012d00f628b842b086a010c5f580668023063c4d380510ac600f40598011000215d4007805b1706034c4c089fd0cfa2f9c5ca821f09522b7202dc0b30dfe1bec19381e703760b942858d3f04e20a242e2822080a300f40088001134e1bfc0078d9101f500f64d380110aea00f42b18050807b00040088575001e27f433e8be706fa2b741bf843b036201bc28e40118002003c03e803d00b60d2c036885110ae209c52789a7069602cc37d807d0aea27f411b806104922b7416089c713d6004435084c480b700f42b18575001e0e1c28b80d900b627f4141853b16360e3c127807080db1c1c6f6897680b715d401e85630a2e2fdc1c3824113fa064c278806c807b269c4fe807d001e086c42b8a4f10a2209c00082d500b602cc1a5806106ca2b7424f80110079018611b80b500c2271c4f5823b13e9016e00789fd00020b542ba82c900b61cbc1b28add093e00f2037c2f50aea16442c7806e807b01f410d8851104e1dd442d877b10ae293c4db809f1406277c4fa803b0b0a363414b803c80df1cbc1bf8add17d6144c60c81111b3e125430483b302f9016e4fe80010592003c03d85750cda0a0c100805b17d6147420a809880b70a9c12d82750e010156184805a807b280c01e8954800300fc000402789da152c02b40018aea0004015811b004e080400e402780021d142ba802b004e158c01a862f0fbd00d62b187450aea00ac3018c3b0d31009e00085750e8a009c44d899e804f00043a285750056180c34c8b4500690006037813d031e01bc0008563001e01242ba8981140601544f589fd004e0204041c105020e14ec20a84a0810301542b1857500ea020202ac563123e04dc21c80b10fbe1bec02a821e8103158c2ba800f070e03ac28b80b901b201cc215853b04b203441b2892f182e17f40118231011901d617a80eb03262dea037c03f00de063a038cbf7146619a2037c0010ac6003c024857513fa01bc5f383651302271c501861f182e02e428c816b082a02aa037c9fd0002003c024807d1302269c2b18575049214ec1418365182e02e428c851f041602cc5fb88c480db2e5406840518a2e0a5421d85c516f500062ba80010abe01443ad84e90b250146028818e80cf2b741578097188a1cba028c0010abe003c02489fd00a2247c09b84390b4219f402a821f08a501464fe80010abe003c0248575130227ac50189a7004e010c28c804f8a3e1054083404397d6010c0ad837d01be0382021c53b04b601b40704001800200fe1718037907a267a000c18f0aea27f400084ed171e152c28b803717ce168433e80d50876056c039824f093500de27685170172013c007805100fa00dc1b2815b14fa037c21f81cf163613ac01f826f028a114a01bc4ed0a2e1cbc20d8401010100064fe800f009215d403d870910a2213c42c8ae5145a078c3d38001006e2f9c1b28981136e25544e3899113be2eb461580ed00760b7422280a715d2025201bc00f009201ec38488590f4e00044278a2d10a2209c01b8981136e27ac4aa8a031322277c4d38bad03b2161401d80ed07322b7404280c5093e01d201bc00f13fa15d429d872f028e19b403e804900f61c2442781e3145a215c4248851104e26044db89eb12aa271c501899113be2eb40ec8ab10b0a00ec1cc80a90242136c620400f806e035c007403d936e0f4c1ea8181020500ee2c189de801f00dc007837b134d003e08d85750076010c00780db05a2069410180b70126159c037803d0e5e147c3368677082a019a021c575023602dc29d80dd0e5e19dc3368be701c600ec037803d0abe120c28f80830532010c20a8205034a019e04689eb114a16e2030cb0b0379010e37f80b300c20dca01cc22b044e00e400a403b8aea046c05b8be70e5e19dc03e866d0a760374037803d171e01c403d870d10ae2b1c033829f05a20b340d2831b0076069c00c85af02f6010c04389ea80cf02dc5f3872f0cee01c429d80dd171e19b4037803d00ce02cc28e841500fa01ec3868851104e16d44f540b7823627f2038c0db0ac60f2c038851e813327ac52b89f480e3101420d406f80a6038c3a2818e80cf0064152853b01ba0b44030c2cd0372019a02bc52d17fe14aa022c9b7062625ba01ec057021215d4030837b007a0f9406d85630416147c25484b704f202944fe403d80c20dec346857500ae01c4037803d008a04241778291022a02dc07b81a5032e071c0f780990a3a01f429a8315082a28ec4d640f780ae01bc03882ef021201141488115016e013c030868d053e32ac085869101ee06c2085c04f007e045c11281eb050d0266022868d129e015c037807105de04241488115016e))) (q (q (ReplayFast.packedGroup 6 0x26444c08607143a14e44288857109e2a645728849145a2ebc0b4828f0b060214402883b00221a84089803d0ce6137412240118b4219f447e86650bea031c6d98be6801f001c2d0867d004e00343158df9155210dc2168add04fa0abc46482b6800f063c4db800f000e0c54008804501162552008c00f05fa2642007c9b7134e0034003802b00fe00043838857149e21444138a0313a227ac00789f5003e004c04485dd03a2110c008898100362b9c4aa401b854e03fc0e9855505da351c1d740118aa60044025803115c60ec4016804d0d8a1384248401393ea27ac4e888b100561c1c42d877b10b21e9c42b8ac7109221445728a99104e11ac35086a30d4a00c44c081d9175e006400d896f05160c145d381670192004a00dc1fd011625542a381810192049c5c3801a803f27ac00789f5000e00044e888b1001a00ac03f8707109e28b442b8a4f1092214457288271406154c2358991026a007c04485dd164a0164221896f004a26045d7802100320e6c16d80e50a6100863838857149e17745a9884910a22b9454c83f9089a19bc01082bd0b661412012c00113a22a6441382a106f606dc43982cb01720ccc4aa85470a01007e4f5800d13fa001c015807f00021c1c42b8a4f1406003c4fa8991026a2744458885b0ef6213c516884910a22b94413846b0d421a8c00f80190736059414680e705b60f6412181db01de1b340128c82803f00044e88553028e2ebc1418981056a1dc41bd83af0bea14b411780f516960fa2007c9eb0002274400689fd000e00ac03f870710ae2b1c424885115ca2a64501845d0b4e003c017898112de06cc1d181d10bf61a8400f8b13041e00ec4aa4031854e00441d983b10c121554270845901fe0b8426a80a115aa01e2015c5530bfa008c046845d0655001e00389a68033021401f805d0031001e4db818f13fa001c04f8045062a0bf4150837b12aa264467b8cd1038617d2003c18f000201fc4f58a030c26277c4e885390e0a216c3bd8857149e21244288a99104e26dc45889fd001a11ac0208007006227d40448a7f00b2011c4b7828b03ae00ac01a8042808f063c30989df13a214e43828857109221444138059149e29fc4c8885b0ef62a64458846b0096260402385850085011e142826106d200aa021c297194e00fa003c00100fe00344fe89b7140627ac020818f0c26277c4e885390e0a213c0f18a2d10ae293c424885115ca2a6441388b108d600c44fa80890bba365c5a98059070605a40038323008d00c60c7800100fe280c30989d10a721c1442b884910a22a644db88b1001a11ac2c28b870086160c01840438b4e00044e8818f028e0a0c12f802701962602020c18f0c26277c4e885390e0a216c3bd884f10ae2b1c4248851153222c423584c70082264402189f50d4a2e1c2c28085052e329c00c404b86f606dc67b40438d42063c30985391162175c2d38481170e25bc2c2812104d609a41328ca717321c440d9809a808328b45728a99031e184c29c88b1008227d4352838302d2021400c81470646329c1418981072e1dc41508b5d0be901062eb85850f1a0482015c0c1005500fe047808500ee04a42128912807b129427e403b8a8e03c2008c2a1002100d60b78ca68033201400c400d801a063a013c2a106f61dc414082b6801f169c150837b006a20c401383af046e0fba006c07f0002274450189c70c3e150c406800f13fa00342d0867d0002274403f8a03138e207c42b8ac71092214457289b7082a29542e681a5007601045d581c7037617d44c083af17ce0d944d38b070add00ee0d285a1082a17344db862d008a25bc1458119041a255423885570282019415288a307f5003e00089d100fe280c4e3881100760e5c00089d113be271c03f8a03103e213c0f189fd001a003c4fa8b4101ca168433e8857149e22c420a841714aa1734020821d04260bac0918990807700044e8807f1406271c01d8415102100ee4ef800113a201fc50189c7103e214454c861f10ae20044fe800d001e27d42258c05109e078c5a0816d0b4219f442d877b136e22c452a85cd0082071c5d58981013e17d405f8be706ca0f4c01d80ae801f00044e889c7001e204400089d1138e207c0b785d70cfa215c56388490c3e26dc20a8a5500960694022896f00760a2c103820d04ce11c409086d8801f269c00089d1138e207c42d877b10ae2b1c4248851153220442d0867d000227442a189b7082a295402581a5008a25bc1458b99041a0d942388be7001e019201ccc510896092a006c07f001900d61bd81f0801b271c00089eb001a2742019c00f0ee100c608980af0ce200ae02f86d8804f20c401883af00d608dc1e340198252137405786da80230434079400f8bea14040e489e48003000439e800f05ea0072007c0110032000439e800f0aea046c301855f017a147c21c824104fe0e3c27481570b390066000813d00fd0046000873d002225844cf401180a600dc00c801100021cf40138575001e108402a8023148e00d40c2807b0e16213c0f189b10e7e0cf200cc01100021cf464f8159133d0046000803700fd00060078575000200440ba811b030a180c0158b110e8a07540138b1b00e61a640ad8157006600642af843902d5006605980190dfe1bec2cb85630a0e02742e88b7900d2033a019c51d0866170c05187008023) (ReplayFast.packedGroup 4 0x20bc02b829d075e13342cd80f90b2606442fa889f002a089a003c005000e00362b4801c800f267c0028011193e0e5c3a28733001e001c21080550002003414e8023097a134c385885110ae213c4138a99149e28b43ba89cb1aae27dc4c489e313da076416d8135007e039407485310aae2532008c00f000e00142108001006e0154011870b10a2215c4138a991092200452787751396355c4fb898913c6275c4f680390b0a04d42c189b10e7e0062007c005019a0b0c4cf400d8e860cc2004c6c11495001e00284f5000a1d1463380050d1a1d14169899f014a1d141bd82a10e5617d41288b9311f20fa41dc8ab6800b269c41e89a7000a001c00689fd0cfa16840078027002234c4004809119fa215415486c48013004c33e855300122f9c5a885f50af60ebc00b40098b422b741bf843708be005469e4005801a001c002801b031e027c02286431af2071c6c3815b16be1f7c004401b831e269c03f800113a2277c6498857109221445728a990a72280c4db80070b62003423589fd0cfa003c01989f50022260430385830d42004c4b7828b0b0e2e7406084dd100e1e740d786728027168433e86430d2e09f2002c007001a004c0248005015a030a009c18f134e001c4fe85a10cfa16c4006846b00fe0004013800f13ea26dc4e88a0313be)) (q (ReplayFast.packedGroup 1 0x400589fc800300143a2800102660072000c005001a014c0028001030a00a2000c005001a003c003899f0a6a00143a28001107a1ec464f87330012) (ReplayFast.packedGroup 0 0x180010202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h13 h37 h41 h45 h46 h112 h122 h123 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := negOk (f:=f) (i:=173) (fun eq => h173 ((endpointIff z 44 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u47 := (R (R (R u45 (R (R (R Z2298 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u61 := (R (R (R u45 (R (R (R Z2301 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u63 := (R u61 (R u57 (R u45 Z3117 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R Z4163 u62 62),Z954,Z954⟩,(R u65 Z1670 65),Z2649⟩,⟨⟨(R u71 Z303 71),Z3909,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,Z1828,Z2786⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1384,(R (R (R Z2140 u41 41) u46 46) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z745,(R Z4062 u63 63),Z745,Z745⟩,Z1518,(R Z2380 u109 109),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1704,Z2665⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3929 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),(R u6 Z1918 6),Z2806⟩,⟨⟨Z550,Z4003,Z550,Z550⟩,Z1406,Z2170,Z3198⟩,⟨⟨(R u65 Z835 65),(R Z4086 u29 29),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1561,(R u121 Z2519 121),Z3432⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u6 Z1069 6),Z1744,Z2688⟩,⟨⟨Z428,Z3946,Z428,Z428⟩,Z1301,(R u47 (R u7 Z1967 7) 47),Z2855⟩,⟨⟨Z612,Z4019,Z612,Z612⟩,Z1422,Z2233,Z3291⟩,⟨⟨Z880,Z4109,Z880,Z880⟩,Z1582,Z2571,Z3512⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),Z1786,Z2745⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,Z1354,(R u112 Z2042 112),Z2888⟩,⟨⟨Z682,Z4038,Z682,Z682⟩,(R Z1479 u125 125),(R u112 Z2261 112),(R u112 Z3307 112)⟩,⟨⟨Z921,Z4147,Z921,Z921⟩,Z1621,(R (R Z2618 u49 49) u59 59),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,(R (R Z4167 u62 62) u63 63),Z975,Z975⟩,(R u65 Z1679 65),Z2653⟩,⟨⟨(R u71 Z311 71),Z3913,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,Z1846,Z2791⟩,⟨⟨Z521,(R Z3987 u29 29),Z521,Z521⟩,Z1388,Z2147,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z771,(R Z4072 u53 53),Z771,Z771⟩,Z1523,(R u112 Z2472 112),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3778,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,Z1720,Z2675⟩,⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2833⟩,⟨⟨Z554,Z4007,Z554,Z554⟩,Z1410,Z2211,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z849,Z4090,Z849,Z849⟩,Z1566,(R u121 Z2528 121),Z3439⟩⟩,⟨⟨⟨Z164,Z3829,Z164,Z164⟩,(R u6 Z1076 6),Z1751,Z2692⟩,⟨⟨Z437,Z3950,Z437,Z437⟩,Z1312,(R u71 Z1988 71),Z2861⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1427,Z2243,Z3295⟩,⟨⟨Z889,Z4113,Z889,Z889⟩,Z1587,Z2583,Z3564⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3897,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1129 7),Z1798,(R Z2751 u125 125)⟩,⟨⟨Z480,(R Z3970 u53 53),Z480,Z480⟩,(R Z1372 u123 123),(R u112 Z2054 112),Z2896⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4044,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1493,Z2265,Z3317⟩,⟨⟨Z928,(R Z4151 u62 62),Z928,Z928⟩,Z1628,Z2626,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u65 Z1685 65),Z2657⟩,⟨⟨Z315,Z3917,Z315,Z315⟩,Z1196,Z1850,Z2796⟩,⟨⟨Z527,Z3991,Z527,Z527⟩,Z1392,Z2156,Z3096⟩,⟨⟨(R u112 Z778 112),(R Z4076 u63 63),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1531,(R u112 Z2480 112),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,Z1725,Z2679⟩,⟨⟨(R u65 Z408 65),(R Z3937 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1263,(R u70 Z1946 70),Z2841⟩,⟨⟨Z564,(R Z4011 u62 62),Z564,Z564⟩,Z1414,(R (R Z2221 u111 111) u123 123),Z3246⟩,⟨⟨Z858,(R Z4097 u53 53),Z858,Z858⟩,Z1571,Z2541,Z3472⟩⟩,⟨⟨⟨Z190,Z3859,Z190,Z190⟩,(R u70 Z1093 70),Z1763,Z2696⟩,⟨⟨Z451,Z3954,Z451,Z451⟩,(R Z1320 u122 122),(R u71 Z2000 71),Z2869⟩,⟨⟨(R u70 Z667 70),Z4029,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,Z2253,Z3299⟩,⟨⟨Z898,(R Z4122 u63 63),Z898,Z898⟩,Z1601,(R Z2591 u122 122),Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3901,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1812,Z2766⟩,⟨⟨Z490,Z3974,Z490,Z490⟩,Z1376,(R u121 Z2100 121),Z2907⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2269,Z3321⟩,⟨⟨Z939,Z4155,Z939,Z939⟩,Z1634,(R Z2641 u123 123),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,Z988,Z1696,Z2661⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3925,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1210,Z1890,Z2802⟩,⟨⟨Z537,Z3995,Z537,Z537⟩,Z1402,(R Z2166 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),(R Z4080 u29 29),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1539,(R u112 (R Z2485 u111 111) 112),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),Z1733,Z2683⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1951 70),Z2846⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,Z1418,Z2226,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z873,Z4102,Z873,Z873⟩,Z1576,(R Z2564 u49 49),Z3505⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3863,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),Z1777,Z2730⟩,⟨⟨Z460,Z3958,Z460,Z460⟩,(R (R Z1344 u25 25) u59 59),Z2017,Z2884⟩,⟨⟨(R u70 Z674 70),Z4033,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2257,Z3303⟩,⟨⟨Z907,Z4128,Z907,Z907⟩,Z1612,Z2604,Z3578⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3905,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1152 71),Z1823,Z2782⟩,⟨⟨Z504,(R Z3978 u63 63),Z504,Z504⟩,Z1380,Z2117,Z2911⟩,⟨⟨(R u71 Z726 71),Z4053,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R u112 Z2369 112),Z3337⟩,⟨⟨Z949,(R Z4159 u53 53),Z949,Z949⟩,Z1638,(R Z2645 u123 123),Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z955,(R Z4164 u63 63),Z955,Z955⟩,(R u65 Z1673 65),Z2650⟩,⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,Z1831,Z2787⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,Z1385,(R (R Z2141 u41 41) u58 58),Z3052⟩,⟨⟨Z751,(R Z4063 u29 29),Z751,Z751⟩,Z1519,(R u47 (R u45 Z2393 45) 47),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3763,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,Z1707,Z2666⟩,⟨⟨Z368,(R Z3930 u53 53),Z368,Z368⟩,(R u121 Z1251 121),(R u6 Z1921 6),Z2812⟩,⟨⟨Z551,Z4004,Z551,Z551⟩,Z1407,(R u47 Z2188 47),Z3199⟩,⟨⟨Z840,(R Z4087 u29 29),Z840,Z840⟩,Z1563,(R u121 Z2522 121),Z3433⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,(R u6 Z1071 6),Z1746,Z2689⟩,⟨⟨Z431,Z3947,Z431,Z431⟩,Z1303,(R u47 (R u7 Z1976 7) 47),Z2856⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1423,Z2237,Z3292⟩,⟨⟨Z882,Z4110,Z882,Z882⟩,Z1583,Z2573,Z3514⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3881,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),Z1789,(R Z2747 u125 125)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,Z1365,(R u112 Z2045 112),Z2890⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R Z1480 u125 125),(R u112 Z2262 112),Z3308⟩,⟨⟨Z924,(R Z4148 u53 53),Z924,Z924⟩,Z1623,(R Z2619 u59 59),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,(R u65 Z1681 65),Z2654⟩,⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,Z1847,Z2792⟩,⟨⟨Z522,(R Z3988 u29 29),Z522,Z522⟩,Z1389,Z2148,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u112 Z772 112),Z4073,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1525,(R u112 Z2473 112),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,Z1721,Z2676⟩,⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),(R u70 Z1940 70),Z2834⟩,⟨⟨Z556,Z4008,Z556,Z556⟩,Z1411,(R (R Z2217 u111 111) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z850,Z4092,Z850,Z850⟩,Z1567,(R u121 Z2529 121),Z3469⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,(R u70 Z1086 70),Z1754,Z2693⟩,⟨⟨Z440,(R Z3951 u29 29),Z440,Z440⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2862⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1455,(R u112 Z2250 112),(R u112 Z3296 112)⟩,⟨⟨Z892,(R Z4118 u53 53),Z892,Z892⟩,Z1589,Z2586,Z3568⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3898,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1130 7),Z1799,(R Z2752 u125 125)⟩,⟨⟨Z481,Z3971,Z481,Z481⟩,(R Z1373 u123 123),Z2060,Z2899⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1505 u29 29) u62 62),(R u112 Z2266 112),Z3318⟩,⟨⟨Z929,(R Z4152 u63 63),Z929,Z929⟩,Z1629,Z2627,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1687,Z2658⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3918,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1200,Z1851,Z2797⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,Z1393,Z2158,Z3098⟩,⟨⟨(R u112 Z781 112),(R Z4077 u29 29),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1532,(R u112 (R Z2482 u111 111) 112),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,Z1727,Z2680⟩,⟨⟨(R u65 Z409 65),(R Z3938 u63 63),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1269,(R u70 Z1947 70),Z2843⟩,⟨⟨Z574,(R Z4012 u62 62),Z574,Z574⟩,Z1415,(R (R Z2222 u111 111) u123 123),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z860,Z4099,Z860,Z860⟩,Z1572,Z2560,Z3488⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3860,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),Z1773,Z2698⟩,⟨⟨Z454,Z3955,Z454,Z454⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2880⟩,⟨⟨(R u70 Z668 70),(R Z4030 u62 62),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,(R u112 Z2254 112),(R u112 Z3300 112)⟩,⟨⟨Z902,Z4125,Z902,Z902⟩,Z1609,(R Z2592 u122 122),Z3574⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),Z1820,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z493,(R Z3975 u62 62),Z493,Z493⟩,Z1377,(R u121 Z2104 121),Z2908⟩,⟨⟨(R u71 Z717 71),(R Z4049 u29 29),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,(R u112 Z2366 112),Z3328⟩,⟨⟨Z942,(R Z4156 u62 62),Z942,Z942⟩,Z1635,(R Z2642 u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z1698,Z2662⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3926,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R (R Z1900 u69 69) u109 109),Z2803⟩,⟨⟨Z538,Z3996,Z538,Z538⟩,Z1403,(R Z2167 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),(R Z4083 u29 29),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,(R u112 (R Z2486 u111 111) 112),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),Z1736,Z2684⟩,⟨⟨Z424,Z3943,Z424,Z424⟩,(R (R Z1292 u25 25) u58 58),Z1952,Z2847⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,Z1419,Z2227,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z875,Z4103,Z875,Z875⟩,Z1578,(R (R Z2565 u49 49) u58 58),Z3508⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3864,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z1778,Z2733⟩,⟨⟨Z463,Z3959,Z463,Z463⟩,(R (R Z1345 u25 25) u59 59),Z2023,Z2885⟩,⟨⟨(R u70 Z676 70),(R Z4034 u29 29),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2258,(R u112 Z3304 112)⟩,⟨⟨Z913,Z4129,Z913,Z913⟩,Z1613,Z2613,Z3579⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z1824,Z2783⟩,⟨⟨Z506,Z3979,Z506,Z506⟩,Z1381,Z2132,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z729 71),(R Z4058 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,(R u112 Z2371 112),Z3339⟩,⟨⟨Z950,(R (R Z4160 u53 53) u62 62),Z950,Z950⟩,Z1639,(R Z2646 u123 123),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,(R Z4165 u62 62),Z957,Z957⟩,(R u65 Z1675 65),Z2651⟩,⟨⟨(R u71 Z309 71),(R Z3911 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1172,Z1837,Z2788⟩,⟨⟨Z516,Z3985,Z516,Z516⟩,Z1386,(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R Z761 u48 48),Z4064,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1520,(R u47 (R u45 Z2395 45) 47),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3775,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,Z1710,Z2667⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1252 121),(R u6 Z1924 6),Z2813⟩,⟨⟨Z552,(R Z4005 u53 53),Z552,Z552⟩,Z1408,(R (R Z2194 u41 41) u59 59),Z3204⟩,⟨⟨Z845,(R (R Z4088 u29 29) u62 62),Z845,Z845⟩,Z1564,(R u121 Z2523 121),Z3436⟩⟩,⟨⟨⟨Z162,Z3827,Z162,Z162⟩,(R u6 Z1073 6),Z1748,Z2690⟩,⟨⟨Z433,Z3948,Z433,Z433⟩,Z1306,(R u7 Z1977 7),Z2857⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4021,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1424,Z2238,(R u112 Z3293 112)⟩,⟨⟨Z884,(R Z4111 u62 62),Z884,Z884⟩,Z1585,Z2579,Z3515⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3895,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),Z1794,(R Z2748 u125 125)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R Z1370 u123 123),(R u112 Z2048 112),Z2891⟩,⟨⟨(R u7 Z691 7),Z4042,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2263,(R u112 Z3309 112)⟩,⟨⟨Z925,Z4149,Z925,Z925⟩,Z1624,(R (R Z2620 u49 49) u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,Z977,(R u65 Z1682 65),Z2655⟩,⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1184,Z1848,Z2793⟩,⟨⟨Z524,Z3989,Z524,Z524⟩,Z1390,Z2150,(R Z3078 u58 58)⟩,⟨⟨(R u112 Z775 112),Z4074,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1526,(R u112 Z2477 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3782,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,Z1722,Z2677⟩,⟨⟨(R u65 Z403 65),(R Z3935 u62 62),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1260 121),(R u70 Z1941 70),Z2837⟩,⟨⟨Z559,Z4009,Z559,Z559⟩,Z1412,(R (R Z2219 u111 111) u123 123),(R Z3208 u125 125)⟩,⟨⟨Z854,Z4095,Z854,Z854⟩,Z1569,(R u121 Z2531 121),Z3470⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,(R u70 Z1089 70),Z1758,Z2694⟩,⟨⟨Z448,(R Z3952 u29 29),Z448,Z448⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2863⟩,⟨⟨(R u70 Z661 70),(R Z4027 u53 53),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2251,Z3297⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,Z1590,(R Z2588 u122 122),Z3569⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3899,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1800,Z2753⟩,⟨⟨Z484,Z3972,Z484,Z484⟩,(R Z1374 u123 123),(R u121 Z2093 121),Z2900⟩,⟨⟨(R u47 (R u7 Z704 7) 47),(R Z4046 u62 62),(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R (R Z1506 u29 29) u62 62),(R u112 Z2267 112),Z3319⟩,⟨⟨Z931,(R Z4153 u53 53),Z931,Z931⟩,Z1631,Z2630,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,Z1693,Z2659⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3919,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,Z1881,Z2800⟩,⟨⟨Z532,Z3993,Z532,Z532⟩,Z1394,Z2161,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u112 Z784 112),(R Z4078 u29 29),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1533,(R u112 (R Z2483 u111 111) 112),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,Z1730,Z2681⟩,⟨⟨(R u65 Z412 65),Z3940,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1286,(R u70 Z1949 70),Z2844⟩,⟨⟨Z575,(R Z4013 u63 63),Z575,Z575⟩,Z1416,Z2223,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z863,(R Z4100 u62 62),Z863,Z863⟩,Z1573,(R (R Z2562 u49 49) u58 58),Z3491⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3861,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),Z1774,Z2699⟩,⟨⟨Z457,Z3956,Z457,Z457⟩,Z1322,(R Z2005 u111 111),Z2881⟩,⟨⟨(R u70 Z670 70),(R Z4031 u63 63),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R u112 Z2255 112),Z3301⟩,⟨⟨Z903,Z4126,Z903,Z903⟩,Z1610,(R Z2593 u122 122),Z3575⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3903,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1148 71),Z1821,Z2780⟩,⟨⟨Z501,(R Z3976 u62 62),Z501,Z501⟩,Z1378,(R u121 Z2106 121),Z2909⟩,⟨⟨(R u71 Z720 71),Z4050,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,(R u112 Z2367 112),Z3331⟩,⟨⟨Z945,(R Z4157 u63 63),Z945,Z945⟩,Z1636,Z2643,Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,Z992,Z1699,Z2663⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3927,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,(R (R Z1902 u69 69) u109 109),Z2804⟩,⟨⟨Z540,Z4001,Z540,Z540⟩,Z1404,(R Z2168 u122 122),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z824 65),(R Z4084 u29 29),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1558 u29 29) u63 63),(R u112 Z2487 112),Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1054 u69 69),Z1741,Z2685⟩,⟨⟨Z425,Z3944,Z425,Z425⟩,(R (R Z1293 u25 25) u58 58),Z1958,Z2849⟩,⟨⟨Z579,Z4017,Z579,Z579⟩,Z1420,Z2231,Z3264⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1579,Z2568,Z3509⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3866,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z1780,Z2739⟩,⟨⟨Z466,Z3960,Z466,Z466⟩,(R (R Z1346 u25 25) u59 59),(R Z2033 u48 48),Z2886⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2259,Z3305⟩,⟨⟨Z916,(R Z4130 u62 62),Z916,Z916⟩,Z1615,(R (R Z2615 u49 49) u59 59),Z3598⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3907,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z1825,Z2784⟩,⟨⟨Z507,Z3980,Z507,Z507⟩,Z1382,(R (R (R Z2138 u41 41) u46 46) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R Z735 u111 111),Z4060,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1516,Z2372,Z3341⟩,⟨⟨Z951,(R (R Z4161 u53 53) u63 63),Z951,Z951⟩,Z1640,Z2647,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,(R Z4166 u63 63),Z973,Z973⟩,(R u65 Z1676 65),Z2652⟩,⟨⟨(R u71 Z310 71),(R Z3912 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1174,Z1839,Z2790⟩,⟨⟨Z519,Z3986,Z519,Z519⟩,Z1387,Z2145,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z768,Z4067,Z768,Z768⟩,Z1522,(R (R (R u47 Z2407 47) u48 48) u63 63),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3776,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,Z1715,Z2674⟩,⟨⟨(R (R (R Z391 u13 13) u25 25) u41 41),Z3932,(R (R (R Z391 u13 13) u25 25) u41 41),(R (R (R Z391 u13 13) u25 25) u41 41)⟩,(R u121 Z1255 121),(R u70 Z1935 70),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z553,(R Z4006 u53 53),Z553,Z553⟩,Z1409,Z2200,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z847,(R (R Z4089 u29 29) u63 63),Z847,Z847⟩,Z1565,(R u121 Z2525 121),Z3437⟩⟩,⟨⟨⟨Z163,Z3828,Z163,Z163⟩,(R u6 Z1074 6),Z1749,Z2691⟩,⟨⟨Z434,Z3949,Z434,Z434⟩,Z1307,(R u47 (R u7 Z1978 7) 47),Z2859⟩,⟨⟨Z633,Z4022,Z633,Z633⟩,Z1426,Z2239,Z3294⟩,⟨⟨Z886,(R Z4112 u63 63),Z886,Z886⟩,Z1586,Z2580,Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3896,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),Z1795,(R Z2750 u125 125)⟩,⟨⟨Z478,(R Z3969 u53 53),Z478,Z478⟩,(R Z1371 u123 123),(R u112 Z2051 112),Z2895⟩,⟨⟨(R u7 Z694 7),(R Z4043 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2264,(R u112 Z3310 112)⟩,⟨⟨Z926,Z4150,Z926,Z926⟩,Z1626,Z2623,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,Z978,(R u65 Z1684 65),Z2656⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,Z1849,Z2794⟩,⟨⟨Z526,Z3990,Z526,Z526⟩,Z1391,Z2152,Z3095⟩,⟨⟨Z777,(R Z4075 u62 62),Z777,Z777⟩,Z1528,(R u112 Z2478 112),Z3380⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,Z1039,Z1724,Z2678⟩,⟨⟨(R u65 Z405 65),(R Z3936 u62 62),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),(R u70 Z1944 70),Z2840⟩,⟨⟨Z561,Z4010,Z561,Z561⟩,Z1413,(R Z2220 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z4096,Z856,Z856⟩,Z1570,(R u121 Z2532 121),Z3471⟩⟩,⟨⟨⟨Z189,Z3858,Z189,Z189⟩,(R u70 Z1091 70),Z1760,Z2695⟩,⟨⟨Z450,Z3953,Z450,Z450⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2867⟩,⟨⟨(R u70 Z664 70),Z4028,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2252,(R u112 Z3298 112)⟩,⟨⟨Z896,(R Z4121 u62 62),Z896,Z896⟩,Z1591,(R Z2589 u122 122),Z3570⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3900,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),Z1806,Z2765⟩,⟨⟨Z486,Z3973,Z486,Z486⟩,Z1375,(R u121 Z2098 121),Z2906⟩,⟨⟨(R u47 (R u7 Z706 7) 47),(R Z4047 u63 63),(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1508,(R u112 Z2268 112),Z3320⟩,⟨⟨Z933,Z4154,Z933,Z933⟩,Z1633,Z2639,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,Z1695,Z2660⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3920,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1207,Z1884,Z2801⟩,⟨⟨Z534,Z3994,Z534,Z534⟩,Z1395,(R Z2164 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z786,(R Z4079 u29 29),Z786,Z786⟩,Z1534,(R u112 (R Z2484 u111 111) 112),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,Z1731,Z2682⟩,⟨⟨Z417,Z3941,Z417,Z417⟩,(R Z1290 u25 25),(R u70 Z1950 70),Z2845⟩,⟨⟨Z576,(R Z4014 u63 63),Z576,Z576⟩,Z1417,Z2225,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z866,(R Z4101 u63 63),Z866,Z866⟩,Z1575,(R (R Z2563 u49 49) u58 58),Z3501⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3862,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),Z1775,Z2729⟩,⟨⟨Z459,Z3957,Z459,Z459⟩,Z1339,Z2011,Z2883⟩,⟨⟨(R u70 Z673 70),Z4032,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,(R u112 Z2256 112),(R u112 Z3302 112)⟩,⟨⟨Z905,(R Z4127 u53 53),Z905,Z905⟩,Z1611,Z2594,Z3577⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1150 71),Z1822,Z2781⟩,⟨⟨Z503,(R Z3977 u63 63),Z503,Z503⟩,Z1379,(R Z2112 u109 109),Z2910⟩,⟨⟨(R u71 Z723 71),Z4051,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,(R u112 Z2368 112),Z3335⟩,⟨⟨Z947,(R Z4158 u53 53),Z947,Z947⟩,Z1637,(R Z2644 u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3754,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1701,Z2664⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),Z1905,Z2805⟩,⟨⟨Z545,Z4002,Z545,Z545⟩,Z1405,(R Z2169 u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z830 65),(R (R Z4085 u29 29) u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1560 u29 29) u63 63),(R u121 Z2516 121),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1742,Z2687⟩,⟨⟨Z427,Z3945,Z427,Z427⟩,Z1296,(R u7 Z1965 7),Z2850⟩,⟨⟨Z609,(R Z4018 u29 29),Z609,Z609⟩,Z1421,Z2232,Z3282⟩,⟨⟨Z878,Z4107,Z878,Z878⟩,Z1581,Z2570,Z3510⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3868,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,Z1783,Z2742⟩,⟨⟨Z468,Z3965,Z468,Z468⟩,(R Z1347 u59 59),Z2038,Z2887⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R u112 Z2260 112),(R u112 Z3306 112)⟩,⟨⟨Z919,(R Z4131 u63 63),Z919,Z919⟩,Z1617,(R (R Z2616 u49 49) u59 59),Z3602⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),Z1826,Z2785⟩,⟨⟨Z510,Z3981,Z510,Z510⟩,Z1383,(R (R Z2139 u41 41) u46 46),(R u121 Z2944 121)⟩,⟨⟨Z739,(R Z4061 u62 62),Z739,Z739⟩,Z1517,Z2374,Z3351⟩,⟨⟨Z952,Z4162,Z952,Z952⟩,(R (R (R Z1661 u37 37) u41 41) u49 49),Z2648,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
